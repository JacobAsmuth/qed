#!/usr/bin/env python3
"""Fast single-process MaxRSS memory regression canary for Qed."""
import argparse, json, os, re, shutil, subprocess, sys, tempfile, time

MINIMAL_INT_APP = """module
prelude
public import Qed.Client
open Qed

component MemCanaryCss:
  state count : Int = 0
  action inc: count += 1
  view:
    <div>
      <span>{count}</span>
      <button onClick={.inc}>+</button>
    </div>
"""

LEAN_LINK_RE = re.compile(r"\blib(?:Lean|leanshared)\b", re.IGNORECASE)


def build_env():
    env = os.environ.copy()
    elan_bin = os.path.expanduser("~/.elan/bin")
    if os.path.isdir(elan_bin) and elan_bin not in env.get("PATH", "").split(os.pathsep):
        env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")
    env["MIMALLOC_PURGE_DELAY"] = "0"
    env["MIMALLOC_ARENA_EAGER_COMMIT"] = "0"
    return env


def resolve_lean_path(root, env):
    if not os.path.isdir(os.path.join(root, ".lake", "packages")):
        p = subprocess.run(["lean", "--print-prefix"], env=env, capture_output=True, text=True)
        sys_lib = os.path.join(p.stdout.strip(), "lib", "lean")
        if p.returncode == 0 and os.path.isdir(sys_lib):
            return os.path.join(root, ".lake", "build", "lib", "lean") + os.pathsep + sys_lib
    p = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], env=env, capture_output=True, text=True, check=True)
    return p.stdout.strip()


def measure(cmd, env):
    t0 = time.monotonic()
    with tempfile.TemporaryFile() as out_f, tempfile.TemporaryFile() as err_f:
        proc = subprocess.Popen(cmd, env=env, stdout=out_f, stderr=err_f)
        _, status, ru = os.wait4(proc.pid, 0)
        wall_s = time.monotonic() - t0
        rc = os.waitstatus_to_exitcode(status)
        proc.returncode = rc
        rss_mib = ru.ru_maxrss / (1024.0 * 1024.0) if sys.platform == "darwin" else ru.ru_maxrss / 1024.0
        err_msg = ""
        if rc != 0:
            err_f.seek(0)
            out_f.seek(0)
            raw = (err_f.read() + out_f.read()).decode("utf-8", errors="replace").strip()
            err_msg = "\n".join(raw.splitlines()[-8:])
    return rc, rss_mib, wall_s, err_msg


def check_no_lean_links(bin_path, env):
    tool = ["otool", "-L", bin_path] if sys.platform == "darwin" else ["ldd", bin_path]
    p = subprocess.run(tool, env=env, capture_output=True, text=True)
    if p.returncode != 0:
        return {"binary": bin_path, "ok": False, "hits": [], "error": (p.stderr or p.stdout).strip()}
    hits = [ln.strip() for ln in p.stdout.splitlines() if LEAN_LINK_RE.search(ln)]
    return {"binary": bin_path, "ok": len(hits) == 0, "hits": hits}


def main():
    ap = argparse.ArgumentParser(description="Run fast Qed single-process MaxRSS canaries.")
    ap.add_argument("--json", action="store_true", help="Emit machine-readable JSON output")
    ap.add_argument("--check-links", action="store_true", help="Build Examples.Counter dist/server if missing and verify zero libLean/libleanshared links")
    args = ap.parse_args()

    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    os.chdir(root)
    env = build_env()
    ext = "dylib" if sys.platform == "darwin" else "so"
    dynlib = os.path.join(".lake", "build", "lib", f"libqed_QedRuntime.{ext}")
    plugin = os.path.join(".lake", "build", "lib", f"libqed_QedElab.{ext}")
    qedjs = os.path.join(".lake", "build", "bin", "qedjs")
    for req in (plugin, qedjs):
        if not os.path.exists(req):
            sys.stderr.write(f"error: missing `{req}`; run `./scripts/qed check` first\n")
            return 1

    lp = resolve_lean_path(root, env)
    lean_env = {**env, "LEAN_PATH": lp}
    counter_src = os.path.join(".qed", "src", "Examples", "Counter.lean")
    cloudbooks_src = os.path.join(".qed", "src", "Examples", "CloudBooks.lean")
    staged_pairs = (
        (os.path.join("Examples", "Counter.qed"), counter_src),
        (os.path.join("Examples", "CloudBooks.qed"), cloudbooks_src),
    )
    if any((not os.path.exists(dst)) or os.path.getmtime(src) > os.path.getmtime(dst) for src, dst in staged_pairs):
        sync_p = subprocess.run(
            ["lean", "--stdin"],
            input="module\nmeta import Cli.QedSrc\n#eval Qed.Cli.syncQedSources\n",
            env=lean_env, capture_output=True, text=True,
        )
        if sync_p.returncode != 0 or any(not os.path.exists(dst) for _, dst in staged_pairs):
            sys.stderr.write(f"error: failed to sync `.qed/src` (run `./scripts/qed check` first):\n{(sync_p.stderr or sync_p.stdout).strip()}\n")
            return 1
    lean_flags = ([f"--load-dynlib={dynlib}"] if os.path.exists(dynlib) else []) + [f"--plugin={plugin}"]
    lean_base = ["lean", "--root=."] + lean_flags
    lean_staged = ["lean", "--root=.qed/src"] + lean_flags
    results = []

    with tempfile.TemporaryDirectory(prefix="qed_mem_canary_") as tmp:
        os.makedirs(os.path.join(tmp, "Examples"), exist_ok=True)
        os.makedirs(os.path.join(tmp, "QedTests"), exist_ok=True)
        app_src = os.path.join(tmp, "MemCanaryCss.lean")
        with open(app_src, "w", encoding="utf-8") as f:
            f.write(MINIMAL_INT_APP)
        prep_rc, _, _, prep_err = measure(
            ["lean", f"--root={tmp}"] + lean_flags + ["-o", os.path.join(tmp, "MemCanaryCss.olean"), app_src], lean_env)
        if prep_rc != 0:
            sys.stderr.write(f"error: failed to compile temp unstyled Int canary:\n{prep_err}\n")
            return 1

        css_env = {**env, "LEAN_PATH": tmp + os.pathsep + lp}
        canaries = [
            ("Examples/Counter.qed (lean)", lean_staged + ["-o", os.path.join(tmp, "Examples", "Counter.olean"), counter_src], lean_env, 400.0),
            ("Examples/CloudBooks.qed (lean)", lean_staged + ["-o", os.path.join(tmp, "Examples", "CloudBooks.olean"), cloudbooks_src], lean_env, 550.0),
            ("Examples.CloudBooks (qedjs --verify-env)", [qedjs, "--verify-env", "Examples.CloudBooks"], lean_env, 250.0),
            ("Unstyled Int span (qedjs --css)", [qedjs, "--css", os.path.join(tmp, "styles.css"), "MemCanaryCss.app", os.path.join(tmp, "out.mjs"), "MemCanaryCss", "--", "MemCanaryCss.app:app"], css_env, 260.0),
            ("lake build --no-build Qed", ["lake", "build", "--no-build", "Qed"], env, 180.0),
            ("QedTests/DbChecksCore.lean (lean)", lean_base + ["-o", os.path.join(tmp, "QedTests", "DbChecksCore.olean"), "QedTests/DbChecksCore.lean"], lean_env, 1150.0),
        ]
        for name, cmd, cenv, ceiling in canaries:
            rc, rss_mib, wall_s, err_msg = measure(cmd, cenv)
            passed = rc == 0 and rss_mib <= ceiling
            results.append({"name": name, "rss_mib": round(rss_mib, 1), "ceiling_mib": ceiling, "wall_s": round(wall_s, 2), "exit_code": rc, "ok": passed, "error": err_msg})

    links = []
    created_dev = False
    dev_srv = os.path.join(".qed", "dev", "server")
    dist_srv = os.path.join("dist", "server")
    try:
        if args.check_links and not os.path.exists(dist_srv) and not os.path.exists(dev_srv):
            created_dev = not os.path.exists(os.path.join(".qed", "dev"))
            p = subprocess.run(["./scripts/qed", "build", "--dev", "--no-verify", "--mod", "Examples.Counter"], env=env, capture_output=True, text=True)
            if p.returncode != 0 or not os.path.exists(dev_srv):
                links.append({"binary": dev_srv, "ok": False, "hits": [], "error": (p.stderr or p.stdout or "missing server binary").strip()})
        for bin_path in (os.path.join(".lake", "build", "bin", "qed"), dist_srv, dev_srv):
            if os.path.exists(bin_path):
                links.append(check_no_lean_links(bin_path, env))
    finally:
        if created_dev and os.path.isdir(os.path.join(".qed", "dev")):
            shutil.rmtree(os.path.join(".qed", "dev"), ignore_errors=True)

    all_ok = all(r["ok"] for r in results) and all(l["ok"] for l in links)
    total_wall = round(sum(r["wall_s"] for r in results), 2)
    if args.json:
        print(json.dumps({"ok": all_ok, "platform": sys.platform, "total_wall_s": total_wall, "canaries": results, "links": links}, indent=2))
    else:
        print(f"{'Canary':<44} {'MaxRSS':>10} {'Ceiling':>10} {'Wall':>8}  Status")
        print("-" * 82)
        for r in results:
            st = "PASS" if r["ok"] else ("FAIL(rc)" if r["exit_code"] != 0 else "FAIL(RSS)")
            print(f"{r['name']:<44} {r['rss_mib']:7.1f} MiB {r['ceiling_mib']:7.0f} MiB {r['wall_s']:6.2f}s  {st}")
            if r["error"]:
                print(f"    {r['error']}")
        for l in links:
            st = "PASS" if l["ok"] else f"FAIL ({', '.join(l['hits']) or l.get('error', 'error')})"
            print(f"Link check (0 libLean/libleanshared): {l['binary']} -> {st}")
        print(f"Total canary wall time: {total_wall:.2f}s  Result: {'PASS' if all_ok else 'FAIL'}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
