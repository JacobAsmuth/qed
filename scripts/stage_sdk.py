#!/usr/bin/env python3
"""Stage a prebuilt Qed SDK directory for GitHub Releases and containers."""
import os, re, shutil, subprocess, sys
from pathlib import Path


def render_staged_lakefile(src: str) -> str:
    blocks = [b.rstrip() for b in re.split(r"(?m)^(?=\[)", src) if b.strip()]
    def lib_block(name: str) -> str:
        pat = re.compile(rf'(?m)^\s*name\s*=\s*["\']{re.escape(name)}["\']\s*(?:#.*)?$')
        for b in blocks:
            if b.splitlines()[0].split("#", 1)[0].strip() == "[[lean_lib]]" and pat.search(b):
                return b
        sys.exit(f"could not find `lean_lib {name}` block in source lakefile.toml")
    return (
        'name = "qed"\ndefaultTargets = ["Qed"]\n\n'
        '[[input_file]]\nname = "libqed_server"\npath = ".lake/build/lib/libqed_server.a"\n\n'
        '[[lean_lib]]\nname = "Qed"\n\n'
        + "\n\n".join(lib_block(n) for n in ("QedElab", "QedRuntime", "QedServer")) + "\n"
    )


def cp_if(src: Path, dst: Path, exe: bool = False) -> None:
    if src.is_file():
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)
        if exe:
            dst.chmod(0o755)


def cp_sufs(sdir: Path, ddir: Path, base: str, sufs) -> None:
    for s in sufs:
        cp_if(sdir / (base + s), ddir / (base + s))


def main(argv) -> int:
    flags = [a for a in argv if a.startswith("-")]
    pos = [a for a in argv if not a.startswith("-")]
    if not set(flags) <= {"--no-bins", "--strip", "--print-lakefile"}:
        sys.exit("usage: stage_sdk.py <dir> [--no-bins] [--strip] | --print-lakefile")

    home = Path(os.environ["QED_HOME"]) if os.environ.get("QED_HOME", "").strip() else Path(__file__).resolve().parent.parent
    lake_path = home / "lakefile.toml"
    if not lake_path.is_file():
        sys.exit(f"cannot find Qed framework lakefile.toml at `{home}` (set QED_HOME)")
    staged_lake = render_staged_lakefile(lake_path.read_text(encoding="utf-8"))
    if "--print-lakefile" in flags:
        if pos or len(flags) != 1:
            sys.exit("usage: stage_sdk.py --print-lakefile")
        sys.stdout.write(staged_lake)
        return 0
    if len(pos) != 1:
        sys.exit("usage: stage_sdk.py <dir> [--no-bins] [--strip]")

    dst, lib_dir, is_osx = Path(pos[0]), home / ".lake/build/lib", sys.platform == "darwin"
    ext = "dylib" if is_osx else "so"
    for req in [lib_dir / f for f in ("libqed_server.a", "libqed_QedRuntime.a", "libqed_QedServer.a",
            f"libqed_QedRuntime.{ext}", f"libqed_QedElab.{ext}", "lean/Qed.olean", "lean/Qed/Ui.olean", "lean/QedElab.olean")]:
        if not req.exists():
            sys.exit(f"missing prebuilt artifact `{req}`; run `./scripts/qed check && lake build QedRuntime:static QedServer:static` first")

    print(f"▸ staging prebuilt Qed SDK into {dst}")
    dst.mkdir(parents=True, exist_ok=True)
    (dst / "lakefile.toml").write_text(staged_lake, encoding="utf-8")
    for rel in ("lean-toolchain", "Qed.lean", "QedElab.lean", "scripts/axioms.lean"):
        cp_if(home / rel, dst / rel)
    for d in ("Qed", "QedElab", "runtime"):
        if (home / d).is_dir():
            shutil.copytree(home / d, dst / d, dirs_exist_ok=True)

    dst_lib = dst / ".lake/build/lib"
    for base in ("libqed_server.a", "libqed_Qed.a", "libqed_QedRuntime.a", "libqed_QedServer.a",
                 f"libqed_Qed.{ext}", f"libqed_QedRuntime.{ext}", f"libqed_QedServer.{ext}", f"libqed_QedElab.{ext}"):
        cp_sufs(lib_dir, dst_lib, base, ("", ".hash", ".rsp", ".trace"))
    for sub, prefixes in (
        ("lib/lean", ("Qed.", "QedElab.", "qed_Qed.", "qed_Qed_", "qed_QedElab.", "qed_QedElab_")),
        ("ir", ("Qed.", "QedElab.")),
    ):
        sdir, ddir = home / ".lake/build" / sub, dst / ".lake/build" / sub
        if sdir.is_dir():
            for entry in sdir.iterdir():
                if entry.is_file() and entry.name.startswith(prefixes):
                    cp_if(entry, ddir / entry.name)
        for root in ("Qed", "QedElab"):
            if (sdir / root).is_dir():
                shutil.copytree(sdir / root, ddir / root, dirs_exist_ok=True)

    if "--no-bins" not in flags:
        for b in ("qed", "qedjs"):
            dst_bin = dst / ".lake/build/bin" / b
            cp_if(home / ".lake/build/bin" / b, dst_bin, exe=True)
            if "--strip" in flags and dst_bin.is_file():
                flag = "-S" if b == "qedjs" else ("-x" if is_osx else "-s")
                subprocess.run(["strip", flag, str(dst_bin)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    print(f"✓ staged prebuilt Qed SDK at {dst}/")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
