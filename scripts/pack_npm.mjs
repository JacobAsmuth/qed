#!/usr/bin/env node
import { execFileSync } from 'child_process';
import fs from 'fs';
import path from 'path';
import { fileURLToPath } from 'url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');

const TARGETS = {
  'darwin-arm64': { os: ['darwin'], cpu: ['arm64'] },
  'darwin-x64': { os: ['darwin'], cpu: ['x64'] },
  'linux-x64': { os: ['linux'], cpu: ['x64'] },
  'linux-arm64': { os: ['linux'], cpu: ['arm64'] },
};

function readRepoVersion() {
  const src = fs.readFileSync(path.join(ROOT, 'Cli', 'QedSrc.lean'), 'utf8');
  const m = src.match(/def\s+qedVersion\s*:\s*String\s*:=\s*"([^"]+)"/);
  if (!m) throw new Error('Could not parse qedVersion from Cli/QedSrc.lean');
  return m[1];
}

function parseArgs(argv) {
  const opts = { version: readRepoVersion(), out: path.join(ROOT, '.qed', 'npm-dist'), local: false, pack: false, bins: {} };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--local') opts.local = true;
    else if (a === '--pack') opts.pack = true;
    else if (a === '--version') opts.version = argv[++i];
    else if (a === '--out') opts.out = path.resolve(argv[++i]);
    else if (a === '--bin') {
      const pair = argv[++i];
      const eq = pair.indexOf('=');
      if (eq <= 0) throw new Error(`Expected --bin <target>=<path>, got: ${pair}`);
      opts.bins[pair.slice(0, eq)] = path.resolve(pair.slice(eq + 1));
    } else {
      throw new Error(`Unknown option: ${a}`);
    }
  }
  if (opts.local) {
    const key = `${process.platform}-${process.arch}`;
    if (!TARGETS[key]) throw new Error(`Unsupported local target: ${key}`);
    opts.bins[key] = path.join(ROOT, '.lake', 'build', 'bin', 'qed');
  }
  return opts;
}

function copyTree(src, dst) {
  fs.mkdirSync(dst, { recursive: true });
  for (const entry of fs.readdirSync(src, { withFileTypes: true })) {
    const s = path.join(src, entry.name);
    const d = path.join(dst, entry.name);
    if (entry.isDirectory()) copyTree(s, d);
    else fs.copyFileSync(s, d);
  }
}

function writeJson(filePath, obj) {
  fs.writeFileSync(filePath, JSON.stringify(obj, null, 2) + '\n', 'utf8');
}

function buildPlatformPkg(outDir, target, binPath, version) {
  const meta = TARGETS[target];
  if (!meta) throw new Error(`Unknown target: ${target}`);
  if (!fs.existsSync(binPath)) throw new Error(`Missing qed binary for ${target}: ${binPath}`);
  const pkgName = `qed-cli-${target}`;
  const pkgDir = path.join(outDir, pkgName);
  const binDir = path.join(pkgDir, 'bin');
  fs.mkdirSync(binDir, { recursive: true });
  const dstBin = path.join(binDir, 'qed');
  fs.copyFileSync(binPath, dstBin);
  fs.chmodSync(dstBin, 0o755);
  try {
    execFileSync('strip', process.platform === 'darwin' ? ['-x', dstBin] : ['-s', dstBin], { stdio: 'ignore' });
  } catch (_) {
    // Cross-platform or pre-stripped binaries may skip strip cleanly.
  }
  writeJson(path.join(pkgDir, 'package.json'), {
    name: pkgName,
    version,
    description: `Prebuilt native qed binary for ${target}.`,
    license: 'MIT',
    repository: { type: 'git', url: 'git+https://github.com/JacobAsmuth/qed.git' },
    os: meta.os,
    cpu: meta.cpu,
    files: ['bin/qed'],
    preferUnplugged: true,
  });
  return pkgDir;
}

function buildWrapperPkg(outDir, name, version, patchFn) {
  const srcDir = path.join(ROOT, 'packages', name);
  const dstDir = path.join(outDir, name);
  copyTree(srcDir, dstDir);
  const pkgPath = path.join(dstDir, 'package.json');
  const pkg = JSON.parse(fs.readFileSync(pkgPath, 'utf8'));
  pkg.version = version;
  patchFn(pkg);
  writeJson(pkgPath, pkg);
  for (const f of fs.readdirSync(path.join(dstDir, 'bin'))) {
    fs.chmodSync(path.join(dstDir, 'bin', f), 0o755);
  }
  return dstDir;
}

function main() {
  const opts = parseArgs(process.argv.slice(2));
  fs.rmSync(opts.out, { recursive: true, force: true });
  fs.mkdirSync(opts.out, { recursive: true });

  const builtDirs = [];
  for (const [target, binPath] of Object.entries(opts.bins)) {
    builtDirs.push(buildPlatformPkg(opts.out, target, binPath, opts.version));
  }

  const cliDir = buildWrapperPkg(opts.out, 'qed-cli', opts.version, (pkg) => {
    const optDeps = {};
    const depTargets = opts.local ? Object.keys(opts.bins) : Object.keys(TARGETS);
    for (const t of depTargets) optDeps[`qed-cli-${t}`] = opts.version;
    pkg.optionalDependencies = optDeps;
  });
  builtDirs.push(cliDir);

  const createDir = buildWrapperPkg(opts.out, 'create-qed', opts.version, (pkg) => {
    pkg.dependencies = { '@qed-lang/cli': opts.version };
  });
  builtDirs.push(createDir);

  const tarballs = {};
  if (opts.pack) {
    const tgzDir = path.join(opts.out, 'tarballs');
    fs.mkdirSync(tgzDir, { recursive: true });
    for (const dir of builtDirs) {
      const out = execFileSync('npm', ['pack', '--pack-destination', tgzDir], { cwd: dir, encoding: 'utf8' }).trim();
      const tgzName = out.split(/\r?\n/).pop().trim();
      tarballs[path.basename(dir)] = path.join(tgzDir, tgzName);
    }
  }

  console.log(JSON.stringify({ version: opts.version, out: opts.out, packages: builtDirs, tarballs }, null, 2));
}

main();
