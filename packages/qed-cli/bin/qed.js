#!/usr/bin/env node
'use strict';

const { spawnSync } = require('child_process');

const PLATFORM_PKGS = {
  'darwin-arm64': 'qed-cli-darwin-arm64',
  'darwin-x64': 'qed-cli-darwin-x64',
  'linux-x64': 'qed-cli-linux-x64',
  'linux-arm64': 'qed-cli-linux-arm64',
};

function resolveBinary() {
  const key = `${process.platform}-${process.arch}`;
  const pkg = PLATFORM_PKGS[key];
  if (!pkg) {
    const hint = process.platform === 'win32'
      ? ' On Windows, run Qed inside WSL2 (Ubuntu/Debian Linux).'
      : '';
    console.error(`qed-cli: unsupported platform ${key}.${hint}`);
    process.exit(1);
  }
  try {
    return require.resolve(`${pkg}/bin/qed`);
  } catch (_) {
    console.error(
      `@qed-lang/cli: missing platform package "${pkg}" for ${key}.\n` +
      `Reinstall without --no-optional (e.g. npm install -g @qed-lang/cli).`
    );
    process.exit(1);
  }
}

const bin = resolveBinary();
const res = spawnSync(bin, process.argv.slice(2), { stdio: 'inherit' });
if (res.error) {
  console.error(`qed-cli: failed to launch ${bin}: ${res.error.message}`);
  process.exit(1);
}
if (res.signal) {
  process.kill(process.pid, res.signal);
}
process.exit(res.status === null ? 1 : res.status);
