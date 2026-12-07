#!/usr/bin/env node
'use strict';

const { spawnSync } = require('child_process');

const args = process.argv.slice(2);
if (args.length === 0 || args[0] === '-h' || args[0] === '--help') {
  console.log('Usage: npm create qed <project-directory>');
  process.exit(args.length === 0 ? 1 : 0);
}

const qedLauncher = require.resolve('@qed-lang/cli/bin/qed.js');
const res = spawnSync(process.execPath, [qedLauncher, 'new', ...args], { stdio: 'inherit' });
if (res.error) {
  console.error(`create-qed: failed to run qed new: ${res.error.message}`);
  process.exit(1);
}
process.exit(res.status === null ? 1 : res.status);
