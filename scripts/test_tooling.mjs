#!/usr/bin/env node
import assert from 'assert/strict';
import { execFile, execFileSync, spawn } from 'child_process';
import crypto from 'crypto';
import fs from 'fs';
import http from 'http';
import os from 'os';
import path from 'path';
import { fileURLToPath } from 'url';
import zlib from 'zlib';

function execFileAsync(cmd, args, opts = {}) {
  return new Promise((resolve, reject) => {
    execFile(cmd, args, { maxBuffer: 16 * 1024 * 1024, ...opts }, (err, stdout, stderr) => {
      if (err) {
        err.stdout = stdout;
        err.stderr = stderr;
        reject(err);
      } else {
        resolve({ stdout, stderr });
      }
    });
  });
}

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const QED_BIN = path.join(ROOT, '.lake', 'build', 'bin', 'qed');

function readRepoVersion() {
  const src = fs.readFileSync(path.join(ROOT, 'Cli', 'QedSrc.lean'), 'utf8');
  const m = src.match(/def\s+qedVersion\s*:\s*String\s*:=\s*"([^"]+)"/);
  assert.ok(m, 'qedVersion found in Cli/QedSrc.lean');
  return m[1];
}

function hostTarget() {
  const key = `${process.platform}-${process.arch}`;
  assert.ok(['darwin-arm64', 'darwin-x64', 'linux-x64', 'linux-arm64'].includes(key), `supported host target: ${key}`);
  return key;
}

function cleanEnv(overrides = {}) {
  const env = { ...process.env };
  for (const k of ['QED_HOME', 'LEAN_PATH', 'QED_CACHE_DIR']) {
    delete env[k];
  }
  const elanBin = path.join(os.homedir(), '.elan', 'bin');
  if (fs.existsSync(elanBin) && !(env.PATH || '').split(':').includes(elanBin)) {
    env.PATH = `${elanBin}:${env.PATH || ''}`;
  }
  return { ...env, ...overrides };
}

function step(msg) {
  console.log(`\n==> ${msg}`);
}

function ok(msg) {
  console.log(`  ✓ ${msg}`);
}

/* =========================================================================
 * Suite 1: TextMate Grammar & VS Code Extension Validation
 * ========================================================================= */
function testVscodeAndGrammar() {
  step('Suite 1: VS Code extension & TextMate grammar validation');
  const extDir = path.join(ROOT, 'editors', 'vscode');
  const pkg = JSON.parse(fs.readFileSync(path.join(extDir, 'package.json'), 'utf8'));
  const langCfg = JSON.parse(fs.readFileSync(path.join(extDir, 'language-configuration.json'), 'utf8'));
  const snippets = JSON.parse(fs.readFileSync(path.join(extDir, 'snippets', 'qed.json'), 'utf8'));
  const grammar = JSON.parse(fs.readFileSync(path.join(extDir, 'syntaxes', 'qed.tmLanguage.json'), 'utf8'));

  assert.equal(pkg.contributes.languages[0].id, 'qed');
  assert.deepEqual(pkg.contributes.languages[0].extensions, ['.qed']);
  assert.equal(pkg.contributes.grammars[0].scopeName, 'source.qed');
  assert.equal(pkg.capabilities?.untrustedWorkspaces?.supported, 'limited');
  assert.ok(pkg.capabilities.untrustedWorkspaces.restrictedConfigurations.includes('qed.serverPath'),
    'qed.serverPath must be restricted in untrusted workspaces');
  assert.equal(pkg.version, readRepoVersion(), 'editors/vscode/package.json version must match qedVersion');
  const cmdIds = (pkg.contributes.commands || []).map((c) => c.command);
  for (const want of ['qed.toggleGoalView', 'qed.restartServer', 'qed.runCheck', 'qed.formatDocument']) {
    assert.ok(cmdIds.includes(want), `VS Code extension must declare command ${want}`);
  }
  const extSrc = fs.readFileSync(path.join(extDir, 'extension.js'), 'utf8');
  assert.ok(extSrc.includes('vscode.workspace.isTrusted') && extSrc.includes('onDidGrantWorkspaceTrust'),
    'extension.js must gate LSP launch on Workspace Trust');
  assert.ok(extSrc.includes('$/lean/plainGoal'), 'extension.js must query $/lean/plainGoal for Proof Goals panel');
  const hostPath = path.join(ROOT, 'runtime', 'qed_host.mjs');
  const devPath = path.join(ROOT, 'runtime', 'qed_dev.mjs');
  execFileSync(process.execPath, ['--check', hostPath]);
  execFileSync(process.execPath, ['--check', devPath]);
  const hostSrc = fs.readFileSync(hostPath, 'utf8');
  const devSrc = fs.readFileSync(devPath, 'utf8');
  assert.ok(hostSrc.includes('timers = new Map()'), 'runtime/qed_host.mjs must store keyed timers in a Map');
  assert.ok(devSrc.includes('(?:qed|lean|mjs|rs|css)') && devSrc.includes('projectRoot'),
    'runtime/qed_dev.mjs must link .qed files using workspace projectRoot');
  assert.equal(grammar.scopeName, 'source.qed');
  assert.ok(Object.keys(snippets).length >= 10, 'at least 10 snippets defined');

  execFileSync(process.execPath, ['--check', path.join(extDir, 'extension.js')]);
  ok('extension.js passes syntax check, Workspace Trust gates, Proof Goals, qed_dev .qed links, qed_host Map timers, and JSON parse cleanly');

  // Verify every #include resolves and every regex compiles cleanly.
  const repo = grammar.repository || {};
  let regexCount = 0;
  function walkRule(rule) {
    if (!rule || typeof rule !== 'object') return;
    if (Array.isArray(rule)) {
      for (const item of rule) walkRule(item);
      return;
    }
    if (typeof rule.include === 'string' && rule.include.startsWith('#')) {
      const target = rule.include.slice(1);
      assert.ok(Object.prototype.hasOwnProperty.call(repo, target), `unresolved grammar include #${target}`);
    }
    for (const key of ['match', 'begin', 'end']) {
      if (typeof rule[key] === 'string') {
        new RegExp(rule[key]);
        regexCount++;
      }
    }
    for (const key of ['patterns', 'captures', 'beginCaptures', 'endCaptures']) {
      if (rule[key]) walkRule(rule[key]);
    }
  }
  walkRule(grammar.patterns);
  for (const r of Object.values(repo)) walkRule(r);
  new RegExp(langCfg.indentationRules.increaseIndentPattern);
  new RegExp(langCfg.indentationRules.decreaseIndentPattern);
  new RegExp(langCfg.wordPattern);
  assert.ok(regexCount >= 20, `expected >= 20 compiled grammar regexes, got ${regexCount}`);
  ok(`all ${regexCount} TextMate regexes compile and every #include resolves`);

  // Sample pattern coverage checks across core Qed sublanguages.
  const sampleChecks = [
    ['top-level component decl', repo['top-declarations'].patterns[0].match, 'component Quantity:'],
    ['top-level database decl', repo['top-declarations'].patterns[0].match, 'database NotesDb:'],
    ['rpc decl', repo['top-declarations'].patterns[1].match, '  rpc placeOrder(qty: Nat) -> Nat!:'],
    ['invariant decl', repo['top-declarations'].patterns[2].match, '  invariant inRange: 1 <= quantity <= 10'],
    ['top style block begin', repo['style-block-top'].begin, 'style shell:'],
    ['nested style block begin', repo['style-block-nested'].begin, '  style card:'],
    ['CSS property', repo['style-body'].patterns[5].match, '  background-color: #2563eb'],
    ['CSS hex color', repo['css-values'].patterns[2].match, '#2563eb'],
    ['CSS unit', repo['css-values'].patterns[3].match, '0.65rem'],
    ['JSX open tag (html)', repo['jsx-open-tag'].begin, '<button onClick={.decrease}>'],
    ['JSX open tag (component)', repo['jsx-open-tag'].begin, '<Ui.Card title={book.title}>'],
    ['JSX close tag', repo['jsx-close-tag'].match, '</Ui.Card>'],
    ['f-string begin', repo['strings'].patterns[0].begin, 'f"Left: {rem}"'],
    ['dot variant', repo['dot-variant'].match, '{.decrease}'],
    ['duration literal', repo['numbers'].patterns[0].match, '500ms'],
  ];
  for (const [label, pat, sample] of sampleChecks) {
    assert.ok(new RegExp(pat).test(sample), `grammar rule "${label}" should match "${sample}"`);
  }
  // Ensure `<` comparison does NOT falsely match JSX open tag.
  assert.equal(new RegExp(repo['jsx-open-tag'].begin).test('if quantity < 10:'), false);
  ok(`all ${sampleChecks.length} sublanguage match checks passed (blocks, CSS, JSX, f-strings, durations)`);
}

/* =========================================================================
 * Suite 2: Live `qed lsp` JSON-RPC End-to-End Test
 * ========================================================================= */
class LspClient {
  constructor(proc) {
    this.proc = proc;
    this.buf = Buffer.alloc(0);
    this.nextId = 1;
    this.pending = new Map();
    this.diagWaiters = [];
    this.diags = [];

    proc.stdout.on('data', (chunk) => {
      this.buf = Buffer.concat([this.buf, chunk]);
      this._drain();
    });
  }

  _drain() {
    while (true) {
      const hdrEnd = this.buf.indexOf('\r\n\r\n');
      if (hdrEnd < 0) return;
      const hdr = this.buf.slice(0, hdrEnd).toString('utf8');
      const m = hdr.match(/Content-Length:\s*(\d+)/i);
      if (!m) throw new Error(`Invalid LSP header: ${hdr}`);
      const len = Number(m[1]);
      const total = hdrEnd + 4 + len;
      if (this.buf.length < total) return;
      const body = this.buf.slice(hdrEnd + 4, total).toString('utf8');
      this.buf = this.buf.slice(total);
      const msg = JSON.parse(body);
      this._handle(msg);
    }
  }

  _handle(msg) {
    if (msg.id !== undefined && this.pending.has(msg.id)) {
      const { resolve, reject } = this.pending.get(msg.id);
      this.pending.delete(msg.id);
      if (msg.error) reject(new Error(`LSP error ${msg.error.code}: ${msg.error.message}`));
      else resolve(msg.result);
    } else if (msg.method === 'textDocument/publishDiagnostics') {
      this.diags.push(msg.params);
      const remaining = [];
      for (const w of this.diagWaiters) {
        if (w.pred(msg.params)) w.resolve(msg.params);
        else remaining.push(w);
      }
      this.diagWaiters = remaining;
    }
  }

  _send(obj) {
    const body = Buffer.from(JSON.stringify(obj), 'utf8');
    const hdr = Buffer.from(`Content-Length: ${body.length}\r\n\r\n`, 'utf8');
    this.proc.stdin.write(Buffer.concat([hdr, body]));
  }

  request(method, params, timeoutMs = 60000) {
    const id = this.nextId++;
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        this.pending.delete(id);
        reject(new Error(`LSP request ${method} timed out after ${timeoutMs}ms`));
      }, timeoutMs);
      this.pending.set(id, {
        resolve: (v) => { clearTimeout(timer); resolve(v); },
        reject: (e) => { clearTimeout(timer); reject(e); },
      });
      this._send({ jsonrpc: '2.0', id, method, params });
    });
  }

  notify(method, params) {
    this._send({ jsonrpc: '2.0', method, params });
  }

  waitDiag(pred, label, timeoutMs = 60000) {
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        reject(new Error(`Timed out waiting for diagnostics (${label}); saw ${JSON.stringify(this.diags.slice(-4))}`));
      }, timeoutMs);
      this.diagWaiters.push({
        pred,
        resolve: (p) => { clearTimeout(timer); resolve(p); },
      });
    });
  }
}

async function testQedLsp(scratch) {
  step('Suite 2: Live `qed lsp` JSON-RPC end-to-end test');
  const appDir = path.join(scratch, 'lsp-app');
  const env = cleanEnv({ QED_HOME: ROOT });
  execFileSync(QED_BIN, ['new', appDir], { cwd: ROOT, env, stdio: 'pipe' });

  const appQedPath = path.join(appDir, 'App.qed');
  const appUri = `file://${fs.realpathSync(appQedPath)}`;
  const validText = fs.readFileSync(appQedPath, 'utf8');

  let stderrBuf = '';
  const proc = spawn(QED_BIN, ['lsp'], { cwd: appDir, env, stdio: ['pipe', 'pipe', 'pipe'] });
  proc.stderr.on('data', (c) => { stderrBuf += c.toString('utf8'); });

  const lsp = new LspClient(proc);
  try {
    const initRes = await lsp.request('initialize', {
      processId: process.pid,
      rootUri: `file://${fs.realpathSync(appDir)}`,
      capabilities: {},
    });
    assert.equal(initRes.capabilities.textDocumentSync.change, 1, 'LSP enforces full-sync change mode');
    assert.equal(initRes.capabilities.documentSymbolProvider, true, 'LSP advertises documentSymbolProvider');
    assert.equal(initRes.capabilities.documentFormattingProvider, true, 'LSP advertises documentFormattingProvider');
    assert.equal(initRes.capabilities.codeActionProvider, true, 'LSP advertises codeActionProvider');
    ok('initialize negotiated full-sync + documentSymbol + formatting + codeAction');

    lsp.notify('initialized', {});

    const cleanDiagP = lsp.waitDiag(
      (p) => p.uri === appUri && Array.isArray(p.diagnostics) && p.diagnostics.length === 0,
      'initial clean diagnostics'
    );
    lsp.notify('textDocument/didOpen', {
      textDocument: { uri: appUri, languageId: 'qed', version: 1, text: validText },
    });
    await cleanDiagP;
    ok('didOpen App.qed received clean diagnostics on App.qed URI');

    const symbols = await lsp.request('textDocument/documentSymbol', {
      textDocument: { uri: appUri },
    });
    assert.ok(Array.isArray(symbols) && symbols.length === 1, `expected 1 top symbol, got ${JSON.stringify(symbols)}`);
    assert.equal(symbols[0].name, 'Quantity');
    const childNames = (symbols[0].children || []).map((c) => c.name);
    for (const want of ['quantity', 'increase', 'decrease', 'inRange', 'view']) {
      assert.ok(childNames.includes(want), `documentSymbol missing child "${want}" in ${JSON.stringify(childNames)}`);
    }
    ok(`documentSymbol returned Quantity -> [${childNames.join(', ')}]`);

    // Hover on `quantity` in `if quantity < 10:` (line 3, col 7).
    const hover = await lsp.request('textDocument/hover', {
      textDocument: { uri: appUri },
      position: { line: 3, character: 8 },
    });
    if (hover && hover.contents) {
      const hoverStr = typeof hover.contents === 'string' ? hover.contents : JSON.stringify(hover.contents);
      assert.ok(!hoverStr.includes('_qed_s.'), `hover leaked _qed_s.: ${hoverStr}`);
    }
    ok('hover request completed cleanly without leaking internal prefixes');

    // Qed-aware dot-variant completion inside `<button onClick={.dec...}>`
    const comp = await lsp.request('textDocument/completion', {
      textDocument: { uri: appUri },
      position: { line: 9, character: 26 },
    });
    const compItems = Array.isArray(comp) ? comp : (comp && Array.isArray(comp.items) ? comp.items : []);
    assert.ok(compItems.some((it) => it.label === 'decrease'), `expected Qed action completion 'decrease', got ${JSON.stringify(compItems.slice(0, 8))}`);
    ok('completion merged Qed dot-variant action suggestions cleanly');

    // Break invariant `Quantity.inRange` by dropping `if quantity > 1:` guard.
    const brokenText = validText.replace('if quantity > 1: quantity -= 1', 'quantity -= 1');
    const brokenDiagP = lsp.waitDiag(
      (p) => p.uri === appUri && p.diagnostics.some((d) => (d.message || '').includes('Quantity.inRange')),
      'invariant violation diagnostic'
    );
    lsp.notify('textDocument/didChange', {
      textDocument: { uri: appUri, version: 2 },
      contentChanges: [{ text: brokenText }],
    });
    const brokenDiag = await brokenDiagP;
    const invErr = brokenDiag.diagnostics.find((d) => (d.message || '').includes('Quantity.inRange'));
    assert.ok(invErr, 'found Quantity.inRange diagnostic');
    const qedLineCount = brokenText.split('\n').length;
    assert.ok(
      invErr.range.start.line >= 0 && invErr.range.start.line < qedLineCount,
      `diagnostic line ${invErr.range.start.line} out of App.qed bounds [0, ${qedLineCount})`
    );
    // `invariant inRange:` is line 6 in App.qed (0-based); Lean's shifted line would be 10.
    assert.ok(
      invErr.range.start.line <= 7,
      `expected remapped App.qed line <= 7 (not Lean shifted line 10), got ${invErr.range.start.line}`
    );
    ok(`didChange invariant failure remapped cleanly to App.qed line ${invErr.range.start.line + 1}`);

    // Quick-fix codeAction on failing invariant diagnostic
    const actions = await lsp.request('textDocument/codeAction', {
      textDocument: { uri: appUri },
      range: invErr.range,
      context: { diagnostics: [invErr] },
    });
    assert.ok(Array.isArray(actions) && actions.some((a) => (a.title || '').includes('prove:') && JSON.stringify(a).includes('case decrease: omega')),
      `expected prove: quick-fix codeAction with case decrease, got ${JSON.stringify(actions)}`);
    ok('codeAction offered quick fix to insert `prove:` tactic block for failing action');

    // Formatting via textDocument/formatting on messy indentation
    const messyText = validText.replace(/^  /gm, '    ').replace('component Quantity:', 'component Quantity :');
    lsp.notify('textDocument/didChange', {
      textDocument: { uri: appUri, version: 3 },
      contentChanges: [{ text: messyText }],
    });
    const fmtEdits = await lsp.request('textDocument/formatting', {
      textDocument: { uri: appUri },
      options: { tabSize: 2, insertSpaces: true },
    });
    assert.ok(Array.isArray(fmtEdits) && fmtEdits.length === 1 && fmtEdits[0].newText === validText,
      `expected formatting edit restoring canonical App.qed, got ${JSON.stringify(fmtEdits)}`);
    ok('textDocument/formatting normalized messy .qed back to canonical 2-space style');

    // Fix invariant and test $/lean/plainGoal inside an explicit prove: block
    const proveText = validText.replace(
      '  invariant inRange: 1 <= quantity <= 10',
      '  invariant inRange: 1 <= quantity <= 10\n    prove:\n      case decrease: split <;> (try dsimp) <;> omega'
    );
    const proveDiagP = lsp.waitDiag(
      (p) => p.uri === appUri && p.diagnostics.length === 0,
      'clean prove: block diagnostics'
    );
    lsp.notify('textDocument/didChange', {
      textDocument: { uri: appUri, version: 4 },
      contentChanges: [{ text: proveText }],
    });
    await proveDiagP;
    const goalRes = await lsp.request('$/lean/plainGoal', {
      textDocument: { uri: appUri },
      position: { line: 8, character: 21 },
    });
    assert.ok(goalRes && typeof goalRes.rendered === 'string' && goalRes.rendered.length > 0,
      `expected non-empty $/lean/plainGoal at tactic start, got ${JSON.stringify(goalRes)}`);
    assert.ok(!goalRes.rendered.includes('_qed_s.') && !goalRes.rendered.includes('QedVal.val') && !goalRes.rendered.includes('≤'),
      `plainGoal leaked internal Lean syntax: ${goalRes.rendered}`);
    ok('$/lean/plainGoal inside prove: block returned clean Qed-formatted goal');

    // External .qed creation triggers syncQedSources via workspace/didChangeWatchedFiles
    const helperQed = path.join(appDir, 'App', 'Extra.qed');
    fs.mkdirSync(path.dirname(helperQed), { recursive: true });
    fs.writeFileSync(helperQed, 'fn double(n: Nat) -> Nat:\n  return n * 2\n', 'utf8');
    lsp.notify('workspace/didChangeWatchedFiles', {
      changes: [{ uri: `file://${fs.realpathSync(helperQed)}`, type: 1 }],
    });
    // Wait for bridge to process notification via a quick synchronous documentSymbol roundtrip
    await lsp.request('textDocument/documentSymbol', { textDocument: { uri: appUri } });
    assert.ok(fs.existsSync(path.join(appDir, '.qed', 'src', 'App', 'Extra.lean')),
      'didChangeWatchedFiles must sync newly created App/Extra.qed into .qed/src/App/Extra.lean');
    ok('workspace/didChangeWatchedFiles synced new .qed file into .qed/src/');

    // Restore original App.qed and verify diagnostics clear
    const fixedDiagP = lsp.waitDiag(
      (p) => p.uri === appUri && p.diagnostics.length === 0,
      'cleared diagnostics after fix'
    );
    lsp.notify('textDocument/didChange', {
      textDocument: { uri: appUri, version: 5 },
      contentChanges: [{ text: validText }],
    });
    await fixedDiagP;
    ok('didChange fix cleared diagnostics back to 0 errors');

    await lsp.request('shutdown', null);
    lsp.notify('exit', null);
    const exitCode = await new Promise((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error(`qed lsp did not exit within 15s after exit notification (stderr=${stderrBuf})`)), 15000);
      proc.once('exit', (code) => { clearTimeout(timer); resolve(code); });
    });
    assert.equal(exitCode, 0, `qed lsp exited cleanly (code=${exitCode}, stderr=${stderrBuf})`);
    ok('qed lsp shut down cleanly with exit code 0');
  } finally {
    if (proc.exitCode === null) proc.kill();
  }
}

async function createTarGzWithSha256(srcDir, archivePath) {
  const tar = spawn('tar', ['-cf', '-', '-C', srcDir, '.'], {
    env: { ...process.env, COPYFILE_DISABLE: '1' },
    stdio: ['ignore', 'pipe', 'pipe'],
  });
  let tarStderr = '';
  tar.stderr.on('data', (c) => { tarStderr += c.toString('utf8'); });
  const gzip = zlib.createGzip({ level: 1 });
  const hash = crypto.createHash('sha256');
  const out = fs.createWriteStream(archivePath);
  tar.stdout.pipe(gzip);
  gzip.on('data', (chunk) => hash.update(chunk));
  gzip.pipe(out);
  const [tarCode] = await Promise.all([
    new Promise((resolve, reject) => {
      tar.once('error', reject);
      tar.once('close', (code) => resolve(code));
    }),
    new Promise((resolve, reject) => {
      gzip.once('error', reject);
      out.once('error', reject);
      out.once('finish', resolve);
    }),
  ]);
  assert.equal(tarCode, 0, `tar -cf failed (code=${tarCode}): ${tarStderr}`);
  return hash.digest('hex');
}

/* =========================================================================
 * Suite 3 & 4: `scripts/stage_sdk.py --strip` + `qed setup` SHA-256 + npm E2E
 * ========================================================================= */
async function testSdkSetupAndNpm(scratch) {
  step('Suite 3: `scripts/stage_sdk.py --strip` & `qed setup` SHA-256 verification');
  const ver = readRepoVersion();
  const target = hostTarget();
  const stagedDir = path.join(scratch, 'staged-sdk');
  const staticLibs = ['libqed_QedRuntime.a', 'libqed_QedServer.a'].map(
    (f) => path.join(ROOT, '.lake', 'build', 'lib', f)
  );
  if (staticLibs.some((p) => !fs.existsSync(p))) {
    execFileSync('lake', ['build', 'QedRuntime:static', 'QedServer:static'], {
      cwd: ROOT,
      env: cleanEnv(),
      stdio: 'inherit',
    });
  }
  const tStage = Date.now();
  execFileSync('python3', [path.join(ROOT, 'scripts', 'stage_sdk.py'), '--strip', stagedDir], {
    cwd: ROOT,
    env: cleanEnv({ QED_HOME: ROOT }),
    stdio: 'pipe',
  });
  const origSize = fs.statSync(QED_BIN).size;
  const strippedSize = fs.statSync(path.join(stagedDir, '.lake', 'build', 'bin', 'qed')).size;
  assert.ok(strippedSize < origSize, `stripped qed (${strippedSize}) should be smaller than unstripped (${origSize})`);
  ok(`stage-sdk --strip shrank qed binary (${(origSize / 1e6).toFixed(1)} MB -> ${(strippedSize / 1e6).toFixed(1)} MB, ${((Date.now() - tStage) / 1000).toFixed(1)}s)`);

  const serveDir = path.join(scratch, 'http-release');
  fs.mkdirSync(serveDir, { recursive: true });
  const archiveName = `qed-sdk-${ver}-${target}.tar.gz`;
  const archivePath = path.join(serveDir, archiveName);
  const tTar = Date.now();
  const sha = await createTarGzWithSha256(stagedDir, archivePath);
  const archiveMb = (fs.statSync(archivePath).size / 1e6).toFixed(1);
  fs.writeFileSync(path.join(serveDir, 'SHA256SUMS.txt'), `${sha}  ${archiveName}\n`, 'utf8');
  ok(`packed staged SDK archive (${archiveMb} MB, gzip -1 + SHA-256 in ${((Date.now() - tTar) / 1000).toFixed(1)}s)`);

  let tamper = false;
  const server = http.createServer((req, res) => {
    const rel = (req.url || '/').replace(/^\/+/, '');
    const file = path.join(serveDir, rel);
    if (!fs.existsSync(file)) {
      res.writeHead(404);
      res.end('not found');
      return;
    }
    res.writeHead(200);
    if (tamper && rel === archiveName) {
      res.end(Buffer.from('corrupted archive bytes'));
    } else {
      fs.createReadStream(file).pipe(res);
    }
  });
  await new Promise((resolve) => server.listen(0, '127.0.0.1', resolve));
  const port = server.address().port;
  const baseUrl = `http://127.0.0.1:${port}`;
  const cacheDir = path.join(scratch, 'qed-cache');

  try {
    const setupEnv = cleanEnv({ QED_CACHE_DIR: cacheDir });
    const tSetup = Date.now();
    await execFileAsync(QED_BIN, ['setup', '--sdk-url', baseUrl], { cwd: scratch, env: setupEnv });
    const cachedSdk = path.join(cacheDir, 'sdk', ver);
    assert.ok(fs.existsSync(path.join(cachedSdk, '.lake', 'build', 'lib', 'lean', 'Qed.olean')), 'cached SDK extracted');
    ok(`qed setup downloaded (${archiveMb} MB), verified SHA-256, and cached SDK (${((Date.now() - tSetup) / 1000).toFixed(1)}s)`);

    // Tampered archive must be rejected.
    tamper = true;
    let failedTamper = false;
    try {
      await execFileAsync(QED_BIN, ['setup', '--force', '--sdk-url', baseUrl], { cwd: scratch, env: setupEnv });
    } catch (e) {
      const combined = (e.stdout?.toString() || '') + (e.stderr?.toString() || '');
      assert.ok(combined.includes('SHA-256 mismatch'), `expected SHA-256 mismatch error, got: ${combined}`);
      failedTamper = true;
    }
    assert.ok(failedTamper, 'tampered SDK archive must fail setup');
    ok('qed setup rejected tampered archive with SHA-256 mismatch');
  } finally {
    server.close();
  }

  step('Suite 4: npm pack + `npm install --ignore-scripts` + `create-qed` + `qed build`');
  const npmOut = path.join(scratch, 'npm-dist');
  const packJson = JSON.parse(
    execFileSync(process.execPath, [path.join(ROOT, 'scripts', 'pack_npm.mjs'), '--local', '--pack', '--out', npmOut], {
      cwd: ROOT,
      encoding: 'utf8',
    })
  );
  const platPkgName = `qed-cli-${target}`;
  const tgzs = [packJson.tarballs[platPkgName], packJson.tarballs['qed-cli'], packJson.tarballs['create-qed']];
  for (const t of tgzs) assert.ok(fs.existsSync(t), `tarball exists: ${t}`);

  const consumerDir = path.join(scratch, 'npm-consumer');
  fs.mkdirSync(consumerDir, { recursive: true });
  fs.writeFileSync(path.join(consumerDir, 'package.json'), '{"name":"consumer","private":true}\n');
  execFileSync('npm', ['install', '--ignore-scripts', '--no-audit', '--no-fund', ...tgzs], {
    cwd: consumerDir,
    stdio: 'pipe',
  });
  ok('npm install --ignore-scripts installed qed-cli, platform binary, and create-qed');

  const npmQed = path.join(consumerDir, 'node_modules', '.bin', 'qed');
  const npmCreate = path.join(consumerDir, 'node_modules', '.bin', 'create-qed');
  const npmEnv = cleanEnv({ QED_CACHE_DIR: cacheDir });

  const verOut = execFileSync(npmQed, ['--version'], { cwd: consumerDir, env: npmEnv, encoding: 'utf8' }).trim();
  assert.equal(verOut, `qed ${ver}`, `qed --version matches repo version (got: ${verOut})`);
  const helpOut = execFileSync(npmQed, ['--help'], { cwd: consumerDir, env: npmEnv, encoding: 'utf8' });
  assert.ok(helpOut.includes('lsp') && helpOut.includes('setup'), 'qed --help lists lsp & setup');
  const docOut = execFileSync(npmQed, ['doctor'], { cwd: consumerDir, env: npmEnv, encoding: 'utf8' });
  assert.ok(docOut.includes('qed-sdk'), 'qed doctor detects cached qed-sdk');
  ok('npm-installed `qed --version`, `qed --help`, and `qed doctor` work against cached SDK');

  const createdApp = path.join(scratch, 'npm-myapp');
  execFileSync(npmCreate, [createdApp], { cwd: consumerDir, env: npmEnv, stdio: 'pipe' });
  assert.ok(fs.existsSync(path.join(createdApp, 'App.qed')), 'create-qed created App.qed');
  assert.ok(fs.existsSync(path.join(createdApp, '.qed', 'sdk', 'lakefile.toml')), 'create-qed linked .qed/sdk');
  ok('npm-installed `create-qed` scaffolded App.qed linked to cached SDK');

  const tBuild = Date.now();
  const buildRes = await execFileAsync(npmQed, ['build'], { cwd: createdApp, env: npmEnv });
  const buildOut = `${buildRes.stdout || ''}\n${buildRes.stderr || ''}`;
  const sdkRebuilds = buildOut.split('\n').filter((l) =>
    /\b(?:Built|Compiled|Linked)\s+(?:qed\/)?(?:Qed|QedElab|QedRuntime|QedServer|libqed_)/.test(l)
  );
  assert.equal(
    sdkRebuilds.length,
    0,
    `staged SDK triggered unexpected Lake rebuilds during npm-installed \`qed build\`:\n${sdkRebuilds.join('\n')}\n--- full output ---\n${buildOut}`
  );
  assert.ok(fs.existsSync(path.join(createdApp, 'dist', 'qed_manifest.json')), 'dist/qed_manifest.json emitted');
  assert.ok(fs.existsSync(path.join(createdApp, 'dist', 'server')), 'dist/server native binary linked');
  ok(`npm-installed \`qed build\` compiled & verified App.qed end-to-end with 0 SDK rebuilds (${((Date.now() - tBuild) / 1000).toFixed(1)}s)`);
}

async function main() {
  assert.ok(fs.existsSync(QED_BIN), `missing ${QED_BIN}; run ./scripts/qed check first`);
  const scratch = fs.mkdtempSync(path.join(os.tmpdir(), 'qed-tooling-test-'));
  try {
    testVscodeAndGrammar();
    await testQedLsp(scratch);
    await testSdkSetupAndNpm(scratch);
    console.log('\n✓ All tooling self-tests passed (grammar, LSP, SDK setup, npm E2E)');
  } finally {
    fs.rmSync(scratch, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error('\n✗ Tooling self-test failed:', err);
  process.exit(1);
});
