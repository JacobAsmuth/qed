const fs = require('fs');
const os = require('os');
const path = require('path');
const vscode = require('vscode');
const { LanguageClient, TransportKind } = require('vscode-languageclient/node');

let client;
let statusBar;
let goalPanel;
let goalTimer;
let checkTerminal;

function resolveQedBinary() {
  const cfgPath = (vscode.workspace.getConfiguration('qed').get('serverPath') || '').trim();
  if (cfgPath) return cfgPath;
  if (vscode.workspace.isTrusted) {
    const folders = vscode.workspace.workspaceFolders || [];
    for (const folder of folders) {
      const localBin = path.join(folder.uri.fsPath, 'node_modules', '.bin', 'qed');
      if (fs.existsSync(localBin)) return localBin;
    }
  }
  const homeBin = path.join(os.homedir(), '.qed', 'bin', 'qed');
  if (fs.existsSync(homeBin)) return homeBin;
  return 'qed';
}

function escapeHtml(s) {
  return String(s || '')
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

function updateStatusBar(state, detail) {
  if (!statusBar) return;
  const active = vscode.window.activeTextEditor;
  const isQed = active && active.document && active.document.languageId === 'qed';
  if (!isQed && !goalPanel) {
    statusBar.hide();
    return;
  }
  if (state === 'starting') {
    statusBar.text = '$(sync~spin) Qed';
    statusBar.tooltip = 'Starting Qed Language Server...';
  } else if (state === 'error') {
    statusBar.text = '$(error) Qed';
    statusBar.tooltip = detail || 'Qed Language Server error (click for actions)';
  } else if (state === 'untrusted') {
    statusBar.text = '$(shield) Qed (Restricted)';
    statusBar.tooltip = 'Trust this workspace to enable Qed Language Server';
  } else {
    statusBar.text = '$(verified) Qed';
    statusBar.tooltip = detail || 'Qed Language Server active (click for Proof Goals / actions)';
  }
  statusBar.show();
}

function renderGoalHtml(title, bodyBlocks, hint) {
  const blocksHtml = bodyBlocks.length
    ? bodyBlocks.map((b) => `<pre class="goal">${escapeHtml(b)}</pre>`).join('\n')
    : `<div class="empty">${escapeHtml(hint || 'No proof goal at cursor.')}</div>`;
  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline';">
<style>
  body { margin: 0; padding: 14px 16px; color: var(--vscode-editor-foreground); background: var(--vscode-editor-background); font: 13px/1.5 var(--vscode-font-family, sans-serif); }
  h2 { margin: 0 0 10px; font-size: 13px; font-weight: 600; color: var(--vscode-descriptionForeground); }
  pre.goal { margin: 0 0 10px; padding: 10px 12px; border-radius: 6px; background: var(--vscode-textCodeBlock-background); border: 1px solid var(--vscode-panel-border, rgba(128,128,128,0.25)); font: 12.5px/1.5 var(--vscode-editor-font-family, monospace); white-space: pre-wrap; word-break: break-word; }
  .empty { color: var(--vscode-descriptionForeground); padding: 10px 0; }
</style>
</head>
<body>
  <h2>${escapeHtml(title)}</h2>
  ${blocksHtml}
</body>
</html>`;
}

async function refreshGoalView() {
  if (!goalPanel) return;
  const editor = vscode.window.activeTextEditor;
  if (!editor || editor.document.languageId !== 'qed') {
    goalPanel.webview.html = renderGoalHtml('Qed Proof Goals', [], 'Focus a .qed file and place the cursor inside a prove: block to inspect goals.');
    return;
  }
  if (!client) {
    goalPanel.webview.html = renderGoalHtml('Qed Proof Goals', [], 'Qed Language Server is not running.');
    return;
  }
  const pos = editor.selection.active;
  const relName = vscode.workspace.asRelativePath(editor.document.uri, false);
  const loc = `${relName}:${pos.line + 1}:${pos.character + 1}`;
  const reqParams = {
    textDocument: { uri: editor.document.uri.toString() },
    position: { line: pos.line, character: pos.character },
  };
  try {
    const goal = await client.sendRequest('$/lean/plainGoal', reqParams);
    if (goal && Array.isArray(goal.goals) && goal.goals.length > 0) {
      goalPanel.webview.html = renderGoalHtml(`Proof Goals (${goal.goals.length}) - ${loc}`, goal.goals);
      return;
    }
    if (goal && typeof goal.rendered === 'string' && goal.rendered.trim()) {
      goalPanel.webview.html = renderGoalHtml(`Proof Goals - ${loc}`, [goal.rendered.replace(/```[a-z]*\n?/g, '').trim()]);
      return;
    }
    const termGoal = await client.sendRequest('$/lean/plainTermGoal', reqParams);
    if (termGoal && typeof termGoal.goal === 'string' && termGoal.goal.trim()) {
      goalPanel.webview.html = renderGoalHtml(`Expected Type - ${loc}`, [termGoal.goal.trim()]);
      return;
    }
    goalPanel.webview.html = renderGoalHtml(`Proof Goals - ${loc}`, [], 'No active proof goal at cursor. Place the cursor inside a `prove:` block to inspect tactic goals.');
  } catch (err) {
    goalPanel.webview.html = renderGoalHtml(`Proof Goals - ${loc}`, [], `Waiting for language server: ${err.message || err}`);
  }
}

function scheduleGoalRefresh() {
  if (!goalPanel) return;
  clearTimeout(goalTimer);
  goalTimer = setTimeout(() => { refreshGoalView(); }, 120);
}

function toggleGoalView() {
  if (!vscode.workspace.isTrusted) {
    vscode.window.showWarningMessage('Trust this workspace to inspect Qed proof goals.');
    return;
  }
  if (goalPanel) {
    goalPanel.reveal(vscode.ViewColumn.Beside, true);
    refreshGoalView();
    return;
  }
  goalPanel = vscode.window.createWebviewPanel('qedProofGoals', 'Qed Proof Goals', { viewColumn: vscode.ViewColumn.Beside, preserveFocus: true }, { enableScripts: false });
  goalPanel.onDidDispose(() => {
    goalPanel = undefined;
    clearTimeout(goalTimer);
    updateStatusBar(client ? 'ready' : 'error');
  });
  refreshGoalView();
}

function startClient() {
  if (client || !vscode.workspace.isTrusted) return;
  const command = resolveQedBinary();
  const serverOptions = {
    command,
    args: ['lsp'],
    transport: TransportKind.stdio,
  };
  const clientOptions = {
    documentSelector: [{ scheme: 'file', language: 'qed' }],
    synchronize: {
      fileEvents: vscode.workspace.createFileSystemWatcher('**/*.qed'),
    },
  };
  const next = new LanguageClient('qed', 'Qed Language Server', serverOptions, clientOptions);
  client = next;
  updateStatusBar('starting');
  next.start().then(() => {
    if (client === next) {
      updateStatusBar('ready');
      scheduleGoalRefresh();
    }
  }).catch((err) => {
    if (client === next) client = undefined;
    updateStatusBar('error', err.message || String(err));
    vscode.window.showErrorMessage(
      `Failed to start Qed Language Server (${command} lsp): ${err.message || err}. Install with: npm install -g @qed-lang/cli`
    );
  });
}

async function restartClient() {
  if (!vscode.workspace.isTrusted) {
    vscode.window.showWarningMessage('Trust this workspace to run the Qed Language Server.');
    return;
  }
  const prev = client;
  client = undefined;
  if (prev) {
    try { await prev.stop(); } catch (_) {}
  }
  startClient();
}

function runCheckCommand() {
  if (!vscode.workspace.isTrusted) {
    vscode.window.showWarningMessage('Trust this workspace to run `qed check`.');
    return;
  }
  const cmd = resolveQedBinary();
  if (!checkTerminal || checkTerminal.exitStatus !== undefined) {
    checkTerminal = vscode.window.createTerminal('Qed Check');
  }
  checkTerminal.show(true);
  const quoted = /\s/.test(cmd) ? `"${cmd.replace(/"/g, '\\"')}"` : cmd;
  checkTerminal.sendText(`${quoted} check`, true);
}

function activate(context) {
  statusBar = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left, 50);
  statusBar.command = 'qed.toggleGoalView';
  context.subscriptions.push(statusBar);

  context.subscriptions.push(
    vscode.commands.registerCommand('qed.toggleGoalView', toggleGoalView),
    vscode.commands.registerCommand('qed.restartServer', restartClient),
    vscode.commands.registerCommand('qed.runCheck', runCheckCommand),
    vscode.commands.registerCommand('qed.formatDocument', () => vscode.commands.executeCommand('editor.action.formatDocument')),
    vscode.window.onDidChangeActiveTextEditor(() => {
      updateStatusBar(vscode.workspace.isTrusted ? (client ? 'ready' : 'starting') : 'untrusted');
      scheduleGoalRefresh();
    }),
    vscode.window.onDidChangeTextEditorSelection(() => scheduleGoalRefresh()),
    vscode.workspace.onDidChangeTextDocument((e) => {
      if (e.document.languageId === 'qed') scheduleGoalRefresh();
    })
  );

  if (vscode.workspace.isTrusted) {
    startClient();
  } else {
    updateStatusBar('untrusted');
    context.subscriptions.push(
      vscode.workspace.onDidGrantWorkspaceTrust(() => {
        startClient();
      })
    );
  }
  context.subscriptions.push({
    dispose: () => {
      clearTimeout(goalTimer);
      if (goalPanel) { goalPanel.dispose(); goalPanel = undefined; }
      const c = client;
      client = undefined;
      return c ? c.stop() : undefined;
    },
  });
}

function deactivate() {
  clearTimeout(goalTimer);
  const c = client;
  client = undefined;
  return c ? c.stop() : undefined;
}

module.exports = { activate, deactivate };
