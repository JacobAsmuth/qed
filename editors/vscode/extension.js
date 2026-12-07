const fs = require('fs');
const os = require('os');
const path = require('path');
const vscode = require('vscode');
const { LanguageClient, TransportKind } = require('vscode-languageclient/node');

let client;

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
  next.start().catch((err) => {
    if (client === next) client = undefined;
    vscode.window.showErrorMessage(
      `Failed to start Qed Language Server (${command} lsp): ${err.message || err}. Install with: npm install -g @qed-lang/cli`
    );
  });
}

function activate(context) {
  if (vscode.workspace.isTrusted) {
    startClient();
  } else {
    context.subscriptions.push(
      vscode.workspace.onDidGrantWorkspaceTrust(() => {
        startClient();
      })
    );
  }
  context.subscriptions.push({
    dispose: () => {
      const c = client;
      client = undefined;
      return c ? c.stop() : undefined;
    },
  });
}

function deactivate() {
  const c = client;
  client = undefined;
  return c ? c.stop() : undefined;
}

module.exports = { activate, deactivate };
