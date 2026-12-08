# Editor & Language Server Setup

Qed ships with a built-in Language Server (`qed lsp`) and formatter (`qed fmt`) inside the `qed` CLI binary.

## Capabilities

`qed lsp` bridges `.qed` files directly onto Lean 4's language server with live line/column remapping and Qed-native ergonomics:

- **Live proof & type diagnostics:** Invariant violations, HTML/CSS validation, database policy checks, and client/server contract errors mapped directly to `.qed` line and column ranges.
- **Qed-formatted hover types:** Strips internal prefixes and formats Lean Unicode symbols into Qed ASCII syntax (`Nat`, `T[]`, `T?`, `->`, `<=`, `and`).
- **Proof-goal inspection (`$/lean/plainGoal` & `$/lean/plainTermGoal`):** Live goal state inside `prove:` tactic blocks, rendered in Qed ASCII syntax.
- **Completions:** Combines Lean's type-aware completions with Qed DSL completions for JSX tags/attributes, CSS properties and design tokens, `.action` / enum variants, and block clauses.
- **Quick fixes (`textDocument/codeAction`):** One-click `lakefile.toml` root fixes for unrooted `.qed` files and `prove:` tactic stubs for failing invariants.
- **Formatting (`textDocument/formatting`):** Uses the same formatter as `qed fmt`.
- **Go-to-definition, references, semantic tokens & instant document symbols.**

---

## VS Code (and Cursor / VSCodium)

The Qed VS Code extension lives in [`editors/vscode/`](../editors/vscode):

- Install a release `.vsix` (attached to GitHub Releases) with `code --install-extension qed-lang-*.vsix`, or load `editors/vscode` locally during development (`npm install` inside `editors/vscode`, then launch an Extension Development Host).
- Commands (Command Palette, `Cmd/Ctrl+Shift+P`):
  - **Qed: Show Proof Goals** (`qed.toggleGoalView`): Opens a side panel showing live proof goals at the cursor (especially useful inside `prove:` blocks).
  - **Qed: Restart Language Server** (`qed.restartServer`): Restarts `qed lsp` after `lakefile.toml` or dependency changes.
  - **Qed: Run Check (`qed check`)** (`qed.runCheck`): Runs full verification in an integrated terminal.
  - **Qed: Format Document** (`qed.formatDocument`): Formats the active `.qed` file.
- Settings:
  - `qed.serverPath`: Explicit path to the `qed` binary (auto-discovers workspace `node_modules/.bin/qed`, `~/.qed/bin/qed`, and `PATH` by default).
  - `qed.trace.server`: Trace LSP traffic (`off`, `messages`, `verbose`).

### Browser Error Overlay Editor Links

Clicking `file.qed:line:col` inside the `qed dev` error overlay opens the file in VS Code by default (`vscode://file/...`). To use another editor, run once in the browser DevTools console:

```js
localStorage.setItem('qed_editor_scheme', 'cursor://file/'); // or 'zed://file/'
```

Alt+click (or Cmd/Ctrl+click) copies `file:line:col` to the clipboard.

---

## Neovim (0.11+)

Register the `.qed` filetype and `qed lsp` via `vim.lsp.config`:

```lua
vim.filetype.add({
  extension = { qed = 'qed' },
})

vim.lsp.config('qed', {
  cmd = { 'qed', 'lsp' },
  filetypes = { 'qed' },
  root_markers = { 'lakefile.toml', 'lakefile.lean', '.git' },
})
vim.lsp.enable('qed')
```

Format with `:lua vim.lsp.buf.format()` or externally via `qed fmt --stdin`.

---

## Helix

Add to `~/.config/helix/languages.toml`:

```toml
[[language]]
name = "qed"
scope = "source.qed"
file-types = ["qed"]
comment-token = "--"
indent = { tab-width = 2, unit = "  " }
language-servers = ["qed-lsp"]
formatter = { command = "qed", args = ["fmt", "--stdin"] }

[language-server.qed-lsp]
command = "qed"
args = ["lsp"]
```

---

## Zed

Configure `qed lsp` and `qed fmt` in your Zed `settings.json`:

```json
{
  "lsp": {
    "qed": {
      "binary": {
        "path": "qed",
        "arguments": ["lsp"]
      }
    }
  },
  "languages": {
    "Qed": {
      "tab_size": 2,
      "language_servers": ["qed"],
      "formatter": {
        "external": {
          "command": "qed",
          "arguments": ["fmt", "--stdin"]
        }
      }
    }
  }
}
```

---

## Emacs (`eglot`)

```elisp
(define-derived-mode qed-mode prog-mode "Qed"
  "Major mode for Qed (.qed) files."
  (setq-local comment-start "-- ")
  (setq-local tab-width 2)
  (setq-local indent-tabs-mode nil))

(add-to-list 'auto-mode-alist '("\\.qed\\'" . qed-mode))
(with-eval-after-load 'eglot
  (add-to-list 'eglot-server-programs '(qed-mode "qed" "lsp")))
(add-hook 'qed-mode-hook #'eglot-ensure)
```
