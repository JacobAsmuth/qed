# @qed-lang/cli

CLI and Language Server (`qed lsp`) for [Qed](https://github.com/JacobAsmuth/qed), a full-stack web framework where the compiler proves your app's behavior at compile time.

## Install

```bash
npm install -g @qed-lang/cli
qed new myapp
cd myapp
qed dev
```

Or scaffold directly without a global install:

```bash
npm create qed myapp
cd myapp
qed dev
```

Supported platforms: macOS (`arm64`, `x64`) and Linux (`x64`, `arm64`). On first run (or via `qed setup`), `qed` caches the pinned Lean toolchain and prebuilt Qed SDK under `~/.qed/`.
