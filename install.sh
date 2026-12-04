#!/usr/bin/env bash
#
# qed installer.  Usage:
#   curl -sSfL https://raw.githubusercontent.com/JacobAsmuth/qed/main/install.sh | bash
#
# Installs the Lean toolchain (elan) if missing, fetches the qed framework into
# ~/.qed/qed, builds the qed CLI, and puts a `qed` launcher on PATH. `qed build`
# transpiles the app to plain JavaScript: no emscripten, no wasm toolchain.
set -euo pipefail

REPO="https://github.com/JacobAsmuth/qed"
BRANCH="main"
QED_DIR="${HOME}/.qed"
SRC="${QED_DIR}/qed"
BIN="${QED_DIR}/bin"

info() { printf '\033[1m==> %s\033[0m\n' "$*"; }
err()  { printf '\033[31merror:\033[0m %s\n' "$*" >&2; exit 1; }

# 1. Lean toolchain (elan). The pinned toolchain installs automatically on first
#    `lake` run (elan reads lean-toolchain).
if ! command -v lake >/dev/null 2>&1 && [ ! -x "${HOME}/.elan/bin/lake" ]; then
  info "installing elan (Lean toolchain manager)"
  case "$(uname -sm)" in
    "Linux x86_64")   TRIPLE="x86_64-unknown-linux-gnu" ;;
    "Darwin arm64")   TRIPLE="aarch64-apple-darwin" ;;
    "Darwin x86_64")  TRIPLE="x86_64-apple-darwin" ;;
    *) err "unsupported platform $(uname -sm); install elan manually from https://github.com/leanprover/elan" ;;
  esac
  tmp="$(mktemp -d)"
  curl -sSfL "https://github.com/leanprover/elan/releases/latest/download/elan-${TRIPLE}.tar.gz" \
    | tar -xz -C "${tmp}"
  "${tmp}/elan-init" -y --default-toolchain none >/dev/null
  rm -rf "${tmp}"
fi
export PATH="${HOME}/.elan/bin:${HOME}/.cargo/bin:${PATH}"
command -v lake >/dev/null 2>&1 || err "lake not found after installing elan"

# 1b. Rust toolchain (cargo) for the native full-stack server shim (`rust/qed_server`).
if ! command -v cargo >/dev/null 2>&1; then
  info "installing Rust toolchain (rustup minimal profile for native server builds)"
  curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --no-modify-path >/dev/null
  export PATH="${HOME}/.cargo/bin:${PATH}"
fi
command -v cargo >/dev/null 2>&1 || err "cargo not found after installing rustup; install Rust from https://rustup.rs"

# 2. Fetch / update the framework.
if [ -d "${SRC}/.git" ]; then
  info "updating qed framework"
  git -C "${SRC}" pull --ff-only
else
  info "fetching qed framework"
  mkdir -p "${QED_DIR}"
  git clone --depth 1 --branch "${BRANCH}" "${REPO}" "${SRC}"
fi

# 3. Build the Rust native server library and Qed CLI (auto-installs the pinned Lean toolchain on first run).
info "building the qed CLI"
(
  cd "${SRC}"
  LEAN_INCLUDE_DIR="$(lean --print-prefix)/include" cargo build --release --manifest-path rust/qed_server/Cargo.toml
  mkdir -p .lake/build/lib
  cp rust/qed_server/target/release/libqed_server.a .lake/build/lib/libqed_server.a
  strip -S .lake/build/lib/libqed_server.a 2>/dev/null || true
  lake build qed qedjs QedElab Qed Qed.Ui Qed.Driver QedServer
)

# 4. Install the launcher on PATH.
mkdir -p "${BIN}"
cat > "${BIN}/qed" <<'LAUNCH'
#!/usr/bin/env bash
export PATH="${HOME}/.elan/bin:${HOME}/.cargo/bin:${PATH}"
export QED_HOME="${HOME}/.qed/qed"
exec "${HOME}/.qed/qed/.lake/build/bin/qed" "$@"
LAUNCH
chmod +x "${BIN}/qed"

# 5. Ensure ~/.qed/bin is on PATH for future shells.
if ! printf '%s' ":${PATH}:" | grep -q ":${BIN}:"; then
  for rc in "${HOME}/.bashrc" "${HOME}/.zshrc" "${HOME}/.profile"; do
    [ -f "$rc" ] || continue
    grep -q '.qed/bin' "$rc" 2>/dev/null && continue
    printf '\n# qed\nexport PATH="%s:$PATH"\n' "${BIN}" >> "$rc"
  done
fi

info "qed installed"
echo "   Open a new shell (or run: export PATH=\"${BIN}:\$PATH\"), then:"
echo "     qed new myapp && cd myapp && qed dev"
