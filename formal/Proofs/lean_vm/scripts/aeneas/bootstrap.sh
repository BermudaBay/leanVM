#!/usr/bin/env bash
# Installs Charon and Aeneas for extract.sh into AENEAS_HOME (default ~/.local/aeneas): the pinned
# nightly release (the one lakefile.toml's `aeneas` package pins), checksum-checked, and the Rust
# nightly its Charon is built against. The Lean library comes through Lake.
set -euo pipefail
release=nightly-2026.12.17-ab0f217
sha=1fdbe34716043b274498bd8d565b42394826fbc1f18450156039f16214e1b2e0
tools=${AENEAS_HOME:-$HOME/.local/aeneas}
mkdir -p "$tools"
if [[ ! -x $tools/aeneas ]]; then
  tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
  curl -fL "https://github.com/AeneasVerif/aeneas/releases/download/$release/aeneas-linux-x86_64.tar.gz" -o "$tmp/a.tgz"
  echo "$sha  $tmp/a.tgz" | sha256sum -c -
  tar -xzf "$tmp/a.tgz" -C "$tools" aeneas charon charon-driver rust-toolchain
fi
channel=$(sed -n 's/^channel = "\(.*\)"/\1/p' "$tools/rust-toolchain")
rustup toolchain install "$channel" --profile minimal -c rustc-dev -c llvm-tools -c rust-src
