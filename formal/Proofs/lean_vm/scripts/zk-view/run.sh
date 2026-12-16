#!/usr/bin/env bash
# The zk view cross-check (not a proof): dumps one honest zk proof's view from the review branch's Rust
# (`view_dump.rs`, copied into a scratch worktree of REV), then `lake exe zk-view-check` recomputes it with
# the Lean model's definitions. Usage: run.sh <dump file>; REV defaults to the review branch's commit.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
dump=$(realpath -m "${1:?a dump file}")
rev=${REV:-1bdcfd3cc}
wt=$(mktemp -d)/zk-view
git -C "$here" worktree add --detach "$wt" "$rev" >/dev/null
trap 'git -C "$here" worktree remove --force "$wt"' EXIT
cp "$here/view_dump.rs" "$wt/crates/zk/tests/view_dump.rs"
(cd "$wt" && RUSTUP_TOOLCHAIN=${RUSTUP_TOOLCHAIN:-nightly-2026-11-30} ZK_VIEW_DUMP="$dump" cargo test --release -p leanvm_zk --test view_dump -- --ignored)
cd "$here/../.." && lake exe zk-view-check "$dump"
