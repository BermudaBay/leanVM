#!/usr/bin/env bash
# The extraction's differential check: at REV (the Rust `extract.sh` extracts), the Rust tests `aeneas_vectors` write
# test vectors (the recorder, the outer proof's `verify`, `masks_hide` and `claim_mask_weights`, `Pads::pad`, the
# term weights' `eq_table`, `ring_sums`, `evaluate_lanes`, `apply` and `value`); `Diff.lean` runs the extracted
# functions on them and fails when one returns other than the Rust did.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
rev=${REV:-$(cat "$here/rev")}
work=$(mktemp -d)
trap 'git -C "$here" worktree remove --force "$work/src" >/dev/null 2>&1 || true; rm -rf "$work"' EXIT
git -C "$here" cat-file -e "$rev^{commit}" 2>/dev/null ||
  git -C "$here" fetch -q https://github.com/BermudaBay/leanVM.git "$rev"
git -C "$here" worktree add --detach "$work/src" "$rev" >/dev/null
export CARGO_TARGET_DIR=$work/target AENEAS_DIFF_DIR=$work/vectors
mkdir -p "$AENEAS_DIFF_DIR"
for crate in verifier lean_vm_zk fiat_shamir_prover lean_pcs_prover; do
  (cd "$work/src" && cargo test -q -p "$crate" --lib aeneas_vectors -- --ignored >/dev/null)
done
cd "$root"
lake build -q LeanVM.ZkMode.Extracted.Verifier.Funs LeanVM.ZkMode.Extracted.Zk.Funs LeanVM.ZkMode.Extracted.Pads.Funs \
  LeanVM.ZkMode.Extracted.Terms.Funs
lake env lean --run scripts/aeneas/Diff.lean "$AENEAS_DIFF_DIR"
