#!/usr/bin/env bash
# The zk Rust extracted by Charon and Aeneas (`LeanVM/ZkMode/Extracted`): the verifier's `zk` module and
# `lean_vm_zk`'s mask checks and weights, the prover's `Pads::pad` and lean_pcs's terms. Runs both on the Rust at REV
# (a scratch worktree) and writes the generated `Types.lean` and `Funs.lean` of each crate; `--check`
# fails when they differ from the checked-in ones. The externals (`*External.lean`) are written by hand:
# the field `E` is opaque (its arithmetic is the statement's, `Spec/Field.lean`).
# Tools: scripts/aeneas/bootstrap.sh (AENEAS_HOME, default ~/.local/aeneas).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
rev=${REV:-$(cat "$here/rev")}
tools=${AENEAS_HOME:-$HOME/.local/aeneas}
check=${1:-}
export PATH=$tools:$PATH RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"/\1/p' "$tools/rust-toolchain")
work=$(mktemp -d)
trap 'git -C "$here" worktree remove --force "$work/src" >/dev/null 2>&1 || true; rm -rf "$work"' EXIT
git -C "$here" cat-file -e "$rev^{commit}" 2>/dev/null ||
  git -C "$here" fetch -q https://github.com/BermudaBay/leanVM.git "$rev"
git -C "$here" worktree add --detach "$work/src" "$rev" >/dev/null
export CARGO_TARGET_DIR=$work/target
status=0
# extract <crate dir> <crate> <out dir> <charon args...>
extract() {
  local dir=$1 crate=$2 out=$3; shift 3
  (cd "$work/src/$dir" && charon cargo --preset=aeneas "$@" --dest-file "$work/$crate.llbc" 2>&1 | grep -iE "error|warning: failed" || true)
  aeneas -backend lean -dest "$work/lean" -subdir "LeanVM/ZkMode/Extracted/$out" -split-files \
    -no-progress-bar -abort-on-error "$work/$crate.llbc" >"$work/ae.log" 2>&1 || { grep -m5 -i error "$work/ae.log"; exit 1; }
  for f in Types Funs; do
    local got=$work/lean/LeanVM/ZkMode/Extracted/$out/$f.lean
    # The one generated option the escape scan forbids; the linter it turns off is not on here.
    sed -i '/^set_option linter.style.setOption false$/d' "$got"
    local want=$root/LeanVM/ZkMode/Extracted/$out/$f.lean
    if [[ $check == --check ]]; then
      diff -q "$want" "$got" >/dev/null || { echo "stale: $want"; status=1; }
    else
      cp "$got" "$want"
    fi
  done
}
R=verifier::zk::record
extract crates/verifier verifier Verifier \
  --start-from "$R" --start-from verifier::zk::spartan --start-from verifier::zk::outer \
  --opaque verifier::field --opaque verifier::transcript \
  --exclude "$R::RECORDER" --exclude "$R::with" --exclude "$R::record" --exclude "$R::hidden" \
  --exclude "$R::require_eq" --exclude "$R::require_nonzero" \
  --exclude "{impl core::fmt::Debug for _}" --exclude "{impl core::default::Default for _}" \
  --exclude "{impl core::iter::traits::accum::Sum<_> for _}" \
  --exclude "{impl core::iter::traits::accum::Product<_> for _}" \
  --exclude "{impl core::ops::arith::Add<_> for $R::Sym}" --exclude "{impl core::ops::arith::Mul<_> for $R::Sym}" \
  --exclude "{impl core::ops::arith::AddAssign<_> for $R::Sym}" \
  --exclude "{impl core::ops::arith::MulAssign<_> for $R::Sym}"
extract crates/lean_vm_zk lean_vm_zk Zk --start-from lean_vm_zk::masks_full_rank --start-from lean_vm_zk::masks_hide \
  --start-from lean_vm_zk::ood_mask_weights --start-from lean_vm_zk::claim_mask_weights \
  --opaque verifier --opaque lean_pcs_verifier
extract crates/prover/fiat_shamir_prover fiat_shamir_prover Pads \
  --start-from fiat_shamir_prover::transcript::Pads::pad --opaque primitives
T=lean_pcs_prover::whir::terms
extract crates/lean_pcs/prover lean_pcs_prover Terms --start-from $T::ring_sums_seq --start-from $T::eq_table_seq \
  --start-from $T::evaluate_lanes_seq --start-from $T::prepare_on \
  --opaque primitives --include primitives::field::gf2_64::F64 --opaque $T::ring_sums --opaque lean_pcs_prover::evaluate_lanes
exit $status
