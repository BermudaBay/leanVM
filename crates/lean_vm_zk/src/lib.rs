// Adapted from trilitech/leanVM zk-mode (Arthur Breitman), MIT/Apache-2.0.
//! leanVM's zero-knowledge mode over leanPCS (`doc/zk-mode-192.md`): its Fiat-Shamir IV, the masking of the values a
//! commitment reveals (Lemma E), the prover's randomness and the zk verifier.
#![forbid(unsafe_code)]

mod stream;
mod verify;

pub use stream::{ZkRandomness, ZkStream};
#[cfg(feature = "zk-test-hooks")]
pub use verify::hooks;
pub use verify::{
    Front, StackOpening, ZkSummary, dry_shape, hidden_section, key_stack, key_weight, key_word_weights, prover_record,
    read_front, split, verify_execution_zk, zk_stack,
};

use lean_pcs_verifier::ood_points;
use verifier::{Digest, E, K, eq_kernel, keccak_hash};

/// The tag a zk-mode proof's Fiat-Shamir IV hashes before the program's, so that no challenge of one mode is one of
/// the other.
pub const ZK_TAG: &[u8] = b"leanvm-zk-192-v1";

/// The zk-mode IV of a program whose plain IV is `iv`: `Keccak-256(ZK_TAG || iv)`.
pub fn zk_fiat_shamir_iv(iv: &[u8; 32]) -> [u8; 32] {
    keccak_hash(&[ZK_TAG, iv].concat()).0
}

/// The 32 bytes a leanPCS opening's claim binds, from a challenge of the walk: its 24 bytes, then zeros.
pub fn binding_bytes(challenge: E) -> [u8; 32] {
    let mut bytes = [0; 32];
    bytes[..24].copy_from_slice(&challenge.to_bytes());
    bytes
}

/// Uniform `K` words appended to each committed vector, which mask the `E` values its commitment and opening reveal
/// (Lemma E): three `K` coordinates per revealed value, three values at most, with room to spare.
pub const MASK_WORDS: usize = 1 << MASK_VARS;

/// Variables of the mask words' index: they are `2^4` aligned words.
pub const MASK_VARS: usize = 4;

/// Lemma E's predicate: the `K`-rank of the revealed values' weights on the mask words is full. `weights[i][j]` is the
/// weight of value `i` on mask word `j`. A value of `E` is three `K`-linear forms of the `K` words, one per limb.
pub fn masks_full_rank(weights: &[Vec<E>]) -> bool {
    let mut rows: Vec<Vec<K>> = Vec::new();
    let mut i = 0;
    while i < weights.len() {
        let mut limb = 0;
        while limb < 3 {
            rows.push(limb_row(&weights[i], limb));
            limb += 1;
        }
        i += 1;
    }
    let n_cols = if weights.is_empty() { 0 } else { weights[0].len() };
    let mut rank = 0;
    let mut col = 0;
    while col < n_cols {
        let pivot = first_nonzero(&rows, rank, col);
        if pivot < rows.len() {
            if pivot != rank {
                let top = core::mem::take(&mut rows[pivot]);
                rows[pivot] = core::mem::replace(&mut rows[rank], top);
            }
            let inv = rows[rank][col].inv();
            let mut r = rank + 1;
            while r < rows.len() {
                let factor = rows[r][col] * inv;
                add_row(&mut rows, r, rank, factor);
                r += 1;
            }
            rank += 1;
        }
        col += 1;
    }
    rank == rows.len()
}

/// Limb `limb` of each weight: a row of Lemma E's matrix.
fn limb_row(weights: &[E], limb: usize) -> Vec<K> {
    let mut row = Vec::new();
    let mut j = 0;
    while j < weights.len() {
        row.push(weights[j].limb(limb));
        j += 1;
    }
    row
}

/// The first row from `from` on whose entry `col` is nonzero; `rows.len()` if none.
fn first_nonzero(rows: &[Vec<K>], from: usize, col: usize) -> usize {
    let mut r = from;
    while r < rows.len() && rows[r][col] == K::ZERO {
        r += 1;
    }
    r
}

/// Row `r` plus `factor` times row `p` (`r != p`), on their common columns. The pivot row is zero before the pivot
/// column, so the whole row is the elimination's step.
fn add_row(rows: &mut [Vec<K>], r: usize, p: usize, factor: K) {
    let mut c = 0;
    while c < rows[r].len() && c < rows[p].len() {
        let x = rows[p][c];
        rows[r][c] = rows[r][c] + factor * x;
        c += 1;
    }
}

/// The weights on the mask words `at..at + MASK_WORDS` (`at` aligned) of the evaluation at `z`: `eq(z, at + j)`, the
/// product of the high variables' factor and `eq(z_0..z_3, j)`.
fn eq_on_mask(z: &[E], at: u64) -> Vec<E> {
    let mut high = E::ONE;
    let mut k = MASK_VARS;
    while k < z.len() {
        high = high * if (at >> k) & 1 == 1 { z[k] } else { E::ONE + z[k] };
        k += 1;
    }
    scaled(high, eq_kernel(&z[..MASK_VARS]))
}

/// `scale` times each entry.
fn scaled(scale: E, mut w: Vec<E>) -> Vec<E> {
    let mut j = 0;
    while j < w.len() {
        w[j] = scale * w[j];
        j += 1;
    }
    w
}

/// The two OOD answers' weights on the mask words at `at` of a commitment of `2^n` words with root `root`: the first
/// rows of Lemma E's matrix.
pub fn ood_mask_weights(n: usize, root: &Digest, at: u64) -> [Vec<E>; 2] {
    let z = ood_points(n as u8, root);
    [eq_on_mask(&z[0], at), eq_on_mask(&z[1], at)]
}

/// The claim value's weights on the mask words: `scale eq(p, j)`, `p` the mask claim's point and `scale` its batching
/// power.
pub fn claim_mask_weights(scale: E, p: &[E]) -> Vec<E> {
    scaled(scale, eq_kernel(p))
}

/// Lemma E's check, public, on both commitments: the stack's three revealed values (its two OOD answers and `T`, whose
/// weight on the masks is the claim's, `stack = [ood0, ood1, claim]`) and the key commitment's two OOD answers must
/// have full `K`-rank on the masks. The verifier rejects a proof that fails it; the prover proves again.
pub fn masks_hide(stack: &[Vec<E>], key_ood: &[Vec<E>]) -> bool {
    masks_full_rank(stack) && masks_full_rank(key_ood)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn full_rank_needs_three_k_dimensions_per_value() {
        let mut stream = ZkStream::new([7; 32]);
        let mut random = |n: usize| (0..n).map(|_| stream.next_e()).collect::<Vec<E>>();
        let three: Vec<Vec<E>> = (0..3).map(|_| random(MASK_WORDS)).collect();
        assert!(masks_full_rank(&three));
        // Eight words cannot carry three values' nine coordinates.
        let narrow: Vec<Vec<E>> = three.iter().map(|w| w[..8].to_vec()).collect();
        assert!(!masks_full_rank(&narrow));
        // A weight in K, or a K-multiple of another, adds less than three dimensions.
        let in_k: Vec<E> = random(MASK_WORDS).iter().map(|e| E::new(e.c0, 0, 0)).collect();
        assert!(!masks_full_rank(&[three[0].clone(), in_k]));
        let scaled: Vec<E> = three[0].iter().map(|&e| e * E::new(5, 0, 0)).collect();
        assert!(!masks_full_rank(&[three[0].clone(), scaled]));
    }

    /// Test vectors for the extraction's differential check (`formal/Proofs/lean_vm/scripts/aeneas/diff.sh`):
    /// `masks_hide` on random stacks and key weights, some short or degenerate (a weight in `K`, a `K`-multiple, a
    /// zero), and `claim_mask_weights`. Written to `$AENEAS_DIFF_DIR/zk.txt`; run with `--ignored`.
    #[test]
    #[ignore]
    fn aeneas_vectors() {
        use std::fmt::Write;
        let Some(dir) = std::env::var_os("AENEAS_DIFF_DIR") else {
            return;
        };
        let put = |s: &mut String, x: E| (0..3).for_each(|i| write!(s, " {}", x.limb(i).0).unwrap());
        let put_v = |s: &mut String, v: &[E]| {
            write!(s, " {}", v.len()).unwrap();
            v.iter().for_each(|&x| put(s, x));
        };
        let mut stream = ZkStream::new([9; 32]);
        let mut text = String::new();
        for case in 0..40usize {
            let mut random = |n: usize| (0..n).map(|_| stream.next_e()).collect::<Vec<E>>();
            let width = [MASK_WORDS, MASK_WORDS, 8, 9, 3, 6][case % 6];
            let mut stack: Vec<Vec<E>> = (0..3).map(|_| random(width)).collect();
            let mut key: Vec<Vec<E>> = (0..2).map(|_| random(width.min(6 + case % 4))).collect();
            match case / 6 % 4 {
                1 => stack[1] = stack[0].iter().map(|&e| e * E::new(3, 0, 0)).collect(),
                2 => key[0] = key[0].iter().map(|e| E::new(e.c0, 0, 0)).collect(),
                3 => stack[2] = vec![E::ZERO; width],
                _ => {}
            }
            let mut line = String::from("hide");
            for set in [&stack, &key] {
                write!(line, " {}", set.len()).unwrap();
                set.iter().for_each(|w| put_v(&mut line, w));
            }
            writeln!(line, " | {}", masks_hide(&stack, &key) as u8).unwrap();
            text.push_str(&line);
            let (scale, p) = (random(1)[0], random(case % 7));
            let mut line = String::from("claim_weights");
            put(&mut line, scale);
            put_v(&mut line, &p);
            line.push_str(" |");
            put_v(&mut line, &claim_mask_weights(scale, &p));
            text.push_str(&line);
            text.push('\n');
        }
        std::fs::write(std::path::Path::new(&dir).join("zk.txt"), text).unwrap();
    }
}
