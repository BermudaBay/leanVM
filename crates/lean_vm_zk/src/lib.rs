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
    let mut rows: Vec<Vec<K>> = weights
        .iter()
        .flat_map(|w| [0, 1, 2].map(|limb| w.iter().map(|e| K([e.c0, e.c1, e.c2][limb])).collect::<Vec<K>>()))
        .collect();
    let (n_rows, n_cols) = (rows.len(), weights.first().map_or(0, Vec::len));
    let mut rank = 0;
    for col in 0..n_cols {
        let Some(pivot) = (rank..n_rows).find(|&r| rows[r][col] != K::ZERO) else {
            continue;
        };
        rows.swap(rank, pivot);
        let (top, below) = rows.split_at_mut(rank + 1);
        let inv = top[rank][col].inv();
        for row in below {
            let factor = row[col] * inv;
            if factor != K::ZERO {
                for (x, &p) in row[col..].iter_mut().zip(&top[rank][col..]) {
                    *x = *x + factor * p;
                }
            }
        }
        rank += 1;
    }
    rank == n_rows
}

/// The weights on the mask words `at..at + MASK_WORDS` (`at` aligned) of the evaluation at `z`: `eq(z, at + j)`, the
/// product of the high variables' factor and `eq(z_0..z_3, j)`.
fn eq_on_mask(z: &[E], at: u64) -> Vec<E> {
    let high = (z.iter().enumerate().skip(MASK_VARS)).fold(E::ONE, |acc, (k, &zk)| {
        acc * if (at >> k) & 1 == 1 { zk } else { E::ONE + zk }
    });
    eq_kernel(&z[..MASK_VARS]).into_iter().map(|e| high * e).collect()
}

/// The two OOD answers' weights on the mask words at `at` of a commitment of `2^n` words with root `root`: the first
/// rows of Lemma E's matrix.
pub fn ood_mask_weights(n: usize, root: &Digest, at: u64) -> Vec<Vec<E>> {
    ood_points(n as u8, root).iter().map(|z| eq_on_mask(z, at)).collect()
}

/// The claim value's weights on the mask words: `scale eq(p, j)`, `p` the mask claim's point and `scale` its batching
/// power.
pub fn claim_mask_weights(scale: E, p: &[E]) -> Vec<E> {
    eq_kernel(p).into_iter().map(|e| scale * e).collect()
}

/// Lemma E's check, public, on both commitments: the stack's three revealed values (its two OOD answers and `T`, whose
/// weight on the masks is `claim`) and the key commitment's two OOD answers must have full `K`-rank on the masks. The
/// verifier rejects a proof that fails it; the prover proves again.
pub fn masks_hide(stack_ood: &[Vec<E>], claim: Vec<E>, key_ood: &[Vec<E>]) -> bool {
    masks_full_rank(&[stack_ood[0].clone(), stack_ood[1].clone(), claim]) && masks_full_rank(key_ood)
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
}
