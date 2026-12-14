// Adapted from trilitech/leanVM zk-mode (Arthur Breitman), MIT/Apache-2.0.
//! leanVM's zero-knowledge mode over leanPCS (`doc/zk-mode-192.md`): its Fiat-Shamir IV, the masking of the values a
//! commitment reveals (Lemma E), the prover's randomness and the zk verifier.
#![forbid(unsafe_code)]

mod stream;
mod verify;

pub use stream::{ZkRandomness, ZkStream};
pub use verify::{
    Front, StackOpening, ZkSummary, dry_shape, hidden_section, key_stack, key_weight, key_word_weights, prover_record,
    read_front, split, verify_execution_zk, zk_stack,
};

use verifier::{E, K, keccak_hash};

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
pub const MASK_WORDS: usize = 16;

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
        let inv = rows[rank][col].inv();
        let pivot_row: Vec<K> = rows[rank].iter().map(|&x| x * inv).collect();
        for (r, row) in rows.iter_mut().enumerate() {
            let factor = row[col];
            if r != rank && factor != K::ZERO {
                for (x, &p) in row.iter_mut().zip(&pivot_row) {
                    *x = *x + factor * p;
                }
            }
        }
        rank += 1;
    }
    rank == n_rows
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
