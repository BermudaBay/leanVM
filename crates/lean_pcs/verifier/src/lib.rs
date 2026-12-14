//! Verifier of leanPCS, a polynomial commitment scheme with honest-verifier zero knowledge.
//!
//! A commitment binds `2^n` words of `K`. Let `f` be the multilinear polynomial in `n` variables that takes word `i`
//! at the bits of `i`, bit 0 first. A claim states that `f` takes `value` at `point`.
//!
//! ```text
//! claim      = VERSION (1 byte) || n (1 byte) || commitment || point (n elements of E) || value (1 element of E)
//! commitment = root (32 bytes) || ood (2 elements of E)
//! ```
//!
//! An element `c_0 + c_1 y + c_2 y^2` of `E` is the big-endian integer `c_0 + c_1 2^64 + c_2 2^128` in 24 bytes. These
//! are the low bytes of the EVM word that holds the element, so a contract writes and reads a claim with no byte swap.
//!
//! `root` is the Merkle root of the encoded words. `ood` holds the values of `f` at the two points that `root` fixes.
//! The root alone leaves a short list of polynomials. `ood` selects one of them, so each claim on one commitment is a
//! claim on the same polynomial. One opening of a commitment hides the words from an honest verifier, but not `value`
//! and `ood`.
//!
//! [`verify`] checks the opening proof of a claim, which opens `value` and `ood` together. The protocol is adapted from
//! [ZOOK](https://eprint.iacr.org/2026/391), Construction 11.1.

#![forbid(unsafe_code)]

mod whir;
mod whir_weights;

pub use whir::{MAX_VARIABLES, MIN_VARIABLES, ZkLevel, zk_levels};
#[doc(hidden)]
pub use whir::{levels_with_queries, mask_weight};

use verifier::{Digest, E, K, Read, Transcript, VerifierError, keccak_hash};
use whir::{Weight, verify_whir};

/// The degree of `E` over `K`, in words per element.
pub const EXT_DEG: usize = size_of::<E>() / size_of::<K>();

/// The bytes of an element of `E` in a claim.
pub const EXT_BYTES: usize = size_of::<E>();

/// The version of the claim's bytes. Version 1 commits at the rate `1/2`.
pub const VERSION: u8 = 1;

/// The rate exponent of [`VERSION`].
#[doc(hidden)]
pub const LOG_INV_RATE: usize = 1;

/// The commitment to `2^n` words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Commitment {
    /// The Merkle root of level 0.
    pub root: Digest,
    /// `f` at each point of [`ood_points`].
    pub ood: [E; 2],
}

/// The element `c_0 + c_1 y + c_2 y^2` of `E` whose bytes are the big-endian integer `c_0 + c_1 2^64 + c_2 2^128`, as
/// the EVM holds a word.
fn element(bytes: &[u8; EXT_BYTES]) -> E {
    let [c_2, c_1, c_0] = bytes.as_chunks().0 else {
        unreachable!("three words")
    };
    E::new(
        u64::from_be_bytes(*c_0),
        u64::from_be_bytes(*c_1),
        u64::from_be_bytes(*c_2),
    )
}

/// The polynomial of the `2^n` words committed in `commitment` takes `value` at `point`, which has `n` coordinates.
/// The bytes of a claim have each element of `E` big-endian, as the EVM holds a word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PcsClaim {
    pub commitment: Commitment,
    pub point: Vec<E>,
    pub value: E,
}

impl PcsClaim {
    /// The number of variables `n`, the number of coordinates of the point.
    pub fn n(&self) -> usize {
        self.point.len()
    }

    /// Encodes the claim, whose hash seeds the opening transcript. An element of `E` is [`EXT_BYTES`] bytes, most
    /// significant word first, each word big-endian.
    pub fn encode(&self) -> Vec<u8> {
        let elements = (self.commitment.ood.iter()).chain(&self.point).chain([&self.value]);
        let mut bytes = vec![VERSION, self.n() as u8];
        bytes.extend(self.commitment.root.0);
        bytes.extend(elements.flat_map(|x| x.to_bytes().into_iter().rev()));
        bytes
    }

    /// Decodes a claim, or returns `None` for another version, an unsupported `n` or a wrong length.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let (&[version, n], rest) = bytes.split_first_chunk::<2>()?;
        let (&root, rest) = rest.split_first_chunk::<32>()?;
        let (elements, []) = rest.as_chunks() else {
            return None;
        };
        if version != VERSION || zk_levels(n.into(), LOG_INV_RATE).is_none() || elements.len() != usize::from(n) + 3 {
            return None;
        }
        let mut elements = elements.iter().map(element);
        let ood = [elements.next()?, elements.next()?];
        let mut point: Vec<E> = elements.collect();
        let value = point.pop()?;
        Some(Self {
            commitment: Commitment {
                root: Digest(root),
                ood,
            },
            point,
            value,
        })
    }
}

/// The out-of-domain points `z^(0)` and `z^(1)` of the polynomial of the `2^n` words committed at `root`. Coordinate
/// `j` of `z^(k)` is the last [`EXT_BYTES`] bytes of `keccak256("leanPCS-ood" || VERSION || n || root || k || j)`.
#[doc(hidden)]
pub fn ood_points(n: u8, root: &Digest) -> [Vec<E>; 2] {
    let coordinate = |k: u8, j: u8| {
        let hash = keccak_hash(&[&b"leanPCS-ood"[..], &[VERSION, n], &root.0, &[k, j]].concat());
        element(hash.0.last_chunk().expect("a digest of 32 bytes"))
    };
    [0, 1].map(|k| (0..n).map(|j| coordinate(k, j)).collect())
}

/// Verifies the opening of `claim` at the rate of [`VERSION`].
pub fn verify(claim: &PcsClaim, proof: &[u8]) -> bool {
    verify_at_rate(claim, LOG_INV_RATE, proof).is_ok()
}

/// Verifies that `proof` opens `claim` on a commitment at the rate `2^-log_inv_rate`. Returns what the walk read of the
/// proof.
///
/// # Errors
///
/// The first check that fails.
#[doc(hidden)]
pub fn verify_at_rate(claim: &PcsClaim, log_inv_rate: usize, proof: &[u8]) -> Result<Read, VerifierError> {
    let seed = keccak_hash(&claim.encode());
    let weight = |r: &[E]| verifier::eq_eval(&claim.point, r);
    verify_claim(
        &claim.commitment,
        claim.n(),
        log_inv_rate,
        seed,
        (&weight, claim.value),
        proof,
    )
}

/// The hash that seeds the opening transcript of a weighted claim, whose weight `binding` fixes.
///
/// ```text
/// "leanPCS-weighted" || VERSION || n || commitment || binding (32 bytes) || value (1 element of E)
/// ```
///
/// The tag's first byte is not [`VERSION`], so these bytes are never a point claim's.
#[doc(hidden)]
pub fn weighted_seed(commitment: &Commitment, n: usize, binding: [u8; 32], value: E) -> Digest {
    let bytes = |x: &E| x.to_bytes().into_iter().rev();
    let mut encoded = [&b"leanPCS-weighted"[..], &[VERSION, n as u8], &commitment.root.0].concat();
    encoded.extend(commitment.ood.iter().flat_map(bytes));
    encoded.extend(binding);
    encoded.extend(bytes(&value));
    keccak_hash(&encoded)
}

/// Verifies that `proof` opens `value = sum_i w_i word_i` on `2^n` words committed at the rate `2^-log_inv_rate`, with
/// `weight` the multilinear extension of `w` in the variables of the word index, bit 0 first. `binding` must fix `w`.
///
/// # Errors
///
/// The first check that fails.
#[doc(hidden)]
pub fn verify_weighted_at_rate(
    commitment: &Commitment,
    n: usize,
    log_inv_rate: usize,
    weight: &dyn Fn(&[E]) -> E,
    value: E,
    binding: [u8; 32],
    proof: &[u8],
) -> Result<Read, VerifierError> {
    let seed = weighted_seed(commitment, n, binding, value);
    verify_claim(commitment, n, log_inv_rate, seed, (weight, value), proof)
}

/// Verifies the opening of the main claim and the commitment's two evaluations, the transcript seeded by `seed`.
fn verify_claim(
    commitment: &Commitment,
    n: usize,
    log_inv_rate: usize,
    seed: Digest,
    main: (Weight, E),
    proof: &[u8],
) -> Result<Read, VerifierError> {
    let levels = zk_levels(n, log_inv_rate).ok_or(VerifierError::WhirShape)?;
    let [ood_0, ood_1] = commitment.ood;
    let [z_0, z_1] = ood_points(n as u8, &commitment.root);
    let (eq_0, eq_1) = (
        |r: &[E]| verifier::eq_eval(&z_0, r),
        |r: &[E]| verifier::eq_eval(&z_1, r),
    );
    let mut transcript = Transcript::new(proof, seed, Digest([0; 32]), true);
    verify_whir(
        &mut transcript,
        &levels,
        commitment.root,
        [main, (&eq_0, ood_0), (&eq_1, ood_1)],
    )?;
    transcript.finish()
}
