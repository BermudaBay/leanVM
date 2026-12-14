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
//! An element `c_0 + c_1 y + c_2 y^2` of `E` is the big-endian integer `c_0 + c_1 2^64 + c_2 2^128` in 24 bytes, the
//! low 24 bytes of the 256-bit EVM integer.
//!
//! `root` is the Merkle root of the encoded words. `ood` holds the values of `f` at the two out-of-domain points that
//! `n` and `root` fix. The root alone leaves a short list of polynomials. Except with the knowledge-soundness error,
//! `ood` selects at most one of them, so each claim on one commitment is a claim on the same polynomial. One opening of
//! a commitment hides the words from an honest verifier, but not `value` and `ood`.
//!
//! [`verify`] checks the opening proof of a claim, which opens `value` and `ood` together. The protocol is adapted from
//! [ZOOK](https://eprint.iacr.org/2026/391), Construction 11.1.

#![forbid(unsafe_code)]

mod whir;

pub use whir::{Level, MAX_VARIABLES, MIN_VARIABLES, ladder};
#[doc(hidden)]
pub use whir::{ladder_with_queries, mask_weight, to_coefficient_order};

use verifier::{Digest, E, K, Read, Transcript, VerifierError, eq_eval, keccak_hash};
use whir::{WeightAt, verify_whir};

/// The degree of `E` over `K`, in words per element.
pub const EXT_DEG: usize = size_of::<E>() / size_of::<K>();

/// The bytes of an element of `E` in a claim.
pub const EXT_BYTES: usize = size_of::<E>();

/// The version of the claim's bytes. Version 1 commits at the rate exponent 1.
pub const VERSION: u8 = 1;

/// The rate exponent of [`VERSION`].
#[doc(hidden)]
pub const LOG_INV_RATE: usize = 1;

/// The commitment to `2^n` words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Commitment {
    /// The Merkle root of the encoded words.
    pub root: Digest,
    /// The two out-of-domain values of `f`.
    pub ood: [E; 2],
}

/// The polynomial of the `2^n` words committed in `commitment` takes `value` at `point`, which has `n` coordinates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PcsClaim {
    pub commitment: Commitment,
    pub point: Vec<E>,
    pub value: E,
}

/// The big-endian bytes of an element of `E`.
fn element_bytes(x: E) -> [u8; EXT_BYTES] {
    let mut bytes = x.to_bytes();
    bytes.reverse();
    bytes
}

/// The element of `E` whose bytes are `bytes`, the inverse of [`element_bytes`].
fn element_of_bytes(bytes: &[u8; EXT_BYTES]) -> E {
    let [c_2, c_1, c_0] = bytes.as_chunks().0 else {
        unreachable!("three words")
    };
    E::new(
        u64::from_be_bytes(*c_0),
        u64::from_be_bytes(*c_1),
        u64::from_be_bytes(*c_2),
    )
}

impl PcsClaim {
    /// The number of coordinates `n` of the point.
    pub fn n(&self) -> usize {
        self.point.len()
    }

    /// Encodes the claim.
    pub fn encode(&self) -> Vec<u8> {
        let elements = (self.commitment.ood.iter()).chain(&self.point).chain([&self.value]);
        let mut bytes = vec![VERSION, self.n() as u8];
        bytes.extend(self.commitment.root.0);
        bytes.extend(elements.flat_map(|&x| element_bytes(x)));
        bytes
    }

    /// Decodes a claim, or returns `None` for another version, an unsupported `n` or a wrong length.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let (&[version, n], rest) = bytes.split_first_chunk::<2>()?;
        let (&root, rest) = rest.split_first_chunk::<32>()?;
        let (elements, []) = rest.as_chunks() else {
            return None;
        };
        if version != VERSION || ladder(n.into(), LOG_INV_RATE).is_none() || elements.len() != usize::from(n) + 3 {
            return None;
        }
        let mut elements = elements.iter().map(element_of_bytes);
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

/// The two out-of-domain points for `n` and `root`. Coordinate `b` of point `index` is the last [`EXT_BYTES`] bytes of
/// `keccak256("leanPCS-ood" || VERSION || n || root || index || b)`.
#[doc(hidden)]
pub fn ood_points(n: u8, root: &Digest) -> [Vec<E>; 2] {
    let coordinate = |index: u8, b: u8| {
        let digest = keccak_hash(&[&b"leanPCS-ood"[..], &[VERSION, n], &root.0, &[index, b]].concat());
        element_of_bytes(digest.0.last_chunk().expect("a digest of 32 bytes"))
    };
    [0, 1].map(|index| (0..n).map(|b| coordinate(index, b)).collect())
}

/// The IV of the opening transcript, the Keccak-256 hash of the encoded claim.
#[doc(hidden)]
pub fn claim_iv(claim: &PcsClaim) -> Digest {
    keccak_hash(&claim.encode())
}

/// The caller's claim followed by the commitment's two out-of-domain claims.
fn initial_claims<'a>(commitment: &Commitment, n: usize, main: (WeightAt<'a>, E)) -> [(WeightAt<'a>, E); 3] {
    let [first_value, second_value] = commitment.ood;
    let [first, second] = ood_points(n as u8, &commitment.root);
    [
        main,
        (Box::new(move |x| eq_eval(&first, x)), first_value),
        (Box::new(move |x| eq_eval(&second, x)), second_value),
    ]
}

/// Verifies the opening at the rate exponent `log_inv_rate` and returns the proof data read.
///
/// # Errors
///
/// Returns the error of the first check that fails.
#[doc(hidden)]
pub fn verify_at_rate(claim: &PcsClaim, log_inv_rate: usize, proof: &[u8]) -> Result<Read, VerifierError> {
    let point = claim.point.clone();
    let main: (WeightAt, E) = (Box::new(move |x| eq_eval(&point, x)), claim.value);
    verify_claim(&claim.commitment, claim.n(), log_inv_rate, claim_iv(claim), main, proof)
}

/// Verifies the opening of `claim` at the rate of [`VERSION`].
pub fn verify(claim: &PcsClaim, proof: &[u8]) -> bool {
    verify_at_rate(claim, LOG_INV_RATE, proof).is_ok()
}

/// The IV of a weighted opening, whose weight `binding` fixes. The tag's first byte is not [`VERSION`], so these bytes
/// are never a point claim's.
///
/// ```text
/// "leanPCS-weighted" || VERSION || n || root || ood (2 elements of E) || binding (32 bytes) || value (1 element of E)
/// ```
#[doc(hidden)]
pub fn weighted_seed(commitment: &Commitment, n: usize, binding: [u8; 32], value: E) -> Digest {
    let mut bytes = [&b"leanPCS-weighted"[..], &[VERSION, n as u8], &commitment.root.0].concat();
    bytes.extend(commitment.ood.iter().flat_map(|&x| element_bytes(x)));
    bytes.extend(binding);
    bytes.extend(element_bytes(value));
    keccak_hash(&bytes)
}

/// Verifies that `proof` opens `value = sum_i w_i word_i` on `2^n` words committed at the rate exponent
/// `log_inv_rate`, `weight` the multilinear extension of `w` in the bits of the word index, bit 0 first. `binding` must
/// fix `w`.
///
/// # Errors
///
/// Returns the error of the first check that fails.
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
    let iv = weighted_seed(commitment, n, binding, value);
    verify_claim(commitment, n, log_inv_rate, iv, (Box::new(weight), value), proof)
}

/// Verifies the opening of the caller's claim and the commitment's two, the transcript seeded by `iv`.
fn verify_claim(
    commitment: &Commitment,
    n: usize,
    log_inv_rate: usize,
    iv: Digest,
    main: (WeightAt, E),
    proof: &[u8],
) -> Result<Read, VerifierError> {
    let levels = ladder(n, log_inv_rate).ok_or(VerifierError::WhirShape)?;
    let mut transcript = Transcript::new(proof, iv, Digest([0; 32]), true);
    verify_whir(
        &mut transcript,
        &levels,
        commitment.root,
        initial_claims(commitment, n, main),
    )?;
    transcript.finish()
}
