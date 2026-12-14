use lean_pcs_verifier::{
    Commitment, EXT_BYTES, LOG_INV_RATE, PcsClaim, VERSION, ladder, ood_points, verify, verify_at_rate,
    verify_weighted_at_rate,
};
use primitives::field::{F64, F192};
use rand::{SeedableRng, rngs::StdRng};
use verifier::{Digest, E, VerifierError, eq_eval, eq_kernel, multilinear_eval};

use crate::whir::Uniform;
use crate::{Committed, commit, commit_at_rate, open, open_weighted_at_rate};

/// The shapes `(n, log_inv_rate)` of the first folds 4, 5 and 6, at each rate exponent.
#[rustfmt::skip]
const SHAPES: [(usize, usize); 12] = [
    (16, 1), (16, 2), (16, 3), (16, 4), (17, 1), (17, 2), (17, 3), (17, 4), (21, 1), (21, 2), (21, 3), (21, 4),
];

pub(crate) fn point(n: usize, rng: &mut StdRng) -> Vec<E> {
    (0..n).map(|_| E::from(F192::uniform(rng))).collect()
}

pub(crate) fn words(n: usize, rng: &mut StdRng) -> Vec<F64> {
    (0..1 << n).map(|_| F64::uniform(rng)).collect()
}

/// The claim at a random point on a commitment to random words, and its proof.
fn prove((n, log_inv_rate): (usize, usize), seed: u64) -> (PcsClaim, Vec<u8>) {
    let mut rng = StdRng::seed_from_u64(seed);
    let committed = commit_at_rate(words(n, &mut rng), log_inv_rate, &mut rng);
    let commitment = committed.commitment();
    let (claim, proof) = open(committed, &point(n, &mut rng), &mut rng);
    assert_eq!(claim.commitment, commitment);
    (claim, proof)
}

#[test]
fn an_honest_opening_verifies() {
    for shape in SHAPES {
        let (claim, proof) = prove(shape, shape.0 as u64);
        assert!(verify_at_rate(&claim, shape.1, &proof).is_ok(), "shape {shape:?}");
        assert_eq!(verify(&claim, &proof), shape.1 == LOG_INV_RATE, "shape {shape:?}");
    }
}

/// A truncated proof and a changed byte are rejected, and so is a byte that no step reads, between the scalars and
/// the Merkle openings.
#[test]
fn a_changed_proof_is_rejected() {
    let levels = ladder(17, LOG_INV_RATE).unwrap();
    let last = &levels[levels.len() - 1];
    let (claim, proof) = prove((17, LOG_INV_RATE), 7);
    let proof_len = proof.len();
    assert!(!verify(&claim, &proof[..proof_len - 1]), "a truncated proof");
    // The mask sum, a round, bytes in the middle and at the end.
    for position in [0, 2 * EXT_BYTES, proof_len / 2, proof_len - 300, proof_len - 1] {
        let mut changed = proof.clone();
        changed[position] ^= 1;
        assert!(!verify(&claim, &changed), "byte {position}");
    }
    // Each level sends its mask sum, two scalars a fold and a nonce, each switch a root and an out-of-domain value, and
    // the base case `mu_star`, the answer and two scalars a main variable.
    let scalars: usize =
        levels.iter().map(|level| 3 + 2 * level.fold).sum::<usize>() + last.lane_len() + 2 * last.main_vars;
    let at = EXT_BYTES * scalars + 32 * (levels.len() - 1);
    assert_eq!(
        verify_at_rate(&claim, LOG_INV_RATE, &[&proof[..at], &[0], &proof[at..]].concat()),
        Err(VerifierError::ProofNotConsumed)
    );
}

/// A changed out-of-domain value or stored word leaves the oracle as it was. The final sumcheck rejects the opening.
#[test]
fn a_false_opening_fails_the_final_check() {
    type Change = fn(&mut Committed);
    let changes: [(&str, Change); 3] = [
        ("a false first answer", |committed| {
            committed.commitment.ood[0] += E::ONE
        }),
        ("a false second answer", |committed| {
            committed.commitment.ood[1] += E::ONE
        }),
        ("a changed word", |committed| committed.words[5] += F64::ONE),
    ];
    for (name, change) in changes {
        let mut rng = StdRng::seed_from_u64(7);
        let mut committed = commit(words(17, &mut rng), &mut rng);
        change(&mut committed);
        let (claim, proof) = open(committed, &point(17, &mut rng), &mut rng);
        assert_eq!(
            verify_at_rate(&claim, LOG_INV_RATE, &proof),
            Err(VerifierError::WhirTerminal),
            "{name}"
        );
    }
}

/// Limb `b` of the test claim's value.
fn value_limb(b: usize) -> u64 {
    0x0102_0304_0506_0708 + 0x1010_1010_1010_1010 * b as u64
}

fn claim() -> PcsClaim {
    PcsClaim {
        commitment: Commitment {
            root: Digest([7; 32]),
            ood: [E::ONE, E::new(2, 3, 0)],
        },
        point: (0..16).map(|i| E::new(i, 0, i)).collect(),
        value: E::new(value_limb(0), value_limb(1), value_limb(2)),
    }
}

/// `version || n || root || ood || point || value`, an element `sum_b c_b y^b` the big-endian bytes of
/// `sum_b c_b 2^(64 b)`.
#[test]
fn the_claim_bytes_follow_the_layout() {
    let claim = claim();
    let bytes = claim.encode();
    let limbs = [[1, 0, 0], [2, 3, 0]]
        .into_iter()
        .chain((0..16).map(|i| [i, 0, i]))
        .chain([[value_limb(0), value_limb(1), value_limb(2)]]);
    let mut expected = [&[VERSION, 16][..], &[7; 32]].concat();
    expected.extend(
        limbs
            .flat_map(|[c_0, c_1, c_2]| [c_2, c_1, c_0].map(u64::to_be_bytes))
            .flatten(),
    );
    assert_eq!(bytes, expected);
    assert_eq!(PcsClaim::decode(&bytes), Some(claim));
}

#[test]
fn a_malformed_claim_does_not_decode() {
    let bytes = claim().encode();
    let with = |n: u8| {
        let mut bytes = [&[VERSION, n][..], &bytes[2..34 + 2 * EXT_BYTES]].concat();
        bytes.resize(34 + EXT_BYTES * (usize::from(n) + 3), 0);
        bytes
    };
    let mut version = bytes.clone();
    version[0] = VERSION + 1;
    assert!(PcsClaim::decode(&with(32)).is_some());
    for (name, bad) in [
        ("a wrong version", version),
        ("one byte more", [&bytes[..], &[0]].concat()),
        ("one byte less", bytes[..bytes.len() - 1].to_vec()),
        ("a missing value", bytes[..bytes.len() - EXT_BYTES].to_vec()),
        ("n below the range", with(15)),
        ("n above the range", with(33)),
        ("one byte", vec![VERSION]),
    ] {
        assert_eq!(PcsClaim::decode(&bad), None, "{name}");
    }
}

/// Pins the Keccak-256 digests of the out-of-domain samples at the zero root and of the claims and proofs for fixed
/// inputs and prover randomness.
#[test]
fn the_bytes_are_pinned() {
    let hex = |bytes: &[u8]| -> String {
        primitives::hash::hash(bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    };
    let samples: Vec<u8> = (ood_points(16, &Digest([0; 32])).iter().flatten())
        .flat_map(|x| x.to_bytes())
        .collect();
    assert_eq!(
        hex(&samples),
        "2a9a337d01216645873e09829b259cafd8382ede570144e9acdc6b3e41ccfd56"
    );
    for (shape, claim_hash, proof_hash) in [
        (
            (16, 1),
            "6c756e600cc88310f6eb5d73ca3f690878103573ff2df637bbcfd571712c087c",
            "4be8d01a3f4bb2d2ece826270adaaaaa77f1f0f8d9c489d86451fb5b6a45453e",
        ),
        (
            (19, 3),
            "6413bb508d1a06d5fd36f5c68f6b823da355b0b75ed807b09986201dc159bb41",
            "3e8cb1c3dc0abb8d235ce5166759e0ed8a40f568076de932f1ba303337583c2f",
        ),
    ] {
        let (claim, proof) = prove(shape, 0x5EED);
        assert_eq!(hex(&claim.encode()), claim_hash, "claim, shape {shape:?}");
        assert_eq!(hex(&proof), proof_hash, "proof, shape {shape:?}");
    }
}

/// A weighted opening at a random dense weight on random words, with its commitment and binding.
fn prove_weighted((n, log_inv_rate): (usize, usize), seed: u64) -> (Commitment, Vec<E>, [u8; 32], E, Vec<u8>) {
    let mut rng = StdRng::seed_from_u64(seed);
    let committed = commit_at_rate(words(n, &mut rng), log_inv_rate, &mut rng);
    let commitment = committed.commitment();
    let weight = point(1 << n, &mut rng);
    let binding = [seed as u8; 32];
    let (value, proof) = open_weighted_at_rate(committed, &weight, binding, &mut rng);
    (commitment, weight, binding, value, proof)
}

/// The weight `eq(point, .)` as a dense table opens the point claim's value.
#[test]
fn an_eq_weight_opens_the_point_value() {
    let open_both = |seed| {
        let mut rng = StdRng::seed_from_u64(seed);
        let committed = commit(words(16, &mut rng), &mut rng);
        (committed, point(16, &mut rng), rng)
    };
    let (committed, at, mut rng) = open_both(9);
    let (claim, _) = open(committed, &at, &mut rng);
    let (committed, at, mut rng) = open_both(9);
    let (value, proof) = open_weighted_at_rate(committed, &eq_kernel(&at), [1; 32], &mut rng);
    assert_eq!(value, claim.value);
    let weight = |r: &[E]| eq_eval(&at, r);
    let verified = verify_weighted_at_rate(&claim.commitment, 16, LOG_INV_RATE, &weight, value, [1; 32], &proof);
    assert!(verified.is_ok());
}

#[test]
fn a_dense_weight_opening_verifies() {
    for log_inv_rate in 1..=4 {
        let (commitment, weight, binding, value, proof) = prove_weighted((16, log_inv_rate), log_inv_rate as u64);
        let mle = |r: &[E]| multilinear_eval(&weight, r).unwrap();
        let verified = verify_weighted_at_rate(&commitment, 16, log_inv_rate, &mle, value, binding, &proof);
        assert!(verified.is_ok(), "rate {log_inv_rate}");
    }
}

/// A wrong value, binding or weight, or a changed proof byte, is rejected.
#[test]
fn a_false_weighted_opening_is_rejected() {
    let (commitment, weight, binding, value, proof) = prove_weighted((16, LOG_INV_RATE), 5);
    let mle = |r: &[E]| multilinear_eval(&weight, r).unwrap();
    let other = |r: &[E]| mle(r) + r[0];
    let mut changed = proof.clone();
    changed[proof.len() / 2] ^= 1;
    type Case<'a> = (&'a str, &'a dyn Fn(&[E]) -> E, E, [u8; 32], &'a [u8]);
    let cases: [Case; 4] = [
        ("a wrong value", &mle, value + E::ONE, binding, &proof),
        ("a wrong binding", &mle, value, [0xFF; 32], &proof),
        ("another weight", &other, value, binding, &proof),
        ("a changed byte", &mle, value, binding, &changed),
    ];
    for (name, weight, value, binding, proof) in cases {
        let verified = verify_weighted_at_rate(&commitment, 16, LOG_INV_RATE, weight, value, binding, proof);
        assert!(verified.is_err(), "{name}");
    }
}
