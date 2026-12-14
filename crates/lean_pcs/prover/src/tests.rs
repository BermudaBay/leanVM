use lean_pcs_verifier::{
    Commitment, EXT_BYTES, EXT_DEG, LOG_INV_RATE, PcsClaim, VERSION, ood_points, verify, verify_at_rate, zk_levels,
};
use primitives::field::{F64, F192};
use rand::{SeedableRng, rngs::StdRng};
use verifier::{Digest, E, K, VerifierError};

use crate::whir::Uniform;
use crate::{Committed, commit, commit_at_rate, open};

/// The shapes `(n, log_inv_rate)` of the first folds 4 and 5 and a larger size, at each rate.
#[rustfmt::skip]
const SHAPES: [(usize, usize); 12] = [
    (16, 1), (16, 2), (16, 3), (16, 4), (17, 1), (17, 2), (17, 3), (17, 4), (21, 1), (21, 2), (21, 3), (21, 4),
];

fn point(n: usize, rng: &mut StdRng) -> Vec<E> {
    (0..n).map(|_| E::from(F192::uniform(rng))).collect()
}

fn words(n: usize, rng: &mut StdRng) -> Vec<F64> {
    (0..1 << n).map(|_| F64::uniform(rng)).collect()
}

/// The claim at a random point on a commitment to random words, and its proof.
fn prove((n, log_inv_rate): (usize, usize), seed: u64) -> (PcsClaim, Vec<u8>) {
    let mut rng = StdRng::seed_from_u64(seed);
    let committed = commit_at_rate(words(n, &mut rng), log_inv_rate, &mut rng);
    open(committed, &point(n, &mut rng), &mut rng)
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
    let levels = zk_levels(17, LOG_INV_RATE).unwrap();
    let last = &levels[levels.len() - 1];
    let (claim, proof) = prove((17, LOG_INV_RATE), 7);
    let n = proof.len();
    assert!(!verify(&claim, &proof[..n - 1]), "a truncated proof");
    // The mask sum, a round, bytes in the middle and at the end.
    for position in [0, 2 * EXT_BYTES, n / 2, n - 300, n - 1] {
        let mut changed = proof.clone();
        changed[position] ^= 1;
        assert!(!verify(&claim, &changed), "byte {position}");
    }
    // Each level's mask sum `mu~` and rounds, each switch's out-of-domain value `y` and nonce, the base case's
    // `mu_star`, answer, nonce and rounds of the main cells, then each switch's root.
    let scalars: usize =
        levels.iter().map(|level| 3 + 2 * level.fold).sum::<usize>() + last.dimension() + 2 * last.main_vars;
    let at = EXT_BYTES * scalars + 32 * (levels.len() - 1);
    assert_eq!(
        verify_at_rate(&claim, LOG_INV_RATE, &[&proof[..at], &[0], &proof[at..]].concat()),
        Err(VerifierError::ProofNotConsumed)
    );
}

/// The prover opens honestly after a change to an answer of the commitment or to a committed word. The claim seeds
/// the transcript, so only the final sumcheck sees that the claim is false.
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

/// The value's word `c_b`.
fn word(b: usize) -> u64 {
    0x0102_0304_0506_0708 + 0x1010_1010_1010_1010 * b as u64
}

fn claim() -> PcsClaim {
    PcsClaim {
        commitment: Commitment {
            root: Digest([7; 32]),
            ood: [E::ONE, E::from(K(2))],
        },
        point: (0..16).map(|i| E::from(K(i))).collect(),
        value: E::new(word(0), word(1), word(2)),
    }
}

/// `version || n || root || ood || point || value`, an element `sum_b c_b y^b` the big-endian bytes of
/// `sum_b c_b 2^(64 b)`.
#[test]
fn the_claim_bytes_follow_the_layout() {
    let claim = claim();
    let bytes = claim.encode();
    let value: Vec<u8> = (0..EXT_DEG).rev().flat_map(|b| word(b).to_be_bytes()).collect();
    assert_eq!(bytes.len(), 106 + EXT_BYTES * 16);
    assert_eq!(bytes[..34], [&[VERSION, 16][..], &[7; 32]].concat());
    assert_eq!(bytes[bytes.len() - EXT_BYTES..], value);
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
        ("a short point", bytes[..bytes.len() - EXT_BYTES].to_vec()),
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
