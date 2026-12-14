// Adapted from trilitech/leanVM zk-mode (Arthur Breitman), MIT/Apache-2.0.
//! The prover's randomness (`doc/zk-mode-192.md` section 2.1): one stream of uniform words, drawn in a documented
//! order before any parallel work, so that a seed reproduces a proof at any thread count.

use verifier::{E, keccak_hash};

/// A source of uniform 64-bit words. A production prover uses [`ZkStream::from_os`].
pub trait ZkRandomness {
    fn next_word(&mut self) -> u64;

    /// One uniform element of `E`: three words, the low limb first.
    fn next_e(&mut self) -> E {
        let c0 = self.next_word();
        let c1 = self.next_word();
        E::new(c0, c1, self.next_word())
    }
}

/// Counter-mode Keccak: block `b` is `Keccak-256("leanvm-zk-stream" || seed || b)`, four words, little-endian. The
/// seed is secret and serves one proof.
pub struct ZkStream {
    seed: [u8; 32],
    block: u64,
    words: [u64; 4],
    used: usize,
}

impl ZkStream {
    /// The default: a stream seeded from the operating system's randomness, for one proof.
    pub fn from_os() -> Result<Self, getrandom::Error> {
        let mut seed = [0; 32];
        getrandom::fill(&mut seed)?;
        Ok(Self::new(seed))
    }

    /// A stream from a given seed, for tests and to reproduce a proof. A known seed reveals the witness.
    pub fn new(seed: [u8; 32]) -> Self {
        Self {
            seed,
            block: 0,
            words: [0; 4],
            used: 4,
        }
    }
}

impl ZkRandomness for ZkStream {
    fn next_word(&mut self) -> u64 {
        if self.used == 4 {
            let input = [&b"leanvm-zk-stream"[..], &self.seed, &self.block.to_le_bytes()].concat();
            self.words = keccak_hash(&input).words();
            self.block += 1;
            self.used = 0;
        }
        self.used += 1;
        self.words[self.used - 1]
    }
}
