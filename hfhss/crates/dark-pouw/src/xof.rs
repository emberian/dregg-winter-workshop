// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pure-Rust RFC 9861 `TurboSHAKE256` (`Keccak-p[1600, 12]`, rate 136 bytes), rejection-sampled
//! finite-field XOF streams, domain-separated binary Merkle trees, and the seed sources every
//! encryption path draws its public `seed_a`, secret noise seeds and decryption masks from.

use crate::par::par_map;

pub use hfhss_wire::keccak::{
    keccak_p12, merkle_verify_exact as merkle_verify, node_hash, ticket_value, Digest, FieldStream,
    Ts, RATE,
};

/// Domain-separation bytes in `0x01..=0x7F` (RFC 9861 §2.1).
pub mod ds {
    pub use hfhss_wire::keccak::ds::{
        FREIVALDS, KEYGEN, LEAF, NODE, NOISE, RANDOMIZER, SEED, TICKET, TICKET_NH,
    };
}

/// 32 bytes from the OS CSPRNG. A WASI host provides `random_get`
/// directly and need not expose a filesystem device.
#[cfg(target_os = "wasi")]
pub fn from_os_rng() -> Digest {
    use rand_core::{OsRng, RngCore};
    let mut out = [0u8; 32];
    OsRng.fill_bytes(&mut out);
    out
}

/// 32 bytes from the operating system CSPRNG (`/dev/urandom`, `std` only).
#[cfg(not(target_os = "wasi"))]
pub fn from_os_rng() -> Digest {
    use std::io::Read;
    let mut out = [0u8; 32];
    std::fs::File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut out))
        .expect("OS entropy source /dev/urandom unavailable");
    out
}

/// Monotone per-key batch counter. Every encryption under a key takes the next value and absorbs it
/// into its `a` and noise expansions, so no two encryptions under one key share `(seed_a, seed_e, batch)`.
#[derive(Debug, Default)]
pub struct BatchCounter(std::sync::atomic::AtomicU64);

impl BatchCounter {
    pub const fn new() -> Self { Self(std::sync::atomic::AtomicU64::new(0)) }
    pub fn next(&self) -> u64 {
        self.0.try_update(std::sync::atomic::Ordering::SeqCst, std::sync::atomic::Ordering::SeqCst, |v| v.checked_add(1)).expect("batch counter exhausted")
    }
    pub fn issued(&self) -> u64 {
        self.0.load(std::sync::atomic::Ordering::SeqCst)
    }
}

/// Origin of every seed an encryption, key generation or distributed decryption consumes.
///
/// `OsEntropy` is the only non-benchmark choice: each `draw` returns 32 fresh OS-random bytes.
/// `FixedForBenchmark(base)` derives every seed as `TurboSHAKE256(SEED; base || label)`, so a run is
/// bit-reproducible. Seeds drawn this way are public to anyone who knows `base`; ciphertexts made
/// with them hide nothing from such a party.
#[derive(Clone, Copy, Debug)]
pub enum SeedSource<'a> {
    OsEntropy,
    FixedForBenchmark(&'a [u8]),
    /// 32 bytes the caller has just drawn from its platform's CSPRNG, where this crate has no way to one (a browser's
    /// WebAssembly). Each `draw` derives from them by its label, so they are good for one key object and are not kept.
    Drawn(&'a [u8; 32]),
}

pub use hfhss_benches::row_ledger::RowLedger;

/// Keep the count with the derivation secret across key objects, processes and restarts.
/// A configured state directory also makes deterministic benchmark keys durable.
pub fn key_row_budget(label: &str, derivation: &[Digest], benchmark: bool) -> std::sync::Arc<RowLedger> {
    use hfhss_benches::row_ledger::state_dir;
    let mut h = Ts::new(ds::KEYGEN);
    h.absorb(b"dark-pouw/key-row-budget/v1");
    for part in derivation { h.absorb(part); }
    let id = h.digest();
    if let Some(dir) = state_dir() { return RowLedger::shared_at(dir, label, &id); }
    if benchmark { return RowLedger::ephemeral_for_test(label, &id); }
    RowLedger::shared_default_durable(label, &id)
}

impl SeedSource<'_> {
    pub fn draw(&self, label: &[u8]) -> Digest {
        match self {
            SeedSource::OsEntropy => from_os_rng(),
            SeedSource::FixedForBenchmark(base) => {
                let mut h = Ts::new(ds::SEED);
                h.absorb_u64(base.len() as u64).absorb(base).absorb(label);
                h.digest()
            }
            SeedSource::Drawn(seed) => {
                let mut h = Ts::new(ds::SEED);
                h.absorb(b"dark-pouw/drawn-entropy/v1").absorb(*seed).absorb(label);
                h.digest()
            }
        }
    }

    pub fn draw3(&self, label: &[u8]) -> [Digest; 3] {
        std::array::from_fn(|p| {
            let mut l = label.to_vec();
            l.extend_from_slice(b"/party");
            l.push(p as u8);
            self.draw(&l)
        })
    }

    pub fn is_fixed_for_benchmark(&self) -> bool {
        matches!(self, SeedSource::FixedForBenchmark(_))
    }
}

pub struct Merkle {
    pub levels: Vec<Vec<Digest>>,
}

impl Merkle {
    pub fn build(mut leaves: Vec<Digest>) -> Self {
        let n = leaves.len().next_power_of_two().max(1);
        leaves.resize(n, [0u8; 32]);
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            let prev = levels.last().unwrap();
            let half = prev.len() / 2;
            let next = par_map(half, |i| node_hash(&prev[2 * i], &prev[2 * i + 1]));
            levels.push(next);
        }
        Self { levels }
    }

    pub fn root(&self) -> Digest {
        self.levels.last().unwrap()[0]
    }

    pub fn path(&self, mut idx: usize) -> Vec<Digest> {
        let mut out = Vec::with_capacity(self.levels.len() - 1);
        for lvl in &self.levels[..self.levels.len() - 1] {
            out.push(lvl[idx ^ 1]);
            idx >>= 1;
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[should_panic(expected = "empty sampling range")]
    fn empty_sampling_range_fails_immediately() {
        Ts::new(ds::SEED).reader().next_below(0);
    }

    #[test]
    fn key_sample_budget_survives_a_process_restart() {
        const TEST: &str = "xof::tests::key_sample_budget_survives_a_process_restart";
        const PHASE: &str = "HFHSS_TEST_LEDGER_PHASE";
        if let Ok(phase) = std::env::var(PHASE) {
            let ledger = key_row_budget("restart-test", &[[4; 32]], false);
            assert!(ledger.is_durable());
            match phase.as_str() {
                "first" => assert_eq!(ledger.charge(7, 7), Ok(7)),
                "second" => assert_eq!(ledger.charge(1, 7), Err(7)),
                _ => panic!("invalid ledger test phase"),
            }
            return;
        }
        let suffix = u64::from_le_bytes(from_os_rng()[..8].try_into().unwrap());
        let dir = std::env::temp_dir().join(format!("sample-ledger-{suffix:x}"));
        let run = |phase: &str| std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", TEST]).env("XDG_STATE_HOME", &dir).env(PHASE, phase).status().unwrap().success();
        let ok = run("first") && run("second");
        std::fs::remove_dir_all(dir).unwrap();
        assert!(ok);
    }

    #[test]
    fn merkle_path_matches_tree_shape() {
        let leaves = [[1; 32], [2; 32], [3; 32]];
        let tree = Merkle::build(leaves.to_vec());
        assert!(merkle_verify(&tree.root(), leaves[2], 2, &tree.path(2), 3));
        assert!(!merkle_verify(&leaves[0], leaves[0], 0, &[], 3));
        assert!(!merkle_verify(&leaves[0], leaves[0], 0, &[], 0));
        assert!(!merkle_verify(&tree.root(), leaves[2], 3, &tree.path(3), 3));
    }

    /// `next_u64` (whole-word fast path) reads the same stream as eight `next_byte` calls, across block
    /// boundaries and at every byte offset.
    #[test]
    fn next_u64_is_eight_next_bytes() {
        for skip in 0..9 {
            let mk = || {
                let mut h = Ts::new(ds::KEYGEN);
                h.absorb(b"xof-word-test");
                h.reader()
            };
            let (mut a, mut b) = (mk(), mk());
            for _ in 0..skip {
                assert_eq!(a.next_byte(), b.next_byte());
            }
            for _ in 0..3 * RATE {
                let w = a.next_u64();
                let bytes: [u8; 8] = std::array::from_fn(|_| b.next_byte());
                assert_eq!(w, u64::from_le_bytes(bytes), "skip {skip}");
            }
        }
    }
}
