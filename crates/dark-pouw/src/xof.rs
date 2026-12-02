// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure-Rust RFC 9861 `TurboSHAKE256` (`Keccak-p[1600, 12]`, rate 136 bytes), rejection-sampled
//! finite-field XOF streams, domain-separated binary Merkle trees, and the seed sources every
//! encryption path draws its public `seed_a`, secret noise seeds and decryption masks from.

use crate::par::par_map;

pub type Digest = [u8; 32];
pub const RATE: usize = 136;

/// Domain-separation bytes in `0x01..=0x7F` (RFC 9861 §2.1).
pub mod ds {
    pub const LEAF: u8 = 0x10;
    pub const NODE: u8 = 0x11;
    pub const NOISE: u8 = 0x12;
    pub const TICKET: u8 = 0x13;
    pub const FREIVALDS: u8 = 0x14;
    pub const KEYGEN: u8 = 0x15;
    pub const SEED: u8 = 0x17;
    /// Labelled fast ticket mode: NH universal compression of the sub-tile, then one `TurboSHAKE256` call.
    pub const TICKET_NH: u8 = 0x18;
    /// Weight randomizer blocks `S_{t,j}` (`weight_binding::randomizer_block`).
    pub const RANDOMIZER: u8 = 0x19;
}

/// 32 bytes from the operating system CSPRNG (`/dev/urandom`, `std` only).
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
    let dir = std::env::var_os("XDG_STATE_HOME").map(std::path::PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| std::path::PathBuf::from(h).join(".local/state")))
        .expect("configure the sample ledger state directory").join("hfhss/rows");
    std::fs::create_dir_all(&dir).expect("create sample ledger directory");
    RowLedger::shared_at(&dir, label, &id)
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

const RC12: [u64; 12] = [
    0x0000_0000_8000_808B, 0x8000_0000_0000_008B, 0x8000_0000_0000_8089, 0x8000_0000_0000_8003,
    0x8000_0000_0000_8002, 0x8000_0000_0000_0080, 0x0000_0000_0000_800A, 0x8000_0000_8000_000A,
    0x8000_0000_8000_8081, 0x8000_0000_0000_8080, 0x0000_0000_8000_0001, 0x8000_0000_8000_8008,
];

const RHO: [u32; 24] = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
];
const PI: [usize; 24] = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];

#[inline]
pub fn keccak_p12(st: &mut [u64; 25]) {
    for &rc in &RC12 {
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = st[x] ^ st[x + 5] ^ st[x + 10] ^ st[x + 15] ^ st[x + 20];
        }
        for x in 0..5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in 0..5 {
                st[x + 5 * y] ^= d;
            }
        }
        let mut cur = st[1];
        for t in 0..24 {
            let dst = PI[t];
            let tmp = st[dst];
            st[dst] = cur.rotate_left(RHO[t]);
            cur = tmp;
        }
        for y in 0..5 {
            let base = 5 * y;
            let row = [st[base], st[base + 1], st[base + 2], st[base + 3], st[base + 4]];
            for x in 0..5 {
                st[base + x] = row[x] ^ ((!row[(x + 1) % 5]) & row[(x + 2) % 5]);
            }
        }
        st[0] ^= rc;
    }
}

#[derive(Clone)]
pub struct Ts {
    st: [u64; 25],
    buf: [u8; RATE],
    pos: usize,
    domain: u8,
}

impl Ts {
    #[inline]
    pub fn new(domain: u8) -> Self {
        debug_assert!((0x01..=0x7F).contains(&domain));
        Self { st: [0u64; 25], buf: [0u8; RATE], pos: 0, domain }
    }

    #[inline]
    pub fn absorb(&mut self, mut data: &[u8]) -> &mut Self {
        while !data.is_empty() {
            let take = (RATE - self.pos).min(data.len());
            self.buf[self.pos..self.pos + take].copy_from_slice(&data[..take]);
            self.pos += take;
            data = &data[take..];
            if self.pos == RATE {
                self.xor_block();
                keccak_p12(&mut self.st);
                self.pos = 0;
            }
        }
        self
    }

    #[inline]
    pub fn absorb_u32(&mut self, x: u32) -> &mut Self {
        self.absorb(&x.to_le_bytes())
    }

    #[inline]
    pub fn absorb_u64(&mut self, x: u64) -> &mut Self {
        self.absorb(&x.to_le_bytes())
    }

    #[inline]
    fn xor_block(&mut self) {
        for (lane, chunk) in self.st[..RATE / 8].iter_mut().zip(self.buf.chunks_exact(8)) {
            *lane ^= u64::from_le_bytes(chunk.try_into().unwrap());
        }
    }

    #[inline]
    fn finalize_state(&mut self) {
        for b in &mut self.buf[self.pos..] {
            *b = 0;
        }
        self.buf[self.pos] ^= self.domain;
        self.buf[RATE - 1] ^= 0x80;
        self.xor_block();
        keccak_p12(&mut self.st);
    }

    #[inline]
    pub fn digest(mut self) -> Digest {
        self.finalize_state();
        let mut out = [0u8; 32];
        for (k, chunk) in out.chunks_exact_mut(8).enumerate() {
            chunk.copy_from_slice(&self.st[k].to_le_bytes());
        }
        out
    }

    pub fn reader(mut self) -> FieldStream {
        self.finalize_state();
        let mut out_buf = [0u8; RATE];
        for (k, chunk) in out_buf.chunks_exact_mut(8).enumerate() {
            chunk.copy_from_slice(&self.st[k].to_le_bytes());
        }
        FieldStream { st: self.st, buf: out_buf, pos: 0 }
    }
}

pub struct FieldStream {
    st: [u64; 25],
    buf: [u8; RATE],
    pos: usize,
}

impl FieldStream {
    #[inline]
    pub fn next_byte(&mut self) -> u8 {
        if self.pos == RATE {
            keccak_p12(&mut self.st);
            for (k, chunk) in self.buf.chunks_exact_mut(8).enumerate() {
                chunk.copy_from_slice(&self.st[k].to_le_bytes());
            }
            self.pos = 0;
        }
        let b = self.buf[self.pos];
        self.pos += 1;
        b
    }

    /// Exact rejection-sampled uniform element in `[0, p)` (`p <= 256`).
    #[inline]
    pub fn next_mod(&mut self, p: u32) -> u32 {
        assert!((1..=256).contains(&p), "byte sampling range must be in 1..=256");
        loop {
            let b = self.next_byte() as u32;
            if b < p {
                return b;
            }
        }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        if self.pos + 8 <= RATE {
            let v = u64::from_le_bytes(self.buf[self.pos..self.pos + 8].try_into().expect("8 bytes"));
            self.pos += 8;
            return v;
        }
        let mut b = [0u8; 8];
        for x in &mut b {
            *x = self.next_byte();
        }
        u64::from_le_bytes(b)
    }

    /// Bit-tight rejection-sampled uniform element in `[0, q)` (`q > 0`).
    #[inline]
    pub fn next_below(&mut self, q: u64) -> u64 {
        assert!(q > 0, "empty sampling range");
        let mask = q.checked_next_power_of_two().unwrap_or(0).wrapping_sub(1);
        loop {
            let x = self.next_u64() & mask;
            if x < q {
                return x;
            }
        }
    }
}

#[inline]
pub fn ticket_value(d: &Digest) -> u64 {
    u64::from_le_bytes(d[..8].try_into().unwrap())
}

pub fn node_hash(l: &Digest, r: &Digest) -> Digest {
    let mut h = Ts::new(ds::NODE);
    h.absorb(l).absorb(r);
    h.digest()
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

pub fn merkle_verify(root: &Digest, leaf: Digest, mut idx: usize, path: &[Digest], leaves: usize) -> bool {
    if idx >= leaves || path.len() != (usize::BITS - (leaves - 1).leading_zeros()) as usize {
        return false;
    }
    let mut acc = leaf;
    for sib in path {
        acc = if idx & 1 == 0 { node_hash(&acc, sib) } else { node_hash(sib, &acc) };
        idx >>= 1;
    }
    idx == 0 && &acc == root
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
