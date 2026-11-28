//! 2-of-3 threshold leanSPHINCS by hash-only multi-party computation at the secret cut.
//!
//! `SK.seed` is XOR-shared three ways in replicated form (Araki, Furukawa, Lindell, Nof, Ohara,
//! CCS 2016): party `i` holds shares `i` and `i+1`, any two parties hold all three. Every
//! secret-dependent Keccak-256 call of signing (the `PRF` deriving WOTS and FORS secrets, the
//! WOTS chain steps below the revealed positions, the FORS leaf hash, `PRF_msg`, and the
//! derivation of `SK.prf` and `PK.seed`) is a single padded block, computed on shares by a
//! 64-way bitsliced `Keccak-f[1600]`: XOR, rotations and permutations are local, each `chi`
//! AND costs one resharing with correlated randomness `alpha_0 ^ alpha_1 ^ alpha_2 = 0` from
//! pairwise TurboSHAKE256 streams. Only values a signature or public key reveals are opened;
//! everything above the cut runs unchanged through [`sign_with`], so the bytes equal
//! single-signer [`crate::sphincs::sign`].
//!
//! Security model: semi-honest parties, honest majority, a trusted dealer for the initial
//! sharing. The three parties run in one process here; each party function reads only its own
//! two shares and its two randomness streams.

use dsig_field::keccak::{DOMAIN_MPC_STREAM, PI_SRC, RC, RHO, turboshake256};
use dsig_field::par;

use crate::sphincs::hash::{Adrs, FORS_PRF, WOTS_HASH, WOTS_PRF, framed};
use crate::sphincs::wots::OtsKey;
use crate::sphincs::{self as sp, CHAIN_LEN, Digest, FORS_HEIGHT, FORS_TREES, LAYER_HEIGHTS, LAYERS, Message, N, PublicKey, SEED_TAG, SecretCut, SecretKey, Signature, V};

const WORDS: usize = 1600;
type Words = Vec<u64>;

/// Three XOR shares of up to 64 bitsliced states: word `j`, bit `k` is state bit `j` of
/// instance `k`.
#[derive(Clone)]
struct Shared([Words; 3]);

/// Bitslice padded blocks (state bit `j` = byte `j/8`, bit `j%8`).
fn bitslice(blocks: &[[u8; 200]]) -> Words {
    let mut w = vec![0u64; WORDS];
    for (k, block) in blocks.iter().enumerate() {
        for (byte, &b) in block.iter().enumerate() {
            for bit in 0..8 {
                w[8 * byte + bit] |= u64::from(b >> bit & 1) << k;
            }
        }
    }
    w
}

/// The first `bytes` bytes of instance `k` of reconstructed words.
fn unslice(w: &[u64], k: usize, bytes: usize) -> Vec<u8> {
    (0..bytes).map(|byte| (0..8).fold(0u8, |acc, bit| acc | (((w[8 * byte + bit] >> k) & 1) as u8) << bit)).collect()
}

/// Keccak-256 padding of a `len`-byte single-block message laid over `public`.
fn padded(public: &[u8]) -> [u8; 200] {
    let mut block = [0u8; 200];
    block[..public.len()].copy_from_slice(public);
    block[public.len()] ^= 0x01;
    block[135] ^= 0x80;
    block
}

/// A pairwise randomness stream: TurboSHAKE256 of `key | batch | round`.
fn stream(key: &[u8; 32], batch: u64, round: usize) -> Words {
    let mut input = [0u8; 48];
    input[..32].copy_from_slice(key);
    input[32..40].copy_from_slice(&batch.to_le_bytes());
    input[40..48].copy_from_slice(&(round as u64).to_le_bytes());
    let mut bytes = vec![0u8; 8 * WORDS];
    turboshake256(&input, DOMAIN_MPC_STREAM, &mut bytes);
    bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}

/// The linear part of a round (`theta`, `rho`, `pi`) on one share.
fn linear(a: &[u64]) -> Words {
    let mut c = [[0u64; 64]; 5];
    for x in 0..5 {
        for z in 0..64 {
            c[x][z] = (0..5).fold(0, |acc, y| acc ^ a[64 * (x + 5 * y) + z]);
        }
    }
    let mut t = a.to_vec();
    for x in 0..5 {
        for z in 0..64 {
            let d = c[(x + 4) % 5][z] ^ c[(x + 1) % 5][(z + 63) % 64];
            for y in 0..5 {
                t[64 * (x + 5 * y) + z] ^= d;
            }
        }
    }
    let mut b = vec![0u64; WORDS];
    for i in 0..25 {
        let (src, r) = (PI_SRC[i], RHO[PI_SRC[i]] as usize);
        for z in 0..64 {
            b[64 * i + z] = t[64 * src + (z + 64 - r) % 64];
        }
    }
    b
}

/// Party `i`'s share of `x & y` before resharing: `x_i y_i ^ x_i y_(i+1) ^ x_(i+1) y_i ^ alpha_i`.
#[inline(always)]
fn and_share(xi: u64, xn: u64, yi: u64, yn: u64, alpha: u64) -> u64 {
    (xi & yi) ^ (xi & yn) ^ (xn & yi) ^ alpha
}

impl Shared {
    /// Public words as shares `(w, 0, 0)`.
    fn public(w: Words) -> Self {
        Self([w, vec![0; WORDS], vec![0; WORDS]])
    }

    /// XOR a shared bit range of `src` (bits `from..from+len`) into bits `to..to+len`.
    fn inject(&mut self, src: &Shared, from: usize, to: usize, len: usize) {
        for s in 0..3 {
            for k in 0..len {
                self.0[s][to + k] ^= src.0[s][from + k];
            }
        }
    }

    /// `Keccak-f[1600]` on shares; `keys[i]` is the randomness key of stream `i`.
    fn keccak_f(&mut self, keys: &[[u8; 32]; 3], batch: u64) {
        for (round, &rc) in RC.iter().enumerate() {
            let b: [Words; 3] = core::array::from_fn(|s| linear(&self.0[s]));
            let streams: [Words; 3] = core::array::from_fn(|s| stream(&keys[s], batch, round));
            for i in 0..3 {
                let n = (i + 1) % 3;
                let out = &mut self.0[i];
                for y in 0..5 {
                    for x in 0..5 {
                        for z in 0..64 {
                            let (j0, j1, j2) = (64 * (x + 5 * y) + z, 64 * ((x + 1) % 5 + 5 * y) + z, 64 * ((x + 2) % 5 + 5 * y) + z);
                            // NOT is a public XOR on share 0 only.
                            let not = |s: usize, v: u64| if s == 0 { !v } else { v };
                            let alpha = streams[i][j0] ^ streams[n][j0];
                            out[j0] = b[i][j0] ^ and_share(not(i, b[i][j1]), not(n, b[n][j1]), b[i][j2], b[n][j2], alpha);
                        }
                    }
                }
            }
            for z in 0..64 {
                if rc >> z & 1 == 1 {
                    self.0[0][z] ^= u64::MAX;
                }
            }
        }
    }

    /// Reconstruct ONLY the first `byte_len` output bytes (`byte_len <= N`) of the active
    /// instances selected by `active_mask`.
    ///
    /// Security invariant: NEVER reconstruct sponge capacity bits or unrevealed rate bytes.
    /// `Keccak-f[1600]` is a public invertible permutation, so opening a full 1600-bit post-state
    /// would invert directly to `SK.seed` or `SK.prf`. Here every bit `>= 8 * byte_len` and every
    /// lane `k` with `(active_mask >> k) & 1 == 0` is zero-masked BEFORE shares are XORed.
    fn open_prefix(&self, byte_len: usize, active_mask: u64) -> Vec<[u8; N]> {
        assert!(byte_len <= N, "refusing to open more than N={N} digest bytes from shared Keccak state");
        let bit_len = 8 * byte_len;
        let mut prefix_words = [0u64; 8 * N];
        for (j, dst) in prefix_words.iter_mut().take(bit_len).enumerate() {
            *dst = (self.0[0][j] & active_mask) ^ (self.0[1][j] & active_mask) ^ (self.0[2][j] & active_mask);
        }
        (0..64)
            .map(|k| {
                let mut out = [0u8; N];
                if (active_mask >> k) & 1 == 1 {
                    for (byte, slot) in out.iter_mut().take(byte_len).enumerate() {
                        *slot = (0..8).fold(0u8, |acc, bit| {
                            acc | (((prefix_words[8 * byte + bit] >> k) & 1) as u8) << bit
                        });
                    }
                }
                out
            })
            .collect()
    }
}

/// XOR shares of a byte string, replicated across three parties.
#[derive(Clone)]
struct ByteShares<const L: usize>([[u8; L]; 3]);

impl<const L: usize> ByteShares<L> {
    /// Bitsliced shares of the same secret in every instance of a batch, at bit offset `at`.
    fn sliced(&self, at: usize) -> Shared {
        let mut sh = Shared([vec![0; WORDS], vec![0; WORDS], vec![0; WORDS]]);
        for s in 0..3 {
            for (byte, &b) in self.0[s].iter().enumerate() {
                for bit in 0..8 {
                    if b >> bit & 1 == 1 {
                        sh.0[s][at + 8 * byte + bit] = u64::MAX;
                    }
                }
            }
        }
        sh
    }
}

/// The three parties of a threshold leanSPHINCS key, simulated in one process.
pub struct ThresholdSigner {
    pk_seed: Digest,
    sk_seed: ByteShares<32>,
    sk_prf: ByteShares<32>,
    keys: [[u8; 32]; 3],
    top: Vec<Vec<Digest>>,
    batches: std::sync::atomic::AtomicU64,
    pub public_key: PublicKey,
}

impl ThresholdSigner {
    /// Deal `sk` into three replicated shares at `epoch = 0` (see [`Self::deal_with_epoch`] for
    /// persistent monotonic restart safety).
    pub fn deal(sk: &SecretKey, coins: &[u8; 160]) -> Self {
        Self::deal_with_epoch(sk, coins, 0)
    }

    /// Deal `sk` into three replicated shares (dealer randomness `coins`: 64 bytes of share
    /// material and 96 bytes of pairwise stream keys) starting at correlated-randomness
    /// `epoch_floor` (`batch_counter = epoch_floor << 24`), derive `PK.seed` (truncation-opened to
    /// `N = 16` bytes only) and `SK.prf` (kept shared locally per party), and build the public top
    /// tree. Persistent callers MUST persist and strictly increment `epoch_floor` (via
    /// [`Self::next_epoch_floor`]) before restarting with the same `coins`.
    pub fn deal_with_epoch(sk: &SecretKey, coins: &[u8; 160], epoch_floor: u64) -> Self {
        assert!(epoch_floor < (1u64 << 40), "epoch_floor overflow");
        let s0: [u8; 32] = coins[..32].try_into().unwrap();
        let s1: [u8; 32] = coins[32..64].try_into().unwrap();
        let s2: [u8; 32] = core::array::from_fn(|i| sk[i] ^ s0[i] ^ s1[i]);
        let keys = core::array::from_fn(|i| coins[64 + 32 * i..96 + 32 * i].try_into().unwrap());
        let mut t = Self {
            pk_seed: [0; N],
            sk_seed: ByteShares([s0, s1, s2]),
            sk_prf: ByteShares([[0; 32]; 3]),
            keys,
            top: Vec::new(),
            batches: (epoch_floor << 24).into(),
            public_key: PublicKey { pk_seed: [0; N], root: [0; N] },
        };
        // H(tag | SK.seed | domain): the secret sits at byte 11.
        let derive = |t: &Self, domain: u8| {
            let mut public = [0u8; 44];
            public[..11].copy_from_slice(SEED_TAG);
            public[43] = domain;
            let mut st = Shared::public(bitslice(&[padded(&public)]));
            st.inject(&t.sk_seed.sliced(0), 0, 88, 256);
            t.run(&mut st);
            st
        };
        t.pk_seed = derive(&t, 0).open_prefix(N, 1)[0];
        let prf = derive(&t, 1);
        t.sk_prf = ByteShares(core::array::from_fn(|s| unslice(&prf.0[s], 0, 32).try_into().unwrap()));
        t.top = sp::tree_levels(&t, &OtsKey::of_index(LAYERS - 1, 0));
        t.public_key = PublicKey { pk_seed: t.pk_seed, root: t.top[LAYER_HEIGHTS[LAYERS - 1]][0] };
        t
    }

    /// Strictly greater `epoch_floor` safe to persist before any subsequent restart on `coins`.
    pub fn next_epoch_floor(&self) -> u64 {
        (self.batches() >> 24) + 1
    }

    fn run(&self, st: &mut Shared) {
        let batch = self.batches.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        st.keccak_f(&self.keys, batch);
    }

    /// Shared `PRF(PK.seed, SK.seed, adrs_k)` for up to 64 addresses.
    fn prf_batch(&self, adrs: &[Adrs]) -> Shared {
        let blocks: Vec<[u8; 200]> = adrs
            .iter()
            .map(|a| {
                let mut public = [0u8; 80];
                public[..N].copy_from_slice(&self.pk_seed);
                public[N..48].copy_from_slice(a.as_bytes());
                padded(&public)
            })
            .collect();
        let mut st = Shared::public(bitslice(&blocks));
        st.inject(&self.sk_seed.sliced(0), 0, 384, 256);
        self.run(&mut st);
        st
    }

    /// One shared tweakable hash `th(PK.seed, adrs_k, value_k)` per instance, `value` shared.
    fn th_batch(&self, adrs: &[Adrs], value: &Shared) -> Shared {
        let blocks: Vec<[u8; 200]> = adrs
            .iter()
            .map(|a| {
                let mut public = [0u8; 64];
                public[..N].copy_from_slice(&self.pk_seed);
                public[N..48].copy_from_slice(a.as_bytes());
                padded(&public)
            })
            .collect();
        let mut st = Shared::public(bitslice(&blocks));
        st.inject(value, 0, 384, 128);
        self.run(&mut st);
        st
    }

    /// The 64 chains of `key`, opening ONLY the `N`-byte prefix of instances `i` at `stop(i) == pos`.
    fn chains(&self, key: &OtsKey, stop: impl Fn(usize) -> usize) -> [Digest; V] {
        let prf: Vec<Adrs> = (0..V).map(|i| key.adrs(WOTS_PRF).with_chain(i as u32)).collect();
        let mut value = self.prf_batch(&prf);
        let mut out = [[0u8; N]; V];
        for pos in 0..CHAIN_LEN {
            let active_mask = (0..V)
                .filter(|&i| stop(i) == pos)
                .fold(0u64, |acc, i| acc | (1u64 << i));
            if active_mask != 0 {
                let opened = value.open_prefix(N, active_mask);
                for i in (0..V).filter(|&i| stop(i) == pos) {
                    out[i] = opened[i];
                }
            }
            if pos + 1 < CHAIN_LEN {
                let adrs: Vec<Adrs> = (0..V).map(|i| key.adrs(WOTS_HASH).with_chain(i as u32).with_hash(pos as u32)).collect();
                value = self.th_batch(&adrs, &value);
            }
        }
        out
    }

    /// Bitsliced 64-instance batches run so far (a cost counter).
    pub fn batches(&self) -> u64 {
        self.batches.load(std::sync::atomic::Ordering::Relaxed)
    }

    pub fn sign(&self, m: &Message) -> Signature {
        sp::sign_with(self, m)
    }
}

impl SecretCut for ThresholdSigner {
    fn pk_seed(&self) -> Digest {
        self.pk_seed
    }

    fn randomizer(&self, m: &Message) -> Digest {
        let mut public = [0u8; 32 + N + 45];
        public[32..32 + N].copy_from_slice(&self.pk_seed);
        public[32 + N..].copy_from_slice(&framed(m));
        let mut st = Shared::public(bitslice(&[padded(&public)]));
        st.inject(&self.sk_prf.sliced(0), 0, 0, 256);
        self.run(&mut st);
        st.open_prefix(N, 1)[0]
    }

    fn wots_ends(&self, keys: &[OtsKey]) -> Vec<[Digest; V]> {
        par::map_range(keys.len(), 1, |k| self.chains(&keys[k], |_| CHAIN_LEN - 1))
    }

    fn wots_open(&self, key: &OtsKey, x: &[u8; V]) -> [Digest; V] {
        self.chains(key, |i| x[i] as usize)
    }

    fn fors_leaves(&self, idx: u64) -> Vec<Vec<Digest>> {
        let per_tree = 1usize << FORS_HEIGHT;
        let total = FORS_TREES * per_tree;
        let batches = par::map_range(total / 64, 1, |b| {
            let cs: Vec<(usize, usize)> = (64 * b..64 * (b + 1)).map(|k| (k / per_tree, k % per_tree)).collect();
            let secrets = self.prf_batch(&cs.iter().map(|&(c, s)| sp::fors::secret_adrs(idx, c, s)).collect::<Vec<_>>());
            let leaves = self.th_batch(&cs.iter().map(|&(c, s)| sp::fors::node_adrs(idx, c, 0, s)).collect::<Vec<_>>(), &secrets);
            leaves.open_prefix(N, u64::MAX)
        });
        batches.concat().chunks(per_tree).map(<[Digest]>::to_vec).collect()
    }

    fn fors_secrets(&self, idx: u64, leaves: &[usize; FORS_TREES]) -> [Digest; FORS_TREES] {
        let adrs: Vec<Adrs> = (0..FORS_TREES).map(|c| sp::fors::fors_adrs(idx, FORS_PRF).with_tree_index(((c << FORS_HEIGHT) + leaves[c]) as u32)).collect();
        let active_mask = (1u64 << FORS_TREES) - 1;
        let opened = self.prf_batch(&adrs).open_prefix(N, active_mask);
        core::array::from_fn(|c| opened[c])
    }

    fn cached_top(&self) -> Option<&[Vec<Digest>]> {
        (!self.top.is_empty()).then_some(&self.top)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn open_prefix_reveals_only_active_truncated_digest_and_zeroes_rest() {
        let mut s0 = vec![0xAAAA_AAAA_AAAA_AAAAu64; WORDS];
        let s1 = vec![0x5555_5555_5555_5555u64; WORDS];
        // Plant all-ones in the full 1600-bit state across all 64 instances (`s0 ^ s1 ^ s2 = u64::MAX`),
        // except plant distinct recognizable bytes in bits `0..128` of active lanes `1` and `5`.
        let s2 = vec![0u64; WORDS];
        s0[0] ^= 1 << 1; // flip bit 0 of lane 1 -> 0 instead of 1
        let sh = Shared([s0, s1, s2]);

        let mask = (1u64 << 1) | (1u64 << 5);
        let opened = sh.open_prefix(N, mask);
        assert_eq!(opened.len(), 64);
        for (k, digest) in opened.iter().enumerate() {
            if k == 1 {
                assert_eq!(digest[0], 0xFE);
                assert!(digest[1..].iter().all(|&b| b == 0xFF));
            } else if k == 5 {
                assert!(digest.iter().all(|&b| b == 0xFF));
            } else {
                // Every inactive instance is identically zeroed!
                assert_eq!(*digest, [0u8; N], "inactive lane {k} leaked");
            }
        }
    }

    #[test]
    #[should_panic(expected = "refusing to open more than N=16 digest bytes")]
    fn open_prefix_refuses_rate_or_capacity_overread() {
        let sh = Shared([vec![0u64; WORDS], vec![0u64; WORDS], vec![0u64; WORDS]]);
        let _ = sh.open_prefix(N + 1, 1);
    }
}
