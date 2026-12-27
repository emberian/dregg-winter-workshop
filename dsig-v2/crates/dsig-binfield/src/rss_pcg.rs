// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dealerless `(d, N)` Replicated Secret Sharing (CNF-RSS / PCG) over Commutative Rings
//! (`GF(2)`, `GF(2^64)`, `GF(2^128)`, `GF(2^320)`, `F_{Q1}`, and `F_{Q1^2}`).
//!
//! Single-source implementation of the algebraic core mechanized in Lean
//! `PanZk.Pool.FlowZeroLeakRss`:
//!
//! * **`RssTopology::FiveOfTwo` (`N = 5, d = 2, 10` excluded pairs, `6` seeds/party):**
//!   - Full `2`-colluder privacy against every pair `C ⊂ [5]`.
//!   - Local degree-`2` multiplication (`pair_owner_5`: `20` cross-terms/party, `0` bytes).
//!   - `1`-round, `2`-recipient `(2, 5)` RSS resharing (`TARGET_PAIR_5`) preserving `2`-colluder
//!     privacy across all `6` coalitions not containing the sender and promoting products back to
//!     degree-`1` RSS.
//!   - `0`-byte local conversion of any degree-`1` `(2, 5)` RSS value to any clearing roster
//!     `H ⊂ [5]` of size `|H| >= 3` (`3`-of-`5`, `4`-of-`5`, or `5`-of-`5`).
//! * **`RssTopology::FourOfOne` (`N = 4, d = 1, 4` excluded singletons, `3` seeds/party):**
//!   - `1`-colluder privacy (`N = 4, d = 2` has no local multiplication holder), `0`-byte local
//!     conversion to any `3`-of-`4` roster.
//! * **`RssTopology::ThreeOfOne` (`N = 3, d = 1, 3` excluded singletons, `2` seeds/party):**
//!   - `1`-colluder privacy (same combinatorics as `dark-3pc-core::mpc::pcgcorr`), shared with
//!     multi-host `cosnark_zoda`.
//!
//! Active security primitives included here:
//! * Unanimous RSS opening (`0%` forgery whenever `<= d` parties are corrupt).
//! * `5`-party zero-shares uniformly hiding individual additive shares subject to their sum.
//! * Batched `GF(2^128)` MAC check (`D = 0`) and GF(2) triple product check (`T = 0`).
//! * Constant-round degree-`2` folding check over `F_{Q1^2} = F_{Q1}[X] / (X^2 - 3)` (`|E| > 2^121.99`).

use dsig_field::keccak::TurboShake256;
use dsig_field::rng::XofRng;

use crate::clmul::clmul_u64;
use crate::ext::{BIN_EXT_BYTES, BinExt};
use crate::gf64::GF2_64;

/// Maximum number of excluded subsets supported across all [`RssTopology`] variants (`C(5, 2) = 10`).
pub const MAX_RSS_SETS: usize = 10;

/// Second Hint-MLWE prime `Q1 = 2^61 - 139263 = 0x1fff_ffff_fffd_e001` (`≡ 1 mod 8192`).
pub const Q1: u64 = 0x1fff_ffff_fffd_e001;
/// Smallest quadratic non-residue modulo `Q1` (`3^((Q1 - 1)/2) ≡ -1 mod Q1`).
pub const Q1_QNR: u64 = 3;

/// The `10` excluded pairs of `[0..5]`, matching Lean `FlowZeroLeakRss.exclPair`.
pub const EXCL_PAIRS_5: [(u8, u8); 10] = [
    (0, 1), (0, 2), (0, 3), (0, 4),
    (1, 2), (1, 3), (1, 4),
    (2, 3), (2, 4),
    (3, 4),
];

/// Cyclic reshare target pair `T^*_i = {(i + 3) mod 5, (i + 4) mod 5}` for sender `i`,
/// matching Lean `FlowZeroLeakRss.targetPair`. Held by `{i, (i + 1) mod 5, (i + 2) mod 5}`.
pub const TARGET_PAIR_5: [usize; 5] = [9, 3, 0, 4, 7];

/// Sorted `3` holders `(p0, p1, p2)` of excluded pair `t`, matching Lean `FlowZeroLeakRss.holders3`.
pub const HOLDERS3_5: [(u8, u8, u8); 10] = [
    (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3),
    (0, 3, 4), (0, 2, 4), (0, 2, 3),
    (0, 1, 4), (0, 1, 3),
    (0, 1, 2),
];

/// Excluded singletons for `N = 4, d = 1`.
const TARGET_SET_4: [usize; 4] = [3, 0, 1, 2];
const HOLDERS3_4: [[u8; 3]; 4] = [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]];

/// Excluded singletons for `N = 3, d = 1`.
const TARGET_SET_3: [usize; 3] = [2, 0, 1];
const HOLDERS2_3: [[u8; 2]; 3] = [[1, 2], [0, 2], [0, 1]];

/// Supported honest-majority CNF-RSS topologies (`2d < N`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RssTopology {
    /// `N = 5, d = 2`: `10` excluded pairs, `6` seeds/party, `2`-colluder privacy.
    FiveOfTwo,
    /// `N = 4, d = 1`: `4` excluded singletons, `3` seeds/party, `1`-colluder privacy.
    FourOfOne,
    /// `N = 3, d = 1`: `3` excluded singletons, `2` seeds/party, `1`-colluder privacy.
    ThreeOfOne,
}

impl RssTopology {
    /// Select the strongest honest-majority RSS topology for `num_parties ∈ {3, 4, 5}`.
    pub const fn for_parties(num_parties: usize) -> Option<Self> {
        match num_parties {
            5 => Some(Self::FiveOfTwo),
            4 => Some(Self::FourOfOne),
            3 => Some(Self::ThreeOfOne),
            _ => None,
        }
    }

    #[inline]
    pub const fn num_parties(self) -> usize {
        match self {
            Self::FiveOfTwo => 5,
            Self::FourOfOne => 4,
            Self::ThreeOfOne => 3,
        }
    }

    #[inline]
    pub const fn corruption_bound(self) -> usize {
        match self {
            Self::FiveOfTwo => 2,
            Self::FourOfOne | Self::ThreeOfOne => 1,
        }
    }

    #[inline]
    pub const fn num_sets(self) -> usize {
        match self {
            Self::FiveOfTwo => 10,
            Self::FourOfOne => 4,
            Self::ThreeOfOne => 3,
        }
    }

    #[inline]
    pub const fn seeds_per_party(self) -> usize {
        match self {
            Self::FiveOfTwo => 6,
            Self::FourOfOne => 3,
            Self::ThreeOfOne => 2,
        }
    }

    #[inline]
    pub const fn holds(self, party: usize, set: usize) -> bool {
        match self {
            Self::FiveOfTwo => {
                if party >= 5 || set >= 10 {
                    return false;
                }
                let (a, b) = EXCL_PAIRS_5[set];
                party != a as usize && party != b as usize
            }
            Self::FourOfOne => party < 4 && set < 4 && party != set,
            Self::ThreeOfOne => party < 3 && set < 3 && party != set,
        }
    }

    /// The holders of set `set` in strictly ascending order.
    pub fn holders(self, set: usize) -> &'static [u8] {
        match self {
            Self::FiveOfTwo => {
                const TABLE: [[u8; 3]; 10] = [
                    [2, 3, 4], [1, 3, 4], [1, 2, 4], [1, 2, 3],
                    [0, 3, 4], [0, 2, 4], [0, 2, 3],
                    [0, 1, 4], [0, 1, 3],
                    [0, 1, 2],
                ];
                &TABLE[set]
            }
            Self::FourOfOne => &HOLDERS3_4[set],
            Self::ThreeOfOne => &HOLDERS2_3[set],
        }
    }

    /// Designated reshare target set `T^*_sender` for `sender`.
    #[inline]
    pub const fn target_set(self, sender: usize) -> usize {
        match self {
            Self::FiveOfTwo => TARGET_PAIR_5[sender],
            Self::FourOfOne => TARGET_SET_4[sender],
            Self::ThreeOfOne => TARGET_SET_3[sender],
        }
    }

    /// Peers (excluding `sender`) that receive `sender`'s reshare value for `target_set(sender)`.
    pub fn reshare_recipients(self, sender: usize) -> Vec<usize> {
        let tgt = self.target_set(sender);
        self.holders(tgt)
            .iter()
            .map(|&p| p as usize)
            .filter(|&p| p != sender)
            .collect()
    }

    /// Peers `sender` whose reshare messages `receiver` receives (strictly ascending).
    pub fn reshare_senders_to(self, receiver: usize) -> Vec<usize> {
        (0..self.num_parties())
            .filter(|&s| s != receiver && self.holds(receiver, self.target_set(s)))
            .collect()
    }

    /// Deterministic local multiplication owner `p` holding both `t` and `u`.
    /// Matches Lean `FlowZeroLeakRss.pairOwner` (for `FiveOfTwo`) and `trioOwner` (for `ThreeOfOne`).
    #[inline]
    pub const fn pair_owner(self, t: usize, u: usize) -> usize {
        match self {
            Self::FiveOfTwo => {
                let start = (t + u) % 5;
                let mut k = 0;
                while k < 5 {
                    let p = (start + k) % 5;
                    if self.holds(p, t) && self.holds(p, u) {
                        return p;
                    }
                    k += 1;
                }
                0
            }
            Self::FourOfOne => {
                let start = (t + u) % 4;
                let mut k = 0;
                while k < 4 {
                    let p = (start + k) % 4;
                    if self.holds(p, t) && self.holds(p, u) {
                        return p;
                    }
                    k += 1;
                }
                0
            }
            Self::ThreeOfOne => {
                if t != 0 && u != 0 {
                    0
                } else if t != 1 && u != 1 {
                    1
                } else {
                    2
                }
            }
        }
    }

    /// Local additive owner inside an active clearing `roster` (length `>= d + 1`) for set `t`.
    /// Matches Lean `FlowZeroLeakRss.rosterOwner` when `roster` has length `3`.
    pub fn roster_owner(self, roster: &[u16], t: usize) -> Option<u16> {
        roster.iter().copied().find(|&p| self.holds(usize::from(p), t))
    }

    /// Whether the maximal allowed coalition represented by excluded set `c` sees set `t`.
    #[inline]
    pub const fn coalition_sees(self, c: usize, t: usize) -> bool {
        t != c
    }

    /// List of sets held by `party` in ascending order.
    pub fn held_sets(self, party: usize) -> Vec<usize> {
        (0..self.num_sets()).filter(|&t| self.holds(party, t)).collect()
    }

    /// All `(t, u)` cross-terms owned by `party` in local multiplication.
    pub fn owned_pairs(self, party: usize) -> Vec<(usize, usize)> {
        let m = self.num_sets();
        let mut out = Vec::new();
        for t in 0..m {
            for u in 0..m {
                if self.pair_owner(t, u) == party {
                    out.push((t, u));
                }
            }
        }
        out
    }
}

// ============================================================================
// Domain-Separated Fast XOF PRG (TurboSHAKE256 + AVX2/SIMD batched XofRng)
// ============================================================================

/// Fast domain-separated PRG stream derived from one 256-bit RSS seed.
pub struct RssPrg(XofRng);

impl RssPrg {
    pub fn new(seed: &[u8; 32], domain: &[u8], counter: u64) -> Self {
        let mut derived = [0u8; 32];
        let mut ts = TurboShake256::new(0x1f);
        ts.absorb(b"dsig/rss-pcg/prg/v1")
            .absorb(seed)
            .absorb(&(domain.len() as u32).to_le_bytes())
            .absorb(domain)
            .absorb(&counter.to_le_bytes());
        ts.squeeze(&mut derived);
        Self(XofRng::from_seed(derived))
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.0.next_u64()
    }

    #[inline]
    pub fn next_u128(&mut self) -> u128 {
        let lo = self.next_u64() as u128;
        let hi = self.next_u64() as u128;
        lo | (hi << 64)
    }

    #[inline]
    pub fn next_fq1(&mut self) -> Fq1 {
        const MASK: u64 = (1u64 << 61) - 1;
        loop {
            let v = self.next_u64() & MASK;
            if v < Q1 {
                return Fq1(v);
            }
        }
    }

    pub fn fill_u64s(&mut self, out: &mut [u64]) {
        for w in out.iter_mut() {
            *w = self.next_u64();
        }
    }
}

// ============================================================================
// Commutative Ring Abstraction & Concrete Ring Implementations
// ============================================================================

/// Commutative ring supporting dealerless `(d, N)` RSS local multiplication, resharing, and wire framing.
pub trait RssRing: Copy + Default + PartialEq + Eq + core::fmt::Debug + Send + Sync + 'static {
    const ZERO: Self;
    const ONE: Self;
    const BYTES: usize;

    fn add(self, rhs: Self) -> Self;
    fn sub(self, rhs: Self) -> Self;
    fn neg(self) -> Self {
        Self::ZERO.sub(self)
    }
    fn mul(self, rhs: Self) -> Self;
    fn random(prg: &mut RssPrg) -> Self;
    fn encode_slice(vals: &[Self], out: &mut Vec<u8>);
    fn decode_slice(bytes: &[u8], count: usize) -> Option<Vec<Self>>;
}

/// Element of `GF(2^128) = GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)`, accelerated by `clmul_u64`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Gf128(pub u128);

impl Gf128 {
    /// Hardware-accelerated carryless multiply mod `X^128 + X^7 + X^2 + X + 1`.
    /// Matches `flow_zero_leak::gf128_mul` bit-for-bit.
    #[inline]
    pub fn mul_fast(self, rhs: Self) -> Self {
        let a0 = self.0 as u64;
        let a1 = (self.0 >> 64) as u64;
        let b0 = rhs.0 as u64;
        let b1 = (rhs.0 >> 64) as u64;
        let p00 = clmul_u64(a0, b0);
        let p11 = clmul_u64(a1, b1);
        let pmid = clmul_u64(a0 ^ a1, b0 ^ b1) ^ p00 ^ p11;
        let lo = p00 ^ (pmid << 64);
        let hi = p11 ^ (pmid >> 64);
        // Reduce hi * X^128 mod (X^128 + X^7 + X^2 + X + 1):
        let t0 = hi ^ (hi << 1) ^ (hi << 2) ^ (hi << 7);
        let ov = (hi >> 127) ^ (hi >> 126) ^ (hi >> 121);
        let ov_red = ov ^ (ov << 1) ^ (ov << 2) ^ (ov << 7);
        Self(lo ^ t0 ^ ov_red)
    }
}

impl RssRing for Gf128 {
    const ZERO: Self = Self(0);
    const ONE: Self = Self(1);
    const BYTES: usize = 16;

    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }
    #[inline]
    fn neg(self) -> Self {
        self
    }
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self.mul_fast(rhs)
    }
    #[inline]
    fn random(prg: &mut RssPrg) -> Self {
        Self(prg.next_u128())
    }
    fn encode_slice(vals: &[Self], out: &mut Vec<u8>) {
        out.reserve(vals.len() * 16);
        for v in vals {
            out.extend_from_slice(&v.0.to_le_bytes());
        }
    }
    fn decode_slice(bytes: &[u8], count: usize) -> Option<Vec<Self>> {
        if bytes.len() != count.checked_mul(16)? {
            return None;
        }
        Some(
            bytes
                .chunks_exact(16)
                .map(|c| Self(u128::from_le_bytes(c.try_into().unwrap())))
                .collect(),
        )
    }
}

impl RssRing for GF2_64 {
    const ZERO: Self = GF2_64::ZERO;
    const ONE: Self = GF2_64::ONE;
    const BYTES: usize = 8;

    #[inline]
    fn add(self, rhs: Self) -> Self {
        self ^ rhs
    }
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        self ^ rhs
    }
    #[inline]
    fn neg(self) -> Self {
        self
    }
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self * rhs
    }
    #[inline]
    fn random(prg: &mut RssPrg) -> Self {
        GF2_64(prg.next_u64())
    }
    fn encode_slice(vals: &[Self], out: &mut Vec<u8>) {
        out.reserve(vals.len() * 8);
        for v in vals {
            out.extend_from_slice(&v.0.to_le_bytes());
        }
    }
    fn decode_slice(bytes: &[u8], count: usize) -> Option<Vec<Self>> {
        if bytes.len() != count.checked_mul(8)? {
            return None;
        }
        Some(
            bytes
                .chunks_exact(8)
                .map(|c| GF2_64(u64::from_le_bytes(c.try_into().unwrap())))
                .collect(),
        )
    }
}

impl RssRing for BinExt {
    const ZERO: Self = BinExt::ZERO;
    const ONE: Self = BinExt::ONE;
    const BYTES: usize = BIN_EXT_BYTES;

    #[inline]
    fn add(self, rhs: Self) -> Self {
        self ^ rhs
    }
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        self ^ rhs
    }
    #[inline]
    fn neg(self) -> Self {
        self
    }
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self * rhs
    }
    #[inline]
    fn random(prg: &mut RssPrg) -> Self {
        BinExt([(); 5].map(|_| GF2_64(prg.next_u64())))
    }
    fn encode_slice(vals: &[Self], out: &mut Vec<u8>) {
        out.reserve(vals.len() * BIN_EXT_BYTES);
        for v in vals {
            out.extend_from_slice(&v.to_bytes());
        }
    }
    fn decode_slice(bytes: &[u8], count: usize) -> Option<Vec<Self>> {
        if bytes.len() != count.checked_mul(BIN_EXT_BYTES)? {
            return None;
        }
        Some(
            bytes
                .chunks_exact(BIN_EXT_BYTES)
                .map(|c| BinExt::from_bytes(c.try_into().unwrap()))
                .collect(),
        )
    }
}

/// Prime field `F_{Q1}` (`Q1 = 2^61 - 139263`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Fq1(pub u64);

impl Fq1 {
    #[inline]
    pub const fn new(v: u64) -> Self {
        Self(v % Q1)
    }

    #[inline]
    pub const fn add_c(self, rhs: Self) -> Self {
        let s = self.0 + rhs.0;
        Self(if s >= Q1 { s - Q1 } else { s })
    }

    #[inline]
    pub const fn sub_c(self, rhs: Self) -> Self {
        Self(if self.0 >= rhs.0 { self.0 - rhs.0 } else { self.0 + Q1 - rhs.0 })
    }

    #[inline]
    pub const fn mul_c(self, rhs: Self) -> Self {
        Self((((self.0 as u128) * (rhs.0 as u128)) % (Q1 as u128)) as u64)
    }

    pub const fn pow(self, mut exp: u64) -> Self {
        let mut base = self;
        let mut acc = Self(1);
        while exp > 0 {
            if (exp & 1) == 1 {
                acc = acc.mul_c(base);
            }
            base = base.mul_c(base);
            exp >>= 1;
        }
        acc
    }

    #[inline]
    pub const fn inv(self) -> Option<Self> {
        if self.0 == 0 {
            None
        } else {
            Some(self.pow(Q1 - 2))
        }
    }
}

impl RssRing for Fq1 {
    const ZERO: Self = Self(0);
    const ONE: Self = Self(1);
    const BYTES: usize = 8;

    #[inline]
    fn add(self, rhs: Self) -> Self {
        self.add_c(rhs)
    }
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        self.sub_c(rhs)
    }
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self.mul_c(rhs)
    }
    #[inline]
    fn random(prg: &mut RssPrg) -> Self {
        prg.next_fq1()
    }
    fn encode_slice(vals: &[Self], out: &mut Vec<u8>) {
        out.reserve(vals.len() * 8);
        for v in vals {
            out.extend_from_slice(&v.0.to_le_bytes());
        }
    }
    fn decode_slice(bytes: &[u8], count: usize) -> Option<Vec<Self>> {
        if bytes.len() != count.checked_mul(8)? {
            return None;
        }
        let mut out = Vec::with_capacity(count);
        for c in bytes.chunks_exact(8) {
            let v = u64::from_le_bytes(c.try_into().unwrap());
            if v >= Q1 {
                return None;
            }
            out.push(Self(v));
        }
        Some(out)
    }
}

/// Quadratic extension `F_{Q1^2} = F_{Q1}[X] / (X^2 - 3)` (`|E| = Q1^2 > 2^{121.99}`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Fq1Ext2(pub [Fq1; 2]);

impl Fq1Ext2 {
    #[inline]
    pub const fn from_base(c0: Fq1) -> Self {
        Self([c0, Fq1(0)])
    }

    #[inline]
    pub const fn scale_base(self, s: Fq1) -> Self {
        Self([self.0[0].mul_c(s), self.0[1].mul_c(s)])
    }

    #[inline]
    pub const fn inv(self) -> Option<Self> {
        // (a + bX)^{-1} = (a - bX) / (a^2 - 3 b^2)
        let a2 = self.0[0].mul_c(self.0[0]);
        let b2 = self.0[1].mul_c(self.0[1]);
        let norm = a2.sub_c(b2.mul_c(Fq1(Q1_QNR)));
        let Some(inv_n) = norm.inv() else {
            return None;
        };
        let neg_b = Fq1(0).sub_c(self.0[1]);
        Some(Self([self.0[0].mul_c(inv_n), neg_b.mul_c(inv_n)]))
    }
}

impl RssRing for Fq1Ext2 {
    const ZERO: Self = Self([Fq1(0), Fq1(0)]);
    const ONE: Self = Self([Fq1(1), Fq1(0)]);
    const BYTES: usize = 16;

    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self([self.0[0].add_c(rhs.0[0]), self.0[1].add_c(rhs.0[1])])
    }
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Self([self.0[0].sub_c(rhs.0[0]), self.0[1].sub_c(rhs.0[1])])
    }
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        let a0b0 = self.0[0].mul_c(rhs.0[0]);
        let a1b1 = self.0[1].mul_c(rhs.0[1]);
        let r0 = a0b0.add_c(a1b1.mul_c(Fq1(Q1_QNR)));
        let r1 = self.0[0].mul_c(rhs.0[1]).add_c(self.0[1].mul_c(rhs.0[0]));
        Self([r0, r1])
    }
    #[inline]
    fn random(prg: &mut RssPrg) -> Self {
        Self([prg.next_fq1(), prg.next_fq1()])
    }
    fn encode_slice(vals: &[Self], out: &mut Vec<u8>) {
        out.reserve(vals.len() * 16);
        for v in vals {
            out.extend_from_slice(&v.0[0].0.to_le_bytes());
            out.extend_from_slice(&v.0[1].0.to_le_bytes());
        }
    }
    fn decode_slice(bytes: &[u8], count: usize) -> Option<Vec<Self>> {
        if bytes.len() != count.checked_mul(16)? {
            return None;
        }
        let mut out = Vec::with_capacity(count);
        for c in bytes.chunks_exact(16) {
            let v0 = u64::from_le_bytes(c[..8].try_into().unwrap());
            let v1 = u64::from_le_bytes(c[8..].try_into().unwrap());
            if v0 >= Q1 || v1 >= Q1 {
                return None;
            }
            out.push(Self([Fq1(v0), Fq1(v1)]));
        }
        Some(out)
    }
}

// ============================================================================
// Ring-Generic `(d, N)` RSS Vectors (`RssVec<R>`)
// ============================================================================

/// One party's view of a length-`len` vector shared in `(d, N)` CNF-RSS over ring `R`.
/// `parts[t]` is `Some(vec)` iff `topo.holds(party, t)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RssVec<R: RssRing> {
    pub topo: RssTopology,
    pub party: usize,
    pub len: usize,
    pub parts: Vec<Option<Vec<R>>>,
}

impl<R: RssRing> RssVec<R> {
    pub fn zeros(topo: RssTopology, party: usize, len: usize) -> Self {
        let parts = (0..topo.num_sets())
            .map(|t| topo.holds(party, t).then(|| vec![R::ZERO; len]))
            .collect();
        Self { topo, party, len, parts }
    }

    /// Expand a fresh uniform degree-`1` RSS vector from this party's held seeds (0 bytes).
    pub fn from_seeds(
        topo: RssTopology,
        party: usize,
        seeds: &[Option<[u8; 32]>],
        domain: &[u8],
        counter: u64,
        len: usize,
    ) -> Self {
        assert_eq!(seeds.len(), topo.num_sets());
        let mut parts = Vec::with_capacity(topo.num_sets());
        for (t, seed_opt) in seeds.iter().enumerate() {
            if topo.holds(party, t) {
                let seed = seed_opt.expect("party must hold seed for held set");
                let mut prg = RssPrg::new(&seed, domain, counter);
                let v: Vec<R> = (0..len).map(|_| R::random(&mut prg)).collect();
                parts.push(Some(v));
            } else {
                parts.push(None);
            }
        }
        Self { topo, party, len, parts }
    }

    /// Embed a public constant vector `c` into `(d, N)` RSS on canonical set `0` (0 bytes).
    pub fn from_public(topo: RssTopology, party: usize, c: &[R]) -> Self {
        let mut out = Self::zeros(topo, party, c.len());
        if let Some(p0) = out.parts[0].as_mut() {
            p0.copy_from_slice(c);
        }
        out
    }

    pub fn add(&self, rhs: &Self) -> Self {
        assert_eq!((self.topo, self.party, self.len), (rhs.topo, rhs.party, rhs.len));
        let parts = self
            .parts
            .iter()
            .zip(&rhs.parts)
            .map(|(a, b)| match (a, b) {
                (Some(va), Some(vb)) => Some(va.iter().zip(vb).map(|(&x, &y)| x.add(y)).collect()),
                (None, None) => None,
                _ => unreachable!("topology mismatch"),
            })
            .collect();
        Self { topo: self.topo, party: self.party, len: self.len, parts }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        assert_eq!((self.topo, self.party, self.len), (rhs.topo, rhs.party, rhs.len));
        let parts = self
            .parts
            .iter()
            .zip(&rhs.parts)
            .map(|(a, b)| match (a, b) {
                (Some(va), Some(vb)) => Some(va.iter().zip(vb).map(|(&x, &y)| x.sub(y)).collect()),
                (None, None) => None,
                _ => unreachable!("topology mismatch"),
            })
            .collect();
        Self { topo: self.topo, party: self.party, len: self.len, parts }
    }

    pub fn scale_public(&self, c: R) -> Self {
        let parts = self
            .parts
            .iter()
            .map(|p| p.as_ref().map(|v| v.iter().map(|&x| x.mul(c)).collect()))
            .collect();
        Self { topo: self.topo, party: self.party, len: self.len, parts }
    }

    /// Elementwise local degree-`2` multiplication producing this party's additive share (0 bytes).
    /// Matches Lean `FlowZeroLeakRss.localMulShare` and `trioLocalMulShare`.
    pub fn local_mul(&self, rhs: &Self) -> Vec<R> {
        assert_eq!((self.topo, self.party, self.len), (rhs.topo, rhs.party, rhs.len));
        let mut acc = vec![R::ZERO; self.len];
        for (t, u) in self.topo.owned_pairs(self.party) {
            let xt = self.parts[t].as_ref().expect("owner holds t");
            let yu = rhs.parts[u].as_ref().expect("owner holds u");
            for i in 0..self.len {
                acc[i] = acc[i].add(xt[i].mul(yu[i]));
            }
        }
        acc
    }

    /// Multiply a single `(d, N)` RSS scalar (`len == 1`) by every entry of `self` locally (0 bytes).
    pub fn local_mul_scalar(&self, scalar: &Self) -> Vec<R> {
        assert_eq!((self.topo, self.party, scalar.len), (scalar.topo, scalar.party, 1));
        let mut acc = vec![R::ZERO; self.len];
        for (t, u) in self.topo.owned_pairs(self.party) {
            let st = scalar.parts[t].as_ref().expect("owner holds t")[0];
            let yu = self.parts[u].as_ref().expect("owner holds u");
            for i in 0..self.len {
                acc[i] = acc[i].add(st.mul(yu[i]));
            }
        }
        acc
    }

    /// Local inner product `sum_i self[i] * rhs[i]` returning this party's additive scalar share (0 bytes).
    pub fn local_inner_product(&self, rhs: &Self) -> R {
        assert_eq!((self.topo, self.party, self.len), (rhs.topo, rhs.party, rhs.len));
        let mut acc = R::ZERO;
        for (t, u) in self.topo.owned_pairs(self.party) {
            let xt = self.parts[t].as_ref().expect("owner holds t");
            let yu = rhs.parts[u].as_ref().expect("owner holds u");
            for i in 0..self.len {
                acc = acc.add(xt[i].mul(yu[i]));
            }
        }
        acc
    }

    /// Local `0`-byte conversion of this degree-`1` RSS vector to additive shares for `roster`.
    /// Matches Lean `FlowZeroLeakRss.rssToTrioShare`.
    pub fn to_roster_additive(&self, roster: &[u16]) -> Vec<R> {
        let mut out = vec![R::ZERO; self.len];
        let me = self.party as u16;
        for t in 0..self.topo.num_sets() {
            if self.topo.roster_owner(roster, t) == Some(me) {
                let vt = self.parts[t].as_ref().expect("roster owner holds t");
                for i in 0..self.len {
                    out[i] = out[i].add(vt[i]);
                }
            }
        }
        out
    }

    /// Prepare this party's `1`-round resharing of additive vector `additive`:
    /// returns `(wire_msg, own_target_val)` where `wire_msg` is sent ONLY to
    /// `topo.reshare_recipients(party)`.
    /// Matches Lean `FlowZeroLeakRss.reshareTerm`.
    pub fn reshare_prepare(
        topo: RssTopology,
        party: usize,
        additive: &[R],
        seeds: &[Option<[u8; 32]>],
        domain: &[u8],
        counter: u64,
    ) -> Vec<R> {
        let target = topo.target_set(party);
        let mut msg = additive.to_vec();
        for t in 0..topo.num_sets() {
            if t == target || !topo.holds(party, t) {
                continue;
            }
            let seed = seeds[t].expect("party holds seed t");
            let mut prg = RssPrg::new(&seed, domain, counter ^ ((party as u64) << 56));
            for slot in &mut msg {
                *slot = slot.sub(R::random(&mut prg));
            }
        }
        msg
    }

    /// Combine this party's own reshared message `own_msg` with peer reshared messages `received`
    /// (`(sender, msg)` for every `sender ∈ topo.reshare_senders_to(party)`) and the seed-derived
    /// pads to obtain the exact degree-`1` `(d, N)` RSS vector `z_T = sum_p s^{(p)}_T`.
    pub fn reshare_combine(
        topo: RssTopology,
        party: usize,
        len: usize,
        own_msg: &[R],
        received: &[(usize, &[R])],
        seeds: &[Option<[u8; 32]>],
        domain: &[u8],
        counter: u64,
    ) -> Self {
        assert_eq!(own_msg.len(), len);
        let mut out = Self::zeros(topo, party, len);
        // 1. Own target_set(party) receives own_msg
        {
            let dst = out.parts[topo.target_set(party)].as_mut().expect("sender holds own target");
            for i in 0..len {
                dst[i] = dst[i].add(own_msg[i]);
            }
        }
        // 2. Peer reshare messages land in target_set(sender)
        for &(sender, msg) in received {
            assert_eq!(msg.len(), len);
            let tgt = topo.target_set(sender);
            let dst = out.parts[tgt].as_mut().expect("receiver holds sender's target");
            for i in 0..len {
                dst[i] = dst[i].add(msg[i]);
            }
        }
        // 3. Seed-derived pads from every sender `s` whose pad set `t` is held by both `s` and `party`
        for s in 0..topo.num_parties() {
            let s_tgt = topo.target_set(s);
            for t in 0..topo.num_sets() {
                if t == s_tgt || !topo.holds(s, t) || !topo.holds(party, t) {
                    continue;
                }
                let seed = seeds[t].expect("party holds seed t");
                let mut prg = RssPrg::new(&seed, domain, counter ^ ((s as u64) << 56));
                let dst = out.parts[t].as_mut().unwrap();
                for slot in dst.iter_mut() {
                    *slot = slot.add(R::random(&mut prg));
                }
            }
        }
        out
    }

    /// Unanimous RSS opening across all `N` parties (`0%` forgery whenever `<= d` parties cheat).
    /// Returns `Err(set_idx)` identifying the first excluded set whose holders disagreed.
    /// Matches Lean `FlowZeroLeakRss.unanimous_open_catches_any_shift`.
    pub fn open_unanimous(views: &[&Self]) -> Result<Vec<R>, usize> {
        assert!(!views.is_empty());
        let topo = views[0].topo;
        let len = views[0].len;
        assert_eq!(views.len(), topo.num_parties());
        let mut sum = vec![R::ZERO; len];
        for t in 0..topo.num_sets() {
            let holders = topo.holders(t);
            let first = views[holders[0] as usize].parts[t]
                .as_ref()
                .expect("holder has set t");
            for &h in &holders[1..] {
                let other = views[h as usize].parts[t]
                    .as_ref()
                    .expect("holder has set t");
                if other != first {
                    return Err(t);
                }
            }
            for i in 0..len {
                sum[i] = sum[i].add(first[i]);
            }
        }
        Ok(sum)
    }
}

/// Zero-share of length `len` summing to `0` across all `N` parties, uniformly masking honest
/// parties' additive shares against any `<= d` colluders.
/// Matches Lean `FlowZeroLeakRss.zeroShare5` (for `N = 5`) and pair-difference zero-shares (`N = 3, 4`).
pub fn zero_share_vec<R: RssRing>(
    topo: RssTopology,
    party: usize,
    seeds: &[Option<[u8; 32]>],
    domain: &[u8],
    counter: u64,
    len: usize,
) -> Vec<R> {
    let mut out = vec![R::ZERO; len];
    for t in 0..topo.num_sets() {
        if !topo.holds(party, t) {
            continue;
        }
        let holders = topo.holders(t);
        let seed = seeds[t].expect("holder has seed t");
        let mut prg = RssPrg::new(&seed, domain, counter);
        match holders.len() {
            3 => {
                // (p0, p1, p2): +w0 to p0, +w1 to p1, -(w0 + w1) to p2
                let (p0, p1, p2) = (holders[0] as usize, holders[1] as usize, holders[2] as usize);
                for slot in &mut out {
                    let w0 = R::random(&mut prg);
                    let w1 = R::random(&mut prg);
                    if party == p0 {
                        *slot = slot.add(w0);
                    } else if party == p1 {
                        *slot = slot.add(w1);
                    } else if party == p2 {
                        *slot = slot.sub(w0.add(w1));
                    }
                }
            }
            2 => {
                // (p0, p1): +w0 to p0, -w0 to p1
                let (p0, p1) = (holders[0] as usize, holders[1] as usize);
                for slot in &mut out {
                    let w0 = R::random(&mut prg);
                    if party == p0 {
                        *slot = slot.add(w0);
                    } else if party == p1 {
                        *slot = slot.sub(w0);
                    }
                }
            }
            _ => unreachable!(),
        }
    }
    out
}

// ============================================================================
// Vectorized Bit-Packed GF(2) RSS Engine (64 bits per u64)
// ============================================================================

/// Bit-packed vector of `n_bits` GF(2) bits shared in `(d, N)` RSS (`64` bits per `u64` word).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitRssVec {
    pub topo: RssTopology,
    pub party: usize,
    pub n_bits: usize,
    pub parts: Vec<Option<Vec<u64>>>,
}

#[inline]
fn tail_mask(n_bits: usize) -> u64 {
    let rem = n_bits & 63;
    if rem == 0 { u64::MAX } else { (1u64 << rem) - 1 }
}

impl BitRssVec {
    #[inline]
    pub fn n_words(n_bits: usize) -> usize {
        n_bits.div_ceil(64)
    }

    pub fn zeros(topo: RssTopology, party: usize, n_bits: usize) -> Self {
        let nw = Self::n_words(n_bits);
        let parts = (0..topo.num_sets())
            .map(|t| topo.holds(party, t).then(|| vec![0u64; nw]))
            .collect();
        Self { topo, party, n_bits, parts }
    }

    pub fn from_seeds(
        topo: RssTopology,
        party: usize,
        seeds: &[Option<[u8; 32]>],
        domain: &[u8],
        counter: u64,
        n_bits: usize,
    ) -> Self {
        let nw = Self::n_words(n_bits);
        let mask = tail_mask(n_bits);
        let mut parts = Vec::with_capacity(topo.num_sets());
        for (t, seed_opt) in seeds.iter().enumerate() {
            if topo.holds(party, t) {
                let seed = seed_opt.expect("party holds seed t");
                let mut prg = RssPrg::new(&seed, domain, counter);
                let mut v = vec![0u64; nw];
                prg.fill_u64s(&mut v);
                if let Some(last) = v.last_mut() {
                    *last &= mask;
                }
                parts.push(Some(v));
            } else {
                parts.push(None);
            }
        }
        Self { topo, party, n_bits, parts }
    }

    pub fn xor(&self, rhs: &Self) -> Self {
        assert_eq!((self.topo, self.party, self.n_bits), (rhs.topo, rhs.party, rhs.n_bits));
        let parts = self
            .parts
            .iter()
            .zip(&rhs.parts)
            .map(|(a, b)| match (a, b) {
                (Some(va), Some(vb)) => Some(va.iter().zip(vb).map(|(&x, &y)| x ^ y).collect()),
                (None, None) => None,
                _ => unreachable!(),
            })
            .collect();
        Self { topo: self.topo, party: self.party, n_bits: self.n_bits, parts }
    }

    pub fn xor_public(&self, pub_words: &[u64]) -> Self {
        let mut out = self.clone();
        if let Some(p0) = out.parts[0].as_mut() {
            for (a, &b) in p0.iter_mut().zip(pub_words) {
                *a ^= b;
            }
            if let Some(last) = p0.last_mut() {
                *last &= tail_mask(self.n_bits);
            }
        }
        out
    }

    /// Vectorized local GF(2) AND across 64 bits per cycle (0 bytes).
    pub fn local_and(&self, rhs: &Self) -> Vec<u64> {
        assert_eq!((self.topo, self.party, self.n_bits), (rhs.topo, rhs.party, rhs.n_bits));
        let nw = Self::n_words(self.n_bits);
        let mut acc = vec![0u64; nw];
        for (t, u) in self.topo.owned_pairs(self.party) {
            let xt = self.parts[t].as_ref().unwrap();
            let yu = rhs.parts[u].as_ref().unwrap();
            for i in 0..nw {
                acc[i] ^= xt[i] & yu[i];
            }
        }
        if let Some(last) = acc.last_mut() {
            *last &= tail_mask(self.n_bits);
        }
        acc
    }

    /// Local degree-`2` `GF(2^128)` SPDZ MAC share `m_k = Δ · bit_k` (branchless mask-XOR, 0 bytes).
    pub fn local_gf128_mac(&self, delta: &RssVec<Gf128>) -> Vec<Gf128> {
        assert_eq!((self.topo, self.party, delta.len), (delta.topo, delta.party, 1));
        let mut acc = vec![0u128; self.n_bits];
        for (t, u) in self.topo.owned_pairs(self.party) {
            let dt = delta.parts[t].as_ref().unwrap()[0].0;
            let bu = self.parts[u].as_ref().unwrap();
            for (w_idx, &word) in bu.iter().enumerate() {
                let base = w_idx * 64;
                let lim = (self.n_bits - base).min(64);
                let mut w = word;
                for k in 0..lim {
                    let mask = 0u128.wrapping_sub((w & 1) as u128);
                    acc[base + k] ^= dt & mask;
                    w >>= 1;
                }
            }
        }
        acc.into_iter().map(Gf128).collect()
    }

    /// Reshare additive bit-packed words into `(d, N)` RSS (`1` word vector sent to `reshare_recipients`).
    pub fn reshare_prepare(
        topo: RssTopology,
        party: usize,
        n_bits: usize,
        additive: &[u64],
        seeds: &[Option<[u8; 32]>],
        domain: &[u8],
        counter: u64,
    ) -> Vec<u64> {
        let nw = Self::n_words(n_bits);
        assert_eq!(additive.len(), nw);
        let mask = tail_mask(n_bits);
        let target = topo.target_set(party);
        let mut msg = additive.to_vec();
        let mut pad = vec![0u64; nw];
        for t in 0..topo.num_sets() {
            if t == target || !topo.holds(party, t) {
                continue;
            }
            let seed = seeds[t].expect("party holds seed t");
            let mut prg = RssPrg::new(&seed, domain, counter ^ ((party as u64) << 56));
            prg.fill_u64s(&mut pad);
            for i in 0..nw {
                msg[i] ^= pad[i];
            }
        }
        if let Some(last) = msg.last_mut() {
            *last &= mask;
        }
        msg
    }

    pub fn reshare_combine(
        topo: RssTopology,
        party: usize,
        n_bits: usize,
        own_msg: &[u64],
        received: &[(usize, &[u64])],
        seeds: &[Option<[u8; 32]>],
        domain: &[u8],
        counter: u64,
    ) -> Self {
        let nw = Self::n_words(n_bits);
        let mask = tail_mask(n_bits);
        let mut out = Self::zeros(topo, party, n_bits);
        {
            let dst = out.parts[topo.target_set(party)].as_mut().unwrap();
            for i in 0..nw {
                dst[i] ^= own_msg[i];
            }
        }
        for &(sender, msg) in received {
            let dst = out.parts[topo.target_set(sender)].as_mut().unwrap();
            for i in 0..nw {
                dst[i] ^= msg[i];
            }
        }
        let mut pad = vec![0u64; nw];
        for s in 0..topo.num_parties() {
            let s_tgt = topo.target_set(s);
            for t in 0..topo.num_sets() {
                if t == s_tgt || !topo.holds(s, t) || !topo.holds(party, t) {
                    continue;
                }
                let seed = seeds[t].expect("party holds seed t");
                let mut prg = RssPrg::new(&seed, domain, counter ^ ((s as u64) << 56));
                prg.fill_u64s(&mut pad);
                let dst = out.parts[t].as_mut().unwrap();
                for i in 0..nw {
                    dst[i] ^= pad[i];
                }
            }
        }
        for part in out.parts.iter_mut().flatten() {
            if let Some(last) = part.last_mut() {
                *last &= mask;
            }
        }
        out
    }

    /// Local `0`-byte conversion of bit-packed RSS to additive bits for `roster`.
    pub fn to_roster_additive(&self, roster: &[u16]) -> Vec<u64> {
        let nw = Self::n_words(self.n_bits);
        let mut out = vec![0u64; nw];
        let me = self.party as u16;
        for t in 0..self.topo.num_sets() {
            if self.topo.roster_owner(roster, t) == Some(me) {
                let vt = self.parts[t].as_ref().unwrap();
                for i in 0..nw {
                    out[i] ^= vt[i];
                }
            }
        }
        if let Some(last) = out.last_mut() {
            *last &= tail_mask(self.n_bits);
        }
        out
    }

    #[inline]
    pub fn get_bit(words: &[u64], idx: usize) -> bool {
        ((words[idx >> 6] >> (idx & 63)) & 1) == 1
    }

    /// Pack words to exact `n_bits.div_ceil(8)` bytes.
    pub fn encode_words(words: &[u64], n_bits: usize, out: &mut Vec<u8>) {
        let n_bytes = n_bits.div_ceil(8);
        let start = out.len();
        out.resize(start + n_bytes, 0);
        for (i, &w) in words.iter().enumerate() {
            let le = w.to_le_bytes();
            let dst_off = start + i * 8;
            let take = 8.min(start + n_bytes - dst_off);
            out[dst_off..dst_off + take].copy_from_slice(&le[..take]);
        }
    }

    pub fn decode_words(bytes: &[u8], n_bits: usize) -> Option<Vec<u64>> {
        let n_bytes = n_bits.div_ceil(8);
        if bytes.len() != n_bytes {
            return None;
        }
        let nw = Self::n_words(n_bits);
        let mut words = vec![0u64; nw];
        for (i, w) in words.iter_mut().enumerate() {
            let mut le = [0u8; 8];
            let src_off = i * 8;
            let take = 8.min(n_bytes - src_off);
            le[..take].copy_from_slice(&bytes[src_off..src_off + take]);
            *w = u64::from_le_bytes(le);
        }
        if let Some(last) = words.last_mut() {
            if (*last & !tail_mask(n_bits)) != 0 {
                return None;
            }
        }
        Some(words)
    }

    /// Unanimous opening of a bit-packed RSS vector (`0%` forgery).
    pub fn open_unanimous(views: &[&Self]) -> Result<Vec<u64>, usize> {
        let topo = views[0].topo;
        let nw = Self::n_words(views[0].n_bits);
        let mut sum = vec![0u64; nw];
        for t in 0..topo.num_sets() {
            let holders = topo.holders(t);
            let first = views[holders[0] as usize].parts[t].as_ref().unwrap();
            for &h in &holders[1..] {
                if views[h as usize].parts[t].as_ref().unwrap() != first {
                    return Err(t);
                }
            }
            for i in 0..nw {
                sum[i] ^= first[i];
            }
        }
        Ok(sum)
    }
}

// ============================================================================
// Active Verification: Batched GF(2^128) MAC + Product Checks & F_{Q1^2} Folding
// ============================================================================

/// Compute this party's `(V_rss, M_V_rss)` for the batched `GF(2^128)` MAC check:
/// `V = R + sum_{k} chi^{k+1} * bit_k`, `M_V = M_R + sum_{k} chi^{k+1} * mac_k`.
pub fn gf128_mac_check_fold(
    r_mask: &RssVec<Gf128>,
    mr_mask: &RssVec<Gf128>,
    bits: &BitRssVec,
    macs: &RssVec<Gf128>,
    chi: Gf128,
) -> (RssVec<Gf128>, RssVec<Gf128>) {
    let topo = bits.topo;
    let party = bits.party;
    assert_eq!(bits.n_bits, macs.len);
    let mut v_out = r_mask.clone();
    let mut mv_out = mr_mask.clone();
    let mut chi_pows = Vec::with_capacity(bits.n_bits);
    let mut cur = chi;
    for _ in 0..bits.n_bits {
        chi_pows.push(cur);
        cur = cur.mul(chi);
    }
    for t in 0..topo.num_sets() {
        if !topo.holds(party, t) {
            continue;
        }
        let bt = bits.parts[t].as_ref().unwrap();
        let mt = macs.parts[t].as_ref().unwrap();
        let mut v_acc = v_out.parts[t].as_ref().unwrap()[0].0;
        let mut mv_acc = mv_out.parts[t].as_ref().unwrap()[0];
        for (k, &cp) in chi_pows.iter().enumerate() {
            let bit = ((bt[k >> 6] >> (k & 63)) & 1) as u128;
            v_acc ^= cp.0 & 0u128.wrapping_sub(bit);
            mv_acc = mv_acc.add(mt[k].mul(cp));
        }
        v_out.parts[t].as_mut().unwrap()[0] = Gf128(v_acc);
        mv_out.parts[t].as_mut().unwrap()[0] = mv_acc;
    }
    (v_out, mv_out)
}

/// Compute this party's additive share of the batched GF(2) triple product check:
/// `T = sum_k chi^k * (m_{c,k} ^ m_{a,k} * b_k) ^ zero_share`.
/// Matches Lean `FlowZeroLeakRss.batched_product_check_sound`.
pub fn gf128_triple_product_check_share(
    b_bits: &BitRssVec,
    ma: &RssVec<Gf128>,
    mc: &RssVec<Gf128>,
    chi: Gf128,
    zero_share: Gf128,
) -> Gf128 {
    let topo = b_bits.topo;
    let party = b_bits.party;
    let n = b_bits.n_bits;
    assert_eq!((ma.len, mc.len), (n, n));
    let mut chi_pows = Vec::with_capacity(n);
    let mut cur = Gf128::ONE;
    for _ in 0..n {
        chi_pows.push(cur);
        cur = cur.mul(chi);
    }
    // 1. Linear term: sum_k chi^k * m_{c, k} (converted locally via canonical party owner on set t)
    let mut acc = zero_share;
    for t in 0..topo.num_sets() {
        if topo.holders(t)[0] as usize == party {
            let mct = mc.parts[t].as_ref().unwrap();
            for k in 0..n {
                acc = acc.add(mct[k].mul(chi_pows[k]));
            }
        }
    }
    // 2. Bilinear term: sum_k chi^k * (m_{a, k} * b_k) across owned (t, u) pairs
    for (t, u) in topo.owned_pairs(party) {
        let mat = ma.parts[t].as_ref().unwrap();
        let bu = b_bits.parts[u].as_ref().unwrap();
        for k in 0..n {
            let bit = ((bu[k >> 6] >> (k & 63)) & 1) as u128;
            if bit != 0 {
                acc = acc.add(mat[k].mul(chi_pows[k]));
            }
        }
    }
    acc
}

/// Precomputed base-field barycentric weights `w_i = prod_{j != i} (i - j)^{-1}` in `F_{Q1}`.
pub fn fq1_barycentric_weights(n: usize) -> Vec<Fq1> {
    if n == 0 {
        return Vec::new();
    }
    let mut fact = vec![Fq1::ONE; n];
    for i in 1..n {
        fact[i] = fact[i - 1].mul_c(Fq1(i as u64));
    }
    let mut inv_fact = vec![Fq1::ONE; n];
    inv_fact[n - 1] = fact[n - 1].inv().expect("n < Q1");
    for i in (1..n).rev() {
        inv_fact[i - 1] = inv_fact[i].mul_c(Fq1(i as u64));
    }
    (0..n)
        .map(|i| {
            let mag = inv_fact[i].mul_c(inv_fact[n - 1 - i]);
            if (n - 1 - i) % 2 == 1 { Fq1(0).sub_c(mag) } else { mag }
        })
        .collect()
}

/// Lagrange extrapolation matrix `W[k - r][i] = L^{(r)}_i(k) ∈ F_{Q1}` for `k ∈ r..2r-1, i ∈ 0..r`.
pub fn fq1_extrap_matrix(r: usize) -> Vec<Vec<Fq1>> {
    if r <= 1 {
        return Vec::new();
    }
    let w = fq1_barycentric_weights(r);
    (r..2 * r - 1)
        .map(|k| {
            let mut ell = Fq1::ONE;
            for s in 0..r {
                ell = ell.mul_c(Fq1((k - s) as u64));
            }
            (0..r)
                .map(|i| {
                    let denom_inv = Fq1((k - i) as u64).inv().unwrap();
                    ell.mul_c(w[i]).mul_c(denom_inv)
                })
                .collect()
        })
        .collect()
}

/// Lagrange basis `[L^{(n)}_0(tau), ..., L^{(n)}_{n-1}(tau)]` in `F_{Q1^2}`.
pub fn fq1ext2_lagrange_at(n: usize, tau: Fq1Ext2) -> Vec<Fq1Ext2> {
    if n == 0 {
        return Vec::new();
    }
    if n == 1 {
        return vec![Fq1Ext2::ONE];
    }
    if tau.0[1].0 == 0 && (tau.0[0].0 as usize) < n {
        let mut out = vec![Fq1Ext2::ZERO; n];
        out[tau.0[0].0 as usize] = Fq1Ext2::ONE;
        return out;
    }
    let w = fq1_barycentric_weights(n);
    let diffs: Vec<Fq1Ext2> = (0..n).map(|i| tau.sub(Fq1Ext2::from_base(Fq1(i as u64)))).collect();
    let mut pref = Vec::with_capacity(n);
    let mut acc = Fq1Ext2::ONE;
    for &d in &diffs {
        acc = acc.mul(d);
        pref.push(acc);
    }
    let ell = acc;
    let mut inv_acc = ell.inv().expect("tau outside domain");
    let mut inv_diffs = vec![Fq1Ext2::ZERO; n];
    for i in (1..n).rev() {
        inv_diffs[i] = inv_acc.mul(pref[i - 1]);
        inv_acc = inv_acc.mul(diffs[i]);
    }
    inv_diffs[0] = inv_acc;
    (0..n).map(|i| ell.mul(inv_diffs[i]).scale_base(w[i])).collect()
}

/// One folding round of the `BBC+19` degree-`2` inner-product check over `F_{Q1^2}`:
/// given RSS vectors `u_vec`, `v_vec` of length `m` (padded to `b * r`), computes this party's
/// local additive shares of the `2r - 2` evaluations `h(0..r-2)` and `h(r..2r-2)` (omitting `h(r-1)`).
pub fn fq1ext2_fold_eval_h(
    u_vec: &RssVec<Fq1Ext2>,
    v_vec: &RssVec<Fq1Ext2>,
    r: usize,
) -> Vec<Fq1Ext2> {
    assert!(r >= 2);
    let topo = u_vec.topo;
    let party = u_vec.party;
    let m = u_vec.len;
    assert_eq!(m, v_vec.len);
    let b = m.div_ceil(r);
    let extrap = fq1_extrap_matrix(r);
    let num_pts = 2 * r - 2; // 0..r-1 (r-1 pts) and r..2r-1 (r-1 pts)
    let mut h_add = vec![Fq1Ext2::ZERO; num_pts];

    // Precompute extrapolated evaluations for every held set t of u and v.
    let owned = topo.owned_pairs(party);
    let mut u_ext: Vec<Option<Vec<Fq1Ext2>>> = vec![None; topo.num_sets()];
    let mut v_ext: Vec<Option<Vec<Fq1Ext2>>> = vec![None; topo.num_sets()];
    for t in 0..topo.num_sets() {
        if !topo.holds(party, t) {
            continue;
        }
        let ut = u_vec.parts[t].as_ref().unwrap();
        let vt = v_vec.parts[t].as_ref().unwrap();
        let mut ue = vec![Fq1Ext2::ZERO; b * (r - 1)];
        let mut ve = vec![Fq1Ext2::ZERO; b * (r - 1)];
        for blk in 0..b {
            let base = blk * r;
            for k in 0..(r - 1) {
                let row = &extrap[k];
                let mut su = Fq1Ext2::ZERO;
                let mut sv = Fq1Ext2::ZERO;
                for i in 0..r {
                    let idx = base + i;
                    if idx < m {
                        su = su.add(ut[idx].scale_base(row[i]));
                        sv = sv.add(vt[idx].scale_base(row[i]));
                    }
                }
                ue[blk * (r - 1) + k] = su;
                ve[blk * (r - 1) + k] = sv;
            }
        }
        u_ext[t] = Some(ue);
        v_ext[t] = Some(ve);
    }

    for (t, u) in owned {
        let ut = u_vec.parts[t].as_ref().unwrap();
        let vu = v_vec.parts[u].as_ref().unwrap();
        let uet = u_ext[t].as_ref().unwrap();
        let veu = v_ext[u].as_ref().unwrap();
        for blk in 0..b {
            let base = blk * r;
            for j in 0..(r - 1) {
                let idx = base + j;
                if idx < m {
                    h_add[j] = h_add[j].add(ut[idx].mul(vu[idx]));
                }
            }
            let ebase = blk * (r - 1);
            for k in 0..(r - 1) {
                h_add[(r - 1) + k] = h_add[(r - 1) + k].add(uet[ebase + k].mul(veu[ebase + k]));
            }
        }
    }
    h_add
}

/// Fold `u_vec`, `v_vec`, and claim `claim_rss` (`len == 1`) at public challenge `tau ∈ F_{Q1^2}`
/// using reshared `h_rss` (`len == 2r - 2`, holding `h(0..r-2)` then `h(r..2r-2)`).
pub fn fq1ext2_fold_apply(
    u_vec: &RssVec<Fq1Ext2>,
    v_vec: &RssVec<Fq1Ext2>,
    claim_rss: &RssVec<Fq1Ext2>,
    h_rss: &RssVec<Fq1Ext2>,
    r: usize,
    tau: Fq1Ext2,
) -> (RssVec<Fq1Ext2>, RssVec<Fq1Ext2>, RssVec<Fq1Ext2>) {
    let topo = u_vec.topo;
    let party = u_vec.party;
    let m = u_vec.len;
    let b = m.div_ceil(r);
    let lag_r = fq1ext2_lagrange_at(r, tau);
    let lag_2r1 = fq1ext2_lagrange_at(2 * r - 1, tau);

    let mut u_next = RssVec::<Fq1Ext2>::zeros(topo, party, b);
    let mut v_next = RssVec::<Fq1Ext2>::zeros(topo, party, b);
    let mut c_next = RssVec::<Fq1Ext2>::zeros(topo, party, 1);

    for t in 0..topo.num_sets() {
        if !topo.holds(party, t) {
            continue;
        }
        let ut = u_vec.parts[t].as_ref().unwrap();
        let vt = v_vec.parts[t].as_ref().unwrap();
        let un = u_next.parts[t].as_mut().unwrap();
        let vn = v_next.parts[t].as_mut().unwrap();
        for blk in 0..b {
            let base = blk * r;
            let mut su = Fq1Ext2::ZERO;
            let mut sv = Fq1Ext2::ZERO;
            for i in 0..r {
                let idx = base + i;
                if idx < m {
                    su = su.add(ut[idx].mul(lag_r[i]));
                    sv = sv.add(vt[idx].mul(lag_r[i]));
                }
            }
            un[blk] = su;
            vn[blk] = sv;
        }
        // Reconstruct implicit h(r - 1) = claim - sum_{j=0..r-2} h(j), then evaluate h(tau)
        let ht = h_rss.parts[t].as_ref().unwrap();
        let ct = claim_rss.parts[t].as_ref().unwrap()[0];
        let mut sum_lo = Fq1Ext2::ZERO;
        let mut eval = Fq1Ext2::ZERO;
        for j in 0..(r - 1) {
            sum_lo = sum_lo.add(ht[j]);
            eval = eval.add(ht[j].mul(lag_2r1[j]));
        }
        let h_last = ct.sub(sum_lo);
        eval = eval.add(h_last.mul(lag_2r1[r - 1]));
        for k in 0..(r - 1) {
            eval = eval.add(ht[(r - 1) + k].mul(lag_2r1[r + k]));
        }
        c_next.parts[t].as_mut().unwrap()[0] = eval;
    }
    (u_next, v_next, c_next)
}

// ============================================================================
// Collaborative Keccak-f[1600] Over `(d, N)` Bit-Packed RSS Shares
// ============================================================================

/// One party's state for `batch_size` parallel collaborative `Keccak-f[1600]` permutations
/// (`25` lanes × `batch_size` `u64` words = `1,600 * batch_size` bits in `(d, N)` RSS).
/// Each round executes `θ, ρ, π` locally (0 bytes), emits `1,600 * batch_size` AND-gate reshare bits
/// for `χ` (`(!a[x+1,y]) & a[x+2,y]`), and finishes `χ, ι` locally.
pub struct RssKeccakState {
    pub topo: RssTopology,
    pub party: usize,
    pub batch_size: usize,
    /// `lanes[lane]` is a `BitRssVec` of `64 * batch_size` bits (`batch_size` `u64`s).
    pub lanes: [BitRssVec; 25],
    pub round: usize,
}

impl RssKeccakState {
    pub fn new(topo: RssTopology, party: usize, batch_size: usize, lanes: [BitRssVec; 25]) -> Self {
        for l in &lanes {
            assert_eq!((l.topo, l.party, l.n_bits), (topo, party, batch_size * 64));
        }
        Self { topo, party, batch_size, lanes, round: 0 }
    }

    /// Execute linear `θ, ρ, π` locally and prepare the `χ`-layer AND reshare message
    /// (`25 * batch_size * 8` bytes, sent to `topo.reshare_recipients(party)`).
    pub fn begin_round(
        &mut self,
        seeds: &[Option<[u8; 32]>],
        domain: &[u8],
        counter: u64,
    ) -> (Vec<u64>, [BitRssVec; 25]) {
        use dsig_field::keccak::{PI_SRC, RHO};
        let nw = self.batch_size;
        let m = self.topo.num_sets();
        // θ, ρ, π act identically and linearly on each held RSS component `t`.
        let mut b_lanes: [BitRssVec; 25] = core::array::from_fn(|_| {
            BitRssVec::zeros(self.topo, self.party, self.batch_size * 64)
        });
        for t in 0..m {
            if !self.topo.holds(self.party, t) {
                continue;
            }
            for k in 0..nw {
                let mut a = [0u64; 25];
                for lane in 0..25 {
                    a[lane] = self.lanes[lane].parts[t].as_ref().unwrap()[k];
                }
                let mut c = [0u64; 5];
                for x in 0..5 {
                    c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
                }
                for x in 0..5 {
                    let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
                    for y in 0..5 {
                        a[x + 5 * y] ^= d;
                    }
                }
                let mut b = [0u64; 25];
                for dst in 0..25 {
                    let src = PI_SRC[dst];
                    b[dst] = a[src].rotate_left(RHO[src]);
                }
                for lane in 0..25 {
                    b_lanes[lane].parts[t].as_mut().unwrap()[k] = b[lane];
                }
            }
        }
        // χ layer: for each (x, y), compute `(!b[x+1,y]) & b[x+2,y]` packed into `25 * nw` u64s.
        let total_bits = 25 * nw * 64;
        let ones = vec![u64::MAX; nw];
        let mut lhs = BitRssVec::zeros(self.topo, self.party, total_bits);
        let mut rhs = BitRssVec::zeros(self.topo, self.party, total_bits);
        for y in 0..5 {
            for x in 0..5 {
                let dst_lane = x + 5 * y;
                let not_b1 = b_lanes[(x + 1) % 5 + 5 * y].xor_public(&ones);
                let b2 = &b_lanes[(x + 2) % 5 + 5 * y];
                let off = dst_lane * nw;
                for t in 0..m {
                    if !self.topo.holds(self.party, t) {
                        continue;
                    }
                    lhs.parts[t].as_mut().unwrap()[off..off + nw]
                        .copy_from_slice(not_b1.parts[t].as_ref().unwrap());
                    rhs.parts[t].as_mut().unwrap()[off..off + nw]
                        .copy_from_slice(b2.parts[t].as_ref().unwrap());
                }
            }
        }
        let add_prod = lhs.local_and(&rhs);
        let msg = BitRssVec::reshare_prepare(
            self.topo,
            self.party,
            total_bits,
            &add_prod,
            seeds,
            domain,
            counter ^ (self.round as u64),
        );
        (msg, b_lanes)
    }

    /// Finish the `χ, ι` round using the reshared AND products.
    pub fn finish_round(
        &mut self,
        b_lanes: &[BitRssVec; 25],
        own_msg: &[u64],
        received: &[(usize, &[u64])],
        seeds: &[Option<[u8; 32]>],
        domain: &[u8],
        counter: u64,
    ) {
        use dsig_field::keccak::RC;
        let nw = self.batch_size;
        let total_bits = 25 * nw * 64;
        let prod = BitRssVec::reshare_combine(
            self.topo,
            self.party,
            total_bits,
            own_msg,
            received,
            seeds,
            domain,
            counter ^ (self.round as u64),
        );
        let rc = RC[self.round];
        let rc_vec = vec![rc; nw];
        for lane in 0..25 {
            let off = lane * nw;
            let mut next_lane = b_lanes[lane].clone();
            for t in 0..self.topo.num_sets() {
                if !self.topo.holds(self.party, t) {
                    continue;
                }
                let dst = next_lane.parts[t].as_mut().unwrap();
                let src = &prod.parts[t].as_ref().unwrap()[off..off + nw];
                for i in 0..nw {
                    dst[i] ^= src[i];
                }
            }
            if lane == 0 {
                next_lane = next_lane.xor_public(&rc_vec);
            }
            self.lanes[lane] = next_lane;
        }
        self.round += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::keccak::keccak_f;

    fn make_seeds(topo: RssTopology, base: u8) -> Vec<Vec<Option<[u8; 32]>>> {
        let m = topo.num_sets();
        let raw: Vec<[u8; 32]> = (0..m)
            .map(|t| {
                let mut s = [0u8; 32];
                s[0] = base;
                s[1] = t as u8;
                s[31] = (t as u8).wrapping_mul(37).wrapping_add(11);
                s
            })
            .collect();
        (0..topo.num_parties())
            .map(|p| (0..m).map(|t| topo.holds(p, t).then_some(raw[t])).collect())
            .collect()
    }

    fn schoolbook_gf128_mul(mut a: u128, mut b: u128) -> u128 {
        let mut acc = 0u128;
        for _ in 0..128 {
            let mask = 0u128.wrapping_sub(b & 1);
            acc ^= a & mask;
            let carry = 0u128.wrapping_sub(a >> 127);
            a = (a << 1) ^ (0x87u128 & carry);
            b >>= 1;
        }
        acc
    }

    #[test]
    fn gf128_clmul_matches_schoolbook_and_fq1ext2_inv_exact() {
        let mut prg = RssPrg::new(&[0x42; 32], b"test/gf128", 0);
        for _ in 0..256 {
            let a = prg.next_u128();
            let b = prg.next_u128();
            assert_eq!(Gf128(a).mul(Gf128(b)).0, schoolbook_gf128_mul(a, b));
            let x = Fq1Ext2::random(&mut prg);
            if x != Fq1Ext2::ZERO {
                assert_eq!(x.mul(x.inv().unwrap()), Fq1Ext2::ONE);
            }
        }
    }

    fn test_ring_mul_and_reshare<R: RssRing>(topo: RssTopology, len: usize) {
        let seeds = make_seeds(topo, 0x71);
        let n = topo.num_parties();
        let xs: Vec<RssVec<R>> = (0..n)
            .map(|p| RssVec::from_seeds(topo, p, &seeds[p], b"x", 1, len))
            .collect();
        let ys: Vec<RssVec<R>> = (0..n)
            .map(|p| RssVec::from_seeds(topo, p, &seeds[p], b"y", 2, len))
            .collect();
        let x_refs: Vec<&RssVec<R>> = xs.iter().collect();
        let y_refs: Vec<&RssVec<R>> = ys.iter().collect();
        let x_plain = RssVec::open_unanimous(&x_refs).unwrap();
        let y_plain = RssVec::open_unanimous(&y_refs).unwrap();

        let add_prods: Vec<Vec<R>> = (0..n).map(|p| xs[p].local_mul(&ys[p])).collect();
        let msgs: Vec<Vec<R>> = (0..n)
            .map(|p| RssVec::reshare_prepare(topo, p, &add_prods[p], &seeds[p], b"res", 3))
            .collect();
        let zs: Vec<RssVec<R>> = (0..n)
            .map(|p| {
                let recv: Vec<(usize, &[R])> = topo
                    .reshare_senders_to(p)
                    .into_iter()
                    .map(|s| (s, msgs[s].as_slice()))
                    .collect();
                RssVec::reshare_combine(topo, p, len, &msgs[p], &recv, &seeds[p], b"res", 3)
            })
            .collect();
        let z_refs: Vec<&RssVec<R>> = zs.iter().collect();
        let z_plain = RssVec::open_unanimous(&z_refs).unwrap();
        for i in 0..len {
            assert_eq!(z_plain[i], x_plain[i].mul(y_plain[i]));
        }

        // Check zero-communication conversion to every (d+1)-party roster.
        if topo == RssTopology::FiveOfTwo {
            for a in 0..5u16 {
                for b in (a + 1)..5 {
                    for c in (b + 1)..5 {
                        let roster = [a, b, c];
                        let s0 = zs[a as usize].to_roster_additive(&roster);
                        let s1 = zs[b as usize].to_roster_additive(&roster);
                        let s2 = zs[c as usize].to_roster_additive(&roster);
                        for i in 0..len {
                            assert_eq!(s0[i].add(s1[i]).add(s2[i]), z_plain[i]);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn local_mul_reshare_and_roster_conversion_across_all_rings_and_topologies() {
        for topo in [RssTopology::FiveOfTwo, RssTopology::FourOfOne, RssTopology::ThreeOfOne] {
            test_ring_mul_and_reshare::<GF2_64>(topo, 17);
            test_ring_mul_and_reshare::<BinExt>(topo, 7);
            test_ring_mul_and_reshare::<Gf128>(topo, 13);
            test_ring_mul_and_reshare::<Fq1>(topo, 19);
            test_ring_mul_and_reshare::<Fq1Ext2>(topo, 11);
        }
    }

    #[test]
    fn unanimous_open_and_batched_mac_and_product_checks_catch_any_tampering() {
        let topo = RssTopology::FiveOfTwo;
        let seeds = make_seeds(topo, 0x33);
        let n_bits = 257;
        let delta: Vec<RssVec<Gf128>> = (0..5)
            .map(|p| RssVec::from_seeds(topo, p, &seeds[p], b"delta", 0, 1))
            .collect();
        let a: Vec<BitRssVec> = (0..5)
            .map(|p| BitRssVec::from_seeds(topo, p, &seeds[p], b"a", 1, n_bits))
            .collect();
        let b: Vec<BitRssVec> = (0..5)
            .map(|p| BitRssVec::from_seeds(topo, p, &seeds[p], b"b", 2, n_bits))
            .collect();
        let c_add: Vec<Vec<u64>> = (0..5).map(|p| a[p].local_and(&b[p])).collect();
        let c_msgs: Vec<Vec<u64>> = (0..5)
            .map(|p| BitRssVec::reshare_prepare(topo, p, n_bits, &c_add[p], &seeds[p], b"rc", 3))
            .collect();
        let c: Vec<BitRssVec> = (0..5)
            .map(|p| {
                let recv: Vec<(usize, &[u64])> = topo
                    .reshare_senders_to(p)
                    .into_iter()
                    .map(|s| (s, c_msgs[s].as_slice()))
                    .collect();
                BitRssVec::reshare_combine(topo, p, n_bits, &c_msgs[p], &recv, &seeds[p], b"rc", 3)
            })
            .collect();

        let make_macs = |bits: &[BitRssVec], dom: &[u8], ctr: u64| -> Vec<RssVec<Gf128>> {
            let add: Vec<Vec<Gf128>> = (0..5).map(|p| bits[p].local_gf128_mac(&delta[p])).collect();
            let msgs: Vec<Vec<Gf128>> = (0..5)
                .map(|p| RssVec::reshare_prepare(topo, p, &add[p], &seeds[p], dom, ctr))
                .collect();
            (0..5)
                .map(|p| {
                    let recv: Vec<(usize, &[Gf128])> = topo
                        .reshare_senders_to(p)
                        .into_iter()
                        .map(|s| (s, msgs[s].as_slice()))
                        .collect();
                    RssVec::reshare_combine(topo, p, n_bits, &msgs[p], &recv, &seeds[p], dom, ctr)
                })
                .collect()
        };
        let ma = make_macs(&a, b"ma", 4);
        let mc = make_macs(&c, b"mc", 5);
        let r_mask: Vec<RssVec<Gf128>> = (0..5)
            .map(|p| RssVec::from_seeds(topo, p, &seeds[p], b"rm", 6, 1))
            .collect();
        let mr_add: Vec<Vec<Gf128>> = (0..5).map(|p| r_mask[p].local_mul_scalar(&delta[p])).collect();
        let mr_msgs: Vec<Vec<Gf128>> = (0..5)
            .map(|p| RssVec::reshare_prepare(topo, p, &mr_add[p], &seeds[p], b"mrm", 7))
            .collect();
        let mr_mask: Vec<RssVec<Gf128>> = (0..5)
            .map(|p| {
                let recv: Vec<(usize, &[Gf128])> = topo
                    .reshare_senders_to(p)
                    .into_iter()
                    .map(|s| (s, mr_msgs[s].as_slice()))
                    .collect();
                RssVec::reshare_combine(topo, p, 1, &mr_msgs[p], &recv, &seeds[p], b"mrm", 7)
            })
            .collect();

        // Honest MAC check D == 0
        let chi1 = Gf128(0x1234_5678_9abc_def0_fedc_ba98_7654_3211);
        let vm: Vec<_> = (0..5)
            .map(|p| gf128_mac_check_fold(&r_mask[p], &mr_mask[p], &c[p], &mc[p], chi1))
            .collect();
        let v_refs: Vec<&RssVec<Gf128>> = vm.iter().map(|(v, _)| v).collect();
        let v_open = RssVec::open_unanimous(&v_refs).unwrap()[0];
        let d_vecs: Vec<RssVec<Gf128>> = (0..5)
            .map(|p| vm[p].1.sub(&delta[p].scale_public(v_open)))
            .collect();
        let d_refs: Vec<&RssVec<Gf128>> = d_vecs.iter().collect();
        assert_eq!(RssVec::open_unanimous(&d_refs).unwrap()[0], Gf128::ZERO);

        // Shifted RSS component in unanimous open -> caught immediately!
        let mut bad_d = d_vecs[0].clone();
        bad_d.parts[9].as_mut().unwrap()[0] = bad_d.parts[9].as_ref().unwrap()[0].add(Gf128::ONE);
        let mut bad_refs = d_refs.clone();
        bad_refs[0] = &bad_d;
        assert_eq!(RssVec::open_unanimous(&bad_refs), Err(9));

        // Honest triple product check T == 0 (with 5-party zero-share)
        let chi2 = Gf128(0xdead_beef_cafe_babe_0123_4567_89ab_cdef);
        let z_shares: Vec<Gf128> = (0..5)
            .map(|p| zero_share_vec::<Gf128>(topo, p, &seeds[p], b"zcheck", 8, 1)[0])
            .collect();
        assert_eq!(z_shares.iter().fold(Gf128::ZERO, |acc, &x| acc.add(x)), Gf128::ZERO);
        let t_open = (0..5)
            .map(|p| gf128_triple_product_check_share(&b[p], &ma[p], &mc[p], chi2, z_shares[p]))
            .fold(Gf128::ZERO, |acc, x| acc.add(x));
        assert_eq!(t_open, Gf128::ZERO);

        // Flip 1 bit of c (with matching tampered MAC!) -> caught by T != 0!
        let mut bad_c_add = c_add.clone();
        bad_c_add[2][0] ^= 1;
        let bad_c_msgs: Vec<Vec<u64>> = (0..5)
            .map(|p| BitRssVec::reshare_prepare(topo, p, n_bits, &bad_c_add[p], &seeds[p], b"rc", 3))
            .collect();
        let bad_c: Vec<BitRssVec> = (0..5)
            .map(|p| {
                let recv: Vec<(usize, &[u64])> = topo
                    .reshare_senders_to(p)
                    .into_iter()
                    .map(|s| (s, bad_c_msgs[s].as_slice()))
                    .collect();
                BitRssVec::reshare_combine(topo, p, n_bits, &bad_c_msgs[p], &recv, &seeds[p], b"rc", 3)
            })
            .collect();
        let bad_mc = make_macs(&bad_c, b"mc", 5);
        let bad_t_open = (0..5)
            .map(|p| gf128_triple_product_check_share(&b[p], &ma[p], &bad_mc[p], chi2, z_shares[p]))
            .fold(Gf128::ZERO, |acc, x| acc.add(x));
        assert_ne!(bad_t_open, Gf128::ZERO, "1-bit product tamper must be caught by T != 0");
    }

    #[test]
    fn fq1ext2_folding_check_accepts_honest_and_rejects_single_error() {
        let topo = RssTopology::FiveOfTwo;
        let seeds = make_seeds(topo, 0x55);
        let m = 200;
        let u: Vec<RssVec<Fq1>> = (0..5)
            .map(|p| RssVec::from_seeds(topo, p, &seeds[p], b"fu", 1, m))
            .collect();
        let v: Vec<RssVec<Fq1>> = (0..5)
            .map(|p| RssVec::from_seeds(topo, p, &seeds[p], b"fv", 2, m))
            .collect();
        let w_add: Vec<Vec<Fq1>> = (0..5).map(|p| u[p].local_mul(&v[p])).collect();
        let run_fold = |w_add_in: &[Vec<Fq1>]| -> Fq1Ext2 {
            let w_msgs: Vec<Vec<Fq1>> = (0..5)
                .map(|p| RssVec::reshare_prepare(topo, p, &w_add_in[p], &seeds[p], b"fw", 3))
                .collect();
            let w: Vec<RssVec<Fq1>> = (0..5)
                .map(|p| {
                    let recv: Vec<(usize, &[Fq1])> = topo
                        .reshare_senders_to(p)
                        .into_iter()
                        .map(|s| (s, w_msgs[s].as_slice()))
                        .collect();
                    RssVec::reshare_combine(topo, p, m, &w_msgs[p], &recv, &seeds[p], b"fw", 3)
                })
                .collect();
            let gamma = Fq1Ext2([Fq1(777_777), Fq1(999_991)]);
            // Lift to Fq1Ext2: U_k = gamma^k * u_k, V_k = v_k, C = sum gamma^k * w_k
            let mut gpows = Vec::with_capacity(m);
            let mut g = Fq1Ext2::ONE;
            for _ in 0..m {
                gpows.push(g);
                g = g.mul(gamma);
            }
            let mut u_cur: Vec<RssVec<Fq1Ext2>> = (0..5)
                .map(|p| {
                    let mut out = RssVec::zeros(topo, p, m);
                    for t in 0..10 {
                        if topo.holds(p, t) {
                            let src = u[p].parts[t].as_ref().unwrap();
                            let dst = out.parts[t].as_mut().unwrap();
                            for k in 0..m {
                                dst[k] = gpows[k].scale_base(src[k]);
                            }
                        }
                    }
                    out
                })
                .collect();
            let mut v_cur: Vec<RssVec<Fq1Ext2>> = (0..5)
                .map(|p| {
                    let mut out = RssVec::zeros(topo, p, m);
                    for t in 0..10 {
                        if topo.holds(p, t) {
                            let src = v[p].parts[t].as_ref().unwrap();
                            let dst = out.parts[t].as_mut().unwrap();
                            for k in 0..m {
                                dst[k] = Fq1Ext2::from_base(src[k]);
                            }
                        }
                    }
                    out
                })
                .collect();
            let mut c_cur: Vec<RssVec<Fq1Ext2>> = (0..5)
                .map(|p| {
                    let mut out = RssVec::zeros(topo, p, 1);
                    for t in 0..10 {
                        if topo.holds(p, t) {
                            let src = w[p].parts[t].as_ref().unwrap();
                            let mut s = Fq1Ext2::ZERO;
                            for k in 0..m {
                                s = s.add(gpows[k].scale_base(src[k]));
                            }
                            out.parts[t].as_mut().unwrap()[0] = s;
                        }
                    }
                    out
                })
                .collect();

            for (round, &r) in [16usize, 13].iter().enumerate() {
                let h_add: Vec<Vec<Fq1Ext2>> = (0..5)
                    .map(|p| fq1ext2_fold_eval_h(&u_cur[p], &v_cur[p], r))
                    .collect();
                let h_len = 2 * r - 2;
                let h_msgs: Vec<Vec<Fq1Ext2>> = (0..5)
                    .map(|p| RssVec::reshare_prepare(topo, p, &h_add[p], &seeds[p], b"fh", 10 + round as u64))
                    .collect();
                let h_rss: Vec<RssVec<Fq1Ext2>> = (0..5)
                    .map(|p| {
                        let recv: Vec<(usize, &[Fq1Ext2])> = topo
                            .reshare_senders_to(p)
                            .into_iter()
                            .map(|s| (s, h_msgs[s].as_slice()))
                            .collect();
                        RssVec::reshare_combine(topo, p, h_len, &h_msgs[p], &recv, &seeds[p], b"fh", 10 + round as u64)
                    })
                    .collect();
                let tau = Fq1Ext2([Fq1(12345 + round as u64), Fq1(67890 + round as u64)]);
                let mut nu = Vec::with_capacity(5);
                let mut nv = Vec::with_capacity(5);
                let mut nc = Vec::with_capacity(5);
                for p in 0..5 {
                    let (a, b, c) = fq1ext2_fold_apply(&u_cur[p], &v_cur[p], &c_cur[p], &h_rss[p], r, tau);
                    nu.push(a);
                    nv.push(b);
                    nc.push(c);
                }
                u_cur = nu;
                v_cur = nv;
                c_cur = nc;
            }
            assert_eq!(u_cur[0].len, 1);
            let u_ref: Vec<&_> = u_cur.iter().collect();
            let v_ref: Vec<&_> = v_cur.iter().collect();
            let c_ref: Vec<&_> = c_cur.iter().collect();
            let u_leaf = RssVec::open_unanimous(&u_ref).unwrap()[0];
            let v_leaf = RssVec::open_unanimous(&v_ref).unwrap()[0];
            let c_leaf = RssVec::open_unanimous(&c_ref).unwrap()[0];
            c_leaf.sub(u_leaf.mul(v_leaf))
        };

        assert_eq!(run_fold(&w_add), Fq1Ext2::ZERO);
        let mut bad_w = w_add.clone();
        bad_w[3][137] = bad_w[3][137].add(Fq1::ONE);
        assert_ne!(run_fold(&bad_w), Fq1Ext2::ZERO);
    }

    #[test]
    fn collaborative_keccak_f1600_over_rss5_matches_cleartext() {
        let topo = RssTopology::FiveOfTwo;
        let seeds = make_seeds(topo, 0x99);
        let batch_size = 4;
        let mut states: Vec<RssKeccakState> = (0..5)
            .map(|p| {
                let lanes = core::array::from_fn(|lane| {
                    BitRssVec::from_seeds(topo, p, &seeds[p], b"keccak-in", lane as u64, batch_size * 64)
                });
                RssKeccakState::new(topo, p, batch_size, lanes)
            })
            .collect();

        // Extract cleartext inputs to verify exact agreement after 24 rounds.
        let mut expected = [[0u64; 25]; 4];
        for lane in 0..25 {
            let refs: Vec<&BitRssVec> = states.iter().map(|s| &s.lanes[lane]).collect();
            let words = BitRssVec::open_unanimous(&refs).unwrap();
            for k in 0..batch_size {
                expected[k][lane] = words[k];
            }
        }
        for st in &mut expected {
            keccak_f(st);
        }

        for r in 0..24 {
            let mut msgs = Vec::with_capacity(5);
            let mut b_all = Vec::with_capacity(5);
            for p in 0..5 {
                let (m, b) = states[p].begin_round(&seeds[p], b"keccak-r", 100);
                msgs.push(m);
                b_all.push(b);
            }
            for p in 0..5 {
                let recv: Vec<(usize, &[u64])> = topo
                    .reshare_senders_to(p)
                    .into_iter()
                    .map(|s| (s, msgs[s].as_slice()))
                    .collect();
                states[p].finish_round(&b_all[p], &msgs[p], &recv, &seeds[p], b"keccak-r", 100);
            }
            assert_eq!(states[0].round, r + 1);
        }

        for lane in 0..25 {
            let refs: Vec<&BitRssVec> = states.iter().map(|s| &s.lanes[lane]).collect();
            let words = BitRssVec::open_unanimous(&refs).unwrap();
            for k in 0..batch_size {
                assert_eq!(words[k], expected[k][lane], "batch {k} lane {lane}");
            }
        }
    }
}
