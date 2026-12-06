//! Binary Shout read-only table coprocessor (`ShoutTable`, `ShoutZkCo`) with explicit
//! characteristic-2 exact 1-hotness verification.
//!
//! Supports multi-table concatenation (offset-prefixed public tables flattened into one power-of-two
//! table `T` of size `K = 2^log_k`) and `N = 2^log_n` read queries `(addr_i, val_i)` proving
//! `val_i == T[addr_i]` over `GF(2^320)`.
//!
//! # Characteristic-2 exact 1-hotness guard (`B = 4`)
//!
//! Over `GF(2)`, a 4-bit vector `(r_0, r_1, r_2, r_3) in {0, 1}^4` of Hamming weight 3 satisfies
//! `e_1 = r_0 + r_1 + r_2 + r_3 = 1`! Therefore [`ShoutDigitBase::Base4`] enforces **both**:
//!
//! * `e_1(r) = r_0 + r_1 + r_2 + r_3 = 1` (odd weight: 1 or 3), AND
//! * `e_2(r) = r_0 r_1 + r_0 r_2 + r_0 r_3 + r_1 r_2 + r_1 r_3 + r_2 r_3 = 0` (even pairwise count:
//!   weight 0, 1, or 4).
//!
//! The unique solution in `{0, 1}^4` is Hamming weight **1** (weight 3 has `e_2 = 3 = 1 != 0` and
//! is rejected!). [`ShoutDigitBase::Base2`] commits 1 bit per digit (`r_0 = 1 + a`, `r_1 = a`),
//! which is 1-hot by construction.

use dsig_binfield::poly::{eq_at_index, eq_table, fold, mle_eval, mle_eval_bits};
use dsig_binfield::zk_bitpcs::eq_spans_gf320;
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, RoundOracle, ZkSumcheckProof};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::Field;
use dsig_field::rng::XofRng;

use crate::layout::{Layout, SegId};
use crate::zk::{Blinding, ZkBits, ZkClaim, ZkCoProver, ZkCoVerifier, ZkProved};

const LABEL: &[u8] = b"dsig-spine/shout";
const LABEL_VHAT: &[u8] = b"dsig-spine/shout/vhat";
const LABEL_K_SC: &[u8] = b"dsig-spine/shout/k-sc";
const LABEL_EK_VAL: &[u8] = b"dsig-spine/shout/ek-val";
const LABEL_PROD_SC: &[u8] = b"dsig-spine/shout/prod-sc";
const LABEL_PROD_FINALS: &[u8] = b"dsig-spine/shout/prod-finals";
const LABEL_OH_SC: &[u8] = b"dsig-spine/shout/oh-sc";
const LABEL_OH_FINALS: &[u8] = b"dsig-spine/shout/oh-finals";
const LABEL_LIN_SC: &[u8] = b"dsig-spine/shout/lin-sc";
const LABEL_SEG_VAL: &[u8] = b"dsig-spine/shout/seg-val";

const VAL_BITS: usize = 64;
const VAL_BIT_VARS: usize = 6;
const BLIND_ELEM_BITS: usize = 320;

/// Digit decomposition base for 1-hot address indicators.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShoutDigitBase {
    /// Base `B = 4` (`d = log_k / 2` digits of 4 bits each) with explicit char-2 `(e_1 = 1, e_2 = 0)` guard.
    Base4,
    /// Base `B = 2` (`d = log_k` digits of 1 committed bit each; 1-hotness is free).
    Base2,
}

/// Concatenated offset-prefixed public read-only table of size `K = 2^log_k`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShoutTable {
    /// Flattened public entries of length `2^log_k` (zero-padded).
    pub entries: Vec<u64>,
    /// Starting offset of each concatenated sub-table in `entries`.
    pub offsets: Vec<usize>,
    /// Lengths of the concatenated sub-tables.
    pub lengths: Vec<usize>,
    /// `log2(entries.len())` (always even and `>= 2` so both `Base4` and `Base2` work directly).
    pub log_k: usize,
    digest: [u8; 32],
}

impl ShoutTable {
    /// Flatten one or more public sub-tables into one offset-prefixed power-of-two table.
    pub fn from_tables(tables: &[Vec<u64>]) -> Self {
        let mut offsets = Vec::with_capacity(tables.len());
        let mut lengths = Vec::with_capacity(tables.len());
        let mut entries = Vec::new();
        for t in tables {
            offsets.push(entries.len());
            lengths.push(t.len());
            entries.extend_from_slice(t);
        }
        let min_len = entries.len().max(4).next_power_of_two();
        let mut log_k = min_len.trailing_zeros() as usize;
        if log_k % 2 == 1 {
            log_k += 1;
        }
        entries.resize(1usize << log_k, 0);
        let mut buf = Vec::with_capacity(8 + 8 * entries.len());
        buf.extend_from_slice(&(log_k as u64).to_le_bytes());
        for &v in &entries {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        let mut digest = [0u8; 32];
        dsig_field::keccak::turboshake256(&buf, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut digest);
        Self { entries, offsets, lengths, log_k, digest }
    }

    /// Global address in `entries` of `(table_idx, local_idx)`.
    pub fn global_addr(&self, table_idx: usize, local_idx: usize) -> usize {
        assert!(table_idx < self.offsets.len() && local_idx < self.lengths[table_idx]);
        self.offsets[table_idx] + local_idx
    }

    /// Public value at global address `addr`.
    pub fn read(&self, addr: usize) -> u64 {
        self.entries[addr]
    }

    /// Number of digits `d` for `base`.
    pub fn digits(&self, base: ShoutDigitBase) -> usize {
        match base {
            ShoutDigitBase::Base4 => self.log_k / 2,
            ShoutDigitBase::Base2 => self.log_k,
        }
    }
}

/// One read query `(addr, val)` into a [`ShoutTable`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShoutQuery {
    pub addr: usize,
    pub val: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShoutError {
    /// Segment missing or wrong size, or invalid query count (`log_n == 0`).
    Segment,
    /// Proof or mask shape mismatch.
    ProofShape,
    /// Blinding span or point degeneracy check failed.
    Blinding,
    /// `k`-reduction sumcheck final equation failed.
    KFinal,
    /// Product `i`-sumcheck final equation failed.
    ProdFinal,
    /// Characteristic-2 1-hotness / address-binding zerocheck failed.
    OneHotFinal,
    /// Final segment linear reduction failed.
    LinearFinal,
}

/// Zero-knowledge proof emitted by [`ShoutZkCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShoutZkProof {
    /// Blinded read claim `v_hat = val~(tau_j, tau_i) ^ R_read`.
    pub v_hat: BinExt,
    pub k_sumcheck: ZkSumcheckProof,
    /// Blinded evaluation `E_ext~(r_k, r_kb)`.
    pub ek_val: BinExt,
    pub prod_sumcheck: ZkSumcheckProof,
    /// Blinded digit evaluations `[R_0~(r_i, r_rb), ..., R_{d-1}~(r_i, r_rb)]`.
    pub prod_finals: Vec<BinExt>,
    /// Present iff `base == ShoutDigitBase::Base4`: char-2 `(e_1 = 1, e_2 = 0)` + addr binding.
    pub one_hot: Option<(ZkSumcheckProof, [BinExt; 6])>,
    pub linear: ZkSumcheckProof,
    /// Final committed segment evaluation `m_seg~(rho)`.
    pub seg_val: BinExt,
}

impl ShoutZkProof {
    pub fn byte_len(&self) -> usize {
        let oh = self.one_hot.as_ref().map_or(0, |(sc, _)| sc.byte_len() + 6 * BIN_EXT_BYTES);
        self.k_sumcheck.byte_len()
            + self.prod_sumcheck.byte_len()
            + oh
            + self.linear.byte_len()
            + BIN_EXT_BYTES * (3 + self.prod_finals.len())
    }
}

/// Zero-knowledge Binary Shout read-only table coprocessor on one spine segment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShoutZkCo<'a> {
    pub table: &'a ShoutTable,
    pub log_n: usize,
    pub base: ShoutDigitBase,
    pub seg: SegId,
}

fn read_bit(words: &[u64], idx: usize) -> bool {
    ((words[idx >> 6] >> (idx & 63)) & 1) == 1
}

fn write_bit(words: &mut [u64], idx: usize, val: bool) {
    let mask = 1u64 << (idx & 63);
    if val {
        words[idx >> 6] |= mask;
    } else {
        words[idx >> 6] &= !mask;
    }
}

/// Read the `slot`-th 320-bit blinding element from `blind_words` (contiguous bits `320*slot..320*(slot+1)`).
fn read_blind_elem(blind_words: &[u64], slot: usize) -> BinExt {
    let base_word = 5 * slot;
    BinExt(core::array::from_fn(|k| GF2_64(blind_words[base_word + k])))
}

/// Analytical `sum_{t=0}^{319} basis(t) * eq(rho_data, 320 * slot + t)`.
fn blind_elem_weight(rho_data: &[BinExt], slot: usize) -> BinExt {
    let base = BLIND_ELEM_BITS * slot;
    let mut acc = BinExt::ZERO;
    for t in 0..BLIND_ELEM_BITS {
        acc ^= BinExt::basis(t) * eq_at_index(rho_data, base + t);
    }
    acc
}

impl<'a> ShoutZkCo<'a> {
    /// Number of committed bit columns per query row (`val`: 64, `ra`: `4*d` or `d`, `addr`: `2*d` or `0`).
    pub fn col_vars(table: &ShoutTable, base: ShoutDigitBase) -> usize {
        let d = table.digits(base);
        let cols = match base {
            ShoutDigitBase::Base4 => VAL_BITS + 4 * d + 2 * d,
            ShoutDigitBase::Base2 => VAL_BITS + d,
        };
        cols.next_power_of_two().trailing_zeros() as usize
    }

    /// Number of data variables (`col_vars + row_vars`) ensuring the low half of `b = 1` fits all
    /// `(8 + d)` 320-bit blinding elements and the high half of `b = 1` holds `>= 1024` untouched bits.
    pub fn data_vars(table: &ShoutTable, log_n: usize, base: ShoutDigitBase) -> usize {
        let d = table.digits(base);
        let cv = Self::col_vars(table, base);
        let min_half_bits = ((8 + d) * BLIND_ELEM_BITS).max(1024);
        let min_data_vars = (min_half_bits.next_power_of_two().trailing_zeros() as usize) + 1;
        (cv + log_n.max(1)).max(min_data_vars)
    }

    /// Total segment bit variables (`data_vars + 1` blinding half bit).
    pub fn segment_vars(table: &ShoutTable, log_n: usize, base: ShoutDigitBase) -> usize {
        Self::data_vars(table, log_n, base) + 1
    }

    pub fn new(layout: &Layout, name: &str, table: &'a ShoutTable, log_n: usize, base: ShoutDigitBase) -> Result<Self, ShoutError> {
        if log_n == 0 {
            return Err(ShoutError::Segment);
        }
        let seg = layout.id(name).ok_or(ShoutError::Segment)?;
        if layout.segment(seg).vars != Self::segment_vars(table, log_n, base) {
            return Err(ShoutError::Segment);
        }
        Ok(Self { table, log_n, base, seg })
    }

    fn my_col_vars(&self) -> usize {
        Self::col_vars(self.table, self.base)
    }

    fn my_data_vars(&self) -> usize {
        Self::data_vars(self.table, self.log_n, self.base)
    }

    fn digits(&self) -> usize {
        self.table.digits(self.base)
    }

    fn digit_vars(&self) -> usize {
        self.digits().max(1).next_power_of_two().trailing_zeros().max(1) as usize
    }

    fn ra_col_offset(&self, digit: usize, u: usize) -> usize {
        match self.base {
            ShoutDigitBase::Base4 => VAL_BITS + 4 * digit + u,
            ShoutDigitBase::Base2 => {
                debug_assert_eq!(u, 0);
                VAL_BITS + digit
            }
        }
    }

    fn addr_col_offset(&self, bit_idx: usize) -> usize {
        match self.base {
            ShoutDigitBase::Base4 => VAL_BITS + 4 * self.digits() + bit_idx,
            ShoutDigitBase::Base2 => VAL_BITS + bit_idx,
        }
    }

    /// Global bit position in the spine table of bit `bit_idx in 0..64` of `val_i`.
    pub fn val_bit_position(&self, layout: &Layout, query_idx: usize, bit_idx: usize) -> usize {
        assert!(query_idx < (1usize << self.log_n) && bit_idx < VAL_BITS);
        layout.position(self.seg, (query_idx << self.my_col_vars()) + bit_idx)
    }

    /// Global bit position in the spine table of bit `bit_idx in 0..log_k` of `addr_i`.
    pub fn addr_bit_position(&self, layout: &Layout, query_idx: usize, bit_idx: usize) -> usize {
        assert!(query_idx < (1usize << self.log_n) && bit_idx < self.table.log_k);
        layout.position(self.seg, (query_idx << self.my_col_vars()) + self.addr_col_offset(bit_idx))
    }

    /// Global bit position in the spine table of 1-hot indicator `(digit, u)` of query `query_idx`.
    pub fn indicator_bit_position(&self, layout: &Layout, query_idx: usize, digit: usize, u: usize) -> usize {
        assert!(query_idx < (1usize << self.log_n) && digit < self.digits());
        layout.position(self.seg, (query_idx << self.my_col_vars()) + self.ra_col_offset(digit, u))
    }

    /// Fill the segment inside `table_words` with honest query values, 1-hot address indicators,
    /// address bits (`b = 0`), and uniform random blinding bits (`b = 1`).
    pub fn fill(&self, layout: &Layout, queries: &[ShoutQuery], table_words: &mut [u64], rng: &mut XofRng) {
        let n = 1usize << self.log_n;
        assert_eq!(queries.len(), n);
        let range = layout.word_range(self.seg);
        let half_words = 1usize << (self.my_data_vars() - 6);
        assert_eq!(range.len(), 2 * half_words);
        let seg_words = &mut table_words[range];
        seg_words[..half_words].fill(0);

        let cv = self.my_col_vars();
        let d = self.digits();
        for (i, q) in queries.iter().enumerate() {
            assert!(q.addr < self.table.entries.len());
            let row_base = i << cv;
            for j in 0..VAL_BITS {
                write_bit(seg_words, row_base + j, ((q.val >> j) & 1) == 1);
            }
            match self.base {
                ShoutDigitBase::Base4 => {
                    for dig in 0..d {
                        let nibble = (q.addr >> (2 * dig)) & 3;
                        write_bit(seg_words, row_base + self.ra_col_offset(dig, nibble), true);
                        write_bit(seg_words, row_base + self.addr_col_offset(2 * dig), (nibble & 1) == 1);
                        write_bit(seg_words, row_base + self.addr_col_offset(2 * dig + 1), (nibble & 2) == 2);
                    }
                }
                ShoutDigitBase::Base2 => {
                    for dig in 0..d {
                        write_bit(seg_words, row_base + self.ra_col_offset(dig, 0), ((q.addr >> dig) & 1) == 1);
                    }
                }
            }
        }
        for slot in &mut seg_words[half_words..] {
            *slot = rng.next_u64();
        }
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(Vec<BinExt>, Vec<BinExt>), ShoutError> {
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != Self::segment_vars(self.table, self.log_n, self.base)) {
            return Err(ShoutError::Segment);
        }
        let base_tag = match self.base {
            ShoutDigitBase::Base4 => 4u8,
            ShoutDigitBase::Base2 => 2u8,
        };
        t.absorb(LABEL, &self.table.digest);
        t.absorb(LABEL, &[base_tag, self.log_n as u8]);
        t.absorb(LABEL, &(self.seg.0 as u64).to_le_bytes());
        let tau_j = t.challenge_exts(VAL_BIT_VARS);
        let tau_i = t.challenge_exts(self.log_n);
        Ok((tau_j, tau_i))
    }

    fn build_claim(&self, layout: &Layout, rho: &[BinExt], val: BinExt) -> ZkClaim {
        let mut point = layout.lift(self.seg, rho);
        point.push(BinExt::ZERO);
        let dv = self.my_data_vars();
        ZkClaim {
            point,
            value: val,
            blind: Blinding::Segment { coord: dv, span: 0..dv },
        }
    }

    fn my_mask_degrees(&self) -> Vec<Vec<usize>> {
        let d = self.digits();
        let mut out = Vec::with_capacity(4);
        out.push(vec![2; self.table.log_k + 1]);
        out.push(vec![d + 1; self.log_n + 1]);
        if matches!(self.base, ShoutDigitBase::Base4) {
            out.push(vec![3; self.digit_vars() + self.log_n + 1]);
        }
        out.push(vec![2; self.my_data_vars() + 1]);
        out
    }
}

/// Degree-2 sumcheck oracle for `sum_x a(x) * b(x)`.
struct ShoutKOracle {
    a: Vec<BinExt>,
    b: Vec<BinExt>,
}

impl RoundOracle for ShoutKOracle {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        debug_assert_eq!(degree, 2);
        let x2 = BinExt::domain_node(2);
        let half = self.a.len() / 2;
        let (mut s0, mut s1, mut s2) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
        for k in 0..half {
            let (a0, a1) = (self.a[2 * k], self.a[2 * k + 1]);
            let (b0, b1) = (self.b[2 * k], self.b[2 * k + 1]);
            s0 ^= a0 * b0;
            s1 ^= a1 * b1;
            s2 ^= (a0 ^ (x2 * (a0 ^ a1))) * (b0 ^ (x2 * (b0 ^ b1)));
        }
        vec![s0, s1, s2]
    }

    fn bind(&mut self, r: BinExt) {
        self.a = fold(&self.a, r);
        self.b = fold(&self.b, r);
    }
}

/// Degree-`(d + 1)` sumcheck oracle for `sum_x e(x) * prod_{m=0}^{d-1} factors[m][x]`.
struct ShoutProdOracle {
    e: Vec<BinExt>,
    factors: Vec<Vec<BinExt>>,
}

impl RoundOracle for ShoutProdOracle {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        debug_assert_eq!(degree, self.factors.len() + 1);
        let half = self.e.len() / 2;
        let nodes: Vec<BinExt> = (0..=degree).map(|x| BinExt::domain_node(x as u64)).collect();
        let mut sums = vec![BinExt::ZERO; degree + 1];
        for k in 0..half {
            let (e0, e1) = (self.e[2 * k], self.e[2 * k + 1]);
            let de = e0 ^ e1;
            for (ni, &x) in nodes.iter().enumerate() {
                let mut prod = if ni == 0 {
                    e0
                } else if ni == 1 {
                    e1
                } else {
                    e0 ^ (x * de)
                };
                for f in &self.factors {
                    let (f0, f1) = (f[2 * k], f[2 * k + 1]);
                    let val = if ni == 0 {
                        f0
                    } else if ni == 1 {
                        f1
                    } else {
                        f0 ^ (x * (f0 ^ f1))
                    };
                    prod *= val;
                }
                sums[ni] ^= prod;
            }
        }
        sums
    }

    fn bind(&mut self, r: BinExt) {
        self.e = fold(&self.e, r);
        for f in &mut self.factors {
            *f = fold(f, r);
        }
    }
}

/// Degree-3 characteristic-2 1-hotness + address-binding zerocheck oracle:
/// `e * ((r0 + r1 + r2 + r3 + 1) + beta * e_2(r) + beta^2 * (a0 + r1 + r3) + beta^3 * (a1 + r2 + r3))`.
struct ShoutOneHotOracle {
    e: Vec<BinExt>,
    r0: Vec<BinExt>,
    r1: Vec<BinExt>,
    r2: Vec<BinExt>,
    r3: Vec<BinExt>,
    a0: Vec<BinExt>,
    a1: Vec<BinExt>,
    beta: BinExt,
}

#[inline]
fn eval_one_hot_poly(
    r0: BinExt,
    r1: BinExt,
    r2: BinExt,
    r3: BinExt,
    a0: BinExt,
    a1: BinExt,
    beta: BinExt,
) -> BinExt {
    let e1 = r0 ^ r1 ^ r2 ^ r3 ^ BinExt::ONE;
    let e2 = (r0 * (r1 ^ r2 ^ r3)) ^ (r1 * (r2 ^ r3)) ^ (r2 * r3);
    let ca0 = a0 ^ r1 ^ r3;
    let ca1 = a1 ^ r2 ^ r3;
    let b2 = beta * beta;
    let b3 = b2 * beta;
    e1 ^ (beta * e2) ^ (b2 * ca0) ^ (b3 * ca1)
}

impl RoundOracle for ShoutOneHotOracle {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        debug_assert_eq!(degree, 3);
        let x2 = BinExt::domain_node(2);
        let x3 = BinExt::domain_node(3);
        let half = self.e.len() / 2;
        let (mut s0, mut s1, mut s2, mut s3) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
        for k in 0..half {
            let (e0, e1) = (self.e[2 * k], self.e[2 * k + 1]);
            let (r00, r01) = (self.r0[2 * k], self.r0[2 * k + 1]);
            let (r10, r11) = (self.r1[2 * k], self.r1[2 * k + 1]);
            let (r20, r21) = (self.r2[2 * k], self.r2[2 * k + 1]);
            let (r30, r31) = (self.r3[2 * k], self.r3[2 * k + 1]);
            let (a00, a01) = (self.a0[2 * k], self.a0[2 * k + 1]);
            let (a10, a11) = (self.a1[2 * k], self.a1[2 * k + 1]);
            s0 ^= e0 * eval_one_hot_poly(r00, r10, r20, r30, a00, a10, self.beta);
            s1 ^= e1 * eval_one_hot_poly(r01, r11, r21, r31, a01, a11, self.beta);
            let (de, dr0, dr1, dr2, dr3, da0, da1) =
                (e0 ^ e1, r00 ^ r01, r10 ^ r11, r20 ^ r21, r30 ^ r31, a00 ^ a01, a10 ^ a11);
            s2 ^= (e0 ^ (x2 * de))
                * eval_one_hot_poly(
                    r00 ^ (x2 * dr0),
                    r10 ^ (x2 * dr1),
                    r20 ^ (x2 * dr2),
                    r30 ^ (x2 * dr3),
                    a00 ^ (x2 * da0),
                    a10 ^ (x2 * da1),
                    self.beta,
                );
            s3 ^= (e0 ^ (x3 * de))
                * eval_one_hot_poly(
                    r00 ^ (x3 * dr0),
                    r10 ^ (x3 * dr1),
                    r20 ^ (x3 * dr2),
                    r30 ^ (x3 * dr3),
                    a00 ^ (x3 * da0),
                    a10 ^ (x3 * da1),
                    self.beta,
                );
        }
        vec![s0, s1, s2, s3]
    }

    fn bind(&mut self, r: BinExt) {
        self.e = fold(&self.e, r);
        self.r0 = fold(&self.r0, r);
        self.r1 = fold(&self.r1, r);
        self.r2 = fold(&self.r2, r);
        self.r3 = fold(&self.r3, r);
        self.a0 = fold(&self.a0, r);
        self.a1 = fold(&self.a1, r);
    }
}

/// Fold public table `T(j, k)` against `eq(tau_j, j)` into `T_tau[k]` (`k in 0..2^log_k`).
fn fold_public_table(table: &ShoutTable, eq_tau_j: &[BinExt]) -> Vec<BinExt> {
    table
        .entries
        .iter()
        .map(|&entry| {
            let mut x = entry;
            let mut acc = BinExt::ZERO;
            while x != 0 {
                let j = x.trailing_zeros() as usize;
                acc ^= eq_tau_j[j];
                x &= x - 1;
            }
            acc
        })
        .collect()
}

/// Scatter `eq_tau_i[i]` into `E_k[k]` according to the ACTUAL committed indicator bits in
/// `data_words` (for honest 1-hot vectors this is O(N); for corrupted non-1-hot indicators such as
/// Hamming weight 3, this computes the exact true sum `sum_i eq(tau_i, i) prod_m r_{m, k_m}(i)`!).
fn scatter_ek(co: &ShoutZkCo<'_>, data_words: &[u64], eq_tau_i: &[BinExt]) -> Vec<BinExt> {
    let k_size = 1usize << co.table.log_k;
    let n = 1usize << co.log_n;
    let cv = co.my_col_vars();
    let d = co.digits();
    let mut ek = vec![BinExt::ZERO; k_size];
    for i in 0..n {
        let row_base = i << cv;
        let eti = eq_tau_i[i];
        match co.base {
            ShoutDigitBase::Base2 => {
                let mut addr = 0usize;
                for dig in 0..d {
                    if read_bit(data_words, row_base + co.ra_col_offset(dig, 0)) {
                        addr |= 1usize << dig;
                    }
                }
                ek[addr] ^= eti;
            }
            ShoutDigitBase::Base4 => {
                // Collect active digit indices (usually 1 per digit; up to 4 if non-1-hot).
                let mut addrs = vec![0usize];
                for dig in 0..d {
                    let mut active = [false; 4];
                    for u in 0..4 {
                        active[u] = read_bit(data_words, row_base + co.ra_col_offset(dig, u));
                    }
                    let mut next = Vec::with_capacity(addrs.len());
                    for &base_a in &addrs {
                        for u in 0..4 {
                            if active[u] {
                                next.push(base_a | (u << (2 * dig)));
                            }
                        }
                    }
                    addrs = next;
                    if addrs.is_empty() {
                        break;
                    }
                }
                for addr in addrs {
                    ek[addr] ^= eti;
                }
            }
        }
    }
    ek
}

fn check_shout_blinding(
    co: &ShoutZkCo<'_>,
    r_k_full: &[BinExt],
    r_i_full: &[BinExt],
    z_oh: Option<&[BinExt]>,
    rho: &[BinExt],
) -> Result<(), ShoutError> {
    let r_k = &r_k_full[..co.table.log_k];
    let r_kb = r_k_full[co.table.log_k];
    if r_kb == BinExt::ZERO || r_kb == BinExt::ONE || eq_at_index(r_k, 1) == BinExt::ZERO {
        return Err(ShoutError::Blinding);
    }
    let r_i = &r_i_full[..co.log_n];
    let r_rb = r_i_full[co.log_n];
    if r_rb == BinExt::ZERO || r_rb == BinExt::ONE || eq_at_index(r_i, 1) == BinExt::ZERO {
        return Err(ShoutError::Blinding);
    }
    if let Some(z) = z_oh {
        let dv = co.digit_vars();
        let z_m = &z[..dv];
        let z_i = &z[dv..dv + co.log_n];
        let z_ob = z[dv + co.log_n];
        if z_ob == BinExt::ZERO || eq_at_index(z_m, 0) == BinExt::ZERO || eq_at_index(z_i, 0) == BinExt::ZERO {
            return Err(ShoutError::Blinding);
        }
    }
    // Untouched high half of `b = 1` (`rho[dv] != 0 && rho[dv - 1] != 0 && eq_spans_gf320(&rho[..dv - 1])`).
    let dv = co.my_data_vars();
    if rho[dv] == BinExt::ZERO || rho[dv - 1] == BinExt::ZERO || !eq_spans_gf320(&rho[..dv - 1]) {
        return Err(ShoutError::Blinding);
    }
    Ok(())
}

impl ZkCoProver for ShoutZkCo<'_> {
    type Proof = ShoutZkProof;
    type Error = ShoutError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        self.my_mask_degrees()
    }

    fn prove_zk(
        &self,
        table: &ZkBits<'_>,
        masks: &[Char2Mask],
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<ZkProved<ShoutZkProof>, ShoutError> {
        let want_masks = if matches!(self.base, ShoutDigitBase::Base4) { 4 } else { 3 };
        if masks.len() != want_masks {
            return Err(ShoutError::ProofShape);
        }
        let (tau_j, tau_i) = self.bind(table.layout, t)?;
        let seg_words = &table.data_words[table.layout.word_range(self.seg)];
        let dv = self.my_data_vars();
        let half_words = 1usize << (dv - 6);
        let data_words = &seg_words[..half_words];
        let blind_words = &seg_words[half_words..2 * half_words];

        let n = 1usize << self.log_n;
        let cv = self.my_col_vars();
        let d = self.digits();
        let eq_tau_j = eq_table(&tau_j);
        let eq_tau_i = eq_table(&tau_i);

        // Blinding elements stored in low half of `b = 1`:
        // slot 0: R_read, slot 1: R_ek, slots 2..2+d: R_prod[0..d], slots 2+d..8+d: R_oh[0..6].
        let r_read = read_blind_elem(blind_words, 0);
        let r_ek = read_blind_elem(blind_words, 1);
        let r_prod: Vec<BinExt> = (0..d).map(|m| read_blind_elem(blind_words, 2 + m)).collect();
        let r_oh: [BinExt; 6] = core::array::from_fn(|c| read_blind_elem(blind_words, 2 + d + c));

        // Compute `val~(tau_j, tau_i)` and send blinded `v_hat = val~(tau_j, tau_i) ^ R_read`.
        let mut val_claim = BinExt::ZERO;
        for i in 0..n {
            let row_base = i << cv;
            let eti = eq_tau_i[i];
            for j in 0..VAL_BITS {
                if read_bit(data_words, row_base + j) {
                    val_claim ^= eti * eq_tau_j[j];
                }
            }
        }
        let v_hat = val_claim ^ r_read;
        t.absorb_ext(LABEL_VHAT, &[v_hat]);

        // Step 1a: `k`-sumcheck (`log_k + 1` vars, degree 2) proving `v_hat = sum_{k, kb} T_ext * E_ext`.
        let k_size = 1usize << self.table.log_k;
        let t_tau = fold_public_table(self.table, &eq_tau_j);
        let ek = scatter_ek(self, data_words, &eq_tau_i);

        let mut t_ext = vec![BinExt::ZERO; 2 * k_size];
        let mut e_ext = vec![BinExt::ZERO; 2 * k_size];
        t_ext[..k_size].copy_from_slice(&t_tau);
        e_ext[..k_size].copy_from_slice(&ek);
        t_ext[k_size] = BinExt::ONE;
        e_ext[k_size] = r_read;
        e_ext[k_size + 1] = r_ek;

        let mut k_oracle = ShoutKOracle { a: t_ext, b: e_ext };
        let k_deg = vec![2; self.table.log_k + 1];
        let (k_sumcheck, r_k_full) = zk_sumcheck::prove(v_hat, &mut k_oracle, &k_deg, &masks[0], LABEL_K_SC, t);
        let ek_val = k_oracle.b[0];
        t.absorb_ext(LABEL_EK_VAL, &[ek_val]);

        // Step 1b: `i`-product sumcheck (`log_n + 1` vars, degree `d + 1`).
        let r_k = &r_k_full[..self.table.log_k];
        let r_kb = r_k_full[self.table.log_k];
        let scale_k0 = BinExt::ONE ^ r_kb;
        let eq_rk0 = eq_at_index(r_k, 0);
        let eq_rk1 = eq_at_index(r_k, 1);

        let mut e_prod = vec![BinExt::ZERO; 2 * n];
        for i in 0..n {
            e_prod[i] = scale_k0 * eq_tau_i[i];
        }
        e_prod[n] = r_kb;

        let mut factors = vec![vec![BinExt::ZERO; 2 * n]; d];
        let mut digit_eqs: Vec<[BinExt; 4]> = Vec::with_capacity(d);
        for m in 0..d {
            match self.base {
                ShoutDigitBase::Base4 => {
                    let eq_m = eq_table(&r_k[2 * m..2 * m + 2]);
                    digit_eqs.push([eq_m[0], eq_m[1], eq_m[2], eq_m[3]]);
                    for i in 0..n {
                        let row_base = i << cv;
                        let mut acc = BinExt::ZERO;
                        for u in 0..4 {
                            if read_bit(data_words, row_base + self.ra_col_offset(m, u)) {
                                acc ^= eq_m[u];
                            }
                        }
                        factors[m][i] = acc;
                    }
                }
                ShoutDigitBase::Base2 => {
                    let c0 = BinExt::ONE ^ r_k[m];
                    digit_eqs.push([c0, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO]);
                    for i in 0..n {
                        let row_base = i << cv;
                        let bit = read_bit(data_words, row_base + self.ra_col_offset(m, 0));
                        factors[m][i] = c0 ^ BinExt::from_bit(bit);
                    }
                }
            }
            // `rb = 1`: `i = 0` carries `(eq(r_k, 0) R_read ^ eq(r_k, 1) R_ek)` in factor 0 (and `1` in others);
            // `i = 1` carries fresh `R_prod[m]` (where `e_prod[n + 1] = 0`).
            factors[m][n] = if m == 0 { (eq_rk0 * r_read) ^ (eq_rk1 * r_ek) } else { BinExt::ONE };
            factors[m][n + 1] = r_prod[m];
        }

        let mut prod_oracle = ShoutProdOracle { e: e_prod, factors };
        let prod_deg = vec![d + 1; self.log_n + 1];
        let (prod_sumcheck, r_i_full) =
            zk_sumcheck::prove(ek_val, &mut prod_oracle, &prod_deg, &masks[1], LABEL_PROD_SC, t);
        let prod_finals: Vec<BinExt> = prod_oracle.factors.iter().map(|f| f[0]).collect();
        t.absorb_ext(LABEL_PROD_FINALS, &prod_finals);

        // Step 2 (Base4 only): Characteristic-2 exact 1-hotness `(e_1 = 1, e_2 = 0)` + addr binding zerocheck.
        let (one_hot, z_oh_opt, oh_meta) = if matches!(self.base, ShoutDigitBase::Base4) {
            let dig_v = self.digit_vars();
            let tau_m = t.challenge_exts(dig_v);
            let tau_i2 = t.challenge_exts(self.log_n);
            let beta = t.challenge_ext();
            let eq_tm = eq_table(&tau_m);
            let eq_ti2 = eq_table(&tau_i2);
            let oh_half = 1usize << (dig_v + self.log_n);
            let mut e_oh = vec![BinExt::ZERO; 2 * oh_half];
            let mut r0 = vec![BinExt::ZERO; 2 * oh_half];
            let mut r1 = vec![BinExt::ZERO; 2 * oh_half];
            let mut r2 = vec![BinExt::ZERO; 2 * oh_half];
            let mut r3 = vec![BinExt::ZERO; 2 * oh_half];
            let mut a0 = vec![BinExt::ZERO; 2 * oh_half];
            let mut a1 = vec![BinExt::ZERO; 2 * oh_half];
            for i in 0..n {
                let row_base = i << cv;
                let eti = eq_ti2[i];
                for m in 0..d {
                    let idx = (i << dig_v) | m;
                    e_oh[idx] = eti * eq_tm[m];
                    r0[idx] = BinExt::from_bit(read_bit(data_words, row_base + self.ra_col_offset(m, 0)));
                    r1[idx] = BinExt::from_bit(read_bit(data_words, row_base + self.ra_col_offset(m, 1)));
                    r2[idx] = BinExt::from_bit(read_bit(data_words, row_base + self.ra_col_offset(m, 2)));
                    r3[idx] = BinExt::from_bit(read_bit(data_words, row_base + self.ra_col_offset(m, 3)));
                    a0[idx] = BinExt::from_bit(read_bit(data_words, row_base + self.addr_col_offset(2 * m)));
                    a1[idx] = BinExt::from_bit(read_bit(data_words, row_base + self.addr_col_offset(2 * m + 1)));
                }
            }
            // `ob = 1` at `(m = 0, i = 0)`: `e_oh = 0`, 6 fresh blinding elements `R_oh[0..6]`.
            r0[oh_half] = r_oh[0];
            r1[oh_half] = r_oh[1];
            r2[oh_half] = r_oh[2];
            r3[oh_half] = r_oh[3];
            a0[oh_half] = r_oh[4];
            a1[oh_half] = r_oh[5];

            let mut oh_oracle = ShoutOneHotOracle { e: e_oh, r0, r1, r2, r3, a0, a1, beta };
            let oh_deg = vec![3; dig_v + self.log_n + 1];
            let (oh_sc, z_oh) = zk_sumcheck::prove(BinExt::ZERO, &mut oh_oracle, &oh_deg, &masks[2], LABEL_OH_SC, t);
            let oh_finals = [
                oh_oracle.r0[0],
                oh_oracle.r1[0],
                oh_oracle.r2[0],
                oh_oracle.r3[0],
                oh_oracle.a0[0],
                oh_oracle.a1[0],
            ];
            t.absorb_ext(LABEL_OH_FINALS, &oh_finals);
            (Some((oh_sc, oh_finals)), Some(z_oh), Some((tau_m, tau_i2, beta)))
        } else {
            (None, None, None)
        };
        let _ = oh_meta;

        // Step 3: Final linear reduction over the full segment (`data_vars + 1` vars, degree 2).
        let gamma = t.challenge_ext();
        let r_i = &r_i_full[..self.log_n];
        let r_rb = r_i_full[self.log_n];
        let eq_r_i = eq_table(r_i);
        let scale_rb0 = BinExt::ONE ^ r_rb;

        let seg_size = 1usize << (dv + 1);
        let seg_half = seg_size / 2;
        let mut w_tbl = vec![BinExt::ZERO; seg_size];

        // Claim 0 (`pow = 1`): `v_hat = val~(tau_j, tau_i) ^ R_read`.
        let mut target = v_hat;
        for i in 0..n {
            let row_base = i << cv;
            let eti = eq_tau_i[i];
            for j in 0..VAL_BITS {
                w_tbl[row_base + j] ^= eti * eq_tau_j[j];
            }
        }
        let mut blind_slot_coeffs = vec![BinExt::ZERO; 8 + d];
        blind_slot_coeffs[0] ^= BinExt::ONE;

        // Claims `1..=d`: `prod_finals[m]` for `m in 0..d`.
        let mut gpow = gamma;
        for m in 0..d {
            let mut c_const = BinExt::ZERO;
            match self.base {
                ShoutDigitBase::Base4 => {
                    for i in 0..n {
                        let row_base = i << cv;
                        let s = gpow * scale_rb0 * eq_r_i[i];
                        for u in 0..4 {
                            w_tbl[row_base + self.ra_col_offset(m, u)] ^= s * digit_eqs[m][u];
                        }
                    }
                }
                ShoutDigitBase::Base2 => {
                    // `R_m(i, 0) = (1 ^ r_k[m]) ^ a_m(i)`, and `sum_{i=0}^{n-1} eq(r_i, i) == 1`.
                    c_const ^= scale_rb0 * (BinExt::ONE ^ r_k[m]);
                    for i in 0..n {
                        let row_base = i << cv;
                        w_tbl[row_base + self.ra_col_offset(m, 0)] ^= gpow * scale_rb0 * eq_r_i[i];
                    }
                }
            }
            if m == 0 {
                let s0 = gpow * r_rb * eq_r_i[0];
                blind_slot_coeffs[0] ^= s0 * eq_rk0;
                blind_slot_coeffs[1] ^= s0 * eq_rk1;
            } else {
                c_const ^= r_rb * eq_r_i[0];
            }
            blind_slot_coeffs[2 + m] ^= gpow * r_rb * eq_r_i[1];
            target ^= gpow * (prod_finals[m] ^ c_const);
            gpow *= gamma;
        }

        // Claims for `Base4` 1-hotness: `oh_finals[0..6]`.
        if let (Some((_, oh_finals)), Some(z_oh)) = (&one_hot, &z_oh_opt) {
            let dig_v = self.digit_vars();
            let eq_zm = eq_table(&z_oh[..dig_v]);
            let eq_zi = eq_table(&z_oh[dig_v..dig_v + self.log_n]);
            let z_ob = z_oh[dig_v + self.log_n];
            let scale_ob0 = BinExt::ONE ^ z_ob;
            let blind_scale = z_ob * eq_zm[0] * eq_zi[0];
            for (c_idx, &val) in oh_finals.iter().enumerate() {
                target ^= gpow * val;
                for i in 0..n {
                    let row_base = i << cv;
                    let si = gpow * scale_ob0 * eq_zi[i];
                    for m in 0..d {
                        let col = if c_idx < 4 {
                            self.ra_col_offset(m, c_idx)
                        } else {
                            self.addr_col_offset(2 * m + (c_idx - 4))
                        };
                        w_tbl[row_base + col] ^= si * eq_zm[m];
                    }
                }
                blind_slot_coeffs[2 + d + c_idx] ^= gpow * blind_scale;
                gpow *= gamma;
            }
        }

        // Write blinding slot weights into `b = 1` low half.
        for (slot, &coeff) in blind_slot_coeffs.iter().enumerate() {
            if coeff == BinExt::ZERO {
                continue;
            }
            let base = seg_half + BLIND_ELEM_BITS * slot;
            for t_idx in 0..BLIND_ELEM_BITS {
                w_tbl[base + t_idx] ^= coeff * BinExt::basis(t_idx);
            }
        }

        let m_tbl: Vec<BinExt> = (0..seg_size).map(|idx| BinExt::from_bit(read_bit(seg_words, idx))).collect();
        let lin_mask = masks.last().unwrap();
        let mut lin_oracle = ShoutKOracle { a: w_tbl, b: m_tbl };
        let lin_deg = vec![2; dv + 1];
        let (linear, rho) = zk_sumcheck::prove(target, &mut lin_oracle, &lin_deg, lin_mask, LABEL_LIN_SC, t);
        let seg_val = lin_oracle.b[0];
        debug_assert_eq!(seg_val, mle_eval_bits(seg_words, &rho));
        t.absorb_ext(LABEL_SEG_VAL, &[seg_val]);

        check_shout_blinding(self, &r_k_full, &r_i_full, z_oh_opt.as_deref(), &rho)?;

        let mut queries = Vec::with_capacity(want_masks);
        queries.push(MaskQueries { point: r_k_full, evals: k_sumcheck.mask_evals.clone() });
        queries.push(MaskQueries { point: r_i_full, evals: prod_sumcheck.mask_evals.clone() });
        if let (Some((oh_sc, _)), Some(z_oh)) = (&one_hot, z_oh_opt) {
            queries.push(MaskQueries { point: z_oh, evals: oh_sc.mask_evals.clone() });
        }
        queries.push(MaskQueries { point: rho.clone(), evals: linear.mask_evals.clone() });

        let claim = self.build_claim(table.layout, &rho, seg_val);
        Ok((
            ShoutZkProof { v_hat, k_sumcheck, ek_val, prod_sumcheck, prod_finals, one_hot, linear, seg_val },
            vec![claim],
            queries,
        ))
    }
}

impl ZkCoVerifier for ShoutZkCo<'_> {
    type Proof = ShoutZkProof;
    type Error = ShoutError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        self.my_mask_degrees()
    }

    fn verify_zk(
        &self,
        layout: &Layout,
        proof: &ShoutZkProof,
        t: &mut BinTranscript,
    ) -> Result<(Vec<ZkClaim>, Vec<MaskQueries>), ShoutError> {
        let (tau_j, tau_i) = self.bind(layout, t)?;
        let n = 1usize << self.log_n;
        let cv = self.my_col_vars();
        let dv = self.my_data_vars();
        let d = self.digits();
        if proof.prod_finals.len() != d {
            return Err(ShoutError::ProofShape);
        }

        let eq_tau_j = eq_table(&tau_j);
        let eq_tau_i = eq_table(&tau_i);
        t.absorb_ext(LABEL_VHAT, &[proof.v_hat]);

        // Step 1a: verify `k`-sumcheck.
        let k_deg = vec![2; self.table.log_k + 1];
        let (r_k_full, f_k, q_k) = zk_sumcheck::verify(proof.v_hat, &proof.k_sumcheck, &k_deg, LABEL_K_SC, t)
            .ok_or(ShoutError::ProofShape)?;
        t.absorb_ext(LABEL_EK_VAL, &[proof.ek_val]);

        let r_k = &r_k_full[..self.table.log_k];
        let r_kb = r_k_full[self.table.log_k];
        let t_tau = fold_public_table(self.table, &eq_tau_j);
        let t_rk = mle_eval(&t_tau, r_k);
        let eq_rk0 = eq_at_index(r_k, 0);
        let eq_rk1 = eq_at_index(r_k, 1);
        let t_ext_eval = ((BinExt::ONE ^ r_kb) * t_rk) ^ (r_kb * eq_rk0);
        if f_k != t_ext_eval * proof.ek_val {
            return Err(ShoutError::KFinal);
        }

        // Step 1b: verify `i`-product sumcheck.
        let prod_deg = vec![d + 1; self.log_n + 1];
        let (r_i_full, f_prod, q_prod) =
            zk_sumcheck::verify(proof.ek_val, &proof.prod_sumcheck, &prod_deg, LABEL_PROD_SC, t)
                .ok_or(ShoutError::ProofShape)?;
        t.absorb_ext(LABEL_PROD_FINALS, &proof.prod_finals);

        let r_i = &r_i_full[..self.log_n];
        let r_rb = r_i_full[self.log_n];
        let eq_r_i = eq_table(r_i);
        let i_dot = (0..n).fold(BinExt::ZERO, |acc, i| acc ^ (eq_tau_i[i] * eq_r_i[i]));
        let e_prod_eval = ((BinExt::ONE ^ r_rb) * (BinExt::ONE ^ r_kb) * i_dot) ^ (r_rb * r_kb * eq_r_i[0]);
        let prod_val = proof.prod_finals.iter().copied().fold(BinExt::ONE, |acc, x| acc * x);
        if f_prod != e_prod_eval * prod_val {
            return Err(ShoutError::ProdFinal);
        }

        // Step 2 (Base4 only): verify char-2 1-hotness + address binding zerocheck.
        let (z_oh_opt, q_oh_opt) = match (self.base, &proof.one_hot) {
            (ShoutDigitBase::Base4, Some((oh_sc, oh_finals))) => {
                let dig_v = self.digit_vars();
                let tau_m = t.challenge_exts(dig_v);
                let tau_i2 = t.challenge_exts(self.log_n);
                let beta = t.challenge_ext();
                let oh_deg = vec![3; dig_v + self.log_n + 1];
                let (z_oh, f_oh, q_oh) = zk_sumcheck::verify(BinExt::ZERO, oh_sc, &oh_deg, LABEL_OH_SC, t)
                    .ok_or(ShoutError::ProofShape)?;
                t.absorb_ext(LABEL_OH_FINALS, oh_finals);

                let eq_tm = eq_table(&tau_m);
                let eq_ti2 = eq_table(&tau_i2);
                let eq_zm = eq_table(&z_oh[..dig_v]);
                let eq_zi = eq_table(&z_oh[dig_v..dig_v + self.log_n]);
                let z_ob = z_oh[dig_v + self.log_n];
                let m_dot = (0..d).fold(BinExt::ZERO, |acc, m| acc ^ (eq_tm[m] * eq_zm[m]));
                let i2_dot = (0..n).fold(BinExt::ZERO, |acc, i| acc ^ (eq_ti2[i] * eq_zi[i]));
                let e_oh_eval = (BinExt::ONE ^ z_ob) * m_dot * i2_dot;
                let poly_val = eval_one_hot_poly(
                    oh_finals[0],
                    oh_finals[1],
                    oh_finals[2],
                    oh_finals[3],
                    oh_finals[4],
                    oh_finals[5],
                    beta,
                );
                if f_oh != e_oh_eval * poly_val {
                    return Err(ShoutError::OneHotFinal);
                }
                (Some(z_oh), Some(q_oh))
            }
            (ShoutDigitBase::Base2, None) => (None, None),
            _ => return Err(ShoutError::ProofShape),
        };

        // Step 3: verify final linear reduction over the full segment.
        let gamma = t.challenge_ext();
        let scale_rb0 = BinExt::ONE ^ r_rb;
        let mut target = proof.v_hat;
        let mut gpow = gamma;
        for m in 0..d {
            let mut c_const = BinExt::ZERO;
            if matches!(self.base, ShoutDigitBase::Base2) {
                c_const ^= scale_rb0 * (BinExt::ONE ^ r_k[m]);
            }
            if m > 0 {
                c_const ^= r_rb * eq_r_i[0];
            }
            target ^= gpow * (proof.prod_finals[m] ^ c_const);
            gpow *= gamma;
        }
        if let Some((_, oh_finals)) = &proof.one_hot {
            for &val in oh_finals {
                target ^= gpow * val;
                gpow *= gamma;
            }
        }

        let lin_deg = vec![2; dv + 1];
        let (rho, f_lin, q_lin) = zk_sumcheck::verify(target, &proof.linear, &lin_deg, LABEL_LIN_SC, t)
            .ok_or(ShoutError::ProofShape)?;
        t.absorb_ext(LABEL_SEG_VAL, &[proof.seg_val]);
        check_shout_blinding(self, &r_k_full, &r_i_full, z_oh_opt.as_deref(), &rho)?;

        // Analytically evaluate `W~(rho)` in `O(2^col_vars + N + 320 * (8 + d))`.
        let rho_data = &rho[..dv];
        let rho_b = rho[dv];
        let eq_col = eq_table(&rho_data[..cv]);
        let eq_row = eq_table(&rho_data[cv..cv + self.log_n]);
        let pad_hi = rho_data[cv + self.log_n..dv]
            .iter()
            .fold(BinExt::ONE, |acc, &x| acc * (BinExt::ONE ^ x));

        // Claim 0 (`val` columns).
        let val_col_dot = (0..VAL_BITS).fold(BinExt::ZERO, |acc, j| acc ^ (eq_tau_j[j] * eq_col[j]));
        let tau_row_dot = (0..n).fold(BinExt::ZERO, |acc, i| acc ^ (eq_tau_i[i] * eq_row[i]));
        let mut w0 = val_col_dot * tau_row_dot;

        let mut blind_slot_coeffs = vec![BinExt::ZERO; 8 + d];
        blind_slot_coeffs[0] ^= BinExt::ONE;

        // Claims `1..=d` (`prod_finals`).
        let ri_row_dot = (0..n).fold(BinExt::ZERO, |acc, i| acc ^ (eq_r_i[i] * eq_row[i]));
        let mut gpow = gamma;
        for m in 0..d {
            let col_dot = match self.base {
                ShoutDigitBase::Base4 => {
                    let eq_m = eq_table(&r_k[2 * m..2 * m + 2]);
                    (0..4).fold(BinExt::ZERO, |acc, u| acc ^ (eq_m[u] * eq_col[self.ra_col_offset(m, u)]))
                }
                ShoutDigitBase::Base2 => eq_col[self.ra_col_offset(m, 0)],
            };
            w0 ^= gpow * scale_rb0 * ri_row_dot * col_dot;
            if m == 0 {
                let s0 = gpow * r_rb * eq_r_i[0];
                blind_slot_coeffs[0] ^= s0 * eq_rk0;
                blind_slot_coeffs[1] ^= s0 * eq_rk1;
            }
            blind_slot_coeffs[2 + m] ^= gpow * r_rb * eq_r_i[1];
            gpow *= gamma;
        }

        // Claims for `Base4` 1-hotness.
        if let Some(z_oh) = &z_oh_opt {
            let dig_v = self.digit_vars();
            let eq_zm = eq_table(&z_oh[..dig_v]);
            let eq_zi = eq_table(&z_oh[dig_v..dig_v + self.log_n]);
            let z_ob = z_oh[dig_v + self.log_n];
            let scale_ob0 = BinExt::ONE ^ z_ob;
            let zi_row_dot = (0..n).fold(BinExt::ZERO, |acc, i| acc ^ (eq_zi[i] * eq_row[i]));
            let blind_scale = z_ob * eq_zm[0] * eq_zi[0];
            for c_idx in 0..6 {
                let col_dot = (0..d).fold(BinExt::ZERO, |acc, m| {
                    let col = if c_idx < 4 {
                        self.ra_col_offset(m, c_idx)
                    } else {
                        self.addr_col_offset(2 * m + (c_idx - 4))
                    };
                    acc ^ (eq_zm[m] * eq_col[col])
                });
                w0 ^= gpow * scale_ob0 * zi_row_dot * col_dot;
                blind_slot_coeffs[2 + d + c_idx] ^= gpow * blind_scale;
                gpow *= gamma;
            }
        }
        w0 *= pad_hi;

        let mut w1 = BinExt::ZERO;
        for (slot, &coeff) in blind_slot_coeffs.iter().enumerate() {
            if coeff != BinExt::ZERO {
                w1 ^= coeff * blind_elem_weight(rho_data, slot);
            }
        }
        let w_rho = ((BinExt::ONE ^ rho_b) * w0) ^ (rho_b * w1);
        if f_lin != w_rho * proof.seg_val {
            return Err(ShoutError::LinearFinal);
        }

        let mut queries = Vec::with_capacity(4);
        queries.push(q_k);
        queries.push(q_prod);
        if let Some(q_oh) = q_oh_opt {
            queries.push(q_oh);
        }
        queries.push(q_lin);

        let claim = self.build_claim(layout, &rho, proof.seg_val);
        Ok((vec![claim], queries))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::zk::{ZkSpineProver, ZkSpineVerifier};

    #[test]
    fn shout_multi_table_roundtrip_base4_and_base2() {
        // Two concatenated tables: 8-bit square table (16 entries) + XOR-const table (16 entries).
        let t0: Vec<u64> = (0..16u64).map(|x| x * x + 7).collect();
        let t1: Vec<u64> = (0..16u64).map(|x| (x * 0x9E37_79B9) ^ 0xA5A5_5A5A).collect();
        let table = ShoutTable::from_tables(&[t0, t1]);
        assert_eq!(table.log_k, 6); // 32 rounded to even log_k = 6 (64 entries, 3 base-4 digits)

        let queries: Vec<ShoutQuery> = (0..8)
            .map(|i| {
                let addr = if i % 2 == 0 {
                    table.global_addr(0, (i * 3) % 16)
                } else {
                    table.global_addr(1, (i * 5) % 16)
                };
                ShoutQuery { addr, val: table.read(addr) }
            })
            .collect();

        let mut rng = XofRng::from_seed([0x61; 32]);
        for base in [ShoutDigitBase::Base4, ShoutDigitBase::Base2] {
            let layout = Layout::new(&[("shout", ShoutZkCo::segment_vars(&table, 3, base))]).unwrap();
            let co = ShoutZkCo::new(&layout, "shout", &table, 3, base).unwrap();
            let mut data = vec![0u64; layout.words()];
            co.fill(&layout, &queries, &mut data, &mut rng);

            let shapes = vec![ZkCoProver::mask_degrees(&co, &layout)];
            let mut tp = BinTranscript::new(b"test-shout");
            let mut sp = ZkSpineProver::commit(layout.clone(), &data, &shapes, b"shout", &mut rng, &mut tp).unwrap();
            let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
            let opening = sp.open(&mut tp).unwrap();

            let mut tv = BinTranscript::new(b"test-shout");
            let mut sv = ZkSpineVerifier::new(layout.clone(), &shapes, &opening, b"shout", &mut tv).unwrap();
            sv.run(&co, &proof, &mut tv).unwrap();
            sv.finish(&opening, &mut tv).unwrap();
        }
    }

    /// Negative test: plant a Hamming-weight-3 indicator `[1, 1, 1, 0]` on digit 0 of query 0
    /// (which STILL satisfies `e_1 = 1 + 1 + 1 + 0 = 1` over `GF(2)`!) AND set `val_0 = T[0] ^ T[1] ^ T[2]`
    /// so the read-check sumcheck STILL passes! The verifier MUST reject specifically via `OneHotFinal`
    /// (`e_2 = 3 = 1 != 0`).
    #[test]
    fn shout_base4_rejects_hamming_weight_3_indicator() {
        let t0: Vec<u64> = vec![
            0x1111_2222_3333_4444,
            0x5555_6666_7777_8888,
            0x9999_AAAA_BBBB_CCCC,
            0xDDDD_EEEE_FFFF_0000,
        ];
        let table = ShoutTable::from_tables(&[t0]);
        assert_eq!(table.log_k, 2); // 1 base-4 digit!

        let queries = vec![
            ShoutQuery { addr: 0, val: table.read(0) },
            ShoutQuery { addr: 1, val: table.read(1) },
            ShoutQuery { addr: 2, val: table.read(2) },
            ShoutQuery { addr: 3, val: table.read(3) },
        ];

        let base = ShoutDigitBase::Base4;
        let layout = Layout::new(&[("shout", ShoutZkCo::segment_vars(&table, 2, base))]).unwrap();
        let co = ShoutZkCo::new(&layout, "shout", &table, 2, base).unwrap();
        let mut rng = XofRng::from_seed([0x77; 32]);
        let mut data = vec![0u64; layout.words()];
        co.fill(&layout, &queries, &mut data, &mut rng);

        // Plant Hamming-weight-3 `[1, 1, 1, 0]` in digit 0 of query 0:
        //   e_1 = 1 ^ 1 ^ 1 ^ 0 = 1 (passes naive sum check!)
        //   e_2 = 1 + 1 + 1 = 1 != 0 (caught by char-2 e_2 guard!)
        // Also adjust `val_0` to `T[0] ^ T[1] ^ T[2]` and `addr_0` to `(r1 ^ r3, r2 ^ r3) = (1, 1)`
        // so EVERY OTHER CHECK (read sumcheck, e_1, addr binding) passes!
        let set_bit = |words: &mut [u64], pos: usize, b: bool| write_bit(words, pos, b);
        set_bit(&mut data, co.indicator_bit_position(&layout, 0, 0, 0), true);
        set_bit(&mut data, co.indicator_bit_position(&layout, 0, 0, 1), true);
        set_bit(&mut data, co.indicator_bit_position(&layout, 0, 0, 2), true);
        set_bit(&mut data, co.indicator_bit_position(&layout, 0, 0, 3), false);
        set_bit(&mut data, co.addr_bit_position(&layout, 0, 0), true); // r1 ^ r3 = 1
        set_bit(&mut data, co.addr_bit_position(&layout, 0, 1), true); // r2 ^ r3 = 1
        let xor_val = table.read(0) ^ table.read(1) ^ table.read(2);
        for j in 0..VAL_BITS {
            set_bit(&mut data, co.val_bit_position(&layout, 0, j), ((xor_val >> j) & 1) == 1);
        }

        let shapes = vec![ZkCoProver::mask_degrees(&co, &layout)];
        let mut tp = BinTranscript::new(b"test-shout-hw3");
        let mut sp = ZkSpineProver::commit(layout.clone(), &data, &shapes, b"hw3", &mut rng, &mut tp).unwrap();
        let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        let mut tv = BinTranscript::new(b"test-shout-hw3");
        let mut sv = ZkSpineVerifier::new(layout.clone(), &shapes, &opening, b"hw3", &mut tv).unwrap();
        let err = sv.run(&co, &proof, &mut tv).unwrap_err();
        assert_eq!(err, crate::zk::ZkSpineError::Coprocessor(ShoutError::OneHotFinal));
    }
}
