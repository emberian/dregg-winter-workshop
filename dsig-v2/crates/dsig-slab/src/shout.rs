//! Binary Shout read-only table coprocessors ([`ShoutTable`], [`ShoutCo`], and [`ShoutZkCo`])
//! with explicit characteristic-2 exact 1-hotness verification.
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

use dsig_binfield::ext::pair_products_c02;
use dsig_binfield::poly::{eq_at_index, eq_eval, eq_table, fold, mle_eval, mle_eval_bits};
use dsig_binfield::zk_bitpcs::eq_spans_gf320;
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, RoundOracle, ZkSumcheckProof};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::Field;
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{prove_multivariate_with, transcript_channel, verify_rounds};

use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use crate::wiring::codec::{Reader, Writer};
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

const LABEL_PLAIN: &[u8] = b"dsig-spine/shout/plain";
const LABEL_PLAIN_VAL: &[u8] = b"dsig-spine/shout/plain/val";
const LABEL_PLAIN_K: &[u8] = b"dsig-spine/shout/plain/k";
const LABEL_PLAIN_EK: &[u8] = b"dsig-spine/shout/plain/ek";
const LABEL_PLAIN_PROD: &[u8] = b"dsig-spine/shout/plain/prod";
const LABEL_PLAIN_PROD_FINALS: &[u8] = b"dsig-spine/shout/plain/prod-finals";
const LABEL_PLAIN_OH: &[u8] = b"dsig-spine/shout/plain/oh";
const LABEL_PLAIN_OH_FINALS: &[u8] = b"dsig-spine/shout/plain/oh-finals";
const LABEL_PLAIN_LIN: &[u8] = b"dsig-spine/shout/plain/lin";
const LABEL_PLAIN_SEG: &[u8] = b"dsig-spine/shout/plain/seg";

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

#[inline]
fn read_bit(words: &[u64], idx: usize) -> bool {
    ((words[idx >> 6] >> (idx & 63)) & 1) == 1
}

#[inline]
fn write_bit(words: &mut [u64], idx: usize, val: bool) {
    let mask = 1u64 << (idx & 63);
    if val {
        words[idx >> 6] |= mask;
    } else {
        words[idx >> 6] &= !mask;
    }
}

#[inline]
fn ra_col_offset_for(base: ShoutDigitBase, digit: usize, u: usize) -> usize {
    match base {
        ShoutDigitBase::Base4 => VAL_BITS + 4 * digit + u,
        ShoutDigitBase::Base2 => {
            debug_assert_eq!(u, 0);
            VAL_BITS + digit
        }
    }
}

#[inline]
fn addr_col_offset_for(base: ShoutDigitBase, digits: usize, bit_idx: usize) -> usize {
    match base {
        ShoutDigitBase::Base4 => VAL_BITS + 4 * digits + bit_idx,
        ShoutDigitBase::Base2 => VAL_BITS + bit_idx,
    }
}

fn fill_queries_data(
    table: &ShoutTable,
    log_n: usize,
    base: ShoutDigitBase,
    cv: usize,
    queries: &[ShoutQuery],
    data_words: &mut [u64],
) {
    let n = 1usize << log_n;
    assert_eq!(queries.len(), n);
    data_words.fill(0);
    let d = table.digits(base);
    for (i, q) in queries.iter().enumerate() {
        assert!(q.addr < table.entries.len());
        let row_base = i << cv;
        for j in 0..VAL_BITS {
            write_bit(data_words, row_base + j, ((q.val >> j) & 1) == 1);
        }
        match base {
            ShoutDigitBase::Base4 => {
                for dig in 0..d {
                    let nibble = (q.addr >> (2 * dig)) & 3;
                    write_bit(data_words, row_base + ra_col_offset_for(base, dig, nibble), true);
                    write_bit(data_words, row_base + addr_col_offset_for(base, d, 2 * dig), (nibble & 1) == 1);
                    write_bit(data_words, row_base + addr_col_offset_for(base, d, 2 * dig + 1), (nibble & 2) == 2);
                }
            }
            ShoutDigitBase::Base2 => {
                for dig in 0..d {
                    write_bit(data_words, row_base + ra_col_offset_for(base, dig, 0), ((q.addr >> dig) & 1) == 1);
                }
            }
        }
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

/// Scatter `eq_tau_i[i]` into `E_k[k]` according to the ACTUAL committed indicator bits in `data_words`.
fn scatter_ek_data(
    table: &ShoutTable,
    log_n: usize,
    base: ShoutDigitBase,
    cv: usize,
    data_words: &[u64],
    eq_tau_i: &[BinExt],
) -> Vec<BinExt> {
    let k_size = 1usize << table.log_k;
    let n = 1usize << log_n;
    let d = table.digits(base);
    let mut ek = vec![BinExt::ZERO; k_size];
    for i in 0..n {
        let row_base = i << cv;
        let eti = eq_tau_i[i];
        match base {
            ShoutDigitBase::Base2 => {
                let mut addr = 0usize;
                for dig in 0..d {
                    if read_bit(data_words, row_base + ra_col_offset_for(base, dig, 0)) {
                        addr |= 1usize << dig;
                    }
                }
                ek[addr] ^= eti;
            }
            ShoutDigitBase::Base4 => {
                let mut addrs = vec![0usize];
                for dig in 0..d {
                    let mut active = [false; 4];
                    for u in 0..4 {
                        active[u] = read_bit(data_words, row_base + ra_col_offset_for(base, dig, u));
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

#[inline]
fn quad_next_claim(claim: BinExt, [c0, c2]: [BinExt; 2], r: BinExt) -> BinExt {
    c0 ^ (r * ((claim ^ c2) ^ (c2 * r)))
}

fn prove_quad(
    mut a: Vec<BinExt>,
    mut b: Vec<BinExt>,
    label: &[u8],
    t: &mut BinTranscript,
) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt, BinExt) {
    assert_eq!(a.len(), b.len());
    assert!(a.len().is_power_of_two());
    let vars = a.len().trailing_zeros() as usize;
    let mut rounds = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);
    for _ in 0..vars {
        let msg = pair_products_c02(&a, &b);
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        rounds.push(msg);
        point.push(r);
        a = fold(&a, r);
        b = fold(&b, r);
    }
    (rounds, point, a[0], b[0])
}

fn verify_quad(
    mut claim: BinExt,
    rounds: &[[BinExt; 2]],
    expected_vars: usize,
    label: &[u8],
    t: &mut BinTranscript,
) -> Option<(Vec<BinExt>, BinExt)> {
    if rounds.len() != expected_vars {
        return None;
    }
    let mut point = Vec::with_capacity(expected_vars);
    for &msg in rounds {
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        claim = quad_next_claim(claim, msg, r);
        point.push(r);
    }
    Some((point, claim))
}

fn write_quad_rounds(w: &mut Writer, rounds: &[[BinExt; 2]]) {
    w.u32(rounds.len());
    for pair in rounds {
        w.exts(pair);
    }
}

fn read_quad_rounds(r: &mut Reader<'_>) -> Option<Vec<[BinExt; 2]>> {
    let count = r.u32()?;
    let elems = r.exts(count.checked_mul(2)?)?;
    Some(elems.chunks_exact(2).map(|c| [c[0], c[1]]).collect())
}

// ------------------------------------------------------------------------------------------------
// Transparent Binary Shout coprocessor (`ShoutCo`)
// ------------------------------------------------------------------------------------------------

/// Transparent proof emitted by [`ShoutCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShoutProof {
    /// `val~(tau_j, tau_i)`.
    pub val_claim: BinExt,
    /// `log_k` degree-2 rounds (`[c0, c2]` per round).
    pub k_rounds: Vec<[BinExt; 2]>,
    /// `E~(r_k)`.
    pub ek_val: BinExt,
    /// `log_n` degree-`(d + 1)` product sumcheck rounds.
    pub prod_rounds: Vec<Vec<BinExt>>,
    /// `[R_0~(r_i), ..., R_{d-1}~(r_i)]`.
    pub prod_finals: Vec<BinExt>,
    /// Present iff `base == ShoutDigitBase::Base4`: char-2 `(e_1 = 1, e_2 = 0)` + addr binding.
    pub one_hot: Option<(Vec<Vec<BinExt>>, [BinExt; 6])>,
    /// `segment_vars` degree-2 linear reduction rounds (`[c0, c2]` per round).
    pub lin_rounds: Vec<[BinExt; 2]>,
    /// Final committed segment evaluation `m_seg~(rho)`.
    pub seg_val: BinExt,
}

impl ShoutProof {
    pub fn byte_len(&self) -> usize {
        let prod_elems: usize = self.prod_rounds.iter().map(Vec::len).sum();
        let oh_elems: usize = self.one_hot.as_ref().map_or(0, |(rs, _)| rs.iter().map(Vec::len).sum::<usize>() + 6);
        BIN_EXT_BYTES * (3 + 2 * self.k_rounds.len() + prod_elems + self.prod_finals.len() + oh_elems + 2 * self.lin_rounds.len())
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::default();
        w.ext(self.val_claim);
        write_quad_rounds(&mut w, &self.k_rounds);
        w.ext(self.ek_val);
        w.rounds(&self.prod_rounds);
        w.u32(self.prod_finals.len());
        w.exts(&self.prod_finals);
        match &self.one_hot {
            None => w.0.push(0),
            Some((rounds, finals)) => {
                w.0.push(1);
                w.rounds(rounds);
                w.exts(finals);
            }
        }
        write_quad_rounds(&mut w, &self.lin_rounds);
        w.ext(self.seg_val);
        w.0
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let val_claim = r.ext()?;
        let k_rounds = read_quad_rounds(&mut r)?;
        let ek_val = r.ext()?;
        let prod_rounds = r.rounds()?;
        let d = r.u32()?;
        let prod_finals = r.exts(d)?;
        let (&tag, rest) = r.0.split_first()?;
        r.0 = rest;
        let one_hot = match tag {
            0 => None,
            1 => {
                let rounds = r.rounds()?;
                let finals: [BinExt; 6] = r.exts(6)?.try_into().ok()?;
                Some((rounds, finals))
            }
            _ => return None,
        };
        let lin_rounds = read_quad_rounds(&mut r)?;
        let seg_val = r.ext()?;
        r.finish()?;
        Some(Self { val_claim, k_rounds, ek_val, prod_rounds, prod_finals, one_hot, lin_rounds, seg_val })
    }
}

/// Transparent Binary Shout read-only table coprocessor on one `(col_vars + log_n).max(6)`-bit
/// segment (zero blinding half).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShoutCo<'a> {
    pub table: &'a ShoutTable,
    pub log_n: usize,
    pub base: ShoutDigitBase,
    pub seg: SegId,
}

impl<'a> ShoutCo<'a> {
    pub fn col_vars(table: &ShoutTable, base: ShoutDigitBase) -> usize {
        ShoutZkCo::col_vars(table, base)
    }

    pub fn segment_vars(table: &ShoutTable, log_n: usize, base: ShoutDigitBase) -> usize {
        (Self::col_vars(table, base) + log_n).max(6)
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

    fn cv(&self) -> usize {
        Self::col_vars(self.table, self.base)
    }

    fn sv(&self) -> usize {
        Self::segment_vars(self.table, self.log_n, self.base)
    }

    fn digits(&self) -> usize {
        self.table.digits(self.base)
    }

    fn digit_vars(&self) -> usize {
        self.digits().max(1).next_power_of_two().trailing_zeros().max(1) as usize
    }

    pub fn val_bit_position(&self, layout: &Layout, query_idx: usize, bit_idx: usize) -> usize {
        assert!(query_idx < (1usize << self.log_n) && bit_idx < VAL_BITS);
        layout.position(self.seg, (query_idx << self.cv()) + bit_idx)
    }

    pub fn addr_bit_position(&self, layout: &Layout, query_idx: usize, bit_idx: usize) -> usize {
        assert!(query_idx < (1usize << self.log_n) && bit_idx < self.table.log_k);
        layout.position(self.seg, (query_idx << self.cv()) + addr_col_offset_for(self.base, self.digits(), bit_idx))
    }

    pub fn indicator_bit_position(&self, layout: &Layout, query_idx: usize, digit: usize, u: usize) -> usize {
        assert!(query_idx < (1usize << self.log_n) && digit < self.digits());
        layout.position(self.seg, (query_idx << self.cv()) + ra_col_offset_for(self.base, digit, u))
    }

    pub fn fill(&self, layout: &Layout, queries: &[ShoutQuery], table_words: &mut [u64]) {
        let seg_words = &mut table_words[layout.word_range(self.seg)];
        fill_queries_data(self.table, self.log_n, self.base, self.cv(), queries, seg_words);
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(Vec<BinExt>, Vec<BinExt>), ShoutError> {
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != self.sv()) {
            return Err(ShoutError::Segment);
        }
        let base_tag = match self.base {
            ShoutDigitBase::Base4 => 4u8,
            ShoutDigitBase::Base2 => 2u8,
        };
        t.absorb(LABEL_PLAIN, &self.table.digest);
        t.absorb(LABEL_PLAIN, &[base_tag, self.log_n as u8]);
        t.absorb(LABEL_PLAIN, &(self.seg.0 as u64).to_le_bytes());
        Ok((t.challenge_exts(VAL_BIT_VARS), t.challenge_exts(self.log_n)))
    }
}

impl CoProver for ShoutCo<'_> {
    type Proof = ShoutProof;
    type Error = ShoutError;

    fn prove(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(ShoutProof, Vec<Claim>), ShoutError> {
        let (tau_j, tau_i) = self.bind(table.layout, t)?;
        let data_words = table.segment(self.seg);
        let n = 1usize << self.log_n;
        let cv = self.cv();
        let sv = self.sv();
        let d = self.digits();
        let eq_tau_j = eq_table(&tau_j);
        let eq_tau_i = eq_table(&tau_i);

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
        t.absorb_ext(LABEL_PLAIN_VAL, &[val_claim]);

        // Step 1a: `k`-sumcheck (`log_k` vars, degree 2).
        let t_tau = fold_public_table(self.table, &eq_tau_j);
        let ek = scatter_ek_data(self.table, self.log_n, self.base, cv, data_words, &eq_tau_i);
        let (k_rounds, r_k, _, ek_val) = prove_quad(t_tau, ek, LABEL_PLAIN_K, t);
        t.absorb_ext(LABEL_PLAIN_EK, &[ek_val]);

        // Step 1b: `i`-product sumcheck (`log_n` vars, degree `d + 1`).
        let mut prod_tables = Vec::with_capacity(d + 1);
        prod_tables.push(eq_tau_i.clone());
        let mut digit_eqs: Vec<[BinExt; 4]> = Vec::with_capacity(d);
        for m in 0..d {
            match self.base {
                ShoutDigitBase::Base4 => {
                    let eq_m = eq_table(&r_k[2 * m..2 * m + 2]);
                    digit_eqs.push([eq_m[0], eq_m[1], eq_m[2], eq_m[3]]);
                    let col: Vec<BinExt> = (0..n)
                        .map(|i| {
                            let row_base = i << cv;
                            (0..4)
                                .filter(|&u| read_bit(data_words, row_base + ra_col_offset_for(self.base, m, u)))
                                .fold(BinExt::ZERO, |acc, u| acc ^ eq_m[u])
                        })
                        .collect();
                    prod_tables.push(col);
                }
                ShoutDigitBase::Base2 => {
                    let c0 = BinExt::ONE ^ r_k[m];
                    digit_eqs.push([c0, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO]);
                    let col: Vec<BinExt> = (0..n)
                        .map(|i| {
                            let bit = read_bit(data_words, (i << cv) + ra_col_offset_for(self.base, m, 0));
                            c0 ^ BinExt::from_bit(bit)
                        })
                        .collect();
                    prod_tables.push(col);
                }
            }
        }
        let mut prod_rounds = Vec::with_capacity(self.log_n);
        let (r_i, prod_fin) = prove_multivariate_with(
            prod_tables,
            d + 1,
            |v: &[BinExt]| v.iter().copied().fold(BinExt::ONE, |acc, x| acc * x),
            transcript_channel(t.inner_mut(), LABEL_PLAIN_PROD, &mut prod_rounds),
        );
        let prod_finals = prod_fin[1..].to_vec();
        t.absorb_ext(LABEL_PLAIN_PROD_FINALS, &prod_finals);

        // Step 2 (`Base4` only): char-2 `(e_1 = 1, e_2 = 0)` + address binding zerocheck.
        let (one_hot, z_oh_opt) = if matches!(self.base, ShoutDigitBase::Base4) {
            let dig_v = self.digit_vars();
            let tau_m = t.challenge_exts(dig_v);
            let tau_i2 = t.challenge_exts(self.log_n);
            let beta = t.challenge_ext();
            let eq_tm = eq_table(&tau_m);
            let eq_ti2 = eq_table(&tau_i2);
            let size = 1usize << (dig_v + self.log_n);
            let mut tables = vec![vec![BinExt::ZERO; size]; 7];
            for i in 0..n {
                let row_base = i << cv;
                let eti = eq_ti2[i];
                for m in 0..d {
                    let idx = (i << dig_v) | m;
                    tables[0][idx] = eti * eq_tm[m];
                    for u in 0..4 {
                        tables[1 + u][idx] =
                            BinExt::from_bit(read_bit(data_words, row_base + ra_col_offset_for(self.base, m, u)));
                    }
                    tables[5][idx] =
                        BinExt::from_bit(read_bit(data_words, row_base + addr_col_offset_for(self.base, d, 2 * m)));
                    tables[6][idx] =
                        BinExt::from_bit(read_bit(data_words, row_base + addr_col_offset_for(self.base, d, 2 * m + 1)));
                }
            }
            let mut oh_rounds = Vec::with_capacity(dig_v + self.log_n);
            let (zp, fin) = prove_multivariate_with(
                tables,
                3,
                move |v: &[BinExt]| v[0] * eval_one_hot_poly(v[1], v[2], v[3], v[4], v[5], v[6], beta),
                transcript_channel(t.inner_mut(), LABEL_PLAIN_OH, &mut oh_rounds),
            );
            let oh_finals: [BinExt; 6] = core::array::from_fn(|c| fin[1 + c]);
            t.absorb_ext(LABEL_PLAIN_OH_FINALS, &oh_finals);
            (Some((oh_rounds, oh_finals)), Some(zp))
        } else {
            (None, None)
        };

        // Step 3: Final linear reduction over `sv` variables.
        let gamma = t.challenge_ext();
        let eq_r_i = eq_table(&r_i);
        let seg_size = 1usize << sv;
        let mut w_tbl = vec![BinExt::ZERO; seg_size];

        for i in 0..n {
            let row_base = i << cv;
            let eti = eq_tau_i[i];
            for j in 0..VAL_BITS {
                w_tbl[row_base + j] ^= eti * eq_tau_j[j];
            }
        }
        let mut gpow = gamma;
        for m in 0..d {
            match self.base {
                ShoutDigitBase::Base4 => {
                    for i in 0..n {
                        let row_base = i << cv;
                        let s = gpow * eq_r_i[i];
                        for u in 0..4 {
                            w_tbl[row_base + ra_col_offset_for(self.base, m, u)] ^= s * digit_eqs[m][u];
                        }
                    }
                }
                ShoutDigitBase::Base2 => {
                    for i in 0..n {
                        let row_base = i << cv;
                        w_tbl[row_base + ra_col_offset_for(self.base, m, 0)] ^= gpow * eq_r_i[i];
                    }
                }
            }
            gpow *= gamma;
        }
        if let Some(z_oh) = &z_oh_opt {
            let dig_v = self.digit_vars();
            let eq_zm = eq_table(&z_oh[..dig_v]);
            let eq_zi = eq_table(&z_oh[dig_v..]);
            for c_idx in 0..6 {
                for i in 0..n {
                    let row_base = i << cv;
                    let si = gpow * eq_zi[i];
                    for m in 0..d {
                        let col = if c_idx < 4 {
                            ra_col_offset_for(self.base, m, c_idx)
                        } else {
                            addr_col_offset_for(self.base, d, 2 * m + (c_idx - 4))
                        };
                        w_tbl[row_base + col] ^= si * eq_zm[m];
                    }
                }
                gpow *= gamma;
            }
        }

        let m_tbl: Vec<BinExt> = (0..seg_size).map(|idx| BinExt::from_bit(read_bit(data_words, idx))).collect();
        let (lin_rounds, rho, _, seg_val) = prove_quad(w_tbl, m_tbl, LABEL_PLAIN_LIN, t);
        debug_assert_eq!(seg_val, mle_eval_bits(data_words, &rho));
        t.absorb_ext(LABEL_PLAIN_SEG, &[seg_val]);

        let claim = (table.layout.lift(self.seg, &rho), seg_val);
        Ok((ShoutProof { val_claim, k_rounds, ek_val, prod_rounds, prod_finals, one_hot, lin_rounds, seg_val }, vec![claim]))
    }
}

impl CoVerifier for ShoutCo<'_> {
    type Proof = ShoutProof;
    type Error = ShoutError;

    fn verify(&self, layout: &Layout, proof: &ShoutProof, t: &mut BinTranscript) -> Result<Vec<Claim>, ShoutError> {
        let (tau_j, tau_i) = self.bind(layout, t)?;
        let cv = self.cv();
        let sv = self.sv();
        let d = self.digits();
        if proof.prod_finals.len() != d || proof.one_hot.is_some() != matches!(self.base, ShoutDigitBase::Base4) {
            return Err(ShoutError::ProofShape);
        }

        let eq_tau_j = eq_table(&tau_j);
        t.absorb_ext(LABEL_PLAIN_VAL, &[proof.val_claim]);

        // Step 1a: verify `k`-sumcheck.
        let (r_k, f_k) = verify_quad(proof.val_claim, &proof.k_rounds, self.table.log_k, LABEL_PLAIN_K, t)
            .ok_or(ShoutError::ProofShape)?;
        t.absorb_ext(LABEL_PLAIN_EK, &[proof.ek_val]);

        let t_tau = fold_public_table(self.table, &eq_tau_j);
        let t_rk = mle_eval(&t_tau, &r_k);
        if f_k != t_rk * proof.ek_val {
            return Err(ShoutError::KFinal);
        }

        // Step 1b: verify `i`-product sumcheck.
        let (r_i, f_prod) =
            verify_rounds(t.inner_mut(), LABEL_PLAIN_PROD, proof.ek_val, &proof.prod_rounds, self.log_n, d + 1)
                .ok_or(ShoutError::ProofShape)?;
        t.absorb_ext(LABEL_PLAIN_PROD_FINALS, &proof.prod_finals);

        let prod_val = proof.prod_finals.iter().copied().fold(BinExt::ONE, |acc, x| acc * x);
        if f_prod != eq_eval(&tau_i, &r_i) * prod_val {
            return Err(ShoutError::ProdFinal);
        }

        // Step 2 (`Base4` only): verify 1-hotness + address binding zerocheck.
        let z_oh_opt = match (self.base, &proof.one_hot) {
            (ShoutDigitBase::Base4, Some((oh_rounds, oh_finals))) => {
                let dig_v = self.digit_vars();
                let tau_m = t.challenge_exts(dig_v);
                let tau_i2 = t.challenge_exts(self.log_n);
                let beta = t.challenge_ext();
                let (z_oh, f_oh) =
                    verify_rounds(t.inner_mut(), LABEL_PLAIN_OH, BinExt::ZERO, oh_rounds, dig_v + self.log_n, 3)
                        .ok_or(ShoutError::ProofShape)?;
                t.absorb_ext(LABEL_PLAIN_OH_FINALS, oh_finals);

                let eq_tm = eq_table(&tau_m);
                let eq_zm = eq_table(&z_oh[..dig_v]);
                let m_dot = (0..d).fold(BinExt::ZERO, |acc, m| acc ^ (eq_tm[m] * eq_zm[m]));
                let i2_dot = eq_eval(&tau_i2, &z_oh[dig_v..]);
                let poly_val = eval_one_hot_poly(
                    oh_finals[0],
                    oh_finals[1],
                    oh_finals[2],
                    oh_finals[3],
                    oh_finals[4],
                    oh_finals[5],
                    beta,
                );
                if f_oh != (m_dot * i2_dot) * poly_val {
                    return Err(ShoutError::OneHotFinal);
                }
                Some(z_oh)
            }
            (ShoutDigitBase::Base2, None) => None,
            _ => return Err(ShoutError::ProofShape),
        };

        // Step 3: verify final linear reduction over `sv` variables.
        let gamma = t.challenge_ext();
        let mut target = proof.val_claim;
        let mut gpow = gamma;
        for m in 0..d {
            let c_const = match self.base {
                ShoutDigitBase::Base4 => BinExt::ZERO,
                ShoutDigitBase::Base2 => BinExt::ONE ^ r_k[m],
            };
            target ^= gpow * (proof.prod_finals[m] ^ c_const);
            gpow *= gamma;
        }
        if let Some((_, oh_finals)) = &proof.one_hot {
            for &v in oh_finals {
                target ^= gpow * v;
                gpow *= gamma;
            }
        }

        let (rho, f_lin) = verify_quad(target, &proof.lin_rounds, sv, LABEL_PLAIN_LIN, t)
            .ok_or(ShoutError::ProofShape)?;
        t.absorb_ext(LABEL_PLAIN_SEG, &[proof.seg_val]);

        let eq_col = eq_table(&rho[..cv]);
        let rho_row = &rho[cv..cv + self.log_n];
        let pad_hi = rho[cv + self.log_n..].iter().fold(BinExt::ONE, |acc, &x| acc * (BinExt::ONE ^ x));

        let val_col_dot = (0..VAL_BITS).fold(BinExt::ZERO, |acc, j| acc ^ (eq_tau_j[j] * eq_col[j]));
        let mut w_rho = val_col_dot * eq_eval(&tau_i, rho_row);

        let ri_row_dot = eq_eval(&r_i, rho_row);
        let mut gpow = gamma;
        for m in 0..d {
            let col_dot = match self.base {
                ShoutDigitBase::Base4 => {
                    let eq_m = eq_table(&r_k[2 * m..2 * m + 2]);
                    (0..4).fold(BinExt::ZERO, |acc, u| acc ^ (eq_m[u] * eq_col[ra_col_offset_for(self.base, m, u)]))
                }
                ShoutDigitBase::Base2 => eq_col[ra_col_offset_for(self.base, m, 0)],
            };
            w_rho ^= gpow * ri_row_dot * col_dot;
            gpow *= gamma;
        }
        if let Some(z_oh) = &z_oh_opt {
            let dig_v = self.digit_vars();
            let eq_zm = eq_table(&z_oh[..dig_v]);
            let zi_row_dot = eq_eval(&z_oh[dig_v..], rho_row);
            for c_idx in 0..6 {
                let col_dot = (0..d).fold(BinExt::ZERO, |acc, m| {
                    let col = if c_idx < 4 {
                        ra_col_offset_for(self.base, m, c_idx)
                    } else {
                        addr_col_offset_for(self.base, d, 2 * m + (c_idx - 4))
                    };
                    acc ^ (eq_zm[m] * eq_col[col])
                });
                w_rho ^= gpow * zi_row_dot * col_dot;
                gpow *= gamma;
            }
        }
        w_rho *= pad_hi;

        if f_lin != w_rho * proof.seg_val {
            return Err(ShoutError::LinearFinal);
        }

        Ok(vec![(layout.lift(self.seg, &rho), proof.seg_val)])
    }
}

// ------------------------------------------------------------------------------------------------
// Zero-knowledge Binary Shout coprocessor (`ShoutZkCo`)
// ------------------------------------------------------------------------------------------------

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

/// Read the `slot`-th 320-bit blinding element from `blind_words` (contiguous bits `320*slot..320*(slot+1)`).
pub(crate) fn read_blind_elem(blind_words: &[u64], slot: usize) -> BinExt {
    let base_word = 5 * slot;
    BinExt(core::array::from_fn(|k| GF2_64(blind_words[base_word + k])))
}

/// Analytical `sum_{t=0}^{319} basis(t) * eq(rho_data, 320 * slot + t)`.
pub(crate) fn blind_elem_weight(rho_data: &[BinExt], slot: usize) -> BinExt {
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
        ra_col_offset_for(self.base, digit, u)
    }

    fn addr_col_offset(&self, bit_idx: usize) -> usize {
        addr_col_offset_for(self.base, self.digits(), bit_idx)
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
        let range = layout.word_range(self.seg);
        let half_words = 1usize << (self.my_data_vars() - 6);
        assert_eq!(range.len(), 2 * half_words);
        let seg_words = &mut table_words[range];
        fill_queries_data(self.table, self.log_n, self.base, self.my_col_vars(), queries, &mut seg_words[..half_words]);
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

/// Degree-3 characteristic-2 1-hotness + address-binding zerocheck oracle.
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

        let r_read = read_blind_elem(blind_words, 0);
        let r_ek = read_blind_elem(blind_words, 1);
        let r_prod: Vec<BinExt> = (0..d).map(|m| read_blind_elem(blind_words, 2 + m)).collect();
        let r_oh: [BinExt; 6] = core::array::from_fn(|c| read_blind_elem(blind_words, 2 + d + c));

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

        let k_size = 1usize << self.table.log_k;
        let t_tau = fold_public_table(self.table, &eq_tau_j);
        let ek = scatter_ek_data(self.table, self.log_n, self.base, cv, data_words, &eq_tau_i);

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
            factors[m][n] = if m == 0 { (eq_rk0 * r_read) ^ (eq_rk1 * r_ek) } else { BinExt::ONE };
            factors[m][n + 1] = r_prod[m];
        }

        let mut prod_oracle = ShoutProdOracle { e: e_prod, factors };
        let prod_deg = vec![d + 1; self.log_n + 1];
        let (prod_sumcheck, r_i_full) =
            zk_sumcheck::prove(ek_val, &mut prod_oracle, &prod_deg, &masks[1], LABEL_PROD_SC, t);
        let prod_finals: Vec<BinExt> = prod_oracle.factors.iter().map(|f| f[0]).collect();
        t.absorb_ext(LABEL_PROD_FINALS, &prod_finals);

        let (one_hot, z_oh_opt) = if matches!(self.base, ShoutDigitBase::Base4) {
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
            (Some((oh_sc, oh_finals)), Some(z_oh))
        } else {
            (None, None)
        };

        let gamma = t.challenge_ext();
        let r_i = &r_i_full[..self.log_n];
        let r_rb = r_i_full[self.log_n];
        let eq_r_i = eq_table(r_i);
        let scale_rb0 = BinExt::ONE ^ r_rb;

        let seg_size = 1usize << (dv + 1);
        let seg_half = seg_size / 2;
        let mut w_tbl = vec![BinExt::ZERO; seg_size];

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
        let cv = self.my_col_vars();
        let dv = self.my_data_vars();
        let d = self.digits();
        if proof.prod_finals.len() != d {
            return Err(ShoutError::ProofShape);
        }

        let eq_tau_j = eq_table(&tau_j);
        t.absorb_ext(LABEL_VHAT, &[proof.v_hat]);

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

        let prod_deg = vec![d + 1; self.log_n + 1];
        let (r_i_full, f_prod, q_prod) =
            zk_sumcheck::verify(proof.ek_val, &proof.prod_sumcheck, &prod_deg, LABEL_PROD_SC, t)
                .ok_or(ShoutError::ProofShape)?;
        t.absorb_ext(LABEL_PROD_FINALS, &proof.prod_finals);

        let r_i = &r_i_full[..self.log_n];
        let r_rb = r_i_full[self.log_n];
        let eq_r_i = eq_table(r_i);
        let i_dot = eq_eval(&tau_i, r_i);
        let e_prod_eval = ((BinExt::ONE ^ r_rb) * (BinExt::ONE ^ r_kb) * i_dot) ^ (r_rb * r_kb * eq_r_i[0]);
        let prod_val = proof.prod_finals.iter().copied().fold(BinExt::ONE, |acc, x| acc * x);
        if f_prod != e_prod_eval * prod_val {
            return Err(ShoutError::ProdFinal);
        }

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
                let eq_zm = eq_table(&z_oh[..dig_v]);
                let z_i = &z_oh[dig_v..dig_v + self.log_n];
                let z_ob = z_oh[dig_v + self.log_n];
                let m_dot = (0..d).fold(BinExt::ZERO, |acc, m| acc ^ (eq_tm[m] * eq_zm[m]));
                let i2_dot = eq_eval(&tau_i2, z_i);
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

        let rho_data = &rho[..dv];
        let rho_b = rho[dv];
        let eq_col = eq_table(&rho_data[..cv]);
        let rho_row = &rho_data[cv..cv + self.log_n];
        let pad_hi = rho_data[cv + self.log_n..dv]
            .iter()
            .fold(BinExt::ONE, |acc, &x| acc * (BinExt::ONE ^ x));

        let val_col_dot = (0..VAL_BITS).fold(BinExt::ZERO, |acc, j| acc ^ (eq_tau_j[j] * eq_col[j]));
        let tau_row_dot = eq_eval(&tau_i, rho_row);
        let mut w0 = val_col_dot * tau_row_dot;

        let mut blind_slot_coeffs = vec![BinExt::ZERO; 8 + d];
        blind_slot_coeffs[0] ^= BinExt::ONE;

        let ri_row_dot = eq_eval(r_i, rho_row);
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

        if let Some(z_oh) = &z_oh_opt {
            let dig_v = self.digit_vars();
            let eq_zm = eq_table(&z_oh[..dig_v]);
            let z_i = &z_oh[dig_v..dig_v + self.log_n];
            let z_ob = z_oh[dig_v + self.log_n];
            let scale_ob0 = BinExt::ONE ^ z_ob;
            let zi_row_dot = eq_eval(z_i, rho_row);
            let blind_scale = z_ob * eq_zm[0] * eq_at_index(z_i, 0);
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
    use crate::slab::{SlabError, SlabProver, SlabVerifier};
    use crate::zk::{ZkSlabProver, ZkSlabVerifier};
    use dsig_binfield::BinTarget;

    #[test]
    fn transparent_shout_co_roundtrip_codec_and_rejections() {
        let t0: Vec<u64> = (0..16u64).map(|x| x.wrapping_mul(x).wrapping_add(7)).collect();
        let t1: Vec<u64> = (0..16u64).map(|x| x.wrapping_mul(0x9E37_79B9) ^ 0xA5A5_5A5A).collect();
        let table = ShoutTable::from_tables(&[t0, t1]);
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

        let mut rng = XofRng::from_seed([0x62; 32]);
        for base in [ShoutDigitBase::Base4, ShoutDigitBase::Base2] {
            assert!(ShoutCo::segment_vars(&table, 3, base) < ShoutZkCo::segment_vars(&table, 3, base));
            let layout = Layout::new(&[("shout", ShoutCo::segment_vars(&table, 3, base))]).unwrap();
            let co = ShoutCo::new(&layout, "shout", &table, 3, base).unwrap();
            let mut words = vec![0u64; layout.words()];
            co.fill(&layout, &queries, &mut words);

            let mut tp = BinTranscript::new(b"test-shout-plain");
            let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Classical128, b"s", &mut tp).unwrap();
            let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
            let opening = sp.open(&mut tp).unwrap();

            let raw = proof.to_bytes();
            let dec = ShoutProof::from_bytes(&raw).expect("decodes");
            assert_eq!(dec, proof);
            assert!(ShoutProof::from_bytes(&raw[..raw.len() - 1]).is_none());
            assert!(ShoutProof::from_bytes(&[raw.as_slice(), &[0]].concat()).is_none());

            let mut tv = BinTranscript::new(b"test-shout-plain");
            let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, b"s", &mut tv).unwrap();
            sv.run(&co, &dec, &mut tv).unwrap();
            sv.finish(&opening.pcs, &mut tv).unwrap();

            // Mutated lookup value must be rejected!
            let mut bad_words = words;
            let p = co.val_bit_position(&layout, 3, 19);
            bad_words[p / 64] ^= 1 << (p % 64);
            let mut tp2 = BinTranscript::new(b"test-shout-plain-bad");
            let mut sp2 = SlabProver::commit(layout.clone(), bad_words, BinTarget::Classical128, b"s", &mut tp2).unwrap();
            let bad_proof = sp2.run(&co, &mut rng, &mut tp2).unwrap();
            let bad_opening = sp2.open(&mut tp2).unwrap();
            let mut tv2 = BinTranscript::new(b"test-shout-plain-bad");
            let mut sv2 = SlabVerifier::new(layout, &bad_opening.commitment, BinTarget::Classical128, b"s", &mut tv2).unwrap();
            assert_eq!(sv2.run(&co, &bad_proof, &mut tv2), Err(SlabError::Coprocessor(ShoutError::KFinal)));
        }

        // Hamming-weight-3 indicator forgery must be rejected via `OneHotFinal` on transparent `ShoutCo`!
        let small = ShoutTable::from_tables(&[vec![
            0x1111_2222_3333_4444,
            0x5555_6666_7777_8888,
            0x9999_AAAA_BBBB_CCCC,
            0xDDDD_EEEE_FFFF_0000,
        ]]);
        let qs: Vec<ShoutQuery> = (0..4).map(|a| ShoutQuery { addr: a, val: small.read(a) }).collect();
        let layout = Layout::new(&[("shout", ShoutCo::segment_vars(&small, 2, ShoutDigitBase::Base4))]).unwrap();
        let co = ShoutCo::new(&layout, "shout", &small, 2, ShoutDigitBase::Base4).unwrap();
        let mut words = vec![0u64; layout.words()];
        co.fill(&layout, &qs, &mut words);
        write_bit(&mut words, co.indicator_bit_position(&layout, 0, 0, 0), true);
        write_bit(&mut words, co.indicator_bit_position(&layout, 0, 0, 1), true);
        write_bit(&mut words, co.indicator_bit_position(&layout, 0, 0, 2), true);
        write_bit(&mut words, co.indicator_bit_position(&layout, 0, 0, 3), false);
        write_bit(&mut words, co.addr_bit_position(&layout, 0, 0), true);
        write_bit(&mut words, co.addr_bit_position(&layout, 0, 1), true);
        let xor_val = small.read(0) ^ small.read(1) ^ small.read(2);
        for j in 0..VAL_BITS {
            write_bit(&mut words, co.val_bit_position(&layout, 0, j), ((xor_val >> j) & 1) == 1);
        }
        let mut tp = BinTranscript::new(b"test-shout-plain-hw3");
        let mut sp = SlabProver::commit(layout.clone(), words, BinTarget::Classical128, b"h", &mut tp).unwrap();
        let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();
        let mut tv = BinTranscript::new(b"test-shout-plain-hw3");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Classical128, b"h", &mut tv).unwrap();
        assert_eq!(sv.run(&co, &proof, &mut tv), Err(SlabError::Coprocessor(ShoutError::OneHotFinal)));
    }

    #[test]
    fn shout_multi_table_roundtrip_base4_and_base2() {
        let t0: Vec<u64> = (0..16u64).map(|x| x * x + 7).collect();
        let t1: Vec<u64> = (0..16u64).map(|x| (x * 0x9E37_79B9) ^ 0xA5A5_5A5A).collect();
        let table = ShoutTable::from_tables(&[t0, t1]);
        assert_eq!(table.log_k, 6);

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
            let mut sp = ZkSlabProver::commit(layout.clone(), &data, &shapes, b"shout", &mut rng, &mut tp).unwrap();
            let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
            let opening = sp.open(&mut tp).unwrap();

            let mut tv = BinTranscript::new(b"test-shout");
            let mut sv = ZkSlabVerifier::new(layout.clone(), &shapes, &opening, b"shout", &mut tv).unwrap();
            sv.run(&co, &proof, &mut tv).unwrap();
            sv.finish(&opening, &mut tv).unwrap();
        }
    }

    #[test]
    fn shout_base4_rejects_hamming_weight_3_indicator() {
        let t0: Vec<u64> = vec![
            0x1111_2222_3333_4444,
            0x5555_6666_7777_8888,
            0x9999_AAAA_BBBB_CCCC,
            0xDDDD_EEEE_FFFF_0000,
        ];
        let table = ShoutTable::from_tables(&[t0]);
        assert_eq!(table.log_k, 2);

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

        let set_bit = |words: &mut [u64], pos: usize, b: bool| write_bit(words, pos, b);
        set_bit(&mut data, co.indicator_bit_position(&layout, 0, 0, 0), true);
        set_bit(&mut data, co.indicator_bit_position(&layout, 0, 0, 1), true);
        set_bit(&mut data, co.indicator_bit_position(&layout, 0, 0, 2), true);
        set_bit(&mut data, co.indicator_bit_position(&layout, 0, 0, 3), false);
        set_bit(&mut data, co.addr_bit_position(&layout, 0, 0), true);
        set_bit(&mut data, co.addr_bit_position(&layout, 0, 1), true);
        let xor_val = table.read(0) ^ table.read(1) ^ table.read(2);
        for j in 0..VAL_BITS {
            set_bit(&mut data, co.val_bit_position(&layout, 0, j), ((xor_val >> j) & 1) == 1);
        }

        let shapes = vec![ZkCoProver::mask_degrees(&co, &layout)];
        let mut tp = BinTranscript::new(b"test-shout-hw3");
        let mut sp = ZkSlabProver::commit(layout.clone(), &data, &shapes, b"hw3", &mut rng, &mut tp).unwrap();
        let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        let mut tv = BinTranscript::new(b"test-shout-hw3");
        let mut sv = ZkSlabVerifier::new(layout.clone(), &shapes, &opening, b"hw3", &mut tv).unwrap();
        let err = sv.run(&co, &proof, &mut tv).unwrap_err();
        assert_eq!(err, crate::zk::ZkSlabError::Coprocessor(ShoutError::OneHotFinal));
    }
}
