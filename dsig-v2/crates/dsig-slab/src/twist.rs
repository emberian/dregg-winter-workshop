//! The Twist read/write memory argument ([`dsig_twist`]) as a coprocessor.
//!
//! `dsig-twist` is commitment-agnostic: it reduces "this trace of `T = 2^log_t` cycles on a
//! memory of `K = 2^log_k` 64-bit cells is consistent" to multilinear claims on bit columns.
//! Here the columns are segments of the table. Only one-bit address digits are supported
//! (`d = log_k`): an address digit column is then the address bit itself, which needs neither a
//! one-hot encoding nor a Hamming-weight argument.
//!
//! | segment | variables | bit `index` |
//! | --- | --- | --- |
//! | `rv`, `wv`, `inc` | `6 + log_t` | bit `u` of cycle `j` at `u + 64 j` |
//! | `addr` | `log_t + c` | cycle `j` of address column `col` at `j + T col` |
//!
//! Address column `i < log_k` is bit `i` of the read address and column `log_k + i` is bit `i`
//! of the write address; `c` is the least number of bits that indexes `2 log_k` columns and
//! makes the segment at least 64 bits. Unused address columns are not constrained.
//!
//! One cycle reads cell `ra`, giving `rv`, then writes `wv` to cell `wa`. A read-only cycle is
//! one with `wa = ra` and `wv = rv`; a system makes it so with [`crate::wiring`].

use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_twist::{
    ColumnClaim, ColumnId, Init, TwistAlgebra, TwistError, TwistHeader, TwistParams, TwistProof, TwistTx, TwistWitness,
};

use crate::hidden::{Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx};
use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};

const LABEL: &[u8] = b"dsig-spine/twist";

/// A Twist instance on four segments of the table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwistCo {
    pub params: TwistParams,
    pub init: Init,
    pub addr: SegId,
    pub rv: SegId,
    pub wv: SegId,
    pub inc: SegId,
}

/// Parameters with one-bit address digits.
pub fn params(log_k: usize, log_t: usize) -> Result<TwistParams, TwistError> {
    TwistParams::new(log_k, log_t, log_k)
}

/// Column-index variables of the `addr` segment.
fn addr_col_vars(p: &TwistParams) -> usize {
    let cols = (2 * p.log_k).next_power_of_two().trailing_zeros() as usize;
    cols.max(6usize.saturating_sub(p.log_t))
}

/// `(suffix, variables)` of the four segments, in the order `addr, rv, wv, inc`.
pub fn segments(p: &TwistParams) -> [(&'static str, usize); 4] {
    let word = 6 + p.log_t;
    [("addr", p.log_t + addr_col_vars(p)), ("rv", word), ("wv", word), ("inc", word)]
}

impl TwistCo {
    /// The instance whose segments are named `"{prefix}/addr"`, `"{prefix}/rv"`,
    /// `"{prefix}/wv"` and `"{prefix}/inc"` in `layout`.
    pub fn new(layout: &Layout, prefix: &str, params: TwistParams, init: Init) -> Result<Self, TwistError> {
        if params.d() != params.log_k {
            return Err(TwistError::Params("the spine places one-bit address digits only"));
        }
        let mut ids = [SegId(0); 4];
        for (slot, (suffix, vars)) in ids.iter_mut().zip(segments(&params)) {
            match layout.id(&format!("{prefix}/{suffix}")) {
                Some(id) if layout.segment(id).vars == vars => *slot = id,
                _ => return Err(TwistError::Shape),
            }
        }
        let [addr, rv, wv, inc] = ids;
        Ok(Self { params, init, addr, rv, wv, inc })
    }

    fn cycles(&self) -> usize {
        1 << self.params.log_t
    }

    /// Table position of bit `bit` of `column` in cycle `cycle` (`bit` is `0` for an address
    /// column, whose address bit is the column's own index).
    pub fn position(&self, layout: &Layout, column: ColumnId, cycle: usize, bit: usize) -> usize {
        assert!(cycle < self.cycles(), "cycle in range");
        match column {
            // With one-bit digits, digit column `i` is address bit `i`, the same bit as `RaBit(i)`.
            ColumnId::Ra(i) | ColumnId::Wa(i) | ColumnId::RaBit(i) | ColumnId::WaBit(i) => {
                assert!(i < self.params.log_k && bit == 0, "address bit in range");
                let col = if matches!(column, ColumnId::Wa(_) | ColumnId::WaBit(_)) { self.params.log_k + i } else { i };
                layout.position(self.addr, cycle + (col << self.params.log_t))
            }
            ColumnId::Rv | ColumnId::Wv | ColumnId::Inc => {
                assert!(bit < 64, "bit of a 64-bit word");
                let seg = match column {
                    ColumnId::Rv => self.rv,
                    ColumnId::Wv => self.wv,
                    _ => self.inc,
                };
                layout.position(seg, bit + 64 * cycle)
            }
            ColumnId::Row | ColumnId::Entry(_) => panic!("the one-address row table is not a column of the slab's two-address Twist"),
        }
    }

    /// Write the witness columns into `words` (the whole table).
    pub fn fill(&self, layout: &Layout, w: &TwistWitness, words: &mut [u64]) -> Result<(), TwistError> {
        let t = self.cycles();
        if [w.ra.len(), w.rv.len(), w.wa.len(), w.wv.len(), w.inc.len()] != [t; 5] {
            return Err(TwistError::Shape);
        }
        for (seg, column) in [(self.rv, &w.rv), (self.wv, &w.wv), (self.inc, &w.inc)] {
            words[layout.word_range(seg)].copy_from_slice(column);
        }
        for j in 0..t {
            for i in 0..self.params.log_k {
                for (column, a) in [(ColumnId::Ra(i), w.ra[j]), (ColumnId::Wa(i), w.wa[j])] {
                    let p = self.position(layout, column, j, 0);
                    let bit = ((a >> i) & 1) as u64;
                    words[p / 64] = (words[p / 64] & !(1 << (p % 64))) | (bit << (p % 64));
                }
            }
        }
        Ok(())
    }

    /// The witness the table holds.
    fn witness(&self, table: &Bits<'_>) -> TwistWitness {
        let address = |j: usize, column: fn(usize) -> ColumnId| {
            (0..self.params.log_k).fold(0u32, |a, i| a | ((table.bit(self.position(table.layout, column(i), j, 0)) as u32) << i))
        };
        let t = self.cycles();
        TwistWitness {
            ra: (0..t).map(|j| address(j, ColumnId::Ra)).collect(),
            rv: table.segment(self.rv).to_vec(),
            wa: (0..t).map(|j| address(j, ColumnId::Wa)).collect(),
            wv: table.segment(self.wv).to_vec(),
            inc: table.segment(self.inc).to_vec(),
        }
    }

    fn lift_point(&self, layout: &Layout, column: ColumnId, point: &[BinExt]) -> Result<Vec<BinExt>, TwistError> {
        if point.len() != self.params.column_vars(column) {
            return Err(TwistError::Shape);
        }
        Ok(match column {
            ColumnId::Ra(i) | ColumnId::RaBit(i) => layout.lift_sub(self.addr, point, i),
            ColumnId::Wa(i) | ColumnId::WaBit(i) => layout.lift_sub(self.addr, point, self.params.log_k + i),
            ColumnId::Rv => layout.lift(self.rv, point),
            ColumnId::Wv => layout.lift(self.wv, point),
            ColumnId::Inc => layout.lift(self.inc, point),
            ColumnId::Row | ColumnId::Entry(_) => return Err(TwistError::Params("the slab lays out two-address Twist columns")),
        })
    }

    fn lift(&self, layout: &Layout, claim: &ColumnClaim) -> Result<Claim, TwistError> {
        Ok((self.lift_point(layout, claim.column, &claim.point)?, claim.value))
    }

    fn bind_header(&self, h: &mut PublicHeader<'_>) {
        let mut bytes = self.params.descriptor();
        for seg in [self.addr, self.rv, self.wv, self.inc] {
            bytes.extend_from_slice(&(seg.0 as u64).to_le_bytes());
        }
        h.absorb_header(LABEL, &bytes);
    }
}

struct HeaderBridge<'a, 'b>(&'a mut PublicHeader<'b>);
impl TwistHeader for HeaderBridge<'_, '_> {
    fn absorb_header(&mut self, label: &[u8], bytes: &[u8]) {
        self.0.absorb_header(label, bytes);
    }
    fn absorb_words(&mut self, label: &[u8], words: &[u64]) {
        self.0.absorb_words(label, words);
    }
    fn draw_challenges(&mut self, count: usize) -> Vec<BinExt> {
        self.0.draw_challenges(count)
    }
}

struct TxBridge<'a, 'b>(&'a mut Tx<'b>);
impl TwistTx for TxBridge<'_, '_> {
    fn send(&mut self, label: &[u8], vals: &[BinExt]) -> Vec<BinExt> {
        self.0.send(label, vals)
    }
    fn draw_challenge(&mut self) -> BinExt {
        self.0.draw_challenge()
    }
    fn draw_challenges(&mut self, count: usize) -> Vec<BinExt> {
        self.0.draw_challenges(count)
    }
}

struct AlgebraBridge<'a, A: Algebra>(&'a mut A);
impl<A: Algebra> TwistAlgebra for AlgebraBridge<'_, A> {
    type V = A::V;
    fn recv(&mut self, t: &mut BinTranscript, label: &[u8], sent: &[BinExt]) -> Vec<Self::V> {
        self.0.recv(t, label, sent)
    }
    fn mul(&mut self, a: Self::V, b: Self::V) -> Self::V {
        self.0.mul(a, b)
    }
    fn reduce_round(&mut self, claim: Self::V, msg: &[Self::V], degree: usize, r: BinExt) -> Option<Self::V> {
        self.0.reduce_round(claim, msg, degree, r)
    }
    fn zero(&mut self, x: Self::V) -> bool {
        self.0.zero(x)
    }
}

/// One implementation for the transparent and hiding modes ([`crate::hidden`]): no `b = 1`
/// blinding halves on the four RAM segments and no `log_t >= 10` minimum cycle floor. Every
/// Twist round message, address/value/increment evaluation, and lane evaluation is padded by the
/// slab's mask bank under [`crate::zk::ZkSlabProver::run_hidden`], running natively on `Uniform`.
impl Coprocessor for TwistCo {
    type Proof = TwistProof;
    type Error = TwistError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        HiddenShape {
            sends: dsig_twist::hidden_sends(&self.params),
            products: dsig_twist::hidden_products(&self.params),
        }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_>) -> Result<(TwistProof, Vec<Claim>), TwistError> {
        let initial = tx.bind_public_header(|h| {
            self.bind_header(h);
            dsig_twist::bind_header(&self.params, &self.init, &mut HeaderBridge(h))
        })?;
        let (proof, claims) =
            dsig_twist::prove_with_channel(&self.params, &self.init, &self.witness(table), initial, &mut TxBridge(tx))?;
        let claims = claims.iter().map(|c| self.lift(table.layout, c)).collect::<Result<_, _>>()?;
        Ok((proof, claims))
    }

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &TwistProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, TwistError> {
        let initial = {
            let mut ph = PublicHeader::new(t);
            self.bind_header(&mut ph);
            dsig_twist::bind_header(&self.params, &self.init, &mut HeaderBridge(&mut ph))?
        };
        let claims = dsig_twist::verify_with_algebra(&self.params, &self.init, proof, initial, &mut AlgebraBridge(a), t)?;
        claims
            .into_iter()
            .map(|(col, pt, val)| Ok((self.lift_point(layout, col, &pt)?, val)))
            .collect()
    }
}

impl CoProver for TwistCo {
    type Proof = TwistProof;
    type Error = TwistError;

    /// Proves the trace the table holds. If that trace is not consistent the proof is one the
    /// verifier rejects, or its claims are false of the table.
    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(TwistProof, Vec<Claim>), TwistError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl CoVerifier for TwistCo {
    type Proof = TwistProof;
    type Error = TwistError;

    fn verify(&self, layout: &Layout, proof: &TwistProof, t: &mut BinTranscript) -> Result<Vec<Claim>, TwistError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

// ------------------------------------------------------------------------------------------------
// One address per cycle with ports ([`dsig_twist::prove_shared_with_channel`])
// ------------------------------------------------------------------------------------------------

/// One-address Twist with ports ([`TwistParams::with_ports`]) as a coprocessor: the row table is
/// its own segment, the read words and the base's address bits are the consumer's.
///
/// | segment | variables | bit `index` |
/// | --- | --- | --- |
/// | `row` | `row_vars + log_t` | entry `y` of cycle `j` at `y + 2^row_vars j` ([`ColumnId::Row`]) |
/// | `rv` | `6 + port_vars + log_t` | bit `u` of word `l` of cycle `j` at `u + 64 (l + n j)` |
/// | `bits` | `log_t + c` | cycle `j` of the `q`-th bit of a one-hot digit at `j + T q` |
///
/// `c` indexes the bits of one-hot digits ([`TwistParams::wide_bits`]) and makes the segment at
/// least 64 bits. The consumer constrains `rv` and `bits` with its own relations; the argument
/// ties them to the row table through its external claims.
///
/// With a [`PortSegment`] the instance is one segment of a longer execution: its memory before
/// the first cycle is [`Init`] (public, or `Init::Committed` to the previous segment's final
/// root) and its memory after the last is committed to `final_root`; the claims on those
/// snapshots ([`dsig_twist::UmemBoundaryClaims`]) are public and opened against the roots by
/// [`dsig_twist::open_umem_uniform`].
#[derive(Clone, Debug)]
pub struct TwistPortCo {
    pub params: TwistParams,
    pub init: Init,
    pub row: SegId,
    pub rv: SegId,
    pub bits: SegId,
    pub segment: Option<PortSegment>,
}

/// The memory ends of a [`TwistPortCo`] segment.
#[derive(Clone, Debug)]
pub struct PortSegment {
    pub final_root: dsig_twist::UmemRoot,
    /// The snapshots with their blinding halves (prover instances).
    pub boundary: Option<dsig_twist::ZkBoundaryWitness>,
    /// The claims on the snapshots: set by the prover's run, given to a verifier instance.
    claims: core::cell::RefCell<Option<dsig_twist::UmemBoundaryClaims>>,
}

impl PortSegment {
    /// A prover's segment: the snapshots before and after with their blinding halves.
    pub fn for_prover(final_root: dsig_twist::UmemRoot, boundary: dsig_twist::ZkBoundaryWitness) -> Self {
        Self { final_root, boundary: Some(boundary), claims: core::cell::RefCell::new(None) }
    }

    /// A verifier's segment: the claims on the snapshots as the proof states them.
    pub fn for_verifier(final_root: dsig_twist::UmemRoot, claims: dsig_twist::UmemBoundaryClaims) -> Self {
        Self { final_root, boundary: None, claims: core::cell::RefCell::new(Some(claims)) }
    }

    /// The claims on the snapshots, after a prover's run.
    pub fn claims(&self) -> Option<dsig_twist::UmemBoundaryClaims> {
        self.claims.borrow().clone()
    }
}

/// Column-index variables of the `bits` segment.
fn port_bit_vars(p: &TwistParams) -> usize {
    let cols = p.wide_bits().len().next_power_of_two().trailing_zeros() as usize;
    cols.max(6usize.saturating_sub(p.log_t))
}

/// `(suffix, variables)` of the three segments, in the order `row, rv, bits`.
pub fn port_segments(p: &TwistParams) -> [(&'static str, usize); 3] {
    [("row", p.row_vars() + p.log_t), ("rv", 6 + p.port_vars + p.log_t), ("bits", p.log_t + port_bit_vars(p))]
}

impl TwistPortCo {
    /// The instance whose segments are `"{prefix}/row"`, `"{prefix}/rv"` and `"{prefix}/bits"`
    /// in `layout`.
    pub fn new(layout: &Layout, prefix: &str, params: TwistParams, init: Init, segment: Option<PortSegment>) -> Result<Self, TwistError> {
        params.check()?;
        if !params.shared {
            return Err(TwistError::Params("the port coprocessor takes one address per cycle"));
        }
        let mut ids = [SegId(0); 3];
        for (slot, (suffix, vars)) in ids.iter_mut().zip(port_segments(&params)) {
            match layout.id(&format!("{prefix}/{suffix}")) {
                Some(id) if layout.segment(id).vars == vars => *slot = id,
                _ => return Err(TwistError::Shape),
            }
        }
        let [row, rv, bits] = ids;
        Ok(Self { params, init, row, rv, bits, segment })
    }

    fn cycles(&self) -> usize {
        1 << self.params.log_t
    }

    fn set(words: &mut [u64], p: usize, bit: bool) {
        words[p / 64] = (words[p / 64] & !(1 << (p % 64))) | (u64::from(bit) << (p % 64));
    }

    /// Write the trace into `words` (the whole table): the row table, and the consumer's read
    /// words and address bits.
    pub fn fill(&self, layout: &Layout, w: &TwistWitness, words: &mut [u64]) -> Result<(), TwistError> {
        let (t, n, p) = (self.cycles(), self.params.port_words(), &self.params);
        if w.ra.len() != t || w.rv.len() != t * n || w.inc.len() != t * n {
            return Err(TwistError::Shape);
        }
        words[layout.word_range(self.rv)].copy_from_slice(&w.rv);
        let width = 1usize << p.row_vars();
        for j in 0..t {
            for l in 0..n {
                for u in 0..64 {
                    Self::set(words, layout.position(self.row, 64 * l + u + width * j), (w.inc[j * n + l] >> u) & 1 == 1);
                }
            }
            for i in 0..p.d() {
                let v = (w.ra[j] as usize >> p.digit_offset(i)) & ((1 << p.digits[i]) - 1);
                for s in 0..p.row_stride(i) {
                    // A one-hot digit stores the indicators of `1..2^w`; a one-bit digit its bit.
                    Self::set(words, layout.position(self.row, p.row_offset(i) + s + width * j), v == s + 1);
                }
            }
            for (q, &b) in p.wide_bits().iter().enumerate() {
                Self::set(words, layout.position(self.bits, j + t * q), (w.ra[j] >> b) & 1 == 1);
            }
        }
        Ok(())
    }

    /// The trace the table holds: each base from its row's digits (the first set indicator, `0`
    /// if none), the increments from the row, the read words from `rv`.
    fn witness(&self, table: &Bits<'_>) -> TwistWitness {
        let (t, n, p) = (self.cycles(), self.params.port_words(), &self.params);
        let width = 1usize << p.row_vars();
        let entry = |j: usize, y: usize| table.bit(table.layout.position(self.row, y + width * j));
        let mut w = TwistWitness { ra: Vec::with_capacity(t), rv: table.segment(self.rv).to_vec(), wa: Vec::new(), wv: Vec::new(), inc: Vec::new() };
        for j in 0..t {
            let base = (0..p.d()).fold(0u32, |a, i| {
                let v = (0..p.row_stride(i)).find(|&s| entry(j, p.row_offset(i) + s)).map_or(0, |s| s + 1);
                a | ((v as u32) << p.digit_offset(i))
            });
            w.ra.push(base);
            for l in 0..n {
                w.inc.push((0..64).fold(0u64, |a, u| a | (u64::from(entry(j, 64 * l + u)) << u)));
            }
        }
        w.wa = w.ra.clone();
        w.wv = w.rv.iter().zip(&w.inc).map(|(r, i)| r ^ i).collect();
        w
    }

    fn lift_point(&self, layout: &Layout, column: ColumnId, point: &[BinExt]) -> Result<Vec<BinExt>, TwistError> {
        if point.len() != self.params.column_vars(column) {
            return Err(TwistError::Shape);
        }
        Ok(match column {
            ColumnId::Row => layout.lift(self.row, point),
            ColumnId::Rv => layout.lift(self.rv, point),
            ColumnId::RaBit(b) => {
                let q = self.params.wide_bits().iter().position(|&x| x == b).ok_or(TwistError::Shape)?;
                layout.lift_sub(self.bits, point, q)
            }
            _ => return Err(TwistError::Params("the port coprocessor has a row table and the consumer's columns")),
        })
    }

    fn dsig_segment(&self) -> Option<dsig_twist::Segment> {
        self.segment.as_ref().map(|s| dsig_twist::Segment { final_root: s.final_root })
    }

    fn bind_header(&self, h: &mut PublicHeader<'_>) -> Result<(), TwistError> {
        let mut bytes = self.params.descriptor();
        for seg in [self.row, self.rv, self.bits] {
            bytes.extend_from_slice(&(seg.0 as u64).to_le_bytes());
        }
        h.absorb_header(b"dsig-spine/twist-port", &bytes);
        dsig_twist::bind_shared_header(&self.params, &self.init, self.dsig_segment(), &mut HeaderBridge(h))
    }
}

impl Coprocessor for TwistPortCo {
    type Proof = dsig_twist::SharedProof;
    type Error = TwistError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        HiddenShape {
            sends: dsig_twist::shared_hidden_sends(&self.params, self.segment.as_ref().map(|_| self.init.is_committed())),
            products: dsig_twist::shared_hidden_products(&self.params),
        }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_>) -> Result<(dsig_twist::SharedProof, Vec<Claim>), TwistError> {
        tx.bind_public_header(|h| self.bind_header(h))?;
        let boundary = match &self.segment {
            Some(s) => Some(s.boundary.as_ref().ok_or(TwistError::Shape)?),
            None => None,
        };
        let (proof, claims, mem) =
            dsig_twist::prove_shared_with_channel(&self.params, &self.init, &self.witness(table), boundary, &mut TxBridge(tx))?;
        if let Some(s) = &self.segment {
            *s.claims.borrow_mut() = mem;
        }
        let claims = claims.iter().map(|c| Ok((self.lift_point(table.layout, c.column, &c.point)?, c.value))).collect::<Result<_, _>>()?;
        Ok((proof, claims))
    }

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &dsig_twist::SharedProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, TwistError> {
        self.bind_header(&mut PublicHeader::new(t))?;
        let mem = match &self.segment {
            Some(s) => Some(s.claims.borrow().clone().ok_or(TwistError::Shape)?),
            None => None,
        };
        let claims = dsig_twist::verify_shared_with_algebra(&self.params, &self.init, mem.as_ref(), proof, &mut AlgebraBridge(a), t)?;
        claims.into_iter().map(|(col, pt, val)| Ok((self.lift_point(layout, col, &pt)?, val))).collect()
    }
}

impl CoProver for TwistPortCo {
    type Proof = dsig_twist::SharedProof;
    type Error = TwistError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(dsig_twist::SharedProof, Vec<Claim>), TwistError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl CoVerifier for TwistPortCo {
    type Proof = dsig_twist::SharedProof;
    type Error = TwistError;

    fn verify(&self, layout: &Layout, proof: &dsig_twist::SharedProof, t: &mut BinTranscript) -> Result<Vec<Claim>, TwistError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

// ------------------------------------------------------------------------------------------------
// One address per cycle on cells of a host lane segment
// ------------------------------------------------------------------------------------------------

/// Words of a lane cell.
pub const LANE_CELL_WORDS: usize = 4;
/// The increment `wv ^ rv` of the access (zero when it is disabled).
pub const LANE_CELL_INC: usize = 0;
/// The digits' stored one-hot indicators: bit `row_offset(i) - 64 + s` is "digit `i` is `s + 1`".
pub const LANE_CELL_OH: usize = 1;
/// The word read (zero when the access is disabled).
pub const LANE_CELL_RV: usize = 2;
/// The address word: its low bits the address of an enabled access, bit 63 set when disabled.
pub const LANE_CELL_T: usize = 3;

/// The one-address parameters of a lane port with the one-hot digit widths `digits` (low first)
/// and `2^log_t` cycles. The Twist address has `sum digits` bits: all but the top one address
/// the port's memory, the top one is the null flag of a disabled access. Every digit is at
/// least two bits wide (a one-bit digit has no link to the host's address word), and the
/// digits' stored indicators fit one word beside the increment (`row_vars = 7`).
pub fn lane_params(digits: &[usize], log_t: usize) -> Result<TwistParams, TwistError> {
    if digits.iter().any(|&w| w < 2) {
        return Err(TwistError::Params("a lane port's digits are one-hot: at least two bits each"));
    }
    let p = TwistParams::with_digits(digits.iter().sum(), log_t, digits.to_vec())?.with_shared_address();
    if p.row_vars() != 7 {
        return Err(TwistError::Params("a lane port's digit indicators fit one word"));
    }
    Ok(p)
}

/// The Twist address a cell's `T` word names: its low `log_k - 1` bits, and bit 63 as the top
/// (null) bit.
pub fn lane_address(p: &TwistParams, t_word: u64) -> u32 {
    let k = p.log_k - 1;
    ((t_word & ((1u64 << k) - 1)) | ((t_word >> 63) << k)) as u32
}

/// The `oh` word of a cell whose Twist address is `address`.
pub fn lane_oh_word(p: &TwistParams, address: u32) -> u64 {
    (0..p.d()).fold(0u64, |oh, i| {
        let v = (address as usize >> p.digit_offset(i)) & ((1 << p.digits[i]) - 1);
        if v == 0 { oh } else { oh | 1 << (p.row_offset(i) - 64 + v - 1) }
    })
}

/// A lane port's proof with the digit widths and cycle count that fix its shape, so a receiver
/// decodes it before it knows the port ([`TwistLaneCo`] refuses one of another shape than its own).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwistLaneProof {
    pub digits: Vec<usize>,
    pub log_t: usize,
    pub proof: dsig_twist::SharedProof,
}

impl TwistLaneProof {
    /// A header of whole 64-bit words (`d`, `log_t`, the `d` digit widths, zeros), then the
    /// one-address proof's field elements.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = vec![self.digits.len() as u8, self.log_t as u8];
        out.extend(self.digits.iter().map(|&w| w as u8));
        out.resize(out.len().next_multiple_of(8), 0);
        out.extend(self.proof.to_bytes());
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let (&d, &log_t) = (bytes.first()?, bytes.get(1)?);
        let header = (2 + d as usize).next_multiple_of(8);
        let (head, body) = bytes.split_at_checked(header)?;
        let (digits, pad) = head[2..].split_at(d as usize);
        if pad.iter().any(|&b| b != 0) {
            return None;
        }
        let digits: Vec<usize> = digits.iter().map(|&w| w as usize).collect();
        let params = lane_params(&digits, log_t as usize).ok()?;
        let proof = dsig_twist::SharedProof::from_bytes(&params, body)?;
        Some(Self { digits, log_t: log_t as usize, proof })
    }

    pub fn byte_len(&self) -> usize {
        (2 + self.digits.len()).next_multiple_of(8) + dsig_binfield::BIN_EXT_BYTES * self.proof.field_count()
    }
}

/// One-address Twist whose cycle table is a block of cells in the lanes of a host segment
/// (`panzk-zkvm`'s `sem_vm` regions): nothing is committed for it but the host's own words.
///
/// The host segment has `6 + word_vars + lane_vars` variables: bit `u` of word `x` of lane `j`
/// at `u + 64 (x + 2^word_vars j)`. Cycle `s + 2^slot_vars j` is the cell at words
/// `base + 4 s ..` of lane `j`: [`LANE_CELL_INC`], [`LANE_CELL_OH`], [`LANE_CELL_RV`],
/// [`LANE_CELL_T`]. The first two are a row of the one-address row table ([`ColumnId::Row`],
/// `row_vars = 7`); `rv` and the bits of `T` are the consumer's columns ([`ColumnId::Rv`],
/// [`ColumnId::RaBit`]: address bit `b` is bit `b` of `T`, the top one bit 63). Every claim of the
/// argument is one point claim on the table.
///
/// The host's rows make a disabled access's cell `(inc, rv, T) = (0, 0, 1 << 63)`: its address
/// lies in the upper half of the Twist memory, which no cycle writes, so it reads zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwistLaneCo {
    pub params: TwistParams,
    pub init: Init,
    pub host: SegId,
    pub word_vars: usize,
    pub lane_vars: usize,
    /// The first word of the block in a lane, a multiple of `4 << slot_vars`.
    pub base: usize,
    pub slot_vars: usize,
}

impl TwistLaneCo {
    /// The port on the cells `base + 4 s`, `s < 2^slot_vars`, of every lane of `host`. `init` is
    /// public: zero, or an image of `2^(sum digits)` words whose upper half is zero.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        layout: &Layout,
        host: SegId,
        word_vars: usize,
        lane_vars: usize,
        base: usize,
        slot_vars: usize,
        digits: &[usize],
        init: Init,
    ) -> Result<Self, TwistError> {
        let params = lane_params(digits, slot_vars + lane_vars)?;
        if host.0 >= layout.segments().len() || layout.segment(host).vars != 6 + word_vars + lane_vars {
            return Err(TwistError::Shape);
        }
        if word_vars < 2 + slot_vars || word_vars >= usize::BITS as usize {
            return Err(TwistError::Params("a lane port's block lies inside the lane"));
        }
        let block = LANE_CELL_WORDS << slot_vars;
        if !base.is_multiple_of(block) || base.checked_add(block).is_none_or(|end| end > 1 << word_vars) {
            return Err(TwistError::Params("a lane port's block is aligned to its size inside the lane"));
        }
        match &init {
            Init::Zero => {}
            Init::Image(words) => {
                let k = 1usize << params.log_k;
                if words.len() != k || words[k / 2..].iter().any(|&w| w != 0) {
                    return Err(TwistError::Params("a lane port's initial image is zero on its null half"));
                }
            }
            Init::Committed(_) => return Err(TwistError::Params("a lane port's initial memory is public")),
        }
        Ok(Self { params, init, host, word_vars, lane_vars, base, slot_vars })
    }

    /// Cycles: `2^(slot_vars + lane_vars)`.
    pub fn cycles(&self) -> usize {
        1 << self.params.log_t
    }

    /// The host segment's word that holds `offset` of cycle `cycle`'s cell.
    pub fn cell_word(&self, cycle: usize, offset: usize) -> usize {
        let (slot, lane) = (cycle & ((1 << self.slot_vars) - 1), cycle >> self.slot_vars);
        (lane << self.word_vars) + self.base + LANE_CELL_WORDS * slot + offset
    }

    /// The trace the host's words hold: each cycle's address from its `T` word, the word read
    /// and the increment.
    pub fn witness_of(&self, host_words: &[u64]) -> TwistWitness {
        let t = self.cycles();
        let at = |c: usize, o: usize| host_words[self.cell_word(c, o)];
        let ra: Vec<u32> = (0..t).map(|c| lane_address(&self.params, at(c, LANE_CELL_T))).collect();
        let rv: Vec<u64> = (0..t).map(|c| at(c, LANE_CELL_RV)).collect();
        let inc: Vec<u64> = (0..t).map(|c| at(c, LANE_CELL_INC)).collect();
        let wv = rv.iter().zip(&inc).map(|(r, i)| r ^ i).collect();
        TwistWitness { wa: ra.clone(), ra, rv, wv, inc }
    }

    fn witness(&self, table: &Bits<'_>) -> TwistWitness {
        self.witness_of(table.segment(self.host))
    }

    /// Write a one-address trace into the cells (`words` is the whole table). The host's own
    /// solver fills them in `sem_vm`; this serves tables assembled by hand.
    pub fn fill_cells(&self, layout: &Layout, w: &TwistWitness, words: &mut [u64]) -> Result<(), TwistError> {
        let t = self.cycles();
        if w.ra.len() != t || w.rv.len() != t || w.inc.len() != t {
            return Err(TwistError::Shape);
        }
        let k = self.params.log_k - 1;
        let host = &mut words[layout.word_range(self.host)];
        for c in 0..t {
            if w.ra[c] as usize >> self.params.log_k != 0 {
                return Err(TwistError::Address);
            }
            let a = u64::from(w.ra[c]);
            host[self.cell_word(c, LANE_CELL_INC)] = w.inc[c];
            host[self.cell_word(c, LANE_CELL_OH)] = lane_oh_word(&self.params, w.ra[c]);
            host[self.cell_word(c, LANE_CELL_RV)] = w.rv[c];
            host[self.cell_word(c, LANE_CELL_T)] = (a & ((1 << k) - 1)) | ((a >> k) << 63);
        }
        Ok(())
    }

    /// The host segment's point for the bit coordinates `bit`, the cell offset's two bits and a
    /// cycle point (slot variables, then lane variables).
    fn host_point(&self, bit: &[BinExt], offset: [BinExt; 2], cycle: &[BinExt]) -> Vec<BinExt> {
        let (slot, lane) = cycle.split_at(self.slot_vars);
        let fixed = self.base >> (2 + self.slot_vars);
        let mut z = Vec::with_capacity(6 + self.word_vars + self.lane_vars);
        z.extend_from_slice(bit);
        z.extend(offset);
        z.extend_from_slice(slot);
        z.extend((0..self.word_vars - 2 - self.slot_vars).map(|i| BinExt::from_bit((fixed >> i) & 1 == 1)));
        z.extend_from_slice(lane);
        z
    }

    fn lift_point(&self, layout: &Layout, column: ColumnId, point: &[BinExt]) -> Result<Vec<BinExt>, TwistError> {
        if point.len() != self.params.column_vars(column) {
            return Err(TwistError::Shape);
        }
        let (zero, one) = (BinExt::ZERO, BinExt::ONE);
        let z = match column {
            // Row entry `y = u + 64 o`, `o` the increment or the indicator word.
            ColumnId::Row => self.host_point(&point[..6], [point[6], zero], &point[7..]),
            ColumnId::Rv => self.host_point(&point[..6], [zero, one], &point[6..]),
            ColumnId::RaBit(b) => {
                if b >= self.params.log_k {
                    return Err(TwistError::Shape);
                }
                let u = if b + 1 == self.params.log_k { 63 } else { b };
                let bit: Vec<BinExt> = (0..6).map(|i| BinExt::from_bit((u >> i) & 1 == 1)).collect();
                self.host_point(&bit, [one, one], point)
            }
            _ => return Err(TwistError::Params("a lane port has a row table and the host's columns")),
        };
        Ok(layout.lift(self.host, &z))
    }

    fn bind_header(&self, h: &mut PublicHeader<'_>) -> Result<(), TwistError> {
        let mut bytes = self.params.descriptor();
        for v in [self.host.0, self.word_vars, self.lane_vars, self.base, self.slot_vars] {
            bytes.extend_from_slice(&(v as u64).to_le_bytes());
        }
        h.absorb_header(b"dsig-spine/twist-lane", &bytes);
        dsig_twist::bind_shared_header(&self.params, &self.init, None, &mut HeaderBridge(h))
    }
}

impl Coprocessor for TwistLaneCo {
    type Proof = TwistLaneProof;
    type Error = TwistError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        HiddenShape {
            sends: dsig_twist::shared_hidden_sends(&self.params, None),
            products: dsig_twist::shared_hidden_products(&self.params),
        }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_>) -> Result<(TwistLaneProof, Vec<Claim>), TwistError> {
        tx.bind_public_header(|h| self.bind_header(h))?;
        let (proof, claims, _) =
            dsig_twist::prove_shared_with_channel(&self.params, &self.init, &self.witness(table), None, &mut TxBridge(tx))?;
        let claims = claims.iter().map(|c| Ok((self.lift_point(table.layout, c.column, &c.point)?, c.value))).collect::<Result<_, _>>()?;
        Ok((TwistLaneProof { digits: self.params.digits.clone(), log_t: self.params.log_t, proof }, claims))
    }

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &TwistLaneProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, TwistError> {
        if proof.digits != self.params.digits || proof.log_t != self.params.log_t {
            return Err(TwistError::Shape);
        }
        self.bind_header(&mut PublicHeader::new(t))?;
        let claims = dsig_twist::verify_shared_with_algebra(&self.params, &self.init, None, &proof.proof, &mut AlgebraBridge(a), t)?;
        claims.into_iter().map(|(col, pt, val)| Ok((self.lift_point(layout, col, &pt)?, val))).collect()
    }
}

impl CoProver for TwistLaneCo {
    type Proof = TwistLaneProof;
    type Error = TwistError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(TwistLaneProof, Vec<Claim>), TwistError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl CoVerifier for TwistLaneCo {
    type Proof = TwistLaneProof;
    type Error = TwistError;

    fn verify(&self, layout: &Layout, proof: &TwistLaneProof, t: &mut BinTranscript) -> Result<Vec<Claim>, TwistError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

// ------------------------------------------------------------------------------------------------
// Zero-knowledge committed `umem` continuation chaining (`Init_Commit -> Final_Commit`)
// ------------------------------------------------------------------------------------------------

/// Proof emitted by [`UmemTwistCo`] on a hiding slab via [`crate::zk::ZkSlabProver::run_hidden`]:
/// the sealed hiding Twist continuation proof plus the verifier-checked blinded boundary claims
/// against `init_root` (when `Init::Committed`) and `final_root`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UmemTwistSlabProof {
    pub twist: crate::hidden::HiddenProof<dsig_twist::TwistContinuationProof>,
    pub final_root: dsig_twist::UmemRoot,
    pub init_claim: Option<dsig_twist::BoundaryClaim>,
    pub final_claim: dsig_twist::BoundaryClaim,
}

/// Zero-knowledge `umem` Twist continuation coprocessor on [`crate::zk::ZkSlabProver::run_hidden`] /
/// [`crate::zk::ZkSlabVerifier::run_hidden`], sharing [`TwistCo`]'s unblinded trace segments
/// (`segments(params)`) with zero `b = 1` trace blinding half.
///
/// Chains `Turn 1.final_root == Turn 2.init_root` with `O(log K)` verifier time, full
/// zero-knowledge memory privacy, and zero in-circuit boundary hashing.
#[derive(Clone, Debug)]
pub struct UmemTwistCo {
    inner: TwistCo,
    pub final_root: dsig_twist::UmemRoot,
    /// Prover-only blinded `(init, final)` memory witness (`None` on verifier instances).
    pub boundary_witness: Option<dsig_twist::ZkBoundaryWitness>,
    /// Populated by `prove_in` on prover instances and pre-populated by `for_verifier` on verifiers.
    boundary_claims: core::cell::RefCell<Option<dsig_twist::UmemBoundaryClaims>>,
}

impl UmemTwistCo {
    /// Prover instance binding `init` (`Zero`, `Image`, or `Init::Committed(init_root)`) to
    /// `final_root` with blinded boundary witness `boundary_witness`.
    pub fn for_prover(
        layout: &Layout,
        prefix: &str,
        params: TwistParams,
        init: Init,
        final_root: dsig_twist::UmemRoot,
        boundary_witness: dsig_twist::ZkBoundaryWitness,
    ) -> Result<Self, TwistError> {
        let inner = TwistCo::new(layout, prefix, params, init)?;
        Ok(Self {
            inner,
            final_root,
            boundary_witness: Some(boundary_witness),
            boundary_claims: core::cell::RefCell::new(None),
        })
    }

    /// Verifier instance binding `init` to `final_root` and the proof's stated boundary claims.
    pub fn for_verifier(
        layout: &Layout,
        prefix: &str,
        params: TwistParams,
        init: Init,
        final_root: dsig_twist::UmemRoot,
        expected_claims: dsig_twist::UmemBoundaryClaims,
    ) -> Result<Self, TwistError> {
        let inner = TwistCo::new(layout, prefix, params, init)?;
        Ok(Self {
            inner,
            final_root,
            boundary_witness: None,
            boundary_claims: core::cell::RefCell::new(Some(expected_claims)),
        })
    }

    /// Boundary claims populated during [`Coprocessor::prove_in`].
    pub fn boundary_claims(&self) -> Option<dsig_twist::UmemBoundaryClaims> {
        self.boundary_claims.borrow().clone()
    }

    /// The `(init_root, final_root)` boundary when `init` is `Init::Committed`.
    pub fn boundary(&self) -> Option<dsig_twist::UmemBoundary> {
        match self.inner.init {
            Init::Committed(init_root) => Some(dsig_twist::UmemBoundary { init_root, final_root: self.final_root }),
            _ => None,
        }
    }

    pub fn fill(&self, layout: &Layout, trace: &TwistWitness, words: &mut [u64]) -> Result<(), TwistError> {
        self.inner.fill(layout, trace, words)
    }

    pub fn position(&self, layout: &Layout, column: ColumnId, cycle: usize, bit: usize) -> usize {
        self.inner.position(layout, column, cycle, bit)
    }

    fn bind_header(&self, h: &mut PublicHeader<'_>) {
        let mut bytes = b"umem-cont".to_vec();
        bytes.extend_from_slice(&self.inner.params.descriptor());
        for seg in [self.inner.addr, self.inner.rv, self.inner.wv, self.inner.inc] {
            bytes.extend_from_slice(&(seg.0 as u64).to_le_bytes());
        }
        h.absorb_header(LABEL, &bytes);
    }
}

impl Coprocessor for UmemTwistCo {
    type Proof = dsig_twist::TwistContinuationProof;
    type Error = TwistError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        HiddenShape {
            sends: dsig_twist::continuation_hidden_sends(&self.inner.params, self.inner.init.is_committed()),
            products: dsig_twist::continuation_hidden_products(&self.inner.params),
        }
    }

    fn prove_in(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        tx: &mut Tx<'_>,
    ) -> Result<(dsig_twist::TwistContinuationProof, Vec<Claim>), TwistError> {
        let bw = self.boundary_witness.as_ref().ok_or(TwistError::Shape)?;
        let r_prime = tx.bind_public_header(|h| {
            self.bind_header(h);
            dsig_twist::bind_continuation_header(&self.inner.params, &self.inner.init, self.final_root, &mut HeaderBridge(h))
        })?;
        let witness = self.inner.witness(table);
        let (proof, trace_claims, bclaims) = dsig_twist::prove_continuation_with_channel(
            &self.inner.params,
            &self.inner.init,
            &witness,
            bw,
            r_prime,
            &mut TxBridge(tx),
        )?;
        *self.boundary_claims.borrow_mut() = Some(bclaims);
        let claims = trace_claims.iter().map(|c| self.inner.lift(table.layout, c)).collect::<Result<_, _>>()?;
        Ok((proof, claims))
    }

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &dsig_twist::TwistContinuationProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, TwistError> {
        let bclaims = self.boundary_claims.borrow().clone().ok_or(TwistError::Shape)?;
        let r_prime = {
            let mut ph = PublicHeader::new(t);
            self.bind_header(&mut ph);
            dsig_twist::bind_continuation_header(&self.inner.params, &self.inner.init, self.final_root, &mut HeaderBridge(&mut ph))?
        };
        let claims = dsig_twist::verify_continuation_with_algebra(
            &self.inner.params,
            &self.inner.init,
            proof,
            r_prime,
            bclaims.init.as_ref(),
            &bclaims.final_mem,
            &mut AlgebraBridge(a),
            t,
        )?;
        claims
            .into_iter()
            .map(|(col, pt, val)| Ok((self.inner.lift_point(layout, col, &pt)?, val)))
            .collect()
    }
}

/// One zero-knowledge `ZkSlab` turn proved with [`UmemTwistCo`] (`run_hidden` + `Uniform`)
/// between committed `boundary` roots.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UmemTurnProof {
    pub boundary: dsig_twist::UmemBoundary,
    pub twist: UmemTwistSlabProof,
    pub opening: crate::zk::ZkSlabOpening,
}

/// A multi-turn zero-knowledge `umem` continuation chain (`R_0 -> R_1 -> ... -> R_S`) where every
/// adjacent pair satisfies `turns[i].boundary.final_root == turns[i + 1].boundary.init_root`, and
/// every boundary root `R_s` is opened at most once via hiding `UniformPlan` (`O(log K)` verifier).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UmemChainProof {
    pub roots: Vec<dsig_twist::UmemRoot>,
    pub turns: Vec<UmemTurnProof>,
    pub boundary_openings: Vec<dsig_twist::UmemOpening>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UmemChainError {
    Shape,
    BoundaryLinkMismatch { turn: usize },
    Twist(TwistError),
    Umem(dsig_twist::UmemError),
    Slab(String),
}

impl From<TwistError> for UmemChainError {
    fn from(e: TwistError) -> Self {
        Self::Twist(e)
    }
}

impl From<dsig_twist::UmemError> for UmemChainError {
    fn from(e: dsig_twist::UmemError) -> Self {
        Self::Umem(e)
    }
}

fn turn_transcript(turn_idx: usize, boundary: &dsig_twist::UmemBoundary) -> BinTranscript {
    let mut t = BinTranscript::new(b"dsig-slab/umem-twist-turn/v2");
    t.absorb_word(b"turn-idx", turn_idx as u64);
    boundary.absorb(&mut t);
    t
}

fn boundary_opening_transcript(root_idx: usize, root: dsig_twist::UmemRoot) -> BinTranscript {
    let mut t = BinTranscript::new(b"dsig-slab/umem-boundary-open/v2");
    t.absorb_word(b"root-idx", root_idx as u64);
    root.absorb(&mut t, b"root-tag", b"root");
    t
}

const UMEM_MAX_GP_RETRIES: usize = 16;

/// Prove one standalone `ZkSlab` turn of a `umem` continuation between `init_state` and `final_state`
/// via [`UmemTwistCo`] + `run_hidden` + `ZKU1`.
///
/// Leaves both `init_state` and `final_state` unconsumed so a suspended turn can wait for an
/// external tool call (e.g. `zkML` or `zkTLS`) and resume Turn 2 from `final_state` before
/// discharging each boundary root in ONE hiding `open_umem_uniform` opening.
#[allow(clippy::too_many_arguments)]
pub fn prove_umem_turn(
    layout: &Layout,
    prefix: &str,
    params: &TwistParams,
    turn_idx: usize,
    trace: &TwistWitness,
    init_state: &dsig_twist::UmemUniformState,
    final_state: &dsig_twist::UmemUniformState,
    profile: dsig_binfield::BinZkProfile,
    dest: dsig_binfield::Destination,
    rng: &mut XofRng,
) -> Result<UmemTurnProof, UmemChainError> {
    let boundary = dsig_twist::UmemBoundary { init_root: init_state.root(), final_root: final_state.root() };
    let bw = dsig_twist::ZkBoundaryWitness {
        init_data: init_state.memory().data.clone(),
        init_blind: init_state.memory().blind.clone(),
        final_data: final_state.memory().data.clone(),
        final_blind: final_state.memory().blind.clone(),
    };
    let co = UmemTwistCo::for_prover(
        layout,
        prefix,
        params.clone(),
        Init::Committed(boundary.init_root),
        boundary.final_root,
        bw,
    )?;
    let table = crate::zk::replay_table(rng, |_| {
        let mut words = vec![0u64; layout.words()];
        co.fill(layout, trace, &mut words)?;
        Ok::<_, TwistError>(words)
    })?;
    let shapes = vec![co.hidden_shape(layout).mask_shape()];
    for _ in 0..UMEM_MAX_GP_RETRIES {
        let mut t = turn_transcript(turn_idx, &boundary);
        let mut prover = crate::zk::ZkSlabProver::commit_uniform_owned(
            layout.clone(),
            table(),
            &table,
            &shapes,
            &boundary.to_bytes(),
            profile,
            &crate::zk::PlanChoice::Table(dest),
            rng,
            &mut t,
        )
        .map_err(|e| UmemChainError::Slab(format!("{e:?}")))?;
        let twist_proof = prover.run_hidden(&co, rng, &mut t).map_err(|e| UmemChainError::Slab(format!("{e:?}")))?;
        match prover.open_slab(&mut t) {
            Ok(opening) => {
                let bclaims = co.boundary_claims().ok_or(UmemChainError::Shape)?;
                let twist = UmemTwistSlabProof {
                    twist: twist_proof,
                    final_root: boundary.final_root,
                    init_claim: bclaims.init,
                    final_claim: bclaims.final_mem,
                };
                return Ok(UmemTurnProof { boundary, twist, opening });
            }
            Err(crate::zk::ZkSlabError::GeneralPosition) => continue,
            Err(e) => return Err(UmemChainError::Slab(format!("{e:?}"))),
        }
    }
    Err(UmemChainError::Slab("GeneralPosition".into()))
}

/// Verify one `ZkSlab` turn of a `umem` continuation against its stated [`dsig_twist::UmemBoundary`].
///
/// The boundary claims (`turn.twist.init_claim`, `turn.twist.final_claim`) must still be discharged
/// against `boundary.init_root` and `boundary.final_root` (see [`verify_umem_chain`]).
pub fn verify_umem_turn(
    layout: &Layout,
    prefix: &str,
    params: &TwistParams,
    turn_idx: usize,
    turn: &UmemTurnProof,
    profile: dsig_binfield::BinZkProfile,
    dest: dsig_binfield::Destination,
) -> Result<(), UmemChainError> {
    if turn.twist.final_root != turn.boundary.final_root {
        return Err(UmemChainError::Shape);
    }
    let expected_claims = dsig_twist::UmemBoundaryClaims {
        init: turn.twist.init_claim.clone(),
        final_mem: turn.twist.final_claim.clone(),
    };
    let co = UmemTwistCo::for_verifier(
        layout,
        prefix,
        params.clone(),
        Init::Committed(turn.boundary.init_root),
        turn.boundary.final_root,
        expected_claims,
    )?;
    let shapes = vec![co.hidden_shape(layout).mask_shape()];
    let mut t = turn_transcript(turn_idx, &turn.boundary);
    let mut verifier = crate::zk::ZkSlabVerifier::new_for_opening(
        layout.clone(),
        &shapes,
        &turn.opening,
        &turn.boundary.to_bytes(),
        profile,
        &crate::zk::PlanChoice::Table(dest),
        &mut t,
    )
    .map_err(|e| UmemChainError::Slab(format!("{e:?}")))?;
    verifier.run_hidden(&co, &turn.twist.twist, &mut t).map_err(|e| UmemChainError::Slab(format!("{e:?}")))?;
    verifier.finish_slab(&turn.opening, &mut t).map_err(|e| UmemChainError::Slab(format!("{e:?}")))
}

/// Prove a complete multi-turn `umem` continuation chain over `(init_mem, turn_traces, post_mems)`
/// (`post_mems.len() == turn_traces.len() >= 1`), chaining `Turn i.final_root == Turn (i+1).init_root`
/// with one hiding `UniformPlan` opening per committed memory snapshot.
#[allow(clippy::too_many_arguments)]
pub fn prove_umem_chain(
    layout: &Layout,
    prefix: &str,
    params: &TwistParams,
    init_mem: Vec<u64>,
    turn_traces: &[TwistWitness],
    post_mems: Vec<Vec<u64>>,
    profile: dsig_binfield::BinZkProfile,
    dest: dsig_binfield::Destination,
    rng: &mut XofRng,
) -> Result<UmemChainProof, UmemChainError> {
    let n_turns = turn_traces.len();
    if n_turns == 0 || post_mems.len() != n_turns {
        return Err(UmemChainError::Shape);
    }
    for _ in 0..UMEM_MAX_GP_RETRIES {
        let mut states = Vec::with_capacity(n_turns + 1);
        for mem in core::iter::once(&init_mem).chain(&post_mems) {
            let (_, state) = dsig_twist::commit_umem_uniform(params.log_k, mem.clone(), profile, dest, rng)?;
            states.push(state);
        }
        match prove_umem_chain_from_states(layout, prefix, params, states, turn_traces, rng) {
            Err(UmemChainError::Umem(dsig_twist::UmemError::GeneralPosition)) => continue,
            result => return result,
        }
    }
    Err(UmemChainError::Umem(dsig_twist::UmemError::GeneralPosition))
}

/// Prove a chain over already committed snapshots in boundary order, preserving their roots.
/// The first snapshot can be authenticated before execution. Each snapshot is consumed once,
/// batching both neighbors' claims at an interior boundary. If a boundary opening fails the
/// general-position check this returns the error instead of silently replacing a pinned root.
/// Use [`prove_umem_chain`] for fresh roots and automatic resampling.
pub fn prove_umem_chain_from_states(
    layout: &Layout,
    prefix: &str,
    params: &TwistParams,
    states: Vec<dsig_twist::UmemUniformState>,
    turn_traces: &[TwistWitness],
    rng: &mut XofRng,
) -> Result<UmemChainProof, UmemChainError> {
    let n_turns = turn_traces.len();
    if n_turns == 0 || states.len() != n_turns + 1 {
        return Err(UmemChainError::Shape);
    }
    let (profile, dest) = (states[0].profile(), states[0].dest());
    if states.iter().any(|st| st.profile() != profile || st.dest() != dest || st.memory().log_k != params.log_k) {
        return Err(UmemChainError::Shape);
    }
    let roots: Vec<_> = states.iter().map(|st| st.root()).collect();
    let mut turns = Vec::with_capacity(n_turns);
    for (s, trace) in turn_traces.iter().enumerate() {
        let turn = prove_umem_turn(layout, prefix, params, s, trace, &states[s], &states[s + 1], profile, dest, rng)?;
        turns.push(turn);
    }
    let mut boundary_openings = Vec::with_capacity(n_turns + 1);
    for (s, st) in states.into_iter().enumerate() {
        let claims = boundary_claims(&turns, s)?;
        let mut t = boundary_opening_transcript(s, roots[s]);
        boundary_openings.push(dsig_twist::open_umem_uniform(st, &claims, &mut t)?);
    }
    Ok(UmemChainProof { roots, turns, boundary_openings })
}

fn boundary_claims(turns: &[UmemTurnProof], s: usize) -> Result<Vec<dsig_twist::BoundaryClaim>, UmemChainError> {
    let mut claims = Vec::with_capacity(2);
    if s > 0 {
        claims.push(turns[s - 1].twist.final_claim.clone());
    }
    if s < turns.len() {
        claims.push(turns[s].twist.init_claim.clone().ok_or(UmemChainError::Shape)?);
    }
    Ok(claims)
}

/// Verify a complete multi-turn `umem` continuation chain in `O(S * log K)` boundary time with
/// zero in-circuit boundary hashing.
pub fn verify_umem_chain(
    layout: &Layout,
    prefix: &str,
    params: &TwistParams,
    proof: &UmemChainProof,
    profile: dsig_binfield::BinZkProfile,
    dest: dsig_binfield::Destination,
) -> Result<(), UmemChainError> {
    let n_turns = proof.turns.len();
    if n_turns == 0 || proof.roots.len() != n_turns + 1 || proof.boundary_openings.len() != n_turns + 1 {
        return Err(UmemChainError::Shape);
    }
    for s in 0..n_turns {
        let b = proof.turns[s].boundary;
        if b.init_root != proof.roots[s] || b.final_root != proof.roots[s + 1] {
            return Err(UmemChainError::BoundaryLinkMismatch { turn: s });
        }
        verify_umem_turn(layout, prefix, params, s, &proof.turns[s], profile, dest)?;
    }
    for s in 0..=n_turns {
        let claims = boundary_claims(&proof.turns, s)?;
        let mut t = boundary_opening_transcript(s, proof.roots[s]);
        dsig_twist::verify_umem_uniform(
            params.log_k,
            proof.roots[s],
            &claims,
            &proof.boundary_openings[s],
            profile,
            dest,
            &mut t,
        )?;
    }
    Ok(())
}

pub mod mem_port;
pub mod one_hot;

#[cfg(test)]
mod cutclaim;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hidden::harness::{self, Variant};
    use dsig_twist::Op;

    fn twist_sent_in_order(p: &TwistProof) -> Vec<BinExt> {
        let mut out = p.word_evals.to_vec();
        out.extend(&p.orth_lhs);
        out.extend(&p.link_evals);
        out.extend(p.main_rounds.iter().flatten().copied());
        out.extend(&p.ra_evals);
        out.extend(&p.wa_evals);
        out.push(p.val_eval);
        out.extend(p.cycle_rounds.iter().flatten().copied());
        out.extend(&p.wa_evals2);
        out.push(p.inc_eval2);
        out.extend(p.orth_evals.iter().flatten().copied());
        out.extend(p.lane_rounds.iter().flatten().copied());
        out.extend(&p.lane_evals);
        out
    }

    fn make_ops(log_k: usize, log_t: usize, salt: u64) -> Vec<Op> {
        let k_size = 1u32 << log_k;
        let t_size = 1usize << log_t;
        let mut ops = Vec::with_capacity(t_size);
        for j in 0..t_size {
            let cell = (j as u32) % k_size;
            if j % 3 == 0 {
                ops.push(Op::Write(cell, salt.wrapping_mul(j as u64 + 1) ^ 0xA5A5_5A5A_1234_5678));
            } else {
                ops.push(Op::Read(cell));
            }
        }
        ops
    }

    #[test]
    fn twist_co_runs_hiding_across_all_pcs_modes_with_refusals_and_two_witnesses() {
        let p = params(4, 5).unwrap(); // 16 cells, 32 cycles (far below TwistZkCo's old 1024-cycle floor!)
        let names: Vec<(String, usize)> = segments(&p).iter().map(|(s, v)| (format!("ram/{s}"), *v)).collect();
        let specs: Vec<(&str, usize)> = names.iter().map(|(n, v)| (n.as_str(), *v)).collect();
        let layout = Layout::new(&specs).unwrap();
        let co = TwistCo::new(&layout, "ram", p.clone(), Init::Zero).unwrap();

        let (wa_tr, _) = TwistWitness::execute_ops(&p, &Init::Zero, &make_ops(4, 5, 0x1111_2222)).unwrap();
        let (wb_tr, _) = TwistWitness::execute_ops(&p, &Init::Zero, &make_ops(4, 5, 0x9999_8888)).unwrap();
        let mut wa = vec![0u64; layout.words()];
        let mut wb = vec![0u64; layout.words()];
        co.fill(&layout, &wa_tr, &mut wa).unwrap();
        co.fill(&layout, &wb_tr, &mut wb).unwrap();

        let proof = harness::run(&layout, &wa, &co, Variant::default())
            .unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(twist_sent_in_order(proof.inner()).len(), co.hidden_shape(&layout).sends);
        assert_eq!(proof.products().len(), co.hidden_shape(&layout).products);
        let err = harness::run_changed(&layout, &wa, &co, Variant::default(), &|hp| {
            hp.tamper_for_test(|inner, _, _, _| inner.inc_eval2 ^= BinExt::ONE);
        })
        .unwrap_err();
        assert!(err.starts_with("finish: "), "{err}");

        // Two-witness view-equivalence under shifted pads (exercises 4-digit chained products!).
        harness::one_view_two_witnesses(&layout, &co, &wa, &wb, &twist_sent_in_order);

        // Refusal teeth + check-off control on a forged read value bit (check 0 = MainSumcheck).
        let mut bad = wa.clone();
        let bit_pos = co.position(&layout, ColumnId::Rv, 7, 13);
        bad[bit_pos / 64] ^= 1 << (bit_pos % 64);
        harness::false_table_outcomes(&layout, &bad, &co, 0);
    }

    fn port_layout(p: &TwistParams) -> Layout {
        let names: Vec<(String, usize)> = port_segments(p).iter().map(|(s, v)| (format!("mem/{s}"), *v)).collect();
        let specs: Vec<(&str, usize)> = names.iter().map(|(n, v)| (n.as_str(), *v)).collect();
        Layout::new(&specs).unwrap()
    }

    fn ports(p: &TwistParams, seed: u64) -> Vec<dsig_twist::PortOp> {
        let mut rng = dsig_field::rng::SplitMix64::new(seed);
        let n = p.port_words();
        let top = (1u64 << p.log_k) - n as u64 + 1;
        (0..1usize << p.log_t)
            .map(|_| {
                let base = (rng.next_u64() % top) as u32;
                let writes = if rng.next_u64() & 1 == 0 { Vec::new() } else { (0..n).map(|_| rng.next_u64()).collect() };
                dsig_twist::PortOp { base, writes }
            })
            .collect()
    }

    /// The port coprocessor hiding: the verifier's view has the declared shape, one view is
    /// explained by the pads of another witness, a changed proof element is refused at the
    /// opening, and a false read word is refused by the read check alone.
    #[test]
    fn twist_port_co_runs_hiding_with_two_witnesses_and_refusals() {
        for p in [TwistParams::new(6, 5, 2).unwrap().with_ports(1), TwistParams::with_digits(6, 5, vec![1, 3, 2]).unwrap().with_shared_address()] {
            let layout = port_layout(&p);
            let init = Init::Image((0..64u64).map(|k| k.wrapping_mul(0x9e37_79b9_7f4a_7c15)).collect());
            let co = TwistPortCo::new(&layout, "mem", p.clone(), init.clone(), None).unwrap();
            let table = |seed| {
                let (w, _) = TwistWitness::execute_ports(&p, &init, &ports(&p, seed)).unwrap();
                let mut words = vec![0u64; layout.words()];
                co.fill(&layout, &w, &mut words).unwrap();
                (w, words)
            };
            let ((wa, ta), (_, tb)) = (table(1), table(2));
            assert_eq!(co.witness(&crate::slab::Bits { layout: &layout, words: &ta }), wa, "the table holds the trace");
            let sent = |pr: &dsig_twist::SharedProof| pr.elements();
            let proof = harness::run(&layout, &ta, &co, Variant::default()).unwrap_or_else(|e| panic!("{e}"));
            assert_eq!(sent(proof.inner()).len(), co.hidden_shape(&layout).sends);
            assert_eq!(proof.products().len(), co.hidden_shape(&layout).products);
            let err = harness::run_changed(&layout, &ta, &co, Variant::default(), &|hp| {
                hp.tamper_for_test(|inner, _, _, _| inner.value_evals[1] += BinExt::ONE);
            })
            .unwrap_err();
            assert!(err.starts_with("finish: "), "{err}");
            harness::one_view_two_witnesses(&layout, &co, &ta, &tb, &sent);
            let mut bad = ta.clone();
            let at = layout.position(co.rv, 64 * 9 + 13);
            bad[at / 64] ^= 1 << (at % 64);
            harness::false_table_outcomes(&layout, &bad, &co, 0);
        }
    }

    /// Two hiding segments chained through committed memory: each segment's run verifies, and
    /// each snapshot opens once against its root with the claims of the segments beside it.
    #[test]
    fn twist_port_segments_chain_through_umem_roots() {
        let p = TwistParams::new(6, 5, 2).unwrap().with_ports(1);
        let layout = port_layout(&p);
        let (profile, dest) = (dsig_binfield::BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain);
        let mut rng = XofRng::from_seed([0x33; 32]);
        let m0: Vec<u64> = (0..64u64).map(|k| k * 7 + 1).collect();
        let (w0, m1) = TwistWitness::execute_ports(&p, &Init::Image(m0.clone()), &ports(&p, 5)).unwrap();
        let (w1, m2) = TwistWitness::execute_ports(&p, &Init::Image(m1.clone()), &ports(&p, 6)).unwrap();
        let states: Vec<_> = [m0, m1, m2].into_iter().map(|m| dsig_twist::commit_umem_uniform(p.log_k, m, profile, dest, &mut rng).unwrap().1).collect();
        let mut claims: Vec<Vec<dsig_twist::BoundaryClaim>> = vec![Vec::new(); 3];
        for (s, w) in [&w0, &w1].into_iter().enumerate() {
            let (before, after) = (&states[s], &states[s + 1]);
            let boundary = dsig_twist::ZkBoundaryWitness {
                init_data: before.memory().data.clone(),
                init_blind: before.memory().blind.clone(),
                final_data: after.memory().data.clone(),
                final_blind: after.memory().blind.clone(),
            };
            let seg = PortSegment::for_prover(after.root(), boundary);
            let co = TwistPortCo::new(&layout, "mem", p.clone(), Init::Committed(before.root()), Some(seg)).unwrap();
            let mut words = vec![0u64; layout.words()];
            co.fill(&layout, w, &mut words).unwrap();
            harness::run(&layout, &words, &co, Variant::default()).unwrap_or_else(|e| panic!("segment {s}: {e}"));
            let mem = co.segment.as_ref().unwrap().claims().unwrap();
            claims[s].push(mem.init.unwrap());
            claims[s + 1].push(mem.final_mem);
        }
        for (s, st) in states.into_iter().enumerate() {
            let root = st.root();
            let label = [b'r', s as u8];
            let opening = dsig_twist::open_umem_uniform(st, &claims[s], &mut BinTranscript::new(&label)).unwrap();
            dsig_twist::verify_umem_uniform(p.log_k, root, &claims[s], &opening, profile, dest, &mut BinTranscript::new(&label)).unwrap();
        }
    }

    /// A table with a host segment of 8 lanes of 32 words and another segment, both random, a
    /// lane port on the two cells at words `8..16` of every lane, and a consistent trace in its
    /// cells: cycle 0 writes word 3, cycle 1 reads it, and of the rest a quarter are disabled
    /// (the null address, nothing read or written) and the others read or write one of six words.
    fn lane_fixture(digits: &[usize], seed: u64) -> (Layout, TwistLaneCo, Vec<u64>, TwistWitness) {
        let (wv, lv, sv, base) = (5, 3, 1, 8);
        let layout = Layout::new(&[("other", 6 + 4), ("host", 6 + wv + lv)]).unwrap();
        let co = TwistLaneCo::new(&layout, layout.id("host").unwrap(), wv, lv, base, sv, digits, Init::Zero).unwrap();
        let k = co.params.log_k - 1;
        let mut rng = dsig_field::rng::SplitMix64::new(seed);
        let mut mem = vec![0u64; 1 << k];
        let mut cycles = Vec::with_capacity(co.cycles());
        for c in 0..co.cycles() {
            let r = rng.next_u64();
            let (a, write) = match c {
                0 => (3usize, true),
                1 => (3, false),
                _ if r % 4 == 0 => {
                    cycles.push(dsig_twist::Cycle { ra: 1 << k, wa: 1 << k, wv: 0 });
                    continue;
                }
                _ => (((r >> 8) % 6) as usize % (1 << k), (r >> 16) & 1 == 1),
            };
            if write {
                mem[a] = rng.next_u64();
            }
            cycles.push(dsig_twist::Cycle { ra: a as u32, wa: a as u32, wv: mem[a] });
        }
        let (w, _) = TwistWitness::execute(&co.params, &Init::Zero, &cycles).unwrap();
        // Random words in both segments; the table past them stays zero.
        let mut words = vec![0u64; layout.words()];
        for name in ["other", "host"] {
            words[layout.word_range(layout.id(name).unwrap())].fill_with(|| rng.next_u64());
        }
        co.fill_cells(&layout, &w, &mut words).unwrap();
        (layout, co, words, w)
    }

    /// Commit, run the port transparent, open, and verify from the proof's bytes.
    fn lane_transparent(layout: &Layout, table: &[u64], co: &TwistLaneCo) -> Result<(), String> {
        let (target, dest) = (dsig_binfield::BinTarget::Everyday80, dsig_binfield::Destination::Offchain);
        let mut t = BinTranscript::new(b"twist-lane");
        let mut sp = crate::SlabProver::commit(layout.clone(), table.to_vec(), target, dest, b"", &mut t).map_err(|e| format!("commit: {e:?}"))?;
        let proof = sp.run(co, &mut XofRng::from_seed([1; 32]), &mut t).map_err(|e| format!("prove: {e:?}"))?;
        let opening = sp.open(&mut t).map_err(|e| format!("open: {e:?}"))?;
        assert_eq!(proof.to_bytes().len(), proof.byte_len());
        let proof = TwistLaneProof::from_bytes(&proof.to_bytes()).ok_or("codec")?;
        let mut t = BinTranscript::new(b"twist-lane");
        let mut sv = crate::SlabVerifier::new(layout.clone(), &opening.commitment, target, dest, b"", &mut t).map_err(|e| format!("bind: {e:?}"))?;
        sv.run(co, &proof, &mut t).map_err(|e| format!("run: {e:?}"))?;
        sv.finish(&opening, &mut t).map_err(|e| format!("finish: {e:?}"))
    }

    /// The lane port on a host segment that holds other words: the cells are the trace, both
    /// modes accept it, the hiding view has the declared shape and one view is explained by the
    /// pads of another witness.
    #[test]
    fn twist_lane_co_runs_transparent_and_hiding_on_a_host_segment() {
        for digits in [vec![3usize, 2], vec![5], vec![2, 2, 2]] {
            let (layout, co, ta, wa) = lane_fixture(&digits, 1);
            let (_, _, tb, _) = lane_fixture(&digits, 2);
            assert_eq!(co.witness(&crate::slab::Bits { layout: &layout, words: &ta }), wa, "the cells hold the trace");
            lane_transparent(&layout, &ta, &co).unwrap_or_else(|e| panic!("{digits:?}: {e}"));
            let sent = |pr: &TwistLaneProof| pr.proof.elements();
            let proof = harness::run(&layout, &ta, &co, Variant::default()).unwrap_or_else(|e| panic!("{digits:?}: {e}"));
            assert_eq!(sent(proof.inner()).len(), co.hidden_shape(&layout).sends);
            assert_eq!(proof.products().len(), co.hidden_shape(&layout).products);
            let err = harness::run_changed(&layout, &ta, &co, Variant::default(), &|hp| {
                hp.tamper_for_test(|inner, _, _, _| inner.proof.value_evals[1] += BinExt::ONE);
            })
            .unwrap_err();
            assert!(err.starts_with("finish: "), "{err}");
            // A proof that states another port's shape is refused before the argument runs.
            let err = harness::run_changed(&layout, &ta, &co, Variant::default(), &|hp| {
                hp.tamper_for_test(|inner, _, _, _| inner.log_t += 1);
            })
            .unwrap_err();
            assert!(err.starts_with("run: "), "{err}");
            harness::one_view_two_witnesses(&layout, &co, &ta, &tb, &sent);
        }
    }

    /// Tables whose cells are not a consistent trace with unit digits that spell `T`'s address
    /// are refused in both modes: a read value or an increment that the memory contradicts (by
    /// the read check alone), two indicators in one digit, a unit digit of another value than
    /// `T`'s, a flipped address bit of `T`, and a cell marked disabled that holds a read.
    #[test]
    fn twist_lane_co_refuses_cells_that_are_not_a_consistent_trace() {
        let (layout, co, good, w) = lane_fixture(&[3, 2], 1);
        assert_eq!((w.ra[0], w.ra[1]), (3, 3));
        let host = layout.word_range(co.host).start;
        let at = |c: usize, o: usize| host + co.cell_word(c, o);
        let refused = |table: &[u64], what: &str| {
            let hiding = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| harness::run(&layout, table, &co, Variant::default()).map(|_| ())));
            assert!(!matches!(hiding, Ok(Ok(()))), "the hiding run accepted {what}");
            let plain = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| lane_transparent(&layout, table, &co)));
            assert!(!matches!(plain, Ok(Ok(()))), "the transparent run accepted {what}");
        };
        let changed = |f: &dyn Fn(&mut Vec<u64>)| {
            let mut bad = good.clone();
            f(&mut bad);
            bad
        };

        let bad = changed(&|t| t[at(1, LANE_CELL_RV)] ^= 1 << 13);
        harness::false_table_outcomes(&layout, &bad, &co, 0);
        refused(&bad, "a read value the memory does not hold");

        let bad = changed(&|t| t[at(0, LANE_CELL_INC)] ^= 1 << 7);
        harness::false_table_outcomes(&layout, &bad, &co, 0);
        refused(&bad, "an increment the next read contradicts");

        // Address 3 is digit 0 = 3 (indicator bit 2), digit 1 = 0.
        assert_eq!(good[at(0, LANE_CELL_OH)], 1 << 2);
        refused(&changed(&|t| t[at(0, LANE_CELL_OH)] |= 1), "two indicators in one digit");
        refused(&changed(&|t| t[at(0, LANE_CELL_OH)] = lane_oh_word(&co.params, 5)), "digits of another address than T's");
        refused(&changed(&|t| t[at(0, LANE_CELL_T)] ^= 1), "an address bit of T that the digits do not have");
        refused(&changed(&|t| t[at(1, LANE_CELL_T)] ^= 1 << 63), "a cell marked disabled that holds a read");
    }

    /// The constructor's geometry: one-hot digits, indicators in one word, an aligned block
    /// inside the lane, a public initial memory.
    #[test]
    fn twist_lane_co_checks_its_geometry() {
        let layout = Layout::new(&[("host", 6 + 5 + 3)]).unwrap();
        let host = layout.id("host").unwrap();
        let new = |wv, lv, base, sv, digits: &[usize], init| TwistLaneCo::new(&layout, host, wv, lv, base, sv, digits, init);
        assert!(new(5, 3, 8, 1, &[3, 2], Init::Zero).is_ok());
        assert!(new(5, 3, 8, 1, &[4, 1], Init::Zero).is_err(), "a one-bit digit");
        assert!(new(5, 3, 8, 1, &[6, 2], Init::Zero).is_err(), "66 indicators");
        assert!(new(5, 3, 4, 1, &[3, 2], Init::Zero).is_err(), "a block not aligned to its size");
        assert!(new(5, 3, 32, 1, &[3, 2], Init::Zero).is_err(), "a block past the lane");
        assert!(new(4, 3, 8, 1, &[3, 2], Init::Zero).is_err(), "a lane of another size than the segment's");
        let mut image = vec![0u64; 32];
        image[5] = 9;
        assert!(new(5, 3, 8, 1, &[3, 2], Init::Image(image.clone())).is_ok());
        image[17] = 1;
        assert!(new(5, 3, 8, 1, &[3, 2], Init::Image(image)).is_err(), "an image that is not zero on the null half");
    }
}
