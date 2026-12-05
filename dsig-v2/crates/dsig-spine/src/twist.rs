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

use dsig_binfield::BinTranscript;
use dsig_field::rng::XofRng;
use dsig_twist::{ColumnClaim, ColumnId, Init, TwistError, TwistParams, TwistProof, TwistWitness};

use crate::layout::{Layout, SegId};
use crate::spine::{Bits, Claim, CoProver, CoVerifier};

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

    fn lift(&self, layout: &Layout, claim: &ColumnClaim) -> Result<Claim, TwistError> {
        if claim.point.len() != self.params.column_vars(claim.column) {
            return Err(TwistError::Shape);
        }
        let point = match claim.column {
            ColumnId::Ra(i) | ColumnId::RaBit(i) => layout.lift_sub(self.addr, &claim.point, i),
            ColumnId::Wa(i) | ColumnId::WaBit(i) => layout.lift_sub(self.addr, &claim.point, self.params.log_k + i),
            ColumnId::Rv => layout.lift(self.rv, &claim.point),
            ColumnId::Wv => layout.lift(self.wv, &claim.point),
            ColumnId::Inc => layout.lift(self.inc, &claim.point),
        };
        Ok((point, claim.value))
    }

    fn bind(&self, t: &mut BinTranscript) {
        let mut bytes = self.params.descriptor();
        for seg in [self.addr, self.rv, self.wv, self.inc] {
            bytes.extend_from_slice(&(seg.0 as u64).to_le_bytes());
        }
        t.absorb(LABEL, &bytes);
    }
}

impl CoProver for TwistCo {
    type Proof = TwistProof;
    type Error = TwistError;

    /// Proves the trace the table holds. If that trace is not consistent the proof is one the
    /// verifier rejects, or its claims are false of the table.
    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(TwistProof, Vec<Claim>), TwistError> {
        self.bind(t);
        let (proof, claims) = dsig_twist::prove(&self.params, &self.init, &self.witness(table), t)?;
        let claims = claims.iter().map(|c| self.lift(table.layout, c)).collect::<Result<_, _>>()?;
        Ok((proof, claims))
    }
}

impl CoVerifier for TwistCo {
    type Proof = TwistProof;
    type Error = TwistError;

    fn verify(&self, layout: &Layout, proof: &TwistProof, t: &mut BinTranscript) -> Result<Vec<Claim>, TwistError> {
        self.bind(t);
        let claims = dsig_twist::verify(&self.params, &self.init, proof, t)?;
        claims.iter().map(|c| self.lift(layout, c)).collect()
    }
}

// ------------------------------------------------------------------------------------------------
// Zero-knowledge mode
// ------------------------------------------------------------------------------------------------

/// Twist in zero knowledge ([`dsig_twist::zk`]) on the zero-knowledge spine. Every column gets
/// one more variable `b`, right after its cycle bits; its `b = 1` half holds uniform bits no
/// relation reads.
///
/// | segment | variables | bit `index` |
/// | --- | --- | --- |
/// | `rv`, `wv`, `inc` | `7 + log_t` | bit `u` of cycle `j`, half `b`, at `u + 64 j + 64 T b` |
/// | `addr` | `log_t + 1 + c` | cycle `j` of address column `col`, half `b`, at `j + T b + 2 T col` |
///
/// Each claim [`dsig_twist::zk::prove_zk`] returns is on a column's `b`-extended point and
/// becomes a [`crate::zk::Blinding::Segment`] claim whose blinding coordinate is `b` and whose
/// span is the column's other coordinates. The two claims on `wa_i` and the two on `inc` share a
/// region and need joint rank `640` (`check_regions`), so `2^log_t >= 640` (the address claims)
/// and in practice `log_t >= 10`. `prove_zk` itself checks the increment column's three
/// functionals jointly (`TwistError::BlindingSpan`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwistZkCo {
    pub params: TwistParams,
    pub init: Init,
    pub addr: SegId,
    pub rv: SegId,
    pub wv: SegId,
    pub inc: SegId,
}

/// `(suffix, variables)` of the four zero-knowledge segments, in the order `addr, rv, wv, inc`.
pub fn zk_segments(p: &TwistParams) -> [(&'static str, usize); 4] {
    let word = 7 + p.log_t;
    let cols = (2 * p.log_k).next_power_of_two().trailing_zeros() as usize;
    [("addr", p.log_t + 1 + cols.max(6usize.saturating_sub(p.log_t + 1))), ("rv", word), ("wv", word), ("inc", word)]
}

impl TwistZkCo {
    pub fn new(layout: &Layout, prefix: &str, params: TwistParams, init: Init) -> Result<Self, TwistError> {
        if params.d() != params.log_k {
            return Err(TwistError::Params("the spine places one-bit address digits only"));
        }
        let mut ids = [SegId(0); 4];
        for (slot, (suffix, vars)) in ids.iter_mut().zip(zk_segments(&params)) {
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

    /// Table position of bit `bit` of `column` in cycle `cycle`, half `b` (`b = false` is the
    /// trace).
    pub fn position(&self, layout: &Layout, column: ColumnId, cycle: usize, bit: usize, b: bool) -> usize {
        let t = self.cycles();
        assert!(cycle < t, "cycle in range");
        match column {
            ColumnId::Ra(i) | ColumnId::Wa(i) | ColumnId::RaBit(i) | ColumnId::WaBit(i) => {
                assert!(i < self.params.log_k && bit == 0, "address bit in range");
                let col = if matches!(column, ColumnId::Wa(_) | ColumnId::WaBit(_)) { self.params.log_k + i } else { i };
                layout.position(self.addr, cycle + t * b as usize + 2 * t * col)
            }
            ColumnId::Rv | ColumnId::Wv | ColumnId::Inc => {
                assert!(bit < 64, "bit of a 64-bit word");
                let seg = match column {
                    ColumnId::Rv => self.rv,
                    ColumnId::Wv => self.wv,
                    _ => self.inc,
                };
                layout.position(seg, bit + 64 * cycle + 64 * t * b as usize)
            }
        }
    }

    fn write(&self, layout: &Layout, w: &TwistWitness, b: bool, words: &mut [u64]) -> Result<(), TwistError> {
        let t = self.cycles();
        if [w.ra.len(), w.rv.len(), w.wa.len(), w.wv.len(), w.inc.len()] != [t; 5] {
            return Err(TwistError::Shape);
        }
        let mut set = |p: usize, bit: bool| words[p / 64] = (words[p / 64] & !(1 << (p % 64))) | ((bit as u64) << (p % 64));
        for j in 0..t {
            for (column, word) in [(ColumnId::Rv, w.rv[j]), (ColumnId::Wv, w.wv[j]), (ColumnId::Inc, w.inc[j])] {
                for u in 0..64 {
                    set(self.position(layout, column, j, u, b), (word >> u) & 1 == 1);
                }
            }
            for i in 0..self.params.log_k {
                for (column, a) in [(ColumnId::Ra(i), w.ra[j]), (ColumnId::Wa(i), w.wa[j])] {
                    set(self.position(layout, column, j, 0, b), (a >> i) & 1 == 1);
                }
            }
        }
        Ok(())
    }

    /// Write the trace into the `b = 0` halves and uniform bits into the `b = 1` halves of the
    /// table's data half `words`.
    pub fn fill(&self, layout: &Layout, trace: &TwistWitness, words: &mut [u64], rng: &mut XofRng) -> Result<(), TwistError> {
        let zk = dsig_twist::ZkWitness::random(&self.params, trace.clone(), || rng.next_u64());
        self.write(layout, &zk.data, false, words)?;
        self.write(layout, &zk.blind, true, words)
    }

    fn read(&self, table: &crate::zk::ZkBits<'_>, b: bool) -> TwistWitness {
        let t = self.cycles();
        let word = |column: ColumnId, j: usize| (0..64).fold(0u64, |a, u| a | ((table.bit(self.position(table.layout, column, j, u, b)) as u64) << u));
        let address = |column: fn(usize) -> ColumnId, j: usize| {
            (0..self.params.log_k).fold(0u32, |a, i| a | ((table.bit(self.position(table.layout, column(i), j, 0, b)) as u32) << i))
        };
        TwistWitness {
            ra: (0..t).map(|j| address(ColumnId::Ra, j)).collect(),
            rv: (0..t).map(|j| word(ColumnId::Rv, j)).collect(),
            wa: (0..t).map(|j| address(ColumnId::Wa, j)).collect(),
            wv: (0..t).map(|j| word(ColumnId::Wv, j)).collect(),
            inc: (0..t).map(|j| word(ColumnId::Inc, j)).collect(),
        }
    }

    fn lift(&self, layout: &Layout, claim: &ColumnClaim) -> Result<crate::zk::ZkClaim, TwistError> {
        let vars = self.params.column_vars(claim.column) + 1;
        if claim.point.len() != vars {
            return Err(TwistError::Shape);
        }
        let mut point = match claim.column {
            ColumnId::Ra(i) | ColumnId::RaBit(i) => layout.lift_sub(self.addr, &claim.point, i),
            ColumnId::Wa(i) | ColumnId::WaBit(i) => layout.lift_sub(self.addr, &claim.point, self.params.log_k + i),
            ColumnId::Rv => layout.lift(self.rv, &claim.point),
            ColumnId::Wv => layout.lift(self.wv, &claim.point),
            ColumnId::Inc => layout.lift(self.inc, &claim.point),
        };
        point.push(dsig_binfield::BinExt::ZERO);
        let b = vars - 1;
        Ok(crate::zk::ZkClaim { point, value: claim.value, blind: crate::zk::Blinding::Segment { coord: b, span: 0..b } })
    }

    fn bind(&self, t: &mut BinTranscript) {
        let mut bytes = b"zk".to_vec();
        bytes.extend_from_slice(&self.params.descriptor());
        for seg in [self.addr, self.rv, self.wv, self.inc] {
            bytes.extend_from_slice(&(seg.0 as u64).to_le_bytes());
        }
        t.absorb(LABEL, &bytes);
    }
}

impl crate::zk::ZkCoProver for TwistZkCo {
    type Proof = dsig_twist::ZkTwistProof;
    type Error = TwistError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        dsig_twist::mask_degrees(&self.params).to_vec()
    }

    fn prove_zk(
        &self,
        table: &crate::zk::ZkBits<'_>,
        masks: &[dsig_binfield::zk_sumcheck::Char2Mask],
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<crate::zk::ZkProved<dsig_twist::ZkTwistProof>, TwistError> {
        let masks: &[dsig_binfield::zk_sumcheck::Char2Mask; 3] = masks.try_into().map_err(|_| TwistError::Shape)?;
        self.bind(t);
        let witness = dsig_twist::ZkWitness { data: self.read(table, false), blind: self.read(table, true) };
        let (proof, claims, queries) = dsig_twist::prove_zk(&self.params, &self.init, &witness, masks, t)?;
        let claims = claims.iter().map(|c| self.lift(table.layout, c)).collect::<Result<_, _>>()?;
        Ok((proof, claims, queries.to_vec()))
    }
}

impl crate::zk::ZkCoVerifier for TwistZkCo {
    type Proof = dsig_twist::ZkTwistProof;
    type Error = TwistError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        dsig_twist::mask_degrees(&self.params).to_vec()
    }

    fn verify_zk(
        &self,
        layout: &Layout,
        proof: &dsig_twist::ZkTwistProof,
        t: &mut BinTranscript,
    ) -> Result<(Vec<crate::zk::ZkClaim>, Vec<dsig_binfield::zk_sumcheck::MaskQueries>), TwistError> {
        self.bind(t);
        let (claims, queries) = dsig_twist::verify_zk(&self.params, &self.init, proof, t)?;
        let claims = claims.iter().map(|c| self.lift(layout, c)).collect::<Result<_, _>>()?;
        Ok((claims, queries.to_vec()))
    }
}
