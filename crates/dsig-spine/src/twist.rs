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
            // Columns of wide address digits, which `TwistCo::new` refuses.
            #[allow(unreachable_patterns)]
            other => panic!("no {other:?} column with one-bit address digits"),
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
            #[allow(unreachable_patterns)]
            _ => return Err(TwistError::Shape),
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
