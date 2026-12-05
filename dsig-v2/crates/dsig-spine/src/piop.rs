//! A `dsig-piop` descriptor as a coprocessor: its columns are bit columns of the table.
//!
//! `dsig-piop` proves a descriptor over `F_p` and ends in evaluation claims
//! `column~(r) = v` over `Ext5` that a commitment scheme must discharge. Here the commitment
//! scheme is the spine.
//!
//! **Map.** Each descriptor table gets one segment of `log_rows + col_vars` variables holding
//! `2^col_vars` *bit columns*: bit `row + rows * s` of the segment is row `row` of bit column
//! `s`. A committed column of the descriptor is a list of bit columns with weights: a width-1
//! column is one bit column with weight 1; a width-`w` column is `w` bit columns with weights
//! `2^b`, so its entries are the `w`-bit integers. Public columns named as *deferred* are mapped
//! the same way and proved with [`dsig_piop::prove_deferring`]; the others stay public. Bit
//! columns beyond the mapped ones are forced to zero at every point at which the PIOP evaluates
//! the table (step 2 below); a table the PIOP never evaluates is not constrained at all.
//!
//! Every assignment the map can express is an assignment of the descriptor, so soundness of the
//! descriptor is unaffected; completeness needs the honest witness to fit its widths
//! ([`PiopMap::fill`] checks).
//!
//! **Discharging the claims.** The claims are grouped by `(table, point)`. For a group at `r`:
//!
//! 1. The prover sends `u_s = bitcolumn_s~(r)` over `Ext5` for every mapped bit column `s` that
//!    is not itself a claimed width-1 column (for those, `u_s` is the claimed value). The
//!    verifier checks `sum_b weight_b u_{s_b} = v` for every claimed wider column.
//! 2. `r_c` is drawn over the column variables and the group becomes the single claim
//!    `seg~(r, r_c) = sum_s eq(r_c, s) u_s`. Both sides are multilinear in `r_c`; if any `u_s` is
//!    wrong, or an unmapped bit column is non-zero at `r`, they differ as polynomials and agree
//!    at `r_c` with probability at most `col_vars / |Ext5|`.
//! 3. The BitZ bridge ([`crate::ext5`]) turns that claim into one table claim.
//!
//! A descriptor with Keccak calls is refused: its obligations would go to [`crate::keccak`] on
//! the same bits, which is not wired up here.

use dsig_binfield::BinTranscript;
use dsig_field::poly::eq_table;
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, par};
use dsig_piop::ir::ColumnKind;
use dsig_piop::{EvalClaim, Oracle, PiopDescriptor, Proof, PublicInputs, VerifyError, Witness, WitnessError};
use dsig_ring_switch::bitz_bridge::{self, BitzError, BitzProof};

use crate::ext5::{bridge_prove, bridge_verify};
use crate::layout::{Layout, SegId};
use crate::spine::{Claim, CoProver, CoVerifier, Bits};

const LABEL_MAP: &[u8] = b"dsig-spine/piop/map";
const LABEL_BITS: &[u8] = b"dsig-spine/piop/bit-evals";

/// Fewest variables of a segment the bridge accepts.
pub const MIN_SEGMENT_VARS: usize = 13;
/// Widest integer column.
pub const MAX_WIDTH: usize = 60;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PiopSpineError {
    /// The map names a table, column or segment that does not exist, or a width outside
    /// `1..=60`, or a deferred column that is not public.
    Map(String),
    /// A witness entry does not fit the width of its column.
    Width { table: String, column: String, row: usize },
    /// The segment's bits are not the witness's bits.
    TableMismatch { table: String },
    Witness(WitnessError),
    Verify(VerifyError),
    /// The descriptor has Keccak calls.
    Keccak,
    Shape,
    /// A claimed integer column is not the weighted sum of its bit columns.
    Decomposition { table: String, column: String },
    Bitz(BitzError),
}

/// One descriptor column as bit columns of its table's segment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColumnMap {
    pub column: usize,
    pub name: String,
    /// First bit column; the column occupies `first .. first + width`.
    pub first: usize,
    pub width: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TableMap {
    pub table: usize,
    pub name: String,
    /// Name of the segment in the [`Layout`].
    pub segment: String,
    pub log_rows: usize,
    pub col_vars: usize,
    pub columns: Vec<ColumnMap>,
}

impl TableMap {
    /// Variables of the segment.
    pub fn vars(&self) -> usize {
        self.log_rows + self.col_vars
    }

    fn bit_columns(&self) -> usize {
        self.columns.iter().map(|c| c.width).sum()
    }

    fn column(&self, column: usize) -> Option<&ColumnMap> {
        self.columns.iter().find(|c| c.column == column)
    }
}

/// How a descriptor's committed and deferred columns sit on the spine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PiopMap {
    tables: Vec<TableMap>,
    deferred: Vec<(usize, usize)>,
}

impl PiopMap {
    /// Map every committed column and every public column listed in `deferred`
    /// (`(table, column)` names) with `width(table, column)` bits; segments are named
    /// `"{prefix}/{table}"`.
    pub fn new(
        desc: &PiopDescriptor,
        prefix: &str,
        deferred: &[(&str, &str)],
        width: impl Fn(&str, &str) -> usize,
    ) -> Result<Self, PiopSpineError> {
        let mut deferred_idx = Vec::new();
        for &(tn, cn) in deferred {
            let found = desc.table(tn).and_then(|(ti, t)| t.column(cn).map(|(ci, c)| (ti, ci, c.kind())));
            match found {
                Some((ti, ci, ColumnKind::Public)) => deferred_idx.push((ti, ci)),
                _ => return Err(PiopSpineError::Map(format!("{tn}.{cn} is not a public column"))),
            }
        }
        deferred_idx.sort_unstable();
        deferred_idx.dedup();
        let mut tables = Vec::new();
        for (ti, t) in desc.tables().iter().enumerate() {
            let mut columns = Vec::new();
            let mut first = 0usize;
            for (ci, c) in t.columns().iter().enumerate() {
                let mapped = c.kind() == ColumnKind::Committed || deferred_idx.contains(&(ti, ci));
                if !mapped {
                    continue;
                }
                let w = width(t.name(), c.name());
                if !(1..=MAX_WIDTH).contains(&w) {
                    return Err(PiopSpineError::Map(format!("{}.{} has width {w}", t.name(), c.name())));
                }
                columns.push(ColumnMap { column: ci, name: c.name().to_string(), first, width: w });
                first += w;
            }
            if columns.is_empty() {
                continue;
            }
            let mut col_vars = first.next_power_of_two().trailing_zeros() as usize;
            col_vars = col_vars.max(MIN_SEGMENT_VARS.saturating_sub(t.log_rows()));
            tables.push(TableMap {
                table: ti,
                name: t.name().to_string(),
                segment: format!("{prefix}/{}", t.name()),
                log_rows: t.log_rows(),
                col_vars,
                columns,
            });
        }
        Ok(Self { tables, deferred: deferred_idx })
    }

    pub fn tables(&self) -> &[TableMap] {
        &self.tables
    }

    /// The deferred public columns, as `dsig-piop` wants them.
    pub fn deferred(&self) -> &[(usize, usize)] {
        &self.deferred
    }

    /// `(name, vars)` of the segments this map needs, for [`Layout::new`].
    pub fn segments(&self) -> Vec<(&str, usize)> {
        self.tables.iter().map(|t| (t.segment.as_str(), t.vars())).collect()
    }

    fn table(&self, table: usize) -> Option<&TableMap> {
        self.tables.iter().find(|t| t.table == table)
    }

    fn seg(&self, layout: &Layout, t: &TableMap) -> Result<SegId, PiopSpineError> {
        match layout.id(&t.segment) {
            Some(id) if layout.segment(id).vars == t.vars() => Ok(id),
            _ => Err(PiopSpineError::Map(format!("segment {} is missing or has the wrong size", t.segment))),
        }
    }

    /// Table position of bit `bit` of `column` at `row`.
    pub fn position(&self, layout: &Layout, table: &str, column: &str, bit: usize, row: usize) -> Result<usize, PiopSpineError> {
        let missing = || PiopSpineError::Map(format!("{table}.{column} bit {bit} row {row} is not mapped"));
        let t = self.tables.iter().find(|t| t.name == table).ok_or_else(missing)?;
        let c = t.columns.iter().find(|c| c.name == column).ok_or_else(missing)?;
        if bit >= c.width || row >= 1 << t.log_rows {
            return Err(missing());
        }
        Ok(layout.position(self.seg(layout, t)?, row + ((c.first + bit) << t.log_rows)))
    }

    /// Write the mapped columns of `witness` into `words` (the whole table).
    pub fn fill(&self, layout: &Layout, witness: &Witness, words: &mut [u64]) -> Result<(), PiopSpineError> {
        for t in &self.tables {
            let seg = self.seg(layout, t)?;
            for c in &t.columns {
                let values = witness.get(&t.name, &c.name).ok_or_else(|| {
                    PiopSpineError::Witness(WitnessError::Missing { table: t.name.clone(), column: c.name.clone() })
                })?;
                for (row, v) in values.iter().enumerate() {
                    let v = v.value();
                    if v >> c.width != 0 {
                        return Err(PiopSpineError::Width { table: t.name.clone(), column: c.name.clone(), row });
                    }
                    for b in 0..c.width {
                        let p = layout.position(seg, row + ((c.first + b) << t.log_rows));
                        let bit = (v >> b) & 1;
                        words[p / 64] = (words[p / 64] & !(1 << (p % 64))) | (bit << (p % 64));
                    }
                }
            }
        }
        Ok(())
    }

    /// Whether the segments of `table` hold exactly the mapped columns of `witness`, with every
    /// other bit column zero: what an honest prover should check before proving.
    pub fn matches(&self, table: &Bits<'_>, witness: &Witness) -> Result<(), PiopSpineError> {
        let mut expected = vec![0u64; table.words.len()];
        self.fill(table.layout, witness, &mut expected)?;
        for t in &self.tables {
            let range = table.layout.word_range(self.seg(table.layout, t)?);
            if expected[range.clone()] != table.words[range] {
                return Err(PiopSpineError::TableMismatch { table: t.name.clone() });
            }
        }
        Ok(())
    }

    fn descriptor(&self, desc: &PiopDescriptor) -> Vec<u8> {
        let mut out = desc.pin().to_vec();
        let mut num = |x: usize| out.extend_from_slice(&(x as u64).to_le_bytes());
        num(self.tables.len());
        for t in &self.tables {
            num(t.table);
            num(t.log_rows);
            num(t.col_vars);
            num(t.columns.len());
            for c in &t.columns {
                num(c.column);
                num(c.first);
                num(c.width);
            }
        }
        num(self.deferred.len());
        for &(ti, ci) in &self.deferred {
            num(ti);
            num(ci);
        }
        for t in &self.tables {
            out.extend_from_slice(t.segment.as_bytes());
            out.push(0);
        }
        out
    }
}

/// The spine as `dsig-piop`'s column oracle. The table's root is already in the transcript, so
/// the bytes it returns carry no binding of their own.
struct SpineOracle;

impl Oracle for SpineOracle {
    fn commit(&mut self, _table: usize, _columns: &[(usize, &[Fp])]) -> Vec<u8> {
        b"dsig-spine".to_vec()
    }
}

/// The evaluation claims of one table at one point, in the order `dsig-piop` produced them.
struct Group {
    table: usize,
    point: Vec<Ext5>,
    values: Vec<(usize, Ext5)>,
}

fn groups(evals: &[EvalClaim]) -> Vec<Group> {
    let mut out: Vec<Group> = Vec::new();
    for e in evals {
        match out.iter_mut().find(|g| g.table == e.table && g.point == e.point) {
            Some(g) => g.values.push((e.column, e.value)),
            None => out.push(Group { table: e.table, point: e.point.clone(), values: vec![(e.column, e.value)] }),
        }
    }
    out
}

/// Whether `u_s` of this column is the claimed value itself and is not sent.
fn implied(c: &ColumnMap, g: &Group) -> Option<Ext5> {
    if c.width != 1 {
        return None;
    }
    g.values.iter().find(|(col, _)| *col == c.column).map(|(_, v)| *v)
}

fn weight(b: usize) -> Ext5 {
    Ext5::from_base(Fp::new(1 << b))
}

/// `sum_s eq(r_c, s) u_s`.
fn combine(u: &[Ext5], r_c: &[Ext5]) -> Ext5 {
    eq_table(r_c).iter().zip(u).map(|(e, u)| *e * *u).sum()
}

/// What one group adds to the proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroupProof {
    /// `u_s` for the bit columns that are not implied, in bit-column order.
    pub bit_evals: Vec<Ext5>,
    pub bitz: BitzProof,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PiopSpineProof {
    pub piop: Proof,
    pub groups: Vec<GroupProof>,
}

impl PiopSpineProof {
    pub fn byte_len(&self) -> usize {
        self.piop.as_bytes().len()
            + self.groups.iter().map(|g| 40 * g.bit_evals.len() + bitz_bridge::proof_bytes(&g.bitz)).sum::<usize>()
    }
}

/// Prover: the map and the witness whose mapped columns [`PiopMap::fill`] wrote into the table.
/// Like `dsig-piop`'s prover it does not check its inputs: on a table that does not hold the
/// witness ([`PiopMap::matches`]) it returns a proof the verifier rejects.
pub struct PiopProver<'a, 'd> {
    pub map: &'a PiopMap,
    pub witness: &'a Witness<'d>,
}

/// Verifier: the map and the public columns that are not deferred.
pub struct PiopVerifier<'a, 'd> {
    pub map: &'a PiopMap,
    pub public: &'a PublicInputs<'d>,
}

impl CoProver for PiopProver<'_, '_> {
    type Proof = PiopSpineProof;
    type Error = PiopSpineError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(PiopSpineProof, Vec<Claim>), PiopSpineError> {
        let desc = self.witness.descriptor();
        t.absorb(LABEL_MAP, &self.map.descriptor(desc));
        let (piop, claims) = dsig_piop::prove_deferring(self.witness, self.map.deferred(), &mut SpineOracle, t.inner_mut())
            .map_err(PiopSpineError::Witness)?;
        if !claims.keccak.is_empty() {
            return Err(PiopSpineError::Keccak);
        }
        let mut out = Vec::new();
        let mut proofs = Vec::new();
        for g in groups(&claims.evals) {
            let tm = self.map.table(g.table).ok_or(PiopSpineError::Shape)?;
            let seg = self.map.seg(table.layout, tm)?;
            let eq_pt = eq_table(&g.point);
            let cols: Vec<(&[Fp], usize)> = tm
                .columns
                .iter()
                .filter(|c| implied(c, &g).is_none())
                .map(|c| self.witness.get(&tm.name, &c.name).ok_or(PiopSpineError::Shape).map(|v| (v, c.width)))
                .collect::<Result<_, _>>()?;
            let per_col: Vec<([Ext5; MAX_WIDTH], usize)> = par::map_range(cols.len(), 1, |idx| {
                let (values, width) = cols[idx];
                let mut acc = [Ext5::ZERO; MAX_WIDTH];
                for (v, &e) in values.iter().zip(&eq_pt) {
                    let mut bits = v.value();
                    while bits != 0 {
                        let b = bits.trailing_zeros() as usize;
                        acc[b] += e;
                        bits &= bits - 1;
                    }
                }
                (acc, width)
            });
            let total_bits: usize = cols.iter().map(|(_, w)| *w).sum();
            let mut bit_evals = Vec::with_capacity(total_bits);
            for (acc, width) in per_col {
                bit_evals.extend_from_slice(&acc[..width]);
            }
            t.inner_mut().absorb_ext(LABEL_BITS, &bit_evals);
            let r_c = t.inner_mut().challenge_exts(tm.col_vars);
            let mut r_p = g.point.clone();
            r_p.extend_from_slice(&r_c);
            // The bridge proves the segment's own value at `r_p`. If the segment does not hold the
            // witness's bits that is not `combine(u, r_c)`, and the verifier's bridge check fails.
            let (_, bitz, claim) = bridge_prove(table, seg, &r_p, rng, t).map_err(PiopSpineError::Bitz)?;
            out.push(claim);
            proofs.push(GroupProof { bit_evals, bitz });
        }
        Ok((PiopSpineProof { piop, groups: proofs }, out))
    }
}

impl CoVerifier for PiopVerifier<'_, '_> {
    type Proof = PiopSpineProof;
    type Error = PiopSpineError;

    fn verify(&self, layout: &Layout, proof: &PiopSpineProof, t: &mut BinTranscript) -> Result<Vec<Claim>, PiopSpineError> {
        let desc = self.public.descriptor();
        t.absorb(LABEL_MAP, &self.map.descriptor(desc));
        let claims = dsig_piop::verify_deferring(self.public, self.map.deferred(), &proof.piop, t.inner_mut())
            .map_err(PiopSpineError::Verify)?;
        if !claims.keccak.is_empty() {
            return Err(PiopSpineError::Keccak);
        }
        let groups = groups(&claims.evals);
        if groups.len() != proof.groups.len() {
            return Err(PiopSpineError::Shape);
        }
        let mut out = Vec::new();
        for (g, gp) in groups.iter().zip(&proof.groups) {
            let tm = self.map.table(g.table).ok_or(PiopSpineError::Shape)?;
            let seg = self.map.seg(layout, tm)?;
            // Every claimed column must be mapped, or its claim would go undischarged.
            if g.values.iter().any(|(col, _)| tm.column(*col).is_none()) || g.point.len() != tm.log_rows {
                return Err(PiopSpineError::Shape);
            }
            let mut sent = gp.bit_evals.iter().copied();
            let mut u = Vec::with_capacity(tm.bit_columns());
            for c in &tm.columns {
                if let Some(v) = implied(c, g) {
                    // Every claim on the column at this point must be that one value.
                    if g.values.iter().any(|(col, other)| *col == c.column && *other != v) {
                        return Err(PiopSpineError::Decomposition { table: tm.name.clone(), column: c.name.clone() });
                    }
                    u.push(v);
                    continue;
                }
                let start = u.len();
                for _ in 0..c.width {
                    u.push(sent.next().ok_or(PiopSpineError::Shape)?);
                }
                for (_, v) in g.values.iter().filter(|(col, _)| *col == c.column) {
                    let sum: Ext5 = u[start..].iter().enumerate().map(|(b, us)| weight(b) * *us).sum();
                    if sum != *v {
                        return Err(PiopSpineError::Decomposition { table: tm.name.clone(), column: c.name.clone() });
                    }
                }
            }
            if sent.next().is_some() {
                return Err(PiopSpineError::Shape);
            }
            t.inner_mut().absorb_ext(LABEL_BITS, &gp.bit_evals);
            let r_c = t.inner_mut().challenge_exts(tm.col_vars);
            let v_p = combine(&u, &r_c);
            let mut r_p = g.point.clone();
            r_p.extend_from_slice(&r_c);
            out.push(bridge_verify(layout, seg, &r_p, v_p, &gp.bitz, t).map_err(PiopSpineError::Bitz)?);
        }
        Ok(out)
    }
}
