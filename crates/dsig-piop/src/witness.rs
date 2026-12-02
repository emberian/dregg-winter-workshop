//! Column assignments: the prover's [`Witness`] (committed and public columns) and the
//! verifier's [`PublicInputs`]. Preprocessed columns are filled from the descriptor.

use crate::ir::{ColumnKind, PiopDescriptor};
use dsig_field::Fp;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WitnessError {
    UnknownTable(String),
    UnknownColumn { table: String, column: String },
    /// The column's kind may not be assigned here (preprocessed, or committed on the verifier).
    NotAssignable { table: String, column: String },
    WrongLength { table: String, column: String, expected: usize, got: usize },
    Missing { table: String, column: String },
    /// A deferred-column list is not a strictly increasing list of public columns.
    Deferred,
    /// The committed stack has `vars` variables, a size without a shipped hiding WHIR schedule
    /// (`dsig_whir::plans`).
    NoSchedule { vars: usize },
    /// The descriptor has a second phase and this entry point has none, or the other way round:
    /// a descriptor with a [`crate::ir::SecondPhase`] is proved only by the two-phase hiding
    /// prover ([`crate::zk::ZkCommitted`]).
    SecondPhase,
    /// A first-phase column differs from the one committed (or bound) before the challenge; for
    /// a public column the names are empty (only a digest of them is kept).
    FirstPhaseChanged { table: String, column: String },
    /// The witness given to [`crate::zk::ZkPhase2::finish`] is for another descriptor.
    DescriptorChanged,
    /// A bus term's denominator `alpha - sum_k beta^k tuple_k` is zero on row `row` of `table` at
    /// the drawn challenges, so the hiding prover's blinded inverse of it (or of a product of
    /// denominators that includes it) does not exist.
    BusDenominatorZero { table: String, row: usize },
    /// The joint opening challenges did not give a full-rank map on the column blinders.
    DegenerateOpening { table: String },
}

/// `[table][column] -> values`; unassigned columns are empty.
struct Columns<'d> {
    desc: &'d PiopDescriptor,
    cols: Vec<Vec<Vec<Fp>>>,
}

impl<'d> Columns<'d> {
    fn new(desc: &'d PiopDescriptor) -> Self {
        let cols = desc
            .tables()
            .iter()
            .map(|t| (0..t.columns().len()).map(|c| t.preprocessed_values(c).unwrap_or_default()).collect())
            .collect();
        Self { desc, cols }
    }

    fn set(&mut self, table: &str, column: &str, values: Vec<Fp>, allow: &[ColumnKind]) -> Result<(), WitnessError> {
        let (ti, t) = self.desc.table(table).ok_or_else(|| WitnessError::UnknownTable(table.into()))?;
        let names = || (table.to_string(), column.to_string());
        let (ci, c) = t.column(column).ok_or_else(|| {
            let (table, column) = names();
            WitnessError::UnknownColumn { table, column }
        })?;
        if !allow.contains(&c.kind()) {
            let (table, column) = names();
            return Err(WitnessError::NotAssignable { table, column });
        }
        if values.len() != t.rows() {
            let (table, column) = names();
            return Err(WitnessError::WrongLength { table, column, expected: t.rows(), got: values.len() });
        }
        self.cols[ti][ci] = values;
        Ok(())
    }

    fn get(&self, table: &str, column: &str) -> Option<&[Fp]> {
        let (ti, t) = self.desc.table(table)?;
        let (ci, _) = t.column(column)?;
        Some(&self.cols[ti][ci]).filter(|v| !v.is_empty()).map(Vec::as_slice)
    }

    /// Every column of a kind in `kinds`, except those in `except` and, unless `second` holds,
    /// the second-phase ones, is assigned.
    fn check(&self, kinds: &[ColumnKind], except: &[(usize, usize)], second: bool) -> Result<(), WitnessError> {
        for (ti, t) in self.desc.tables().iter().enumerate() {
            for (ci, c) in t.columns().iter().enumerate() {
                let wanted = kinds.contains(&c.kind()) && !except.contains(&(ti, ci)) && (second || !c.second_phase());
                if wanted && self.cols[ti][ci].len() != t.rows() {
                    return Err(WitnessError::Missing { table: t.name().into(), column: c.name().into() });
                }
            }
        }
        Ok(())
    }
}

/// Every committed and public column, as the prover sees them.
pub struct Witness<'d>(Columns<'d>);

impl<'d> Witness<'d> {
    pub fn new(desc: &'d PiopDescriptor) -> Self {
        Self(Columns::new(desc))
    }

    pub fn descriptor(&self) -> &'d PiopDescriptor {
        self.0.desc
    }

    /// Assign a committed or public column (exactly `2^log_rows` values). Second-phase columns
    /// are assigned here too, after the challenge they depend on is drawn.
    pub fn set(&mut self, table: &str, column: &str, values: Vec<Fp>) -> Result<(), WitnessError> {
        self.0.set(table, column, values, &[ColumnKind::Committed, ColumnKind::Public])
    }

    pub fn get(&self, table: &str, column: &str) -> Option<&[Fp]> {
        self.0.get(table, column)
    }

    /// The public part, for the verifier. Second-phase public columns are left out: the
    /// verifier computes them from its challenge ([`crate::zk::verify_zk2_closed`]).
    pub fn public_inputs(&self) -> PublicInputs<'d> {
        let mut p = PublicInputs::new(self.0.desc);
        for (ti, t) in self.0.desc.tables().iter().enumerate() {
            for (ci, c) in t.columns().iter().enumerate() {
                if c.kind() == ColumnKind::Public && !c.second_phase() {
                    p.0.cols[ti][ci] = self.0.cols[ti][ci].clone();
                }
            }
        }
        p
    }

    pub(crate) fn check(&self) -> Result<(), WitnessError> {
        self.0.check(&[ColumnKind::Committed, ColumnKind::Public], &[], true)
    }

    /// Every first-phase committed and public column is assigned.
    pub(crate) fn check_first_phase(&self) -> Result<(), WitnessError> {
        self.0.check(&[ColumnKind::Committed, ColumnKind::Public], &[], false)
    }

    pub(crate) fn columns(&self) -> &[Vec<Vec<Fp>>] {
        &self.0.cols
    }
}

/// The public columns, as the verifier sees them.
pub struct PublicInputs<'d>(Columns<'d>);

impl<'d> PublicInputs<'d> {
    pub fn new(desc: &'d PiopDescriptor) -> Self {
        Self(Columns::new(desc))
    }

    pub fn descriptor(&self) -> &'d PiopDescriptor {
        self.0.desc
    }

    /// Assign a first-phase public column. A second-phase public column is not assignable here:
    /// the verifier sets it from its own challenge ([`Phase2Public`]).
    pub fn set(&mut self, table: &str, column: &str, values: Vec<Fp>) -> Result<(), WitnessError> {
        if self.0.desc.table(table).and_then(|(_, t)| t.column(column)).is_some_and(|(_, c)| c.second_phase()) {
            return Err(WitnessError::NotAssignable { table: table.into(), column: column.into() });
        }
        self.0.set(table, column, values, &[ColumnKind::Public])
    }

    pub fn get(&self, table: &str, column: &str) -> Option<&[Fp]> {
        self.0.get(table, column)
    }

    /// Every first-phase public column outside `deferred` is assigned, and no second-phase one.
    pub(crate) fn check_except(&self, deferred: &[(usize, usize)]) -> Result<(), WitnessError> {
        self.0.check(&[ColumnKind::Public], deferred, false)?;
        self.second_unset()
    }

    fn second_unset(&self) -> Result<(), WitnessError> {
        for (ti, t) in self.0.desc.tables().iter().enumerate() {
            for (ci, c) in t.columns().iter().enumerate() {
                if c.second_phase() && c.kind() == ColumnKind::Public && !self.0.cols[ti][ci].is_empty() {
                    return Err(WitnessError::NotAssignable { table: t.name().into(), column: c.name().into() });
                }
            }
        }
        Ok(())
    }

    /// The columns with the second-phase public ones assigned from `values` (a copy).
    pub(crate) fn with_second(&self, values: Phase2Public<'d>) -> Result<Vec<Vec<Vec<Fp>>>, WitnessError> {
        let mut cols = self.0.cols.clone();
        for (ti, t) in self.0.desc.tables().iter().enumerate() {
            for (ci, c) in t.columns().iter().enumerate() {
                if c.second_phase() && c.kind() == ColumnKind::Public {
                    let v = &values.0.cols[ti][ci];
                    if v.len() != t.rows() {
                        return Err(WitnessError::Missing { table: t.name().into(), column: c.name().into() });
                    }
                    cols[ti][ci] = v.clone();
                }
            }
        }
        Ok(cols)
    }

    pub(crate) fn columns(&self) -> &[Vec<Vec<Fp>>] {
        &self.0.cols
    }
}

/// The second-phase public columns, assigned by the verifier's caller from the challenge the
/// verifier drew ([`crate::zk::verify_zk2_closed`]); nothing else is assignable here.
pub struct Phase2Public<'d>(Columns<'d>);

impl<'d> Phase2Public<'d> {
    pub(crate) fn new(desc: &'d PiopDescriptor) -> Self {
        let mut c = Columns::new(desc);
        for t in &mut c.cols {
            for col in t.iter_mut() {
                col.clear();
            }
        }
        Self(c)
    }

    pub fn descriptor(&self) -> &'d PiopDescriptor {
        self.0.desc
    }

    /// Assign a second-phase public column.
    pub fn set(&mut self, table: &str, column: &str, values: Vec<Fp>) -> Result<(), WitnessError> {
        if !self.0.desc.table(table).and_then(|(_, t)| t.column(column)).is_some_and(|(_, c)| c.second_phase()) {
            return Err(WitnessError::NotAssignable { table: table.into(), column: column.into() });
        }
        self.0.set(table, column, values, &[ColumnKind::Public])
    }
}
