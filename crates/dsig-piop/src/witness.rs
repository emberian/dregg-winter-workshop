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

    fn check(&self, kinds: &[ColumnKind], except: &[(usize, usize)]) -> Result<(), WitnessError> {
        for (ti, t) in self.desc.tables().iter().enumerate() {
            for (ci, c) in t.columns().iter().enumerate() {
                if kinds.contains(&c.kind()) && !except.contains(&(ti, ci)) && self.cols[ti][ci].len() != t.rows() {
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

    /// Assign a committed or public column (exactly `2^log_rows` values).
    pub fn set(&mut self, table: &str, column: &str, values: Vec<Fp>) -> Result<(), WitnessError> {
        self.0.set(table, column, values, &[ColumnKind::Committed, ColumnKind::Public])
    }

    pub fn get(&self, table: &str, column: &str) -> Option<&[Fp]> {
        self.0.get(table, column)
    }

    /// The public part, for the verifier.
    pub fn public_inputs(&self) -> PublicInputs<'d> {
        let mut p = PublicInputs::new(self.0.desc);
        for (ti, t) in self.0.desc.tables().iter().enumerate() {
            for (ci, c) in t.columns().iter().enumerate() {
                if c.kind() == ColumnKind::Public {
                    p.0.cols[ti][ci] = self.0.cols[ti][ci].clone();
                }
            }
        }
        p
    }

    pub(crate) fn check(&self) -> Result<(), WitnessError> {
        self.0.check(&[ColumnKind::Committed, ColumnKind::Public], &[])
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

    pub fn set(&mut self, table: &str, column: &str, values: Vec<Fp>) -> Result<(), WitnessError> {
        self.0.set(table, column, values, &[ColumnKind::Public])
    }

    pub fn get(&self, table: &str, column: &str) -> Option<&[Fp]> {
        self.0.get(table, column)
    }

    pub(crate) fn check_except(&self, deferred: &[(usize, usize)]) -> Result<(), WitnessError> {
        self.0.check(&[ColumnKind::Public], deferred)
    }

    pub(crate) fn columns(&self) -> &[Vec<Vec<Fp>>] {
        &self.0.cols
    }
}
