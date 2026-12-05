//! Column commitments and the evaluation claims they must discharge.
//!
//! The PIOP never sees how a committed column is bound. The prover hands each table's committed
//! columns to an [`Oracle`], which returns binding bytes; those bytes go into the proof and the
//! transcript. At the end, [`crate::prove`] returns and [`crate::verify`] outputs the same
//! [`Claims`]: the commitments and the exact list of `(table, column, point, value)` evaluation
//! claims a polynomial commitment scheme must discharge. Soundness of the PIOP is stated in the
//! model where those claims are checked against the committed columns, which is what
//! [`IdealOracle`] does.

use crate::ir::{KECCAK_BITS_PER_INSTANCE, KeccakVariant, PiopDescriptor};
use dsig_field::keccak::{RC, State, keccak_f, keccak_p, round, turboshake256};
use dsig_field::{Ext5, Fp, poly};

/// Binds committed columns. Implementations must make the returned bytes binding: two
/// different column sets must not yield the same bytes.
pub trait Oracle {
    /// Commit to the committed columns of `table`, given as `(column index, values)` in
    /// descriptor order. The returned bytes are written into the proof and absorbed.
    fn commit(&mut self, table: usize, columns: &[(usize, &[Fp])]) -> Vec<u8>;
}

/// A table commitment as it appears in the proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Commitment {
    pub table: usize,
    pub bytes: Vec<u8>,
}

/// `MLE(column)(point) == value`, with `point` little-endian (`point[i]` binds index bit `i`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalClaim {
    pub table: usize,
    pub column: usize,
    pub point: Vec<Ext5>,
    pub value: Ext5,
}

/// A Keccak relation the PIOP does not check: for every instance, the committed output (and
/// midpoint) bit columns are the permutation of the committed input bit column. Each side is
/// `(table, column)`; instance `i` is rows `2048 i .. 2048 i + 1600` (bit `k` of state word `w` at row `64 w + k`),
/// rows `1600 .. 2048` of each instance are zero. Booleanity of the input and midpoint columns
/// is a descriptor gate (the loader insists on it); everything else is owed by the discharger.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeccakObligation {
    pub name: String,
    pub variant: KeccakVariant,
    pub input: (usize, usize),
    pub midpoint: Option<(usize, usize)>,
    pub output: (usize, usize),
    pub log_rows: usize,
}

/// What remains after the PIOP verifier accepts: discharge every evaluation claim against the
/// commitments, and every Keccak obligation with a coprocessor proof. Accepting a proof with
/// `keccak` non-empty and not discharging it is unsound.
#[must_use = "undischarged PIOP Claims provide zero commitment or Keccak soundness"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claims {
    pub commitments: Vec<Commitment>,
    pub evals: Vec<EvalClaim>,
    pub keccak: Vec<KeccakObligation>,
}

impl Claims {
    pub(crate) fn new(desc: &PiopDescriptor) -> Self {
        let keccak = desc
            .keccak_gkr_calls()
            .iter()
            .map(|k| KeccakObligation {
                name: k.name().to_string(),
                variant: k.variant(),
                input: k.input(),
                midpoint: k.midpoint(),
                output: k.output(),
                log_rows: desc.tables()[k.input().0].log_rows(),
            })
            .collect();
        Self { commitments: Vec::new(), evals: Vec::new(), keccak }
    }
}

/// TurboSHAKE256 domain byte of an [`IdealOracle`] binding.
pub const IDEAL_ORACLE_DOMAIN: u8 = dsig_field::keccak::DOMAIN_IDEAL_ORACLE;

/// The ideal column oracle: binds by a TurboSHAKE256 hash of the columns and discharges a claim
/// by evaluating the multilinear extension of the stored column.
#[derive(Default)]
pub struct IdealOracle {
    tables: Vec<Stored>,
}

struct Stored {
    table: usize,
    binding: Vec<u8>,
    columns: Vec<(usize, Vec<Fp>)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OracleError {
    /// A claim or commitment names a table the oracle never committed.
    UnknownTable(usize),
    /// The proof carries different binding bytes from the ones the oracle produced.
    CommitmentMismatch(usize),
    UnknownColumn { table: usize, column: usize },
    /// [`IdealOracle::discharge`] was asked to accept claims that still owe this Keccak call.
    UndischargedKeccak(String),
    /// The committed bit columns of this call are not a Keccak permutation.
    KeccakRelation(String),
    PointLength { table: usize, column: usize },
    WrongValue { table: usize, column: usize },
}

impl IdealOracle {
    pub fn new() -> Self {
        Self::default()
    }

    fn table(&self, table: usize) -> Result<&Stored, OracleError> {
        self.tables.iter().find(|t| t.table == table).ok_or(OracleError::UnknownTable(table))
    }

    /// A committed column, as stored.
    pub fn column(&self, table: usize, column: usize) -> Option<&[Fp]> {
        self.table(table).ok()?.columns.iter().find(|(c, _)| *c == column).map(|(_, v)| v.as_slice())
    }

    /// Check every commitment and evaluation claim; refuse if any Keccak obligation is owed.
    pub fn discharge(&self, claims: &Claims) -> Result<(), OracleError> {
        if let Some(k) = claims.keccak.first() {
            return Err(OracleError::UndischargedKeccak(k.name.clone()));
        }
        self.discharge_evals(claims)
    }

    /// [`IdealOracle::discharge`], with every Keccak obligation handed to `keccak` (a
    /// coprocessor verifier, or [`IdealOracle::keccak_relation`] in the ideal model).
    pub fn discharge_with(
        &self,
        claims: &Claims,
        mut keccak: impl FnMut(&IdealOracle, &KeccakObligation) -> Result<(), OracleError>,
    ) -> Result<(), OracleError> {
        self.discharge_evals(claims)?;
        claims.keccak.iter().try_for_each(|k| keccak(self, k))
    }

    /// The ideal Keccak functionality: check the relation directly on the stored columns.
    pub fn keccak_relation(&self, k: &KeccakObligation) -> Result<(), OracleError> {
        let bad = || OracleError::KeccakRelation(k.name.clone());
        let side = |(t, c): (usize, usize)| self.column(t, c).ok_or(OracleError::UnknownColumn { table: t, column: c });
        let input = side(k.input)?;
        let mid = k.midpoint.map(side).transpose()?;
        let output = side(k.output)?;
        let states = |bits: &[Fp]| -> Option<Vec<State>> {
            bits.chunks_exact(KECCAK_BITS_PER_INSTANCE)
                .map(|inst| {
                    let mut s = [0u64; 25];
                    for (j, b) in inst.iter().enumerate() {
                        match (b.value(), j < 1600) {
                            (0, _) => {}
                            (1, true) => s[j / 64] |= 1 << (j % 64),
                            _ => return None,
                        }
                    }
                    Some(s)
                })
                .collect()
        };
        let (ins, outs) = (states(input).ok_or_else(bad)?, states(output).ok_or_else(bad)?);
        let mids = mid.map(|m| states(m).ok_or_else(bad)).transpose()?;
        for (i, (a, out)) in ins.iter().zip(&outs).enumerate() {
            let mut s = *a;
            match (k.variant, &mids) {
                (KeccakVariant::TurboShake12, _) => keccak_p(&mut s, 12),
                (KeccakVariant::Keccak24, None) => keccak_f(&mut s),
                (KeccakVariant::Keccak24, Some(m)) => {
                    RC[..12].iter().for_each(|rc| round(&mut s, *rc));
                    if s != m[i] {
                        return Err(bad());
                    }
                    RC[12..].iter().for_each(|rc| round(&mut s, *rc));
                }
            }
            if s != *out {
                return Err(bad());
            }
        }
        Ok(())
    }

    fn discharge_evals(&self, claims: &Claims) -> Result<(), OracleError> {
        for c in &claims.commitments {
            if self.table(c.table)?.binding != c.bytes {
                return Err(OracleError::CommitmentMismatch(c.table));
            }
        }
        for e in &claims.evals {
            if !claims.commitments.iter().any(|c| c.table == e.table) {
                return Err(OracleError::UnknownTable(e.table));
            }
            let (_, values) = self
                .table(e.table)?
                .columns
                .iter()
                .find(|(c, _)| *c == e.column)
                .ok_or(OracleError::UnknownColumn { table: e.table, column: e.column })?;
            if values.len() != 1 << e.point.len() {
                return Err(OracleError::PointLength { table: e.table, column: e.column });
            }
            if poly::mle_eval_base(values, &e.point) != e.value {
                return Err(OracleError::WrongValue { table: e.table, column: e.column });
            }
        }
        Ok(())
    }
}

impl Oracle for IdealOracle {
    fn commit(&mut self, table: usize, columns: &[(usize, &[Fp])]) -> Vec<u8> {
        let mut data = Vec::new();
        data.extend_from_slice(&(table as u64).to_le_bytes());
        data.extend_from_slice(&(columns.len() as u64).to_le_bytes());
        for (c, values) in columns {
            data.extend_from_slice(&(*c as u64).to_le_bytes());
            data.extend_from_slice(&(values.len() as u64).to_le_bytes());
            for v in *values {
                data.extend_from_slice(&v.to_bytes());
            }
        }
        let mut digest = vec![0u8; 32];
        turboshake256(&data, IDEAL_ORACLE_DOMAIN, &mut digest);
        self.tables.retain(|t| t.table != table);
        let columns = columns.iter().map(|(c, v)| (*c, v.to_vec())).collect();
        self.tables.push(Stored { table, binding: digest.clone(), columns });
        digest
    }
}
