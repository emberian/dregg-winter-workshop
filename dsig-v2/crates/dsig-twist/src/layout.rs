//! A self-contained instantiation: every Twist column in one [`dsig_binfield::pcs`] bit table.
//!
//! Each column occupies an aligned subcube of the table, so a claim on a column is the claim on
//! the table at the same point extended by the subcube's (Boolean) selector bits. A system with
//! its own shared bit table does the same placement itself and calls [`crate::prove`] and
//! [`crate::verify`] directly. Claims on [`TwistParams::external_columns`] are not opened here:
//! [`prove_committed`] and [`verify_committed`] hand them back for the caller's own columns.

use dsig_binfield::pcs::{self, BinCommitment, BinPcsError, BinPcsParams, BinPcsProof, BinProverState, BinTarget};
use dsig_binfield::{BinExt, BinTranscript, Destination};

use crate::params::{ColumnClaim, ColumnId, Init, TwistError, TwistParams};
use crate::protocol::{TwistProof, prove, verify};
use crate::witness::TwistWitness;

/// Smallest table `BinPcs` accepts.
const MIN_BIT_VARS: usize = 13;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    pub bit_vars: usize,
    /// `(column, first bit, variables)`.
    pub slots: Vec<(ColumnId, usize, usize)>,
}

impl Layout {
    /// Columns in decreasing size, packed without gaps; every offset is a multiple of its
    /// column's size.
    pub fn new(params: &TwistParams) -> Self {
        let mut columns: Vec<(ColumnId, usize)> = params.columns().into_iter().map(|c| (c, params.column_vars(c))).collect();
        columns.sort_by_key(|c| std::cmp::Reverse(c.1));
        let mut offset = 0usize;
        let mut slots = Vec::with_capacity(columns.len());
        for (column, vars) in columns {
            slots.push((column, offset, vars));
            offset += 1 << vars;
        }
        let bit_vars = (offset.next_power_of_two().trailing_zeros() as usize).max(MIN_BIT_VARS);
        Self { bit_vars, slots }
    }

    fn slot(&self, column: ColumnId) -> (usize, usize) {
        let &(_, offset, vars) = self.slots.iter().find(|s| s.0 == column).expect("column in layout");
        (offset, vars)
    }

    /// The packed bit table (64 bits per word, little-endian) holding every column.
    pub fn table(&self, params: &TwistParams, w: &TwistWitness) -> Result<Vec<u64>, TwistError> {
        params.check()?;
        w.check(params)?;
        let mut table = vec![0u64; 1 << (self.bit_vars - 6)];
        let mut set = |bit: usize| table[bit >> 6] |= 1 << (bit & 63);
        let committed = params.columns();
        let committed = |column: &ColumnId| committed.contains(column);
        for i in 0..params.d() {
            for (column, addrs) in [(ColumnId::Ra(i), &w.ra), (ColumnId::Wa(i), &w.wa)].into_iter().filter(|c| committed(&c.0)) {
                let (offset, _) = self.slot(column);
                for (j, &a) in addrs.iter().enumerate() {
                    let digit = params.digit_of(i, a);
                    if params.is_wide(i) {
                        set(offset + digit + (j << params.digits[i]));
                    } else if digit == 1 {
                        set(offset + j);
                    }
                }
            }
        }
        for b in params.wide_bits() {
            for (column, addrs) in [(ColumnId::RaBit(b), &w.ra), (ColumnId::WaBit(b), &w.wa)].into_iter().filter(|c| committed(&c.0)) {
                let (offset, _) = self.slot(column);
                for (j, &a) in addrs.iter().enumerate() {
                    if (a >> b) & 1 == 1 {
                        set(offset + j);
                    }
                }
            }
        }
        for (column, words) in [(ColumnId::Rv, &w.rv), (ColumnId::Wv, &w.wv), (ColumnId::Inc, &w.inc)].into_iter().filter(|c| committed(&c.0)) {
            let (offset, _) = self.slot(column);
            table[offset >> 6..(offset >> 6) + words.len()].copy_from_slice(words);
        }
        Ok(table)
    }

    /// The claims on committed columns, and those on columns the table does not hold.
    pub fn split_external(&self, claims: Vec<ColumnClaim>) -> (Vec<ColumnClaim>, Vec<ColumnClaim>) {
        claims.into_iter().partition(|c| self.slots.iter().any(|s| s.0 == c.column))
    }

    /// The table claim equivalent to a column claim.
    pub fn table_claim(&self, claim: &ColumnClaim) -> (Vec<BinExt>, BinExt) {
        let (offset, vars) = self.slot(claim.column);
        assert_eq!(claim.point.len(), vars, "claim point width");
        let mut point = claim.point.clone();
        point.extend((vars..self.bit_vars).map(|b| BinExt::from_bit((offset >> b) & 1 == 1)));
        (point, claim.value)
    }
}

/// A committed trace, on the prover's side.
pub struct CommittedTrace {
    pub layout: Layout,
    pub pcs: BinPcsParams,
    state: BinProverState,
}

impl CommittedTrace {
    pub fn commitment(&self) -> &BinCommitment {
        self.state.commitment()
    }

    /// Open column claims against the committed table, continuing the transcript `t`.
    pub fn open(&self, claims: &[ColumnClaim], t: &mut BinTranscript) -> Result<BinPcsProof, BinPcsError> {
        let table_claims: Vec<_> = claims.iter().map(|c| self.layout.table_claim(c)).collect();
        pcs::open(&self.pcs, &self.state, &table_claims, t)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommittedProof {
    pub twist: TwistProof,
    pub opening: BinPcsProof,
}

impl CommittedProof {
    pub fn size_bytes(&self) -> usize {
        self.twist.to_bytes().len() + self.opening.to_bytes().len()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CommittedError {
    Twist(TwistError),
    Pcs(BinPcsError),
}

fn pcs_params(layout: &Layout, target: BinTarget, dest: Destination) -> Result<BinPcsParams, CommittedError> {
    BinPcsParams::for_destination(layout.bit_vars, target, dest).map_err(CommittedError::Pcs)
}

/// The transcript of the committed instantiation, with the commitment absorbed.
pub fn transcript(commitment: &BinCommitment) -> BinTranscript {
    let mut t = BinTranscript::new(b"dsig-twist/committed/v1");
    t.absorb_digest(b"twist/commitment", &commitment.root);
    t
}

/// Commit to the witness columns.
pub fn commit(params: &TwistParams, w: &TwistWitness, target: BinTarget, dest: Destination) -> Result<CommittedTrace, CommittedError> {
    let layout = Layout::new(params);
    let pcs = pcs_params(&layout, target, dest)?;
    let (_, state) = pcs::commit(&pcs, &layout.table(params, w).map_err(CommittedError::Twist)?);
    Ok(CommittedTrace { layout, pcs, state })
}

/// Prove consistency of a committed trace and open every claim the argument leaves on a
/// committed column. Returns the proof and the claims on external columns.
pub fn prove_committed(
    params: &TwistParams,
    init: &Init,
    w: &TwistWitness,
    committed: &CommittedTrace,
) -> Result<(CommittedProof, Vec<ColumnClaim>), CommittedError> {
    let mut t = transcript(committed.commitment());
    let (twist, claims) = prove(params, init, w, &mut t).map_err(CommittedError::Twist)?;
    let (claims, external) = committed.layout.split_external(claims);
    let opening = committed.open(&claims, &mut t).map_err(CommittedError::Pcs)?;
    Ok((CommittedProof { twist, opening }, external))
}

/// Verify a committed trace against its commitment and the initial memory. Returns the claims
/// on external columns ([`TwistParams::external_columns`]; none unless shared): the trace is
/// consistent only if the caller's own columns satisfy them.
pub fn verify_committed(
    params: &TwistParams,
    init: &Init,
    commitment: &BinCommitment,
    proof: &CommittedProof,
    target: BinTarget,
    dest: Destination,
) -> Result<Vec<ColumnClaim>, CommittedError> {
    let layout = Layout::new(params);
    let pcs = pcs_params(&layout, target, dest)?;
    let mut t = transcript(commitment);
    let claims = verify(params, init, &proof.twist, &mut t).map_err(CommittedError::Twist)?;
    let (claims, external) = layout.split_external(claims);
    let table_claims: Vec<_> = claims.iter().map(|c| layout.table_claim(c)).collect();
    pcs::verify(&pcs, commitment, &table_claims, &proof.opening, &mut t).map_err(CommittedError::Pcs)?;
    Ok(external)
}
