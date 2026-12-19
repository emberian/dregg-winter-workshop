//! A self-contained instantiation: every Twist column in one [`dsig_binfield::pcs`] bit table.
//!
//! Each column occupies an aligned subcube of the table, so a claim on a column is the claim on
//! the table at the same point extended by the subcube's (Boolean) selector bits. A system with
//! its own shared bit table does the same placement itself and calls [`crate::prove`] and
//! [`crate::verify`] directly. Claims on [`TwistParams::external_columns`] are not opened here:
//! [`prove_committed`] and [`verify_committed`] hand them back for the caller's own columns.

use dsig_binfield::pcs::{self, BinCommitment, BinPcsError, BinPcsParams, BinPcsProof, BinProverState, BinTarget};
use dsig_binfield::{BinTranscript, ChallengeField, Destination};

use crate::params::{ColumnClaim, ColumnId, Init, TwistError, TwistParams};
use crate::protocol::{TwistProof, prove, verify};
use crate::shared::{SharedProof, prove_shared, verify_shared};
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
        if params.shared {
            // One column, the row table.
            let vars = params.column_vars(ColumnId::Row);
            return Self { bit_vars: vars.max(MIN_BIT_VARS), slots: vec![(ColumnId::Row, 0, vars)] };
        }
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
        if params.shared {
            // Row `j` at `j << row_vars`: the increment's word, then each digit's stored columns.
            let rv = params.row_vars();
            let n = params.port_words();
            for (j, &a) in w.ra.iter().enumerate() {
                let base = j << rv;
                table[(base >> 6)..(base >> 6) + n].copy_from_slice(&w.inc[j * n..(j + 1) * n]);
                for i in 0..params.d() {
                    let (v, wide) = (params.digit_of(i, a), params.is_wide(i));
                    if v != 0 {
                        let bit = base + params.row_offset(i) + if wide { v - 1 } else { 0 };
                        table[bit >> 6] |= 1 << (bit & 63);
                    }
                }
            }
            return Ok(table);
        }
        let mut set = |bit: usize| table[bit >> 6] |= 1 << (bit & 63);
        let committed = params.columns();
        let committed = |column: &ColumnId| committed.contains(column);
        for i in 0..params.d() {
            for (column, addrs) in [(ColumnId::Ra(i), &w.ra), (ColumnId::Wa(i), &w.wa)].into_iter().filter(|c| committed(&c.0)) {
                let (offset, _) = self.slot(column);
                for (j, &a) in addrs.iter().enumerate() {
                    let digit = params.digit_of(i, a);
                    if params.is_wide(i) {
                        // One address per cycle leaves the indicator of digit value 0 implicit.
                        if !(params.shared && digit == 0) {
                            set(offset + digit + (j << params.digits[i]));
                        }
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
    pub fn split_external<E>(&self, claims: Vec<ColumnClaim<E>>) -> (Vec<ColumnClaim<E>>, Vec<ColumnClaim<E>>) {
        claims.into_iter().partition(|c| self.slots.iter().any(|s| s.0 == c.column))
    }

    /// The table claim equivalent to a column claim.
    pub fn table_claim<E: ChallengeField>(&self, claim: &ColumnClaim<E>) -> (Vec<E>, E) {
        let (offset, vars) = self.slot(claim.column);
        assert_eq!(claim.point.len(), vars, "claim point width");
        let mut point = claim.point.clone();
        point.extend((vars..self.bit_vars).map(|b| if (offset >> b) & 1 == 1 { E::ONE } else { E::ZERO }));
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
    pub fn open<E: ChallengeField>(&self, claims: &[ColumnClaim<E>], t: &mut BinTranscript) -> Result<BinPcsProof<E>, BinPcsError> {
        let table_claims: Vec<_> = claims.iter().map(|c| self.layout.table_claim(c)).collect();
        pcs::open(&self.pcs, &self.state, &table_claims, t)
    }
}

/// The argument's proof: two addresses per cycle, or one ([`TwistParams::shared`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Argument {
    Separate(TwistProof),
    Shared(SharedProof),
}

impl Argument {
    pub fn to_bytes(&self) -> Vec<u8> {
        match self {
            Self::Separate(p) => p.to_bytes(),
            Self::Shared(p) => p.to_bytes(),
        }
    }
}

/// Prove with the argument `params` selects. The caller must already have absorbed its
/// commitment into `t`.
pub fn prove_argument(params: &TwistParams, init: &Init, w: &TwistWitness, t: &mut BinTranscript) -> Result<(Argument, Vec<ColumnClaim>), TwistError> {
    if params.shared {
        prove_shared(params, init, w, t).map(|(p, c)| (Argument::Shared(p), c))
    } else {
        prove(params, init, w, t).map(|(p, c)| (Argument::Separate(p), c))
    }
}

/// Verify with the argument `params` selects; a proof of the other argument is refused.
pub fn verify_argument(params: &TwistParams, init: &Init, proof: &Argument, t: &mut BinTranscript) -> Result<Vec<ColumnClaim>, TwistError> {
    match (params.shared, proof) {
        (true, Argument::Shared(p)) => verify_shared(params, init, p, t),
        (false, Argument::Separate(p)) => verify(params, init, p, t),
        _ => Err(TwistError::Shape),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommittedProof {
    pub twist: Argument,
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
    let (twist, claims) = prove_argument(params, init, w, &mut t).map_err(CommittedError::Twist)?;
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
    let claims = verify_argument(params, init, &proof.twist, &mut t).map_err(CommittedError::Twist)?;
    let (claims, external) = layout.split_external(claims);
    let table_claims: Vec<_> = claims.iter().map(|c| layout.table_claim(c)).collect();
    pcs::verify(&pcs, commitment, &table_claims, &proof.opening, &mut t).map_err(CommittedError::Pcs)?;
    Ok(external)
}
