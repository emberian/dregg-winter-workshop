//! The leanXMSS aggregate ([`dsig_agg::leanxmss`]) with its table opening wrapped.
//!
//! Statement, hints, `Keccak-GKR` and wiring are those of
//! [`dsig_agg::leanxmss::prove_aggregate`]; only the commitment to the `Input || Output` table and
//! the discharge of the three claims on it differ ([`crate::wrap`]). Like the `BinPcs` aggregate
//! this proof is not zero knowledge: the hints are public.

use dsig_agg::leanxmss::{AggregateError, AggregateStatement, Hint, Signature, trace_aggregate};
use dsig_agg::wiring::{self, WiringError, WiringProof};
use dsig_binfield::{BIN_EXT_BYTES, BinExt};
use dsig_field::keccak::State;
use dsig_keccak_gkr::GkrProof;
use dsig_lattice_pcs::ring71::SecurityTier;

use crate::wrap::{WrapError, WrapParams, WrappedProof, prove_wrapped, verify_wrapped};

/// One wrapped proof that every claim of a statement has a valid signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WrappedAggregate {
    /// One hint per claim, in statement order.
    pub hints: Vec<Hint>,
    pub wiring: WiringProof,
    pub proof: WrappedProof,
}

/// Byte sizes of the parts of a [`WrappedAggregate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AggregateBytes {
    pub hints: usize,
    pub wiring: usize,
    pub root: usize,
    pub gkr: usize,
    pub batch: usize,
    pub bridge: usize,
    pub opening: usize,
}

impl AggregateBytes {
    pub fn total(&self) -> usize {
        self.hints + self.wiring + self.root + self.gkr + self.batch + self.bridge + self.opening
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WrappedAggregateError {
    /// The statement is malformed, a signature is invalid, or a hint does not fit its claim.
    Statement(AggregateError),
    /// The parameters are for a different number of permutations than the statement pads to.
    Params,
    Wiring(WiringError),
    Wrap(WrapError),
}

impl From<AggregateError> for WrappedAggregateError {
    fn from(e: AggregateError) -> Self {
        Self::Statement(e)
    }
}

impl From<WiringError> for WrappedAggregateError {
    fn from(e: WiringError) -> Self {
        Self::Wiring(e)
    }
}

impl From<WrapError> for WrappedAggregateError {
    fn from(e: WrapError) -> Self {
        Self::Wrap(e)
    }
}

/// Wrap parameters for `stmt` (its padded permutation count fixes the table) at `tier`, with the
/// 24-layer GKR.
pub fn params_for(stmt: &AggregateStatement, tier: SecurityTier) -> Option<WrapParams> {
    WrapParams::with_tier(stmt.padded_permutations(), tier)
}

/// Wrap parameters for `stmt` at `tier` with the 12-layer checkpointed GKR: half the GKR
/// transcript, for a committed table twice as large.
pub fn checkpointed_params_for(stmt: &AggregateStatement, tier: SecurityTier) -> Option<WrapParams> {
    WrapParams::checkpointed_with_tier(stmt.padded_permutations(), tier)
}

fn wiring_elements(w: &WiringProof) -> impl Iterator<Item = &BinExt> {
    w.hi_rounds.iter().flatten().chain(&w.family_evals).chain(w.lo_rounds.iter().flatten()).chain([&w.table_eval])
}

impl WrappedAggregate {
    pub fn bytes(&self, params: &WrapParams) -> AggregateBytes {
        let p = self.proof.bytes(params);
        AggregateBytes {
            hints: Hint::BYTES * self.hints.len(),
            wiring: self.wiring.byte_len(),
            root: p.root,
            gkr: p.gkr,
            batch: p.batch,
            bridge: p.bridge,
            opening: p.opening,
        }
    }

    /// The hint count, the hints, the three wiring lengths, the wiring elements, then the
    /// wrapped proof: sixteen bytes of framing over [`AggregateBytes::total`].
    pub fn to_bytes(&self, params: &WrapParams) -> Vec<u8> {
        let mut out = Vec::with_capacity(16 + self.bytes(params).total());
        let put = |out: &mut Vec<u8>, x: usize| out.extend_from_slice(&(x as u32).to_le_bytes());
        put(&mut out, self.hints.len());
        self.hints.iter().for_each(|h| out.extend_from_slice(&h.to_bytes()));
        put(&mut out, self.wiring.hi_rounds.len());
        put(&mut out, self.wiring.family_evals.len());
        put(&mut out, self.wiring.lo_rounds.len());
        wiring_elements(&self.wiring).for_each(|e| out.extend_from_slice(&e.to_bytes()));
        out.extend_from_slice(&self.proof.to_bytes(params));
        out
    }

    pub fn from_bytes(params: &WrapParams, bytes: &[u8]) -> Option<Self> {
        let mut rest = bytes;
        fn take<'a>(rest: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (head, tail) = rest.split_at_checked(n)?;
            *rest = tail;
            Some(head)
        }
        fn count(rest: &mut &[u8]) -> Option<usize> {
            Some(u32::from_le_bytes(take(rest, 4)?.try_into().unwrap()) as usize)
        }
        fn ext(rest: &mut &[u8]) -> Option<BinExt> {
            Some(BinExt::from_bytes(take(rest, BIN_EXT_BYTES)?.try_into().unwrap()))
        }
        fn pairs(rest: &mut &[u8], n: usize) -> Option<Vec<[BinExt; 2]>> {
            (0..n).map(|_| Some([ext(rest)?, ext(rest)?])).collect()
        }
        let n = count(&mut rest)?;
        let hints = take(&mut rest, n.checked_mul(Hint::BYTES)?)?.as_chunks().0.iter().map(Hint::from_bytes).collect();
        let (hi, families, lo) = (count(&mut rest)?, count(&mut rest)?, count(&mut rest)?);
        let elements = 2usize.checked_mul(hi)?.checked_add(families)?.checked_add(2usize.checked_mul(lo)?)?.checked_add(1)?;
        if rest.len() < BIN_EXT_BYTES.checked_mul(elements)? {
            return None;
        }
        let hi_rounds = pairs(&mut rest, hi)?;
        let family_evals = (0..families).map(|_| ext(&mut rest)).collect::<Option<_>>()?;
        let lo_rounds = pairs(&mut rest, lo)?;
        let table_eval = ext(&mut rest)?;
        let proof = WrappedProof::from_bytes(params, GkrProof::encoded_len(params.variant, params.instances), rest)?;
        Some(Self { hints, wiring: WiringProof { hi_rounds, family_evals, lo_rounds, table_eval }, proof })
    }
}

/// Prove that every claim of `stmt` is signed by the signature at the same position.
pub fn prove_aggregate_wrapped(
    params: &WrapParams,
    stmt: &AggregateStatement,
    signatures: &[Signature],
) -> Result<WrappedAggregate, WrappedAggregateError> {
    let (hints, inputs) = trace_aggregate(stmt, signatures)?;
    prove_aggregate_wrapped_traced(params, stmt, hints, &inputs)
}

/// [`prove_aggregate_wrapped`] from the output of [`trace_aggregate`], without checking it: the
/// proof verifies only if `inputs` really are the hinted verifications.
pub fn prove_aggregate_wrapped_traced(
    params: &WrapParams,
    stmt: &AggregateStatement,
    hints: Vec<Hint>,
    inputs: &[State],
) -> Result<WrappedAggregate, WrappedAggregateError> {
    if params.instances != stmt.padded_permutations() || inputs.len() != params.instances {
        return Err(WrappedAggregateError::Params);
    }
    let calls = stmt.calls(&hints)?;
    let mut t = stmt.transcript(&hints);
    let (_, proof, wiring) = prove_wrapped(params, params.variant, inputs, &mut t, |t, words, _| {
        let (wiring, claim) = wiring::prove(&calls, words, params.instances, t)?;
        Ok::<_, WrappedAggregateError>((vec![claim], wiring))
    })?;
    Ok(WrappedAggregate { hints, wiring, proof })
}

/// Succinct in the signatures (none are read), linear in the claims: accepts only if the claims
/// are strictly ascending and every claim has a signature `dsig_agg::leanxmss::verify` accepts.
pub fn verify_aggregate_wrapped(
    params: &WrapParams,
    stmt: &AggregateStatement,
    proof: &WrappedAggregate,
) -> Result<(), WrappedAggregateError> {
    if params.instances != stmt.padded_permutations() {
        return Err(WrappedAggregateError::Params);
    }
    let calls = stmt.calls(&proof.hints)?;
    let mut t = stmt.transcript(&proof.hints);
    verify_wrapped(params, params.variant, &proof.proof, &mut t, |t| {
        Ok::<_, WrappedAggregateError>(vec![wiring::verify(&calls, params.instances, &proof.wiring, t)?])
    })
}
