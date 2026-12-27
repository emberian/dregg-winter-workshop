//! Observe origin settlement without creating a second escrow. The host must
//! supply its authoritative verifier and authenticate finalized tips upstream.
//! A local outcome port commits to this observation. It cannot prove finality,
//! authorize a payout, or establish that a chain failed to include a fill.

use super::{
    CallAuthenticator, Digest50, FloorChecker, IntervalBound, Lair, MembraneId, MembraneRegistry,
    PipelineMode, SoonConstraint, SoonError, SoonId, words_bytes,
};
use crate::soonvar::{ResolvedSoonValue, SoonResolutionWitness};
use crate::zolean::{BusPortDir, ZoleanBusWitness};
use dreggference_wire::interchain::{EscrowLifecycle, InterchainSettlementVerifier};
use dsig_field::keccak::keccak256;

pub const SCHEMA_ESCROW_OUTCOME_V1: u64 = u64::from_le_bytes(*b"XCESCR01");
/// An open-solver settlement additionally commits the successful origin
/// credit's full payout account. Legacy and refund observations remain v1.
pub const SCHEMA_OPEN_SOLANA_PAYOUT_V1: u64 = u64::from_le_bytes(*b"XCSOLP01");
/// Scalar outcome codes match the vault's terminal escrow statuses.
pub const SETTLED_TO_SOLVER: i128 = 2;
pub const REFUNDED_TO_MAKER: i128 = 3;

/// A handle into the Lair's existing SoonTable. All lifecycle state stays
/// in the origin verifier and the callback table.
#[derive(Clone, Copy, Debug)]
pub struct EscrowWatch {
    pub soon_id: SoonId,
    pub intent_id: [u8; 32],
}

fn observation(
    source: &InterchainSettlementVerifier,
    id: [u8; 32],
    lair_id: u64,
) -> Result<([u8; 32], [u8; 48], EscrowLifecycle), SoonError> {
    let (terms, status) = source
        .escrows
        .get(&id)
        .ok_or(SoonError::ConstraintRefused("unknown origin escrow"))?;
    if terms.intent_id() != id || terms.drglink_bus_commit48 == [0; 48] {
        return Err(SoonError::ConstraintRefused("invalid escrow binding"));
    }
    // intent_id already commits both pool scopes and the entire bus port.
    let binding = keccak256(
        &[
            b"DRG/LAIR/ESCROW/v1".as_slice(),
            &lair_id.to_le_bytes(),
            &source.spine_scope,
            &source.finality_grace_period.to_le_bytes(),
            &id,
        ]
        .concat(),
    );
    Ok((binding, terms.drglink_bus_commit48, *status))
}

impl<A: CallAuthenticator, F: FloorChecker> Lair<A, F> {
    /// Allocate a local callback. Its era window is independent of the
    /// order's wall-clock expiry and the origin's refund challenge period.
    #[allow(clippy::too_many_arguments)]
    pub fn watch_escrow(
        &mut self,
        source: &InterchainSettlementVerifier,
        intent_id: [u8; 32],
        registry: &MembraneRegistry,
        constraint_book_vk: Digest50,
        membranes: Vec<MembraneId>,
        open_era: u64,
        expiry_era: u64,
        salt: [u64; 4],
    ) -> Result<EscrowWatch, SoonError> {
        let (binding, causal_ancestor_commit48, _) = observation(source, intent_id, self.lair_id)?;
        let record = self.soons.allocate_next(
            registry,
            self.lair_id,
            self.lair_id,
            PipelineMode::Arg,
            constraint_book_vk,
            membranes,
            vec![],
            open_era,
            expiry_era,
            binding,
            IntervalBound::range(SETTLED_TO_SOLVER, REFUNDED_TO_MAKER),
            vec![SoonConstraint::LightconeWindow {
                causal_ancestor_commit48,
                open_era,
                expiry_era,
            }],
            salt,
        )?;
        Ok(EscrowWatch {
            soon_id: record.soon_id,
            intent_id,
        })
    }

    /// Returns None only for a live callback observing a recorded nonterminal
    /// escrow. Use a fresh salt for the terminal outcome port.
    pub fn poll_escrow(
        &mut self,
        watch: EscrowWatch,
        source: &InterchainSettlementVerifier,
        registry: &MembraneRegistry,
        now_era: u64,
        salt: [u64; 4],
    ) -> Result<Option<ResolvedSoonValue>, SoonError> {
        let (binding, bus, status) = observation(source, watch.intent_id, self.lair_id)?;
        let id = watch.soon_id;
        let rec = self.soons.get(id).ok_or(SoonError::UnknownSoonId(id))?;
        if rec.header.stapled_value_digest != binding {
            return Err(SoonError::HeaderMismatch("wrong escrow or spine policy"));
        }
        let outcome = match status {
            EscrowLifecycle::Open | EscrowLifecycle::RefundRequested { .. } => {
                rec.pending_bounds()?;
                rec.check_live(registry, now_era)?;
                return Ok(None);
            }
            EscrowLifecycle::SettledToSolver | EscrowLifecycle::SettledOpenSolana { .. } => {
                SETTLED_TO_SOLVER
            }
            EscrowLifecycle::RefundedToMaker => REFUNDED_TO_MAKER,
        };
        let header = rec.header.clone();
        let membranes = rec.membrane_stack.clone();
        let common = keccak256(
            &[
                b"DRG/LAIR/ESCROW/RESULT/v1".as_slice(),
                &words_bytes(&header.payload_words()),
                &outcome.to_le_bytes(),
            ]
            .concat(),
        );
        let (schema, digest) = match status {
            EscrowLifecycle::SettledOpenSolana { payout_account } => (
                SCHEMA_OPEN_SOLANA_PAYOUT_V1,
                keccak256(
                    &[
                        b"DRG/LAIR/ESCROW/SOLANA-PAYOUT/v1".as_slice(),
                        &common,
                        &payout_account,
                    ]
                    .concat(),
                ),
            ),
            _ => (SCHEMA_ESCROW_OUTCOME_V1, common),
        };
        let words = std::array::from_fn(|i| {
            u64::from_le_bytes(digest[8 * i..8 * i + 8].try_into().unwrap())
        });
        let witness = SoonResolutionWitness {
            causal_ancestor_commit48: Some(bus),
            ..Default::default()
        };
        self.soons
            .resolve_staged(
                id,
                &header,
                &membranes,
                registry,
                now_era,
                outcome,
                words,
                None,
                &witness,
                |_, payload_words| {
                    if salt == [0; 4] {
                        return Err(SoonError::BusSaltZero);
                    }
                    Ok(ZoleanBusWitness {
                        direction: BusPortDir::Export,
                        schema,
                        payload_words,
                        salt,
                    }
                    .to_public())
                },
            )
            .map(Some)
    }
}
