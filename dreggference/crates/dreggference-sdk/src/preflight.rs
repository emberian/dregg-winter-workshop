// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Client-side admission of an operator's `OperatorBond`, to re-run against a fresh read of the
//! bond before every query rather than once at startup: an operator can request an unbond at any
//! moment, and the stake it moves into `unbonding_amount` leaves with it after `unbond_slots`
//! however the queries it served in between are later judged.

use dreggference_wire::protocol::OperatorBond;

/// Why an operator's bond does not back a query.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BondRefusal {
    /// `active == 0`: below the minimum bond, slashed out, or never activated.
    Inactive,
    /// The active `bonded_amount` alone is below what the query needs.
    InsufficientActive { bonded: u64, required: u64 },
    /// An unbond is pending and the active `bonded_amount` alone is below what the query needs;
    /// `withdrawable_in` is how many slots remain until the unbonding stake may leave (`0` once
    /// it may).
    Unbonding { bonded: u64, unbonding: u64, required: u64, withdrawable_in: u64 },
}

/// Admit `bond` for a query needing `min_required` staked `$DREGG` at slot `now_slot`.
///
/// Only the active `bonded_amount` counts. `unbonding_amount` never does: it is already on its
/// way out and cannot be relied on to answer for a query served now.
pub fn verify_operator_active_bond(
    bond: &OperatorBond,
    min_required: u64,
    now_slot: u64,
) -> Result<(), BondRefusal> {
    if bond.active == 0 {
        return Err(BondRefusal::Inactive);
    }
    if bond.bonded_amount >= min_required {
        return Ok(());
    }
    if bond.unbonding_amount > 0 {
        return Err(BondRefusal::Unbonding {
            bonded: bond.bonded_amount,
            unbonding: bond.unbonding_amount,
            required: min_required,
            withdrawable_in: bond.unbond_ready_slot.saturating_sub(now_slot),
        });
    }
    Err(BondRefusal::InsufficientActive { bonded: bond.bonded_amount, required: min_required })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bond(active: u8, bonded: u64, unbonding: u64, ready: u64) -> OperatorBond {
        OperatorBond {
            operator: [1; 32],
            vault: [2; 32],
            bonded_amount: bonded,
            unbonding_amount: unbonding,
            unbond_requested_slot: 0,
            unbond_ready_slot: ready,
            withdraw_locked_until_slot: 0,
            epochs_clean: 0,
            reputation_weight: 0,
            slashed_count: 0,
            active_challenges: 0,
            active_disputes: 0,
            total_slashed: 0,
            auto_compound: 0,
            active,
            bump: 0,
            vault_bump: 0,
            last_clean_epoch: 0,
        }
    }

    #[test]
    fn unbonding_stake_never_counts_toward_a_query() {
        // 100 bonded + 900 unbonding is a 100-stake operator, not a 1,000-stake one.
        let b = bond(1, 100, 900, 5_000);
        assert_eq!(
            verify_operator_active_bond(&b, 1_000, 4_000),
            Err(BondRefusal::Unbonding { bonded: 100, unbonding: 900, required: 1_000, withdrawable_in: 1_000 })
        );
        assert_eq!(
            verify_operator_active_bond(&b, 1_000, 6_000),
            Err(BondRefusal::Unbonding { bonded: 100, unbonding: 900, required: 1_000, withdrawable_in: 0 })
        );
        // Its remaining active stake still backs a query that needs no more than it.
        assert_eq!(verify_operator_active_bond(&b, 100, 4_000), Ok(()));
        assert_eq!(
            verify_operator_active_bond(&bond(1, 99, 0, 0), 100, 0),
            Err(BondRefusal::InsufficientActive { bonded: 99, required: 100 })
        );
        assert_eq!(verify_operator_active_bond(&bond(0, 1_000, 0, 0), 1, 0), Err(BondRefusal::Inactive));
    }
}
