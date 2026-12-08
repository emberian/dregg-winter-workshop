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
    /// An unbond is pending, so the operator cannot back a new query even while its remaining
    /// active balance is sufficient; `withdrawable_in` is how many slots remain until the
    /// unbonding stake may leave (`0` once it may).
    Unbonding { bonded: u64, unbonding: u64, required: u64, withdrawable_in: u64 },
}

/// Admit `bond` for a query needing `min_required` staked `$DREGG` at slot `now_slot`.
///
/// Any nonzero `unbonding_amount` refuses admission, regardless of the active balance: a new
/// query must not consume stake the operator is already withdrawing from the dispute window.
pub fn verify_operator_active_bond(
    bond: &OperatorBond,
    min_required: u64,
    now_slot: u64,
) -> Result<(), BondRefusal> {
    if bond.active == 0 {
        return Err(BondRefusal::Inactive);
    }
    if bond.unbonding_amount > 0 {
        return Err(BondRefusal::Unbonding {
            bonded: bond.bonded_amount,
            unbonding: bond.unbonding_amount,
            required: min_required,
            withdrawable_in: bond.unbond_ready_slot.saturating_sub(now_slot),
        });
    }
    if bond.bonded_amount >= min_required {
        return Ok(());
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
    fn any_pending_unbond_refuses_a_new_query() {
        let b = bond(1, 100, 900, 5_000);
        assert_eq!(
            verify_operator_active_bond(&b, 1_000, 4_000),
            Err(BondRefusal::Unbonding { bonded: 100, unbonding: 900, required: 1_000, withdrawable_in: 1_000 })
        );
        assert_eq!(
            verify_operator_active_bond(&b, 100, 6_000),
            Err(BondRefusal::Unbonding { bonded: 100, unbonding: 900, required: 100, withdrawable_in: 0 })
        );
        // A large active balance does not let an operator keep admitting work after unbonding.
        assert_eq!(
            verify_operator_active_bond(&bond(1, 10_000, 1, 5_000), 1_000, 4_000),
            Err(BondRefusal::Unbonding { bonded: 10_000, unbonding: 1, required: 1_000, withdrawable_in: 1_000 })
        );
        assert_eq!(
            verify_operator_active_bond(&bond(1, 99, 0, 0), 100, 0),
            Err(BondRefusal::InsufficientActive { bonded: 99, required: 100 })
        );
        assert_eq!(verify_operator_active_bond(&bond(1, 100, 0, 0), 100, 0), Ok(()));
        assert_eq!(verify_operator_active_bond(&bond(0, 1_000, 0, 0), 1, 0), Err(BondRefusal::Inactive));
    }
}
