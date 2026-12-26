// SPDX-License-Identifier: AGPL-3.0-or-later
//! Direct evaluation of Lean's venue circuits. The ledger leg supplies the openings.
//! Running SLRN computes the wires. Checking SLBC on the public statement is a
//! separate, mandatory step. Neither operation makes a proof for the L1 batch.

use std::sync::OnceLock;

use dsig_slab::slab_circuit::LoadedSlabCircuit;

use super::dark_ladder::{DarkLadderClearPublicInputs, LadderLot, dark_ladder_book_commit};
use super::scoring_dealer::{Q62_ONE, ScoringClearPublicInputs, ScoringDealerState};

struct Circuit {
    name: &'static str,
    code: &'static [u8],
    order: &'static [u8],
    loaded: OnceLock<LoadedSlabCircuit>,
}

static DEALER: Circuit = Circuit {
    name: "dealer",
    code: include_bytes!("../../artifacts/polytope_margin/dealer.slbc"),
    order: include_bytes!("../../artifacts/polytope_margin/dealer.slrn"),
    loaded: OnceLock::new(),
};
static LADDER: Circuit = Circuit {
    name: "ladder",
    code: include_bytes!("../../artifacts/polytope_margin/ladder.slbc"),
    order: include_bytes!("../../artifacts/polytope_margin/ladder.slrn"),
    loaded: OnceLock::new(),
};

impl Circuit {
    fn check(&self, public: &[u64], inputs: &[u64]) -> Result<(), String> {
        let c = self.loaded.get_or_init(|| LoadedSlabCircuit::from_slbc_bytes(self.code).expect("the emitted venue circuit"));
        let wires = c.run(self.order, inputs).map_err(|e| format!("{}.slrn: {e:?}", self.name))?;
        c.check_witness(public, &wires).map_err(|e| format!("{}.slbc: {e:?}", self.name))
    }
}

/// Apply the four-lot circuit to the entire sorted book. The same boundary
/// separates every block. Padding is never filled or counted as real base.
/// The leg also checks the full commitment and ordering across block edges.
pub(super) fn ladder(p: &DarkLadderClearPublicInputs, book: &[LadderLot]) -> Result<(), String> {
    if !p.verify_committed_sound_relation(book) {
        return Err("dark ladder public inputs disagree with the book".into());
    }
    let mut left = p.cursor_after as usize;
    let mut quote = 0u64;
    // An empty clearing still has one circuit invocation, clamped to zero.
    for i in 0..book.len().div_ceil(4).max(1) {
        let block = &book[4 * i..book.len().min(4 * i + 4)];
        let filled = left.min(block.len());
        left -= filled;
        let mut prices = [u64::MAX; 4];
        for (price, lot) in prices.iter_mut().zip(block) {
            *price = lot.price;
        }
        let cost = prices[..filled].iter().try_fold(0u64, |n, &v| n.checked_add(v)).ok_or("ladder block cost overflow")?;
        quote = quote.checked_add(cost).ok_or("ladder clearing cost overflow")?;
        let public = DarkLadderClearPublicInputs {
            book_commit: dark_ladder_book_commit(&prices),
            cursor_after: filled as u64,
            base_after: (4 - filled) as u64,
            y_quote_after: cost,
            boundary_price: p.boundary_price,
            clamp_lo: 0,
            clamp_hi: block.len() as u64,
        }.to_words();
        let mut inputs = [0; 14];
        inputs[..10].copy_from_slice(&public);
        inputs[10..].copy_from_slice(&prices);
        LADDER.check(&public, &inputs)?;
    }
    if left != 0 || quote != p.y_quote_after {
        return Err("the ladder blocks do not cover this clearing".into());
    }
    Ok(())
}

const BASIS: [[u64; 3]; 3] = [[Q62_ONE, 0, 0], [0, Q62_ONE, 0], [0, 0, Q62_ONE]];

/// The three pure payouts must actually occur in the committed market.
/// There may also be other rows (e.g. the failure payout), which the full
/// dealer price and solvency calculation still includes.
pub fn dealer_supported(state: &ScoringDealerState) -> bool {
    state.inventory.len() == 3 && BASIS.iter().all(|row| state.states.iter().any(|s| s == row))
}

/// The 15 accounting words plus the nine public payoff words of
/// marketScoringDealerCircuit. We check membership against the account's
/// matrix, without assuming it was generated from a particular spline.
pub(super) fn dealer(
    p: &ScoringClearPublicInputs,
    before: &ScoringDealerState,
    after: &ScoringDealerState,
    opening: [u64; 4],
) -> Result<(), String> {
    let (public, input) = dealer_witness(p, before, after, opening)?;
    DEALER.check(&public, &input)
}

fn dealer_witness(
    p: &ScoringClearPublicInputs,
    before: &ScoringDealerState,
    after: &ScoringDealerState,
    opening: [u64; 4],
) -> Result<([u64; 24], [u64; 85]), String> {
    let [cash_b, cost_b, cash_a, cost_a] = opening;
    let b = p.b;
    if !(1..=Q62_ONE).contains(&b) || p.bps_denom == 0 || before.inventory.len() != 3 || after.inventory.len() != 3 {
        return Err("invalid three-leg dealer inputs".into());
    }
    let mut input = [0; 85];
    input[..15].copy_from_slice(&p.to_words());
    input[15..17].copy_from_slice(&[cash_b, cost_b]);
    input[17..20].copy_from_slice(&before.inventory);
    input[20..22].copy_from_slice(&[cash_a, cost_a]);
    input[22..25].copy_from_slice(&after.inventory);
    let delta: [i128; 3] = std::array::from_fn(|i| i128::from(after.inventory[i]) - i128::from(before.inventory[i]));
    let high = *delta.iter().max().unwrap();
    let low = *delta.iter().min().unwrap();
    // The full hull quote has already been checked by apply_fill. For the
    // circuit's supporting inequality, maximize price · delta subject to
    // three positive weights summing to Q62_ONE. Give one unit to each
    // coordinate, then all remaining weight to one maximizer.
    let mut prices = [1; 3];
    prices[delta.iter().position(|&d| d == high).unwrap()] = Q62_ONE - 2;
    // On identity rows the price words themselves are exact positive weights.
    input[25..28].copy_from_slice(&prices);
    input[28..31].copy_from_slice(&prices);
    input[31..40].copy_from_slice(BASIS.as_flattened());
    let word = |n: i128| u64::try_from(n).map_err(|_| "dealer circuit word out of range");
    let shift = (-low).max(0);
    let sum = delta.iter().sum::<i128>();
    input[40] = p.bps_denom - 1;
    input[41] = word(shift)?;
    for (i, d) in delta.into_iter().enumerate() {
        input[42 + i] = word(d + shift)?;
        input[48 + i] = word((3 * d - sum).abs())?;
    }
    input[45..48].copy_from_slice(&[word(low + shift)?, word(high + shift)?, word(high - low)?]);
    input[51] = word(input[48..51].iter().copied().map(i128::from).sum::<i128>() / 3)?;
    // expAtomCheckM. The state inventory of a pure payout is its
    // coordinate, with zero remainder. Round the Pade bound upwards.
    for (atom, &s) in input[52..].chunks_exact_mut(11).zip(&after.inventory) {
        let d = s.checked_add(cost_a).ok_or("dealer exponent out of range")?;
        let n = (d / b).min(63);
        let r = d % b;
        let e = (u128::from(Q62_ONE >> n) * u128::from(3 * b - r)).div_ceil(u128::from(3 * b + r));
        atom[..5].copy_from_slice(&[s, 0, r, e.max(1) as u64, 3 * b - r]);
        for (bit, mask) in atom[5..].iter_mut().enumerate() {
            *mask = if n & (1 << bit) == 0 { 0 } else { u64::MAX };
        }
    }
    let mut public = [0; 24];
    public[..15].copy_from_slice(&p.to_words());
    public[15..].copy_from_slice(BASIS.as_flattened());
    Ok((public, input))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::dark_ladder::DarkLadderVault;
    use crate::solana_squared::scoring_dealer::{DealerKey, DealerMove, ScoringDealerLeg, FEE_BPS_DENOM, scoring_dealer_state_commit, subsidy_of};

    #[test]
    fn ladder_checks_partial_blocks_and_the_separator() {
        let lots = [2, 3, 5, 7, 11, 13, 17].map(|price| LadderLot { owner: [1; 32], bin_id: price, price });
        let mut empty = DarkLadderVault::new(vec![], 0).unwrap();
        let zero = empty.clear_against_net_demand(0, 0).unwrap();
        ladder(&DarkLadderClearPublicInputs::from_clear_result(&empty, &zero, 0, 0), &[]).unwrap();
        for cursor in 0..=lots.len() {
            let mut v = DarkLadderVault::new(lots.to_vec(), 0).unwrap();
            let res = v.clear_against_net_demand(cursor as u64, 0).unwrap();
            let p = DarkLadderClearPublicInputs::from_clear_result(&v, &res, 0, lots.len() as u64);
            ladder(&p, &lots).unwrap();
        }
        let public = DarkLadderClearPublicInputs {
            book_commit: dark_ladder_book_commit(&[2, 3, 5, 7]), cursor_after: 2, base_after: 2,
            y_quote_after: 5, boundary_price: 3, clamp_lo: 0, clamp_hi: 4,
        }.to_words();
        let mut inputs = [public.as_slice(), &[2, 3, 5, 7]].concat();
        LADDER.check(&public, &inputs).unwrap();
        inputs[7] = 6;
        assert!(LADDER.check(&inputs[..10], &inputs).unwrap_err().contains("ladder.slbc"));
    }

    #[test]
    fn dealer_binds_the_public_payoff_matrix_beside_the_accounting_words() {
        let b = 1 << 20;
        let cash = 2_000_000;
        let cost = subsidy_of(b, 3).unwrap();
        let state = ScoringDealerState::founded(b, cash.into(), 3, 12, 18).unwrap();
        let commit = scoring_dealer_state_commit(cash, cost, &state.inventory);
        let p = ScoringClearPublicInputs {
            state_before_commit: commit, state_after_commit: commit, b, kappa: 12, kappa_prime: 18,
            bps_denom: FEE_BPS_DENOM, debit_out: 0, cash_in: 0, fee: 0,
        };
        let (mut public, input) = dealer_witness(&p, &state, &state, [cash, cost, cash, cost]).unwrap();
        DEALER.check(&public, &input).unwrap();
        public.swap(15, 16);
        assert!(DEALER.check(&public, &input).unwrap_err().contains("dealer.slbc"));
    }

    #[test]
    fn dealer_checks_both_directions_and_requires_real_payouts() {
        let mut state = ScoringDealerState::founded(1 << 20, 2_000_000, 3, 12, 18).unwrap();
        assert!(dealer_supported(&state));
        let key = DealerKey::of([1; 4], &state, 0);
        for (take, give) in [(1000, 0), (0, 1000)] {
            assert!(dealer_supported(&state));
            let fill = state.quote_fill(vec![take, 0, 0], vec![give, 0, 0]).unwrap();
            let leg = ScoringDealerLeg { key, before: state, action: DealerMove::Trade { fill } };
            state = leg.step().unwrap().0;
        }
        assert_eq!(state.inventory, [0; 3]);
        state.states.pop();
        assert!(!dealer_supported(&state));
    }
}
