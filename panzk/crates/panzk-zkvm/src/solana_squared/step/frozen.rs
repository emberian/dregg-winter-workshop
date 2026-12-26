// SPDX-License-Identifier: AGPL-3.0-or-later
//! Evidence for WindOut from a Step snapshot. The caller needs the frozen
//! venue state, the ledger and, for a note, the holder's note history.
//! No batch, venue signature or new L2 state transition is involved.

use super::{Ledger, OwingPort, Root, wide};
use crate::solana_squared::{
    autopoietic_venue::{AutopoieticLeg, AutopoieticMove, AutopoieticVenue, VenueKey, kernel_digest},
    dark_ladder::{DarkLadderKey, DarkLadderVault, write_ladder_vault},
    evidence::PolytopeEscrow,
    partition_key::{MarketKey, Outcome, SPLITS},
    partition_market::State,
    scoring_dealer::{DealerKey, ScoringDealerState, write_dealer_state},
    shielded_amm::{CIRCUITS, Hash, Leaving, Owned, Shielded, Spending, note_asset},
};
use dreggference_wire::pool5::{DrgPool5Note, SparsePool5Tree};
use dsig_solana_wire::{ledger_run::bytes, note_out::right_binding, pcs::SolanaSecurityTier, wind_out::rights::{self, Quote}};

/// The state preimages. A dealer's market is opened under the same root.
pub enum Valuation<'a> {
    Cover(&'a PolytopeEscrow),
    Ladder(&'a DarkLadderKey, &'a DarkLadderVault),
    Venue(&'a VenueKey, &'a AutopoieticVenue),
    Dealer(&'a DealerKey, &'a ScoringDealerState, &'a MarketKey, &'a State),
}

fn blob(b: &mut Vec<u8>, data: &[u8]) -> Result<(), String> {
    b.extend(u32::try_from(data.len()).map_err(|_| "oversized opening")?.to_le_bytes());
    b.extend(data);
    Ok(())
}

impl Valuation<'_> {
    fn write(&self, ledger: &Ledger, b: &mut Vec<u8>) -> Result<(), String> {
        match self {
            Self::Cover(c) => {
                b.push(rights::COVER);
                b.extend(bytes(&c.cover));
                b.extend(c.posted.to_le_bytes());
            }
            Self::Ladder(k, v) => {
                b.push(rights::LADDER);
                b.extend(k.to_bytes());
                let mut state = vec![];
                write_ladder_vault(&mut state, v);
                blob(b, &state)?;
            }
            Self::Venue(k, v) => {
                b.push(rights::VENUE);
                // Keep the exact canonical key and books. Replace the two
                // circuit blobs with the digest used by commitment_with.
                let kernel = &v.gauge.kernel;
                let raw = AutopoieticLeg { key: (*k).clone(), before: (*v).clone(), action: AutopoieticMove::TickGauge }.to_bytes();
                let start = 4 + k.to_bytes().len();
                let end = raw.len() - 9 - kernel.slbc.len() - kernel.slrn.len();
                b.extend(&raw[..start]);
                blob(b, &raw[start..end])?;
                b.extend(kernel_digest(&kernel.slbc, &kernel.slrn));
            }
            Self::Dealer(k, d, mk, m) => {
                b.push(rights::DEALER);
                b.extend(k.to_bytes());
                let mut state = vec![];
                write_dealer_state(&mut state, d);
                // The states have their digest beside it, as in dealer_commitment.
                state.truncate(44 + d.inventory.len() * 8);
                blob(b, &state)?;
                b.extend(ledger.opening(&k.market).ok_or("missing market")?);
                b.extend(CIRCUITS[0]);
                b.extend(SPLITS.as_flattened());
                blob(b, &mk.to_bytes())?;
                b.extend(bytes(&m.view.commitment()));
                b.extend(m.sets.to_le_bytes());
                let (tag, value) = match m.outcome {
                    None => (0u64, 0),
                    Some(Outcome::Valid(x)) => (1, x),
                    Some(Outcome::Failure) => (2, 0),
                };
                b.extend(tag.to_le_bytes());
                b.extend(value.to_le_bytes());
                blob(b, &m.hall.as_ref().map_or_else(Vec::new, |h| h.committed()))?;
            }
        }
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub struct StepExit {
    pub cell: OwingPort,
    pub quote: Quote,
    /// Input of the QUOTE instruction.
    pub issuer: Vec<u8>,
    /// Input of the REDEEM instruction. The first opening also begins a note run.
    pub holder: Vec<u8>,
}

impl OwingPort {
    pub fn frozen_exit(&self, ledger: &Ledger, units: u64, state: Valuation<'_>) -> Result<StepExit, String> {
        let debt = OwingPort { owner: self.home, ..*self };
        // This quote opens the two cells under the exact key, as Quote::read
        // and Quote::holder do. Another registered key with the same asset
        // number must not prevent redemption of an existing frozen debt.
        let balance = self.balance_at(ledger).map_err(|_| "invalid holder cell")?;
        let liability = debt.balance_at(ledger).map_err(|_| "invalid debt cell")?;
        if units == 0 || balance < 0 || units > balance as u64 || liability >= 0 || balance as u64 > liability.unsigned_abs() {
            return Err("unbacked bearer claim".into());
        }
        let open = |k: &Root| ledger.opening(k).ok_or("missing frozen account");
        let mut issuer = [self.kind.to_le_bytes(), units.to_le_bytes()].concat();
        issuer.extend(open(&self.home)?);
        issuer.extend(open(&debt.key())?);
        issuer.extend(ledger.registry.way(&self.vk()).words().into_iter().flat_map(u64::to_le_bytes));
        state.write(ledger, &mut issuer)?;
        let quote = Quote::read(&wide(&ledger.root()), ledger.inbox, &issuer).map_err(|e| format!("frozen quote refused: {e:?}"))?;
        let holder = [open(&self.owner)?, open(&self.key())?].concat();
        Ok(StepExit { cell: *self, quote, issuer, holder })
    }
}

impl StepExit {
    /// Burn one complete note. No change note can be appended after freeze.
    /// The wallet may rebuild the note tree from public commitments.
    pub fn leave_note(&self, vault: &Hash, pool: &Shielded, tree: &SparsePool5Tree, note: &Owned, to: Hash, seed: Hash) -> Result<Leaving, String> {
        let asset = self.cell.asset();
        let units = self.quote.units;
        if note.note.asset_id != note_asset(asset) || pool.key.asset != asset || note.note.amount != units {
            return Err("expected one whole note of the right".into());
        }
        let way = pool.key.out.ok_or("the settled pool key does not pin an L1 verifier")?;
        let tier = SolanaSecurityTier::from_tag(way.tier).ok_or("unknown proof tier")?;
        let scope = pool.scope();
        let binding = right_binding(vault, &scope, &to, asset, units);
        let at = pool.find(&note.note.commitment()).ok_or("missing note")?;
        let made = core::array::from_fn(|i| {
            let mut salt = note.note.salt;
            salt[0] ^= (i + 1) as u8;
            DrgPool5Note::standard(note.note.asset_id, 0, note.note.owner_root, salt)
        });
        let spend = Spending::new(scope, binding, note, at, tree, made, units).ok_or("invalid note path")?;
        if !pool.anchors().contains(&spend.root) { return Err("the frozen pool does not retain this root".into()); }
        let leaving = Leaving::prove(&spend, &to, tier, seed)?;
        pool.shown_unspent(&leaving.nullifiers)?;
        Ok(leaving)
    }
}

#[cfg(test)]
#[path = "frozen_tests.rs"]
mod tests;
