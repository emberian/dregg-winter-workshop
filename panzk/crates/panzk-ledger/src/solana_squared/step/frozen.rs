// SPDX-License-Identifier: AGPL-3.0-or-later
//! Evidence for WindOut from a Step snapshot. The caller needs the frozen
//! venue state, the ledger and, for a note, the holder's note history.
//! No batch, venue signature or new L2 state transition is involved.

use super::{Ledger, OwingPort, Root, wide};
use crate::solana_squared::{Account, venue_circuit::general};
use crate::solana_squared::{
    autopoietic_venue::{AutopoieticLeg, AutopoieticMove, AutopoieticVenue, VenueKey, kernel_digest},
    dark_ladder::{DarkLadderKey, DarkLadderVault, write_ladder_vault},
    evidence::PolytopeEscrow,
    partition_key::{MarketKey, Outcome, split_pins},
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
    Partition(&'a MarketKey, &'a general::partition::State),
    Dealer(&'a DealerKey, &'a ScoringDealerState, &'a MarketKey, &'a State),
}

fn blob(b: &mut Vec<u8>, data: &[u8]) -> Result<(), String> {
    b.extend(u32::try_from(data.len()).map_err(|_| "oversized opening")?.to_le_bytes());
    b.extend(data);
    Ok(())
}

impl Valuation<'_> {
    fn write(&self, ledger: &Ledger, home: &Root, b: &mut Vec<u8>) -> Result<(), String> {
        let issuer = ledger.get(home).and_then(Account::as_vk).ok_or("missing issuer")?;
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
            Self::Partition(k, s) => {
                s.commitment(k)?;
                b.push(rights::BOUND_PARTITION);
                b.extend(bytes(&[0x50415254495431, k.basis.legs() as u64, k.q, k.deadline]));
                b.extend(bytes(&general::partition_feed::market_name(k)));
                b.extend(s.sets.to_le_bytes());
                b.push(u8::from(s.prices.is_some()));
                if let Some(prices) = &s.prices {
                    for p in prices { b.extend(p.to_le_bytes()); }
                }
            }
            Self::Venue(k, v) if general::autopoietic::registration(k, rights::LP_SHAPE)
                .is_ok_and(|key| issuer.vk == wide(&key.bound_vk())) => {
                b.push(rights::BOUND_VENUE);
                general::autopoietic::write_frozen(k, v, b)?;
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
                if general::dealer_terms(k, d).is_ok_and(|terms| {
                    let key = crate::solana_squared::step::closing::ProvenKey { terms, shapes: vec![rights::DEALER_SHAPE, general::RIGHTS_MARK], asset: 0 };
                    issuer.vk == wide(&key.bound_vk())
                }) {
                    b.push(rights::BOUND_DEALER);
                    b.extend(bytes(&k.market));
                    b.extend(bytes(&general::parameters(d)));
                    b.extend(k.number.to_le_bytes());
                    b.extend((d.states.len() as u64).to_le_bytes());
                    for x in d.states.iter().flatten() { b.extend(x.to_le_bytes()); }
                    b.extend((d.cash as u64).to_le_bytes());
                    for x in &d.inventory { b.extend(x.to_le_bytes()); }
                } else {
                    b.push(rights::DEALER);
                    b.extend(k.to_bytes());
                    let mut state = vec![];
                    write_dealer_state(&mut state, d);
                    // The states have their digest beside it, as in dealer_commitment.
                    state.truncate(44 + d.inventory.len() * 8);
                    blob(b, &state)?;
                }
                b.extend(ledger.opening(&k.market).ok_or("missing market")?);
                b.extend(CIRCUITS[0]);
                b.extend(split_pins(mk.basis.legs()).as_flattened());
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
        state.write(ledger, &self.home, &mut issuer)?;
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

/// Public material a wallet can give the payer of a custody escape. In
/// particular it contains neither the note opening nor the spending key.
#[derive(Clone, Debug)]
pub struct CustodyNote {
    pub anchor: Hash,
    pub nullifier: Hash,
    pub key: Vec<u8>,
    pub blocks: Vec<Vec<u8>>,
    pub proof: dsig_solana_wire::prover::ProvedSlab,
}

impl StepExit {
    /// An escape of one note, whose id is its one nullifier. The single-note
    /// circuit exposes the right as its asset and units as its amount.
    pub fn custody_note(&self, vault: &Hash, pool: &Shielded, note: &Owned, to: Hash, tier: u8, seed: Hash) -> Result<CustodyNote, String> {
        use crate::solana_squared::frozen_escape::prove_note;
        let asset = self.cell.asset();
        if pool.key.asset != asset || note.note.asset_id != note_asset(asset) || note.note.amount != self.quote.units {
            return Err("expected one whole note of the quoted right".into());
        }
        let (at, path, anchor) = pool.placed_note(&note.note.commitment()).ok_or("no such note in this pool")?;
        let scope = pool.scope();
        let bind = right_binding(vault, &scope, &to, asset, self.quote.units);
        let (nullifier, proof) = prove_note(note, at.into(), &path, &anchor, &scope, &bind, tier, seed)?;
        let blocks = pool.shown_unspent_of(&[nullifier])?;
        Ok(CustodyNote { anchor, nullifier, key: pool.key_shown(), blocks, proof })
    }

    /// Bytes for `solana-squared escape --right`. A public holder signs at
    /// redemption. A pool holder includes the proof made for that recipient.
    pub fn custody_bundle(&self, note: Option<&CustodyNote>) -> Result<Vec<u8>, String> {
        let mut b = b"SSQERITE".to_vec();
        blob(&mut b, &self.issuer)?;
        blob(&mut b, &self.holder)?;
        b.push(u8::from(note.is_some()));
        if let Some(n) = note {
            b.extend(n.anchor);
            b.extend(n.nullifier);
            blob(&mut b, &n.key)?;
            b.extend(u32::try_from(n.blocks.len()).map_err(|_| "too many blocks")?.to_le_bytes());
            for piece in &n.blocks {
                blob(&mut b, piece)?;
            }
            b.push(n.proof.security_tier);
            b.extend(n.proof.vk_digest);
            b.extend(n.proof.statements_root);
            blob(&mut b, &n.proof.proof_bytes)?;
        }
        Ok(b)
    }
}

impl CustodyNote {
    /// Parse a wallet export. The quote, the holder and the statement must
    /// still be checked against the ledger and the destination.
    pub fn read_bundle(raw: &[u8]) -> Result<(&[u8], &[u8], Option<Self>), dsig_solana_wire::claim_run::Refused> {
        use dsig_solana_wire::claim_run::{Reader, Refused};
        fn field<'a>(r: &mut Reader<'a>) -> Result<&'a [u8], Refused> {
            let len = r.u32()?;
            r.take(len as usize)
        }
        let mut r = Reader(raw);
        if r.take(8)? != b"SSQERITE" { return Err(Refused::Shape); }
        let (issuer, holder) = (field(&mut r)?, field(&mut r)?);
        let note = match r.u8()? {
            0 => None,
            1 => {
                let (anchor, nullifier) = (r.take(32)?.try_into().unwrap(), r.take(32)?.try_into().unwrap());
                let key = field(&mut r)?.to_vec();
                let mut blocks = Vec::new();
                for _ in 0..r.u32()? {
                    let piece = field(&mut r)?;
                    if piece.is_empty() { return Err(Refused::Shape); }
                    blocks.push(piece.to_vec());
                }
                let proof = dsig_solana_wire::prover::ProvedSlab {
                    batch_count: 1,
                    security_tier: r.u8()?,
                    vk_digest: crate::solana_squared::frozen_escape::note_key_of(r.take(32)?).ok_or(Refused::Shape)?.1,
                    statements_root: r.take(32)?.try_into().unwrap(),
                    proof_bytes: field(&mut r)?.to_vec(),
                };
                Some(Self { anchor, nullifier, key, blocks, proof })
            }
            _ => return Err(Refused::Shape),
        };
        if !r.0.is_empty() { return Err(Refused::Shape); }
        Ok((issuer, holder, note))
    }
}

#[cfg(test)]
#[path = "frozen_tests.rs"]
pub(in crate::solana_squared) mod tests;
