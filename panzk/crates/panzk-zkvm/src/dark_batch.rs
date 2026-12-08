//! Dark batch settlement: a `k`-party [`crate::co_receipt::BatchCoReceipt`] whose one clearing
//! vector is the verified outcome of a sealed uniform-price batch auction
//! ([`dsig_dark_coord::dark_fba`]), instead of a vector the matcher chose.
//!
//! The auction clears among three custodians over secret-shared orders and publishes only the
//! clearing tick, the cleared volume, one padded note per order, and a hash-based proof that
//! these are the uniform-price clearing of the admitted orders. A settlement binds a batch to
//! that proof in four steps ([`verify_dark_fba_settlement`]):
//!
//! 1. the batch proof verifies for the admitted manifest and the published outcome;
//! 2. the batch's clearing vector is [`dark_clearing_vector`] of the verified outcome and the
//!    auction id, so every maker's residual membrane was filled with the verified price and
//!    with the admission table (the slot owners) it consents to;
//! 3. every settling owner opens its own order commitment ([`DarkFillOpening`]), which gives
//!    its side and its fill against the verified note;
//! 4. the net asset flow of every principal over the batch's edges is exactly its opened fills
//!    at the one clearing price: no edge moves anything else.
//!
//! The host then refuses a slot it already settled
//! ([`crate::bushel_host::BushelHost::accept_batch_co_receipt`]), so a fill settles once.
//!
//! What stays hidden: orders that do not settle are never opened, whether they were unfilled or
//! simply have not settled yet. A settling owner reveals its own order (side, limit tick,
//! quantity) and fill, and the edges' deltas are public as in any batch.

use std::collections::BTreeMap;

use dsig_dark_coord::dark_fba::{self, Epoch, Manifest, OrderOpening, Outcome, PublicBatch, K};

use crate::bushel_host::{AssetDelta, BushelId, Digest50, PrincipalId, digest50, words_bytes};
use crate::co_receipt::BatchEdge;

/// How lots and ticks of an auction map to asset amounts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DarkSettlementTerms {
    /// The good the auction trades.
    pub good_asset: BushelId,
    /// The asset the good is paid in.
    pub quote_asset: BushelId,
    /// Units of `good_asset` in one lot.
    pub lot_size: u64,
    /// Units of `quote_asset` paid per lot at tick `0`.
    pub tick_base: u64,
    /// Units of `quote_asset` added to the price of a lot by each tick.
    pub tick_step: u64,
}

impl DarkSettlementTerms {
    /// Units of `quote_asset` one lot costs at `tick`.
    pub fn price(&self, tick: u8) -> Option<u64> {
        if usize::from(tick) >= K {
            return None;
        }
        self.tick_step.checked_mul(u64::from(tick))?.checked_add(self.tick_base)
    }

    fn words(&self) -> [u64; 5] {
        [self.good_asset, self.quote_asset, self.lot_size, self.tick_base, self.tick_step]
    }
}

/// An auction's admission table: the ordered order commitments and the principal that owns each
/// slot. The table is authenticated outside this module (it is the auction's admission log);
/// its digest rides in the clearing vector, so a maker's membrane fill names the table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DarkAuction {
    pub epoch: Epoch,
    pub terms: DarkSettlementTerms,
    pub manifest: Vec<Manifest>,
    /// `owners[slot]` settles the fill of `manifest[slot]`.
    pub owners: Vec<PrincipalId>,
}

impl DarkAuction {
    /// The digest of the epoch, the terms, the admission root and the slot owners.
    pub fn id(&self) -> Digest50 {
        digest50(
            b"bushel.dark_fba.auction.v1",
            &[
                &words_bytes(&self.epoch),
                &words_bytes(&self.terms.words()),
                &dark_fba::admission_root(&self.manifest),
                &words_bytes(&self.owners),
            ],
        )
    }
}

/// An owner's opening of the order it admitted at `slot`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DarkFillOpening {
    pub slot: u32,
    pub opening: OrderOpening,
}

/// What a dark batch carries besides its edges: the auction, its verified public outcome, and
/// the openings of the fills this batch settles.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DarkFbaSettlement {
    pub auction: DarkAuction,
    pub public: PublicBatch,
    /// The batch proof in its canonical encoding (`dark_fba::BatchProof::write_to`).
    pub proof: Vec<u8>,
    /// The settled slots, strictly ascending.
    pub openings: Vec<DarkFillOpening>,
}

impl DarkFbaSettlement {
    /// Canonical digest, bound into the digest of the batch that carries the settlement.
    pub fn digest(&self) -> Digest50 {
        let auction_id = self.auction.id();
        let notes = words_bytes(&self.public.notes);
        let mut openings = Vec::with_capacity(self.openings.len() * 52);
        for o in &self.openings {
            openings.extend_from_slice(&o.slot.to_le_bytes());
            openings.extend_from_slice(&words_bytes(&o.opening.0));
        }
        digest50(
            b"bushel.dark_fba.settlement.v1",
            &[
                &auction_id,
                &[self.public.outcome.tick],
                &self.public.outcome.volume.to_le_bytes(),
                &notes,
                &self.proof,
                &openings,
            ],
        )
    }
}

/// Why a dark settlement was refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DarkBatchError {
    Shape(&'static str),
    /// The batch proof does not verify for the manifest and the published outcome.
    Clearing(dsig_dark_coord::Error),
    /// The auction cleared no volume, so there is no price to settle at.
    NoTrade,
    PriceOverflow,
    /// The batch's clearing vector is not the verified outcome's.
    ClearingVectorMismatch,
    /// An opening is not the commitment admitted at its slot, or contradicts the slot's note.
    Opening { slot: u32, error: dsig_dark_coord::Error },
    /// Some principal's net flow over the edges is not its opened fills at the clearing price.
    FlowMismatch,
}

/// A verified settlement: the auction, the price of a lot, and the slots it settles.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DarkSettled {
    pub auction_id: Digest50,
    pub price: u64,
    pub slots: Vec<u32>,
}

/// The one clearing vector of a dark batch: `[price, tick, volume]` and the auction id as seven
/// little-endian words (the last zero-padded). Every edge's membrane is filled with it.
pub fn dark_clearing_vector(auction_id: &Digest50, price: u64, outcome: Outcome) -> Vec<u64> {
    let mut v = vec![price, u64::from(outcome.tick), outcome.volume];
    let mut padded = [0u8; 56];
    padded[..50].copy_from_slice(auction_id);
    for chunk in padded.chunks_exact(8) {
        let mut word = [0u8; 8];
        word.copy_from_slice(chunk);
        v.push(u64::from_le_bytes(word));
    }
    v
}

/// Net signed flow per `(principal, asset)`; entries that net to zero are absent.
pub type Flows = BTreeMap<(PrincipalId, BushelId), i128>;

fn add_flows(net: &mut Flows, who: PrincipalId, deltas: &[AssetDelta]) {
    for d in deltas {
        *net.entry((who, d.asset)).or_insert(0) += i128::from(d.delta as i64);
    }
}

/// The net flow of every principal over the public deltas of `edges`.
pub fn edge_flows(edges: &[BatchEdge]) -> Flows {
    let mut net = Flows::new();
    for e in edges {
        add_flows(&mut net, e.co_receipt.owner_a, &e.co_receipt.delta_a);
        add_flows(&mut net, e.fill.owner_b, &e.fill.delta_b);
    }
    net.retain(|_, v| *v != 0);
    net
}

/// Verify a dark settlement against the net `flows` of a batch's edges ([`edge_flows`]) and the
/// batch's `clearing` vector. See the module documentation for the four checks.
pub fn verify_dark_fba_settlement(
    s: &DarkFbaSettlement,
    flows: &Flows,
    clearing: &[u64],
) -> Result<DarkSettled, DarkBatchError> {
    let a = &s.auction;
    let terms = &a.terms;
    if a.owners.len() != a.manifest.len() {
        return Err(DarkBatchError::Shape("one owner per admitted order"));
    }
    if terms.good_asset == terms.quote_asset || terms.lot_size == 0 {
        return Err(DarkBatchError::Shape("terms need two assets and a positive lot"));
    }
    let mut proof = s.proof.as_slice();
    dark_fba::verify_encoded(a.epoch, &a.manifest, &s.public, &mut proof).map_err(DarkBatchError::Clearing)?;
    if !proof.is_empty() {
        return Err(DarkBatchError::Shape("bytes after the batch proof"));
    }
    let outcome = s.public.outcome;
    if outcome.volume == 0 {
        return Err(DarkBatchError::NoTrade);
    }
    let price = terms.price(outcome.tick).ok_or(DarkBatchError::PriceOverflow)?;
    let auction_id = a.id();
    if clearing != dark_clearing_vector(&auction_id, price, outcome) {
        return Err(DarkBatchError::ClearingVectorMismatch);
    }
    if s.openings.is_empty() {
        return Err(DarkBatchError::Shape("no fill opened"));
    }
    let mut expected = Flows::new();
    let mut slots = Vec::with_capacity(s.openings.len());
    let mut previous: Option<u32> = None;
    for o in &s.openings {
        if previous.is_some_and(|p| o.slot <= p) {
            return Err(DarkBatchError::Shape("opened slots not strictly ascending"));
        }
        previous = Some(o.slot);
        let i = o.slot as usize;
        let (Some(m), Some(&note)) = (a.manifest.get(i), s.public.notes.get(i)) else {
            return Err(DarkBatchError::Shape("opened slot outside the batch"));
        };
        let (order, fill) = dark_fba::open_admitted_order(a.epoch, i, m, note, &o.opening)
            .map_err(|error| DarkBatchError::Opening { slot: o.slot, error })?;
        let sign: i128 = if order.buy { 1 } else { -1 };
        let lots = i128::from(fill);
        let owner = a.owners[i];
        *expected.entry((owner, terms.good_asset)).or_insert(0) += sign * lots * i128::from(terms.lot_size);
        *expected.entry((owner, terms.quote_asset)).or_insert(0) -= sign * lots * i128::from(price);
        slots.push(o.slot);
    }
    expected.retain(|_, v| *v != 0);
    if &expected != flows {
        return Err(DarkBatchError::FlowMismatch);
    }
    Ok(DarkSettled { auction_id, price, slots })
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_dark_coord::dark_fba::{Custodian, Order, OwnerKey};
    use dsig_field::rng::XofRng;

    const GOOD: BushelId = 0xA55E_0001;
    const QUOTE: BushelId = 0xA55E_0002;
    const BUYER: PrincipalId = 11;
    const SELLER: PrincipalId = 22;
    const RESTING: PrincipalId = 33;

    /// A buy of 2 lots at tick 10, a sell of 1 lot at tick 2 and an empty slot clear 1 lot at
    /// tick 2. Returns the settlement of both fills and the owners' keys.
    fn cleared() -> (DarkFbaSettlement, Vec<OwnerKey>) {
        let mut rng = XofRng::from_seed([7; 32]);
        let epoch = [7, 9];
        let mut custodians: [Custodian; 3] = core::array::from_fn(|i| Custodian::new(i).unwrap());
        let mut manifest = Vec::new();
        let mut keys = Vec::new();
        for (slot, (buy, tick, quantity)) in [(true, 10, 2), (false, 2, 1), (false, 0, 0)].into_iter().enumerate() {
            let (m, packets, key) = dark_fba::submit(epoch, slot, Order { buy, tick, quantity }, &mut rng).unwrap();
            for (c, p) in custodians.iter_mut().zip(packets) {
                c.ingest(epoch, &m, p).unwrap();
            }
            manifest.push(m);
            keys.push(key);
        }
        let candidate = dark_fba::evaluate(epoch, custodians.each_ref(), &mut rng).unwrap();
        assert_eq!(candidate.public.outcome, Outcome { tick: 2, volume: 1 });
        let mut proof = Vec::new();
        dark_fba::prove(&manifest, &candidate, &mut rng).unwrap().write_to(&mut proof).unwrap();
        let settlement = DarkFbaSettlement {
            auction: DarkAuction {
                epoch,
                terms: DarkSettlementTerms { good_asset: GOOD, quote_asset: QUOTE, lot_size: 10, tick_base: 100, tick_step: 5 },
                manifest,
                owners: vec![BUYER, SELLER, RESTING],
            },
            public: candidate.public.clone(),
            proof,
            openings: vec![
                DarkFillOpening { slot: 0, opening: keys[0].opening() },
                DarkFillOpening { slot: 1, opening: keys[1].opening() },
            ],
        };
        (settlement, keys)
    }

    /// One lot at tick 2 costs `100 + 2 * 5 = 110`: the buyer takes 10 of the good for 110.
    fn uniform_flows(quote: i128) -> Flows {
        Flows::from([((BUYER, GOOD), 10), ((BUYER, QUOTE), -quote), ((SELLER, GOOD), -10), ((SELLER, QUOTE), quote)])
    }

    #[test]
    fn a_dark_batch_settles_only_the_opened_fills_at_the_verified_uniform_price() {
        let (s, keys) = cleared();
        let id = s.auction.id();
        let clearing = dark_clearing_vector(&id, 110, s.public.outcome);
        assert_eq!(clearing.len(), 10);
        assert_eq!(&clearing[..3], &[110, 2, 1]);

        let settled = verify_dark_fba_settlement(&s, &uniform_flows(110), &clearing).unwrap();
        assert_eq!(settled, DarkSettled { auction_id: id, price: 110, slots: vec![0, 1] });

        // A clearing the proof does not cover: another tick, another volume, a tampered note.
        let mut other_tick = s.clone();
        other_tick.public.outcome.tick = 3;
        let v = dark_clearing_vector(&id, 115, other_tick.public.outcome);
        assert!(matches!(verify_dark_fba_settlement(&other_tick, &uniform_flows(115), &v), Err(DarkBatchError::Clearing(_))));
        let mut other_note = s.clone();
        other_note.public.notes[0] ^= 3;
        assert!(matches!(verify_dark_fba_settlement(&other_note, &uniform_flows(110), &clearing), Err(DarkBatchError::Clearing(_))));
        let mut damaged = s.clone();
        let last = damaged.proof.len() - 1;
        damaged.proof[last] ^= 1;
        assert!(verify_dark_fba_settlement(&damaged, &uniform_flows(110), &clearing).is_err());
        let mut trailing = s.clone();
        trailing.proof.push(0);
        assert!(verify_dark_fba_settlement(&trailing, &uniform_flows(110), &clearing).is_err());

        // A clearing vector the matcher chose: another price, or another admission table.
        let cheaper = dark_clearing_vector(&id, 109, s.public.outcome);
        assert_eq!(verify_dark_fba_settlement(&s, &uniform_flows(109), &cheaper), Err(DarkBatchError::ClearingVectorMismatch));
        let mut other_owners = s.clone();
        other_owners.auction.owners[1] = RESTING;
        assert_eq!(verify_dark_fba_settlement(&other_owners, &uniform_flows(110), &clearing), Err(DarkBatchError::ClearingVectorMismatch));

        // Edges that do not move exactly the opened fills at the one price: a seller paid less,
        // a bystander riding along, a buyer taking the lot the order book did not fill.
        assert_eq!(verify_dark_fba_settlement(&s, &uniform_flows(109), &clearing), Err(DarkBatchError::FlowMismatch));
        let mut bystander = uniform_flows(110);
        bystander.insert((RESTING, GOOD), 5);
        assert_eq!(verify_dark_fba_settlement(&s, &bystander, &clearing), Err(DarkBatchError::FlowMismatch));
        let mut double = uniform_flows(220);
        double.insert((BUYER, GOOD), 20);
        double.insert((SELLER, GOOD), -20);
        assert_eq!(verify_dark_fba_settlement(&s, &double, &clearing), Err(DarkBatchError::FlowMismatch));

        // Openings: only the buyer's (its fill has no counter-flow), another owner's row, a slot
        // listed twice, a slot outside the batch.
        let mut lone = s.clone();
        lone.openings.pop();
        assert_eq!(verify_dark_fba_settlement(&lone, &uniform_flows(110), &clearing), Err(DarkBatchError::FlowMismatch));
        let mut swapped = s.clone();
        swapped.openings[0].opening = keys[1].opening();
        assert!(matches!(
            verify_dark_fba_settlement(&swapped, &uniform_flows(110), &clearing),
            Err(DarkBatchError::Opening { slot: 0, .. })
        ));
        let mut twice = s.clone();
        twice.openings[1] = twice.openings[0];
        assert!(matches!(verify_dark_fba_settlement(&twice, &uniform_flows(110), &clearing), Err(DarkBatchError::Shape(_))));
        let mut outside = s.clone();
        outside.openings[1].slot = 3;
        assert!(matches!(verify_dark_fba_settlement(&outside, &uniform_flows(110), &clearing), Err(DarkBatchError::Shape(_))));

        // The resting order may be opened too: it filled nothing, so it moves nothing.
        let mut with_resting = s.clone();
        with_resting.openings.push(DarkFillOpening { slot: 2, opening: keys[2].opening() });
        assert_eq!(verify_dark_fba_settlement(&with_resting, &uniform_flows(110), &clearing).unwrap().slots, vec![0, 1, 2]);
        assert_ne!(with_resting.digest(), s.digest());
    }
}
