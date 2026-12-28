// SPDX-License-Identifier: AGPL-3.0-or-later
//! Permissionless, empty issuer and single-batch hall on an enrolled
//! two-of-three feed. Only the feed is shared. The new accounts have
//! their own bound keys, collateral, orders and independent deadline.

use super::*;
use bearer::Listing;
use panzk_zkvm::solana_squared::{
    partition_key::{Basis, MarketKey as PartitionKey, even},
    venue_circuit::general::{hall, partition, partition_feed::Anchor},
};

pub(super) const MAX_PARTITIONS: usize = 64;

/// The feed address binds the publication slot and ordered reporters.
/// The issuer program fixes the winner at equality and the failure row.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Terms {
    pub feed: String,
    pub cut: u64,
    pub q: u64,
    pub closes: u64,
    pub deadline: u64,
}

fn hex_key(at: &Root) -> String { hex::encode(address_of(at)) }

impl Terms {
    pub(super) fn write(&self, w: &mut BinWriter) {
        w.bytes(self.feed.as_bytes());
        for n in [self.cut, self.q, self.closes, self.deadline] { w.u64(n); }
    }

    pub(super) fn read(r: &mut BinReader<'_>) -> Option<Self> {
        let feed = std::str::from_utf8(r.slice(64)?).ok()?.to_owned();
        Some(Self { feed, cut: r.u64()?, q: r.u64()?, closes: r.u64()?, deadline: r.u64()? })
    }

    fn template<'a>(&self, enrolled: &'a [Listing]) -> Result<&'a Listing, String> {
        enrolled.iter().find(|x| hex_key(&x.anchor.address()) == self.feed)
            .ok_or_else(|| "expected an enrolled reporter feed address".into())
    }

    fn derive(&self, e: &MarketsEnv, base: &Listing) -> Result<Listing, String> {
        let [_, part, batch, _] = e.bearer_shapes.ok_or("no bearer proof keys")?;
        if self.cut == 0 || self.closes == 0 || self.closes > base.anchor.time
            || self.deadline <= base.anchor.time.saturating_add(4) {
            return Err("expected a positive cut, close by publication and at least five slots to resolve".into());
        }
        let key = PartitionKey {
            basis: Basis::Ranges { cuts: vec![self.cut] }, q: self.q,
            opens: self.closes, deadline: self.deadline, ..base.key.clone()
        };
        listing(base.source, key, base.anchor, part, batch)
    }
}

/// The same derivation for manifest and participant markets. No user
/// chooses the verifier, ledger address, initial state, or an owner.
pub(super) fn listing(source: Root, key: PartitionKey, anchor: Anchor, part: Root, batch: Root) -> Result<Listing, String> {
    let vk = partition::registration(&key, part)?.bound_vk();
    let initial = partition::State::default().commitment(&key)?;
    let issuer = home_of(&vk, None, &initial, source[0]);
    let b = hall::BatchKey { issuer, q: key.q, lot: 1, closes: key.opens, deadline: key.deadline };
    let v = b.registration(batch)?.bound_vk();
    let first = hall::State::default().commitment(&b)?;
    let hall = Some((home_of(&v, None, &first, 0), b));
    Ok(Listing { source, issuer, hall, vk, anchor, key })
}

/// Rebuild from the manifest on replay too. The snapshot cannot insert
/// a reporter, replace a genesis market or move terms to another issuer.
pub(super) fn all(e: &MarketsEnv, m: &Markets) -> Result<Vec<Listing>, String> {
    let mut out = bearer::listings(e, &m.claims)?;
    let enrolled = out.len();
    for (at, state) in &m.bearer {
        if let Some(terms) = &state.terms {
            let base = terms.template(&out[..enrolled])?;
            let x = terms.derive(e, base)?;
            if x.issuer != *at || out[..enrolled].iter().any(|b| b.issuer == *at) {
                return Err("partition terms do not match their issuer".into());
            }
            out.push(x);
        }
    }
    Ok(out)
}

fn prepare(env: &Env, e: &MarketsEnv, m: &Markets, ledger: &Ledger, slot: u64, terms: &Terms)
    -> Result<(Listing, Value), String>
{
    if !env.proved || !env.venues || env.custody_room || env.pool.as_ref().is_none_or(|pool| pool.proved.is_none()) {
        return Err("partition opening requires the venues proof network".into());
    }
    if m.bearer.len() >= MAX_PARTITIONS { return Err("no room for another binary partition".into()); }
    if slot.saturating_add(1) >= terms.closes { return Err("leave at least one slot for orders after opening".into()); }
    let enrolled = bearer::listings(e, &m.claims)?;
    let base = terms.template(&enrolled)?;
    if !bearer::keyed(e, ledger, m, base) || m.bearer[&base.issuer].value.is_some() {
        return Err("expected a registered, unpublished feed".into());
    }
    let x = terms.derive(e, base)?;
    let (hall, _) = x.hall.ok_or("missing partition hall")?;
    if m.bearer.contains_key(&x.issuer) || ledger.get(&x.issuer).is_some() || ledger.get(&hall).is_some() {
        return Err("partition issuer or hall already exists".into());
    }
    let review = json!({
        "address":hex_key(&x.issuer), "hall":hex_key(&hall), "basisOf":hex_key(&x.source),
        "feed":terms.feed, "reporters":x.anchor.reporters.iter().map(hex_key).collect::<Vec<_>>(),
        "publicationSlot":dec(x.anchor.time), "cut":dec(terms.cut), "q":dec(terms.q),
        "closes":dec(terms.closes), "deadline":dec(terms.deadline),
        "rule":"two_of_three", "failurePrices":even(2, terms.q).into_iter().map(dec).collect::<Vec<_>>(),
        "proofMode":ProofMode::L1Proof
    });
    Ok((x, review))
}

pub(super) fn quote(env: &Env, e: &MarketsEnv, m: &Markets, ledger: &Ledger, terms: &Terms) -> Result<Value, String> {
    let slot = ledger.slot.checked_add(1).ok_or("slot overflow")?;
    Ok(prepare(env, e, m, ledger, slot, terms)?.1)
}

pub(super) fn open(w: &mut Work, env: &Env, e: &MarketsEnv, m: &mut Markets, terms: &Terms) -> Result<Value, String> {
    let (x, review) = prepare(env, e, m, w.batch.ledger(), w.slot(), terms)?;
    let (_, batch_key) = x.hall.ok_or("missing partition hall")?;
    let shape = e.bearer_shapes.ok_or("missing hall proof key")?[2];
    let hall_vk = batch_key.registration(shape)?.bound_vk();
    let state = bearer::Opening { terms: Some(terms.clone()), ..Default::default() };
    // Both writes are ordinary step-book creates in the same atomic action.
    w.register(x.vk);
    let issuer = w.batch.create(x.vk, None, state.issuer.commitment(&x.key)?, x.source[0]).map_err(why)?;
    w.register(hall_vk);
    let hall = w.batch.create(hall_vk, None, state.hall.commitment(&batch_key)?, 0).map_err(why)?;
    m.bearer.insert(issuer, state);
    if issuer != x.issuer || Some(hall) != x.hall.map(|h| h.0) || !bearer::keyed(e, w.batch.ledger(), m, &x) {
        return Err("new partition does not match the enrolled terms".into());
    }
    Ok(review)
}
