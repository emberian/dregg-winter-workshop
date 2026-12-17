//! The managed local worker already has a funded opening, a verified
//! voucher and a fixture receipt key. Reuse the compact collection effect
//! and ticket without fabricating an external signer or an RPC grant.
use super::{
    authorized, codec, escrow, pool5_nullifier, private, r1_group, read, sha256,
    LocalMarket, Pin, Result, ShieldedPayWordVerifier, Terms, quote,
};
use crate::market::{close, payout::retain::opening, payout_apply, ReceiptPqKey};
use dreggference_node::paid_service::{compact::RetainedNote, r1::PILOT_EXPIRY};
use dreggference_sdk::dreggfi_router::local_market::{RetainTerms, RETAIN_CONTEXT};
use dreggference_wire::mldsa44::MLDSA44_SIG_LEN;
use panzk_passkey_wasm::pool5::WasmPool5Vault;
use std::path::Path;

struct Authority {
    terms: RetainTerms,
    key: ReceiptPqKey,
    wallet: Pin,
    channel_terms: Terms,
    scope: Pin,
    pin: [u8; 72],
    earned: Vec<u8>,
}

// Reconstruct exactly the funding pin, nullifier and amount the operator
// signed. There is no dependence on buyer custody or the purchase directory.
fn authority(worker: &Path, capacity: u64, market: &LocalMarket) -> Result<Authority> {
    private(worker)?;
    if !worker.join("opening").symlink_metadata()?.is_file() {
        return Err("missing R1 operator opening".into());
    }
    let (o, terms) = codec::read_opening(worker, capacity, 2, PILOT_EXPIRY)?;
    let reserved = terms
        .registered_amount()
        .map_err(|_| "invalid R1 reserve")?;
    let note = terms.channel_note(quote(), reserved, &o.secret, o.salt);
    let funding = note.commitment();
    let channel = pool5_nullifier(
        &terms.channel_key(&o.secret),
        &funding,
        o.index.into(),
        &o.scope,
    );

    let base: Pin = read(&worker.join("claim.pin"), 32)?
        .try_into()
        .map_err(|_| "invalid R1 funding pin")?;
    let prior = market.snapshot(base)?;
    let (id, seed) = match read(&worker.join("key"), 57)?.as_slice() {
        s if s == [46; 57] => (43, [46; 57]),
        s if s == [47; 57] && capacity != 5 => (45, [47; 57]),
        _ => return Err("invalid local R1 operator".into()),
    };
    let earned = read(&worker.join("earned"), 108)?;
    let mut verifier =
        ShieldedPayWordVerifier::new(terms, o.scope, 5).map_err(|_| "invalid R1 channel")?;
    verifier
        .verify_wire_tick(&earned)
        .map_err(|_| "invalid R1 worker voucher")?;
    let ticks = verifier.current_voucher().tick;
    let row = r1_group::plan(&terms, ticks)?;
    if prior.current_root() != o.root
        || prior.pool_scope() != o.scope
        || o.scope != crate::market::net().scope()
        || prior.tree().len() != o.first
        || o.index.checked_add(3) != Some(o.first)
        || prior.live_payword_leaf(&terms, &note, o.index.into(), &o.secret) != Some(funding)
        || terms.payee_owner_root != escrow::descriptor([id; 32])?.owner_root
    {
        return Err("retained payment differs from funded R1 job".into());
    }
    let mut pin = [0u8; 72];
    pin[..32].copy_from_slice(&base);
    pin[32..64].copy_from_slice(&channel);
    pin[64..].copy_from_slice(&row.earned.to_le_bytes());
    let reservation = sha256(&[b"private-order/retain/v1", &pin, &earned, &[id]]);
    Ok(Authority {
        terms: RetainTerms {
            base,
            funding,
            index: o.index,
            reservation,
            channel,
            asset: quote(),
            reserved,
            due: row.earned,
            ticks,
        },
        key: ReceiptPqKey::from_classical_seed(&seed),
        wallet: [id; 32],
        channel_terms: terms,
        scope: o.scope,
        pin,
        earned,
    })
}

const INTENT: &str = "retain-intent.sig";
const NOTE: &str = "retained-note.bin";

// Caller holds the order lock. Persist the encrypted opening and intent
// before committing the ticket. A lost reply recovers the signed first spend.
pub(crate) fn collect(order: &Path, dir: &Path) -> Result<Pin> {
    let mut market = LocalMarket::open(&order.join("market"))?;
    let primary = dir == order.join("initial");
    let capacity = if primary {
        5
    } else {
        let state = read(&order.join("initial/state"), 98)?;
        match state.get(1) {
            Some(ticks @ 1..=3) => u64::from(4 - ticks),
            _ => return Err("invalid R1 prefix".into()),
        }
    };

    let worker = dir.join("worker");
    let authority = authority(&worker, capacity, &market)?;
    let Authority {
        terms,
        wallet,
        channel_terms,
        scope,
        pin,
        earned,
        ..
    } = &authority;
    let terminal = market.first_spend(terms.channel)?;
    let checkpoint = if dir.join("settled.pin").try_exists()? {
        Some(terminal.ok_or("missing retained payment")?)
    } else {
        None
    };
    let (id, _, _) = authorized(dir, *channel_terms, *scope, terms.funding, pin, checkpoint)?;
    if *wallet != [id; 32]
        || channel_terms.payer_refund_owner_root != escrow::descriptor([42; 32])?.owner_root
        || read(&dir.join("pin"), 72)? != pin
        || read(&dir.join("buyer/claim.pin"), 32)? != terms.base
        || read(&dir.join("buyer/authorized"), 108)? != *earned
    {
        return Err("R1 buyer and operator records differ".into());
    }
    claim(&mut market, &worker, authority, terminal)
}

/// The operator's half of a retained collection. It reads the worker's
/// private files and the ordered ledger and nothing of the buyer's. The
/// caller has already matched the voucher to the buyer's authorization,
/// or is a settlement-only control with no buyer record.
fn claim(
    market: &mut LocalMarket,
    worker: &Path,
    authority: Authority,
    terminal: Option<Pin>,
) -> Result<Pin> {
    let Authority {
        terms, key, wallet, ..
    } = authority;
    if terminal.is_some() {
        return recover(market, worker, terms, &key).map(|(terminal, _, _)| terminal);
    }
    if market.pin() != Some(terms.base) {
        return Err("R1 retained claim requires the original funded head".into());
    }
    let prior = market.pool().ok_or("missing R1 funding")?;
    let candidate = payout_apply::claim_only(
        prior.clone(),
        terms.channel,
        terms.due,
        PILOT_EXPIRY,
        &read(&worker.join("claim.bin"), 16 << 20)?,
    )?;
    let (note, effect) = opening(prior, &candidate, terms)?;
    note.open(&WasmPool5Vault::open(wallet, None)?, terms, effect)?;
    let bytes = bincode::serialize(&note)?;
    if !worker.join(NOTE).try_exists()? {
        close::retain(worker, NOTE, &bytes)?;
    } else if read(&worker.join(NOTE), 8192)? != bytes {
        return Err("R1 payment opening changed".into());
    }
    if !worker.join(INTENT).try_exists()? {
        let sig = key
            .sign_message(&effect, RETAIN_CONTEXT)
            .ok_or("cannot sign R1 claim")?;
        close::retain(worker, INTENT, &sig)?;
    }
    let sig = read(&worker.join(INTENT), MLDSA44_SIG_LEN)?;
    market
        .commit_retained(candidate, terms, key.pk(), &sig)
        .map_err(Into::into)
}

fn recover(
    market: &LocalMarket,
    worker: &Path,
    terms: RetainTerms,
    key: &ReceiptPqKey,
) -> Result<(Pin, RetainedNote, Pin)> {
    let sig = read(&worker.join(INTENT), MLDSA44_SIG_LEN)?;
    let terminal = market.recover_retained(terms, key.pk(), &sig)?;
    let (note, effect) = opening(
        &market.snapshot(terms.base)?,
        &market.snapshot(terminal)?,
        terms,
    )?;
    if read(&worker.join(NOTE), 8192)? != bincode::serialize(&note)? {
        return Err("R1 retained note differs from signed collection".into());
    }
    Ok((terminal, note, effect))
}

/// Recover the primary operator's exact signed receipt from the worker's
/// private files and the existing ordered ledger, including after a spend.
pub(crate) fn worker_receipt(
    worker: &Path,
    market: &LocalMarket,
) -> Result<(RetainTerms, ReceiptPqKey, Pin, RetainedNote, Pin)> {
    let Authority {
        terms, key, wallet, ..
    } = authority(worker, 5, market)?;
    let (_, note, effect) = recover(market, worker, terms, &key)?;
    note.open(&WasmPool5Vault::open(wallet, None)?, terms, effect)?;
    Ok((terms, key, wallet, note, effect))
}

/// Retain the primary operator's proceeds from its own records alone. A
/// settlement-only control has a funded channel, a voucher and a claim
/// proof but no buyer directory to compare them against.
#[cfg(test)]
pub(crate) fn claim_primary(market: &mut LocalMarket, worker: &Path) -> Result<Pin> {
    let authority = authority(worker, 5, market)?;
    let terminal = market.first_spend(authority.terms.channel)?;
    claim(market, worker, authority, terminal)
}
