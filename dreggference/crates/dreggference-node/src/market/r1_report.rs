//! Economic receipt for an existing managed R1 order. The private host orders
//! verified appends. This reader checks their effects and the buyer's notes,
//! without replaying inference or treating the receipt as a spending permit.
use super::{close::read, codec, escrow, Bill, LeaseUsage, LocalMarket, Result, quote};
use dreggference_node::paid_service::{r1_group, SHA256};
use dreggference_sdk::dreggfi_router::{
    ChainShieldedPool as Pool, DreggFiClientWallet, PayWordStatus,
};
use dreggference_wire::{
    pool5::pool5_nullifier,
    pool5_payword::{Pool5PayWordChannelTerms as Terms, ShieldedPayWordVerifier},
    receipt::sha256,
};
use serde_json::{json, Value};
use std::{fs::File, os::unix::fs::MetadataExt, path::Path};

type Pin = [u8; 32];

#[path = "r1_retain.rs"]
mod r1_retain;
#[cfg(test)]
pub(crate) use r1_retain::claim_primary;
pub(crate) use r1_retain::{collect, worker_receipt};

// Deserialize only the cross-check. Never propagate private results, paths
// or serde diagnostics into the exported receipt.
#[derive(serde::Deserialize)]
struct Completion {
    worker_quote: Vec<(u8, u64)>,
    tokens: [u32; 2],
    settlement: Option<String>,
    #[serde(default)]
    bytes: Vec<u8>,
}

// Deliberately not Serialize. Only the summary and a hiding commitment
// may leave the order host. The terminal digest is private.
pub(crate) struct Report {
    pub summary: Value,
    pub terminal: Pin,
    pub delivery: Vec<u8>,
}

fn private(path: &Path) -> Result<()> {
    let m = path.symlink_metadata()?;
    // SAFETY: geteuid takes no arguments.
    if !m.is_dir() || m.uid() != unsafe { libc::geteuid() } || m.mode() & 0o077 != 0 {
        return Err("expected a private R1 directory".into());
    }
    Ok(())
}

fn authorized(
    dir: &Path,
    terms: Terms,
    scope: Pin,
    leaf: Pin,
    pin: &[u8],
    terminal: Option<Pin>,
) -> Result<(u8, u32, r1_group::GroupPlan)> {
    let buyer = dir.join("buyer");
    let state = read(&dir.join("state"), 98)?;
    let wire = read(&buyer.join("authorized"), 108)?;
    let mut verifier =
        ShieldedPayWordVerifier::new(terms, scope, 5).map_err(|_| "invalid R1 channel")?;
    verifier
        .verify_wire_tick(&wire)
        .map_err(|_| "invalid R1 buyer voucher")?;
    let tick = verifier.current_voucher().tick;
    let row = r1_group::plan(&terms, tick)?;
    if let Some(terminal) = terminal {
        let digest = sha256(&[b"private-order/settled/v1", &terminal, pin, &state, &wire]);
        if read(&dir.join("settled.pin"), 32)? != digest {
            return Err("R1 terminal differs from authorized settlement".into());
        }
    }
    if !matches!(state.len(), 34 | 98)
        || state[1] != tick as u8
        || state[2..34] != leaf
        || pin[64..] != row.earned.to_le_bytes()
    {
        return Err("R1 settlement differs from buyer authorization".into());
    }
    for i in 1..=tick {
        r1_group::require_publication(&buyer, leaf, i)?;
    }
    if row.terminal {
        let record = read(&buyer.join("result.bin"), 144)?;
        if record.len() != 144
            || &record[..8] != b"DRGBUY01"
            || record[8..40] != leaf
            || read(&buyer.join("result.pin"), 32)? != sha256(&[&record])
        {
            return Err("R1 delivery does not match the terminal lease".into());
        }
    }
    Ok((state[0], tick, row))
}

// A lost refund acknowledgement or offline worker doesn't affect the
// ordered output. An open reservation isn't evidence of a timeout.
fn check_idle(dir: &Path, before: &Pool, after: &Pool, expected: Pin) -> Result<()> {
    for path in [
        "state",
        "settled.pin",
        "buyer/authorized",
        "buyer/result.bin",
        "worker/earned",
    ] {
        if dir.join(path).try_exists()? {
            return Err("conflicting R1 authorization".into());
        }
    }
    if after.tree().len() != before.tree().len() + 1
        || after.leaf_commitment(before.tree().len().into()) != Some(expected)
        || after.spent_nullifier_count() != before.spent_nullifier_count() + 1
        || after.vault_balance(&quote()) != before.vault_balance(&quote())
    {
        return Err("expected an idle R1 refund".into());
    }
    Ok(())
}

pub(crate) fn inspect(order: &Path) -> Result<Report> {
    private(order)?;
    let guard = File::open(order)?;
    guard.try_lock().map_err(|_| "R1 order is active")?;
    let (peer, retaining) = match read(&order.join("settlement.mode"), 1)?.as_slice() {
        [0] => (false, false),
        [2] => (true, false),
        [3] => (false, true),
        _ => return Err("expected a noncompact R1 order".into()),
    };
    let complete = order.join("complete.json");
    let idle = !complete.try_exists()?;
    let split = order.join("replacement").try_exists()?;
    if split && (peer || idle) {
        return Err("unexpected R1 replacement".into());
    }
    let root = order.join("market");
    private(&root)?;
    // LocalMarket::open can initialize an empty directory or finish funding.
    // Only inspect an existing, quiescent ledger.
    if !root.join("market-head").symlink_metadata()?.is_file()
        || root.join("market-funding-intent").try_exists()?
    {
        return Err("R1 market is not ready for inspection".into());
    }
    let market = LocalMarket::open(&root)?;
    // A later operator spend is a separate decision. Inspect the historical
    // buyer balance at the final collection, even after the operator moves it.
    let historical;
    let (head, expected_terminal) = if retaining && !idle {
        let last = order.join(if split { "replacement" } else { "initial" });
        let pin = read(&last.join("pin"), 72)?;
        let nf = pin.get(32..64).ok_or("short R1 authority")?.try_into()?;
        let terminal = market.first_spend(nf)?.ok_or("missing R1 claim")?;
        historical = market.snapshot(terminal)?;
        (&historical, Some(terminal))
    } else {
        (market.pool().ok_or("empty R1 market")?, market.pin())
    };
    let wallet = DreggFiClientWallet::from_webauthn_prf([42; 32], None)
        .map_err(|_| "cannot reopen R1 buyer")?;
    let mut prior = None;
    let mut prior_change = None;
    let mut change = 140u64;
    let mut refunds = 0;
    let mut vault = 250;
    let mut groups = 0u32;
    let mut quotes = Vec::new();
    let mut leases = Vec::new();
    for name in ["initial", "replacement"] {
        let primary = name == "initial";
        if !primary && !split {
            break;
        }
        let dir = order.join(name);
        let buyer = dir.join("buyer");
        private(&dir)?;
        private(&buyer)?;
        let marker = dir.join("worker/remote.pin");
        if marker.try_exists()? {
            let key = read(&marker, 89)?;
            if !peer || key.len() != 89 || read(&dir.join("worker/operator.pin"), 89)? != key {
                return Err("wrong R1 peer marker".into());
            }
        } else if peer && !idle {
            return Err("missing R1 peer marker".into());
        }
        let capacity = if primary { 5 } else { u64::from(4 - groups) };
        if !buyer.join("opening").symlink_metadata()?.is_file() {
            return Err("missing R1 buyer opening".into());
        }
        let (o, terms) = codec::read_opening(
            &buyer,
            capacity,
            2,
            dreggference_node::paid_service::r1::PILOT_EXPIRY,
        )?;
        let reserve = terms.registered_amount().map_err(|_| "bad R1 terms")?;
        let channel = terms.channel_note(quote(), reserve, &o.secret, o.salt);
        let leaf = channel.commitment();
        let index = u64::from(o.index);
        let nf = pool5_nullifier(&terms.channel_key(&o.secret), &leaf, index, &o.scope);
        let pin = read(&dir.join("pin"), 72)?;
        let funded: Pin = read(&buyer.join("claim.pin"), 32)?
            .try_into()
            .map_err(|_| "invalid R1 funding pin")?;
        let before = market.snapshot(funded)?;
        if pin.len() != (if idle { 64 } else { 72 })
            || pin[..32] != funded
            || pin[32..64] != nf
            || market.predecessor(funded)? != prior
            || before.vault_balance(&quote()) != vault
            || before.current_root() != o.root
            || before.pool_scope() != o.scope
            || o.scope != super::net().scope()
            || before.tree().len() != o.first
            || o.index.checked_add(3) != Some(o.first)
            || before.live_payword_leaf(&terms, &channel, index, &o.secret) != Some(leaf)
        {
            return Err("wrong R1 funding or history".into());
        }
        let terminal = market.first_spend(nf)?.ok_or("R1 lease is still open")?;
        if market.predecessor(terminal)? != Some(funded) {
            return Err("unrelated transition in R1 order".into());
        }
        let after = market.snapshot(terminal)?;
        let (worker, ticks, paid, refund) = if idle {
            r1_group::require_retirement(&buyer, leaf, funded)?;
            let expected = terms.payer_refund_note(quote(), reserve, o.salt).commitment();
            check_idle(&dir, &before, &after, expected)?;
            (43, 0, 0, reserve)
        } else {
            // In particular, a lost peer ACK can leave worker/earned one
            // group behind the accepted first spend. Never bill that mirror.
            let (worker, ticks, row) =
                authorized(&dir, terms, o.scope, leaf, &pin, Some(terminal))?;
            let last = !primary || !split;
            if row.terminal != last || row.first != (groups + ticks - 1) * 24 {
                return Err("noncontiguous R1 groups".into());
            }
            if retaining {
                after.retained_claim_since(&before, nf, row.refund != 0)?;
            } else {
                after.payout_effect_since(&before, funded, nf, quote(), row.earned)?;
            }
            (worker, ticks, row.earned, row.refund)
        };
        if !matches!(worker, 43 | 45)
            || (primary && worker != 43)
            || terms.payee_owner_root != escrow::descriptor([worker; 32])?.owner_root
        {
            return Err("wrong R1 payee".into());
        }
        match wallet
            .payword_status(head, &terms, &channel, index, &o.secret)
            .map_err(|_| "invalid R1 buyer refund")?
        {
            PayWordStatus::Refund {
                ticks: n,
                output,
                spent: false,
            } if n == u64::from(ticks) && output.note.amount == refund => (),
            PayWordStatus::Exhausted if refund == 0 && paid == reserve => (),
            _ => return Err("R1 refund differs from the ordered payment".into()),
        }
        // A replacement spends exactly the primary change. Its own change
        // and the primary refund must remain spendable at the final head.
        if let Some(previous) = prior_change {
            if market.first_spend(previous)? != Some(funded) {
                return Err("R1 replacement did not consume buyer change".into());
            }
        }
        let memo = before.published_memos().last().ok_or("missing R1 change")?;
        let scan = wallet.scan_chain_memos_fmd(head, &[memo]);
        let [note] = scan.discovered_notes.as_slice() else {
            return Err("missing R1 buyer change".into());
        };
        if note.leaf_idx != index + 1
            || note.note.asset_id != quote()
            || note.note.amount.checked_add(reserve) != Some(change)
            || head.is_nullifier_spent(&note.nullifier) != (primary && split)
        {
            return Err("incorrect R1 buyer change".into());
        }
        prior_change = Some(note.nullifier);
        change = note.note.amount;
        refunds += refund;
        groups += ticks;
        vault = after.vault_balance(&quote());
        prior = Some(terminal);
        quotes.push((worker, paid));
        leases.push(LeaseUsage { terms, paid });
    }
    let mut delivery = Vec::new();
    if !idle {
        let saved: Completion = serde_json::from_slice(&read(&complete, 64 << 10)?)
            .map_err(|_| "invalid R1 completion")?;
        let last = order.join(if split { "replacement" } else { "initial" });
        let record = read(&last.join("buyer/result.bin"), 144)?;
        for token in saved.tokens {
            delivery.extend_from_slice(&token.to_le_bytes());
        }
        if saved.worker_quote != quotes
            || saved.settlement.as_deref() != retaining.then_some("local_worker_retained")
            || groups != 4
            || record.get(136..) != Some(delivery.as_slice())
        {
            return Err("R1 completion differs from settled leases".into());
        }
        delivery.extend(saved.bytes);
    }
    let bill = Bill::reconcile(140, 0, change + refunds, groups.into(), &leases)?;
    let withdrawn = if retaining { 0 } else { bill.paid() };
    if expected_terminal != prior || vault.checked_add(withdrawn) != Some(250) {
        return Err("R1 settlement differs from market head".into());
    }
    let legs: Vec<_> = quotes
        .iter()
        .zip(bill.workers())
        .map(|((worker, _), line)| {
            json!({
                "worker": worker, "capacity": line.reserved / line.unit_price,
                "ticks": line.ticks, "paid": line.paid, "refund": line.refunded,
            })
        })
        .collect();
    let mut report = Report {
        terminal: prior.ok_or("missing terminal")?,
        delivery,
        summary: json!({
            "kind":"dregg.r1.local.v1", "model_sha256":SHA256, "profile":"Everyday80",
            "status":if idle { "refunded" } else { "settled" },
            "transport":if peer { "peer" } else { "local" },
            "legs":legs, "before":250, "after":vault, "remaining":bill.remaining(),
        }),
    };
    if retaining && !idle {
        report.summary["settlement"] = "local_worker_retained".into();
    }
    Ok(report)
}
