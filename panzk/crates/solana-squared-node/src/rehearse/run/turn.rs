// SPDX-License-Identifier: AGPL-3.0-or-later
//! The turn of the stakes' epoch. An epoch has a million of the ledger's slots, nine days of Solana's at two slots each, so no rehearsal waits for one: Solana stops and starts again in a slot after the
//! turn, as at the end of a rehearsal. A real network has blocks in all of those slots and this one has none, so what this shows is the turn and not the days before it.

use dsig_solana_wire::samasika::EPOCH_SLOTS;

use super::*;
use crate::config::NetworkManifest;
use crate::l1::{L1Adapter as _, SolanaRpcL1Client};

#[derive(Clone, Debug, clap::Args)]
pub struct TurnArgs {
    /// This producer takes half of its stake back before the turn. The epoch after the next is drawn without it.
    #[arg(long)]
    unstake: Option<String>,
    /// This node is away over the turn.
    #[arg(long)]
    away: Option<String>,
    /// Batches of the new epoch that have to be settled.
    #[arg(long, default_value_t = 4)]
    batches: u64,
}

/// The first of Solana's slots that is `after` of the ledger's into the epoch after that of `slot`.
pub(in crate::rehearse) fn next_epoch(genesis: u64, slot_len: u64, slot: u64, after: u64) -> (u64, u64) {
    let epoch = slot.saturating_sub(genesis) / slot_len / EPOCH_SLOTS + 1;
    (epoch, genesis + (epoch * EPOCH_SLOTS + after) * slot_len)
}

pub fn turn(p: &Plan, a: &TurnArgs) -> Result<(), String> {
    let mut steps = Steps::of(p)?;
    let net = Net::of(p).map_err(|e| format!("no network of this plan is up: {e}"))?;
    let m = NetworkManifest::load(&net.manifest)?;
    if m.producers.is_none() {
        return Err("only a network of producers has epochs of stakes".into());
    }
    let control = steps.dir.join("turn.control");
    let r = Running { p, net, control, wrong: Mutex::default(), down: Mutex::default() };
    let key = |name: &str| p.out().join(format!("net/keys/{name}.key"));
    let v = SolanaRpcL1Client::from_manifest(&m, None, None)?.observe_vault()?;
    let (epoch, to) = next_epoch(v.genesis, v.slot_len, v.slot, 3);
    if v.lease_slots <= to - v.slot {
        return Err(format!("the turn is {} slots away and the vault's lease is {}: anybody could freeze it on the way. Give the plan a longer `lease_slots`", to - v.slot, v.lease_slots));
    }
    let mut said = json!({ "epoch": epoch, "from_slot": v.slot, "to_slot": to, "settled_before": v.seq });
    if let Some(who) = &a.unstake {
        let name = if who == "sequencer" { "operator" } else { who.as_str() };
        let l1 = SolanaRpcL1Client::from_manifest(&m, Some(&key("payer")), Some(&key(name)))?;
        let me = crate::config::load_ed25519_signing_key(key(name))?.verifying_key().to_bytes();
        let has = v.stakers.iter().find(|s| s.key == me).ok_or_else(|| format!("{who} has no stake"))?.bonded;
        l1.unstake(has / 2)?;
        said["unstaked"] = json!({ "who": who, "of": has, "takes": has / 2 });
    }
    if let Some(n) = &a.away {
        r.control(n, "kill")?;
        said["away"] = json!(n);
    }
    steps.step(&format!("Solana goes on in slot {to}, in epoch {epoch}"), || r.pass(to.saturating_sub(v.slot)))?;
    if let Some(n) = &a.away {
        r.control(n, "start")?;
        said["ready_after_s"] = json!(r.back(n)?);
    }
    // Every node that has the chain is in the new epoch, and L1 settles what is made there.
    let within = Duration::from_secs(30 * a_batch_takes(p));
    steps.step(&format!("{} batches of epoch {epoch}", a.batches), || {
        until("batches after the turn", within, || {
            let n = r.settled()?;
            if n >= v.seq + a.batches { Ok(()) } else { Err(format!("L1 has settled {n}, and {} before the turn", v.seq)) }
        })?;
        until("every node in the new epoch", within, || {
            for (n, url) in &r.net.urls {
                let s = get(&format!("{url}/status"))?;
                if s["chain"]["epoch"].as_u64().is_some_and(|e| e != epoch) {
                    return Err(format!("{n} is in epoch {}", s["chain"]["epoch"]));
                }
            }
            Ok(())
        })
    })?;
    said["settled_after"] = json!(r.settled()?);
    println!("   {said}");
    steps.keep(&json!({ "turn": said }))
}
