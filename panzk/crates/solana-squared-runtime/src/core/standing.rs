// SPDX-License-Identifier: AGPL-3.0-or-later
//! What `GET /status`, `GET /light/batch/<seq>` and `GET /light/agent/<address>` show from the node's checked state.
//!
//! All of it is what this node has checked itself: L1's table of stakes, the blocks of its chain, the certificates of the stake, and what a locked batch's keys made
//! of its orders. A field that this node cannot answer is `null`.

use std::collections::BTreeSet;

use dsig_solana_wire::finality::{Final, certified_with, quorum};
use panzk_zkvm::solana_squared::Digest;
use panzk_zkvm::solana_squared::blind_seq::BlindBatch;
use serde::{Deserialize, Serialize};

use super::{Block, Chain, Common, Effects, Follower, Value, WireMsg, json, send, unhex, why};
use crate::book::Unsealed;
use crate::slots::{self, SlotKeys};
use crate::tibe::TibeKeys;
use crate::wire;

/// How many of the last blocks and batches `/status` has.
const LAST: u64 = 8;

/// What became of the orders under slot encryption of one locked batch.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct Course {
    /// Of the locked batch.
    root_hex: String,
    locked: u32,
    /// Those that hold an action.
    opened: u32,
    /// Those that nothing makes the ciphertext of, which the batch's key part shows.
    void: u32,
    /// Those that open, and to no action.
    empty: u32,
}

impl Course {
    pub(super) fn of(root: &Digest, orders: &[Unsealed]) -> Self {
        let n = |f: &dyn Fn(&Unsealed) -> bool| orders.iter().filter(|u| u.order.slotted() && f(u)).count() as u32;
        Course { root_hex: hex::encode(root), locked: n(&|_| true), opened: n(&|u| u.holds.is_some()), void: n(&|u| u.void), empty: n(&|u| !u.void && u.holds.is_none()) }
    }

    fn json(&self) -> Value {
        json!({ "locked": self.locked, "opened": self.opened, "void": self.void, "empty": self.empty })
    }
}

/// What the orders of the locked batch `b` came to, by its key part. Without orders there is none.
fn read(s: Option<&SlotKeys>, t: Option<&TibeKeys>, b: &BlindBatch, part: Option<&str>) -> Result<Course, String> {
    let orders = match (part, s, t) {
        (Some(p), Some(s), _) => s.read(b, &slots::decode_part(&unhex("a key part", p)?).ok_or("not a key part")?)?,
        (Some(p), None, Some(t)) => {
            let kp = panzk_zkvm::solana_squared::lattice_tibe::TibeKeyPart::decode(&unhex("a tibe key part", p)?)
                .ok_or("not a tibe key part")?;
            t.read(b, &kp)?
        }
        (None, ..) if b.slotted().next().is_some() => return Err("nothing opens the orders of this batch".into()),
        (None, ..) => vec![],
        (Some(_), None, None) => return Err("this network has no slot encryption keys".into()),
    };
    Ok(Course::of(&b.root(), &orders))
}

/// The least that is more than two thirds of `total`.
fn needed(total: u64) -> u64 {
    (u128::from(total) * 2 / 3 + 1) as u64
}

fn signer_positions(keys: &[[u8; 32]], signed: impl Iterator<Item = [u8; 32]>) -> Vec<usize> {
    let signed: BTreeSet<_> = signed.collect();
    keys.iter().enumerate().filter_map(|(i, key)| signed.contains(key).then_some(i)).collect()
}

impl super::NodeCore {
    /// One read on the core thread. No batch can arrive between rendering the
    /// agent and opening the account whose commitment authenticates it.
    pub(crate) fn agent_opening(&self, key: &super::Root) -> Result<Value, String> {
        let c = &self.common;
        if let Some(why) = c.lacks_state() {
            return Err(why);
        }
        let state = c.state();
        let Some(kept) = state.agents.get(key) else { return Ok(Value::Null) };
        let account = c.account_proof(key)?;
        if !account.is_null() && account["commitment_hex"] != hex::encode(&kept.agent.commitment()[..32]) {
            return Err("the agent does not match its account proof".into());
        }
        let agent = crate::agent::shown(key, kept, state.ledger.slot + 1, &c.beacon);
        Ok(json!({ "agent": agent, "account": account }))
    }
}

impl Common {
    /// The epoch of the table by which the statement after `before` is certified. L1 may measure the one after its last by a later table.
    fn table_after(&self, before: &Final) -> u64 {
        let l1 = self.l1.as_ref().and_then(|l| l.certified.as_ref()).filter(|c| c.statement() == Some(*before));
        l1.map_or(certified_with(before), |c| c.table_epoch)
    }

    fn place_of(&self, k: &Chain, producer: &[u8; 32]) -> Option<usize> {
        k.position(producer)
    }

    /// Who made a block and in which slot, whether this node checked the proof that the slot was won, and whether the block is final.
    fn block_json(&self, k: &Chain, b: &Block) -> Value {
        json!({
            "seq": b.seq, "slot": b.slot(), "producer": self.place_of(k, &b.producer), "producer_hex": hex::encode(b.producer),
            "gear": if b.fast_view.is_some() { "scheduled" } else { "lottery" }, "fast_view": b.fast_view,
            "slot_proof_checked": k.has_checked(b), "final": k.is_certified(b) || b.seq < k.done(),
        })
    }

    /// The stake that signed the block of batch `seq`, and what it took. The weights are `null` where this node does not have the table that they were counted by.
    fn finality_json(&self, k: &Chain, seq: u64) -> Option<Value> {
        let f = self.finals.as_ref()?;
        let c = f.certified(seq + 1)?;
        // By their place, not in the order their votes came, which is another at each node.
        let signers = signer_positions(k.producer_keys(), c.signatures.iter().map(|s| s.0));
        let by = f.statement(seq).and_then(|before| k.all_weights().get(&self.table_after(&before)));
        // As many as make no quorum were counted by another table than this one.
        let signed = by.as_ref().map(|w| c.signatures.iter().filter_map(|s| w.of.get(&s.0)).sum::<u64>()).filter(|s| by.as_ref().is_some_and(|w| quorum(*s, w.total)));
        let of = by.filter(|_| signed.is_some());
        Some(json!({
            "seq": seq, "signers": signers, "signed": signed.map(|s| s.to_string()), "needed": of.as_ref().map(|w| needed(w.total).to_string()),
            "total": of.as_ref().map(|w| w.total.to_string()),
        }))
    }

    /// Who may make blocks and with what stake, the last blocks, and how far they are final; `null` where one sequencer makes the batches.
    pub(super) fn producers_json(&self) -> Value {
        let (Some(k), Some(f)) = (&self.chain, &self.finals) else { return Value::Null };
        let by = k.all_weights().get(&self.table_after(&f.last_certified()));
        let seats = self.slots.as_ref().map(|s| &s.seating.seats).or_else(|| self.tibe.as_ref().map(|t| &t.seating.seats));
        let keys = k.producer_keys();
        let stake = |key: &[u8; 32]| by.as_ref().map(|w| w.of.get(key).copied().unwrap_or(0));
        let list: Vec<Value> = keys
            .iter()
            .enumerate()
            .map(|(i, key)| json!({ "key_hex": hex::encode(key), "stake": stake(key).map(|s| s.to_string()), "seats": seats.and_then(|s| s.get(i)) }))
            .collect();
        let named: BTreeSet<&[u8; 32]> = keys.iter().collect();
        json!({
            // The stake that counts for the next block: of the producers, all that is staked, and what of it is needed.
            "list": list, "total": by.as_ref().map(|w| w.total.to_string()), "needed": by.as_ref().map(|w| needed(w.total).to_string()),
            "others": by.as_ref().map(|w| w.of.iter().filter(|s| !named.contains(s.0)).map(|s| *s.1).sum::<u64>().to_string()),
            "blocks": k.blocks().iter().rev().take(LAST as usize).map(|b| self.block_json(k, b)).collect::<Vec<_>>(),
            "final": f.done().checked_sub(1).and_then(|seq| self.finality_json(k, seq)), "final_on_l1": self.final_on_l1().map(|f| f.number),
        })
    }

    /// The keys that open sealed orders, and what became of the last batches' orders; `null` where the network takes none.
    pub(super) fn sealed_json(&self) -> Value {
        if self.slots.is_none() && self.tibe.is_none() {
            return Value::Null;
        }
        // A batch is locked before it is certified.
        let next = self.views.last_key_value().map(|v| v.0 + 1).max(self.courses.last_key_value().map(|c| c.0 + 1)).unwrap_or(0);
        let one = |seq: u64| {
            let mut v = self.course(seq)?.json();
            v["seq"] = seq.into();
            Some(v)
        };
        if let Some(t) = &self.tibe {
            return json!({
                "mode": "lattice_tibe", "profile": t.config.profile, "unbounded": true,
                "seats": t.seating.seats.iter().sum::<u32>(), "threshold": t.seating.threshold,
                "mpk_digest_hex": t.config.mpk_digest_hex,
                "batches": (next.saturating_sub(LAST)..next).rev().filter_map(one).collect::<Vec<_>>(),
            });
        }
        let s = self.slots.as_ref().expect("slots checked above");
        json!({
            "seats": s.seating.seats.iter().sum::<u32>(), "threshold": s.seating.threshold, "sealed_across_rounds": s.seals_twins(),
            "batches": (next.saturating_sub(LAST)..next).rev().filter_map(one).collect::<Vec<_>>(),
        })
    }

    /// What of this `GET /light/batch/<seq>` has beside the batch itself.
    pub(super) fn made_json(&self, seq: u64) -> [(&'static str, Value); 3] {
        let block = self.chain.as_ref().and_then(|k| Some(self.block_json(k, k.block(seq)?)));
        let last = self.chain.as_ref().and_then(|k| self.finality_json(k, seq));
        [("block", block.unwrap_or_default()), ("final", last.unwrap_or_default()), ("sealed", self.course(seq).map(|c| c.json()).unwrap_or_default())]
    }

    // --- The course of sealed orders ---

    pub(super) fn keep_course(&mut self, seq: u64, of: Course) {
        super::keep(&mut self.courses, seq, of);
    }

    /// What became of the orders of batch `seq`, where this node opened them or was shown it. Not of a batch that another took the number of.
    fn course(&self, seq: u64) -> Option<Course> {
        let c = self.courses.get(&seq).cloned().or_else(|| self.shelf.as_ref()?.course(seq))?;
        let other = self.chain.as_ref().and_then(|k| k.block(seq)).is_some_and(|b| hex::encode(b.batch) != c.root_hex);
        (!other).then_some(c)
    }

    /// Somebody shows this node a locked batch with what opened it. It has checked the lock and the opening when it takes it.
    fn on_opened(&mut self, batch: &str, lock: &str, part: Option<&str>) -> Result<(), String> {
        if self.slots.is_none() && self.tibe.is_none() {
            return Ok(());
        }
        let b = wire::decode_blind_batch(&unhex("a batch", batch)?).ok_or("not a batch")?;
        let seq = b.lane.seq;
        if self.course(seq).is_some() {
            return Ok(());
        }
        match &self.chain {
            // It has the block's lock or its certificate, each of which it checked.
            Some(k) if k.holds(seq, &b.root()) && seq < k.locked().max(k.done()) => {}
            Some(_) => return Err("a batch that this node has not seen locked".into()),
            None => {
                let lock = wire::decode_blind_cert(&unhex("a certificate", lock)?).ok_or("not a certificate")?;
                self.committee_of(b.lane.epoch).ok_or("a batch of another committee")?.locks(&lock, &b, &[]).map_err(why)?;
            }
        }
        let c = if self.tibe.is_some() {
            read(None, self.tibe.as_deref(), &b, part)?
        } else {
            if self.seats.1.slot_windows.first().is_some_and(|p| crate::slots::windows::window(b.pair) < p.id && b.pair >= crate::slots::windows::WIDTH) {
                return Err("the locked batch predates the retained slot windows".into());
            }
            let s = self.slot_keys(b.pair).ok_or("waiting for the locked batch's slot window")?;
            read(Some(s), None, &b, part)?
        };
        if let Some(shelf) = &self.shelf {
            shelf.put_course(seq, &c)?;
        }
        self.keep_course(seq, c);
        Ok(())
    }
}

impl Follower {
    /// Ask who makes batches for what opened the last ones, one after another, where this light client was not told.
    pub(super) fn ask_opened(&mut self, c: &Common) -> Effects {
        if (c.slots.is_none() && c.tibe.is_none()) || c.now_ms.saturating_sub(self.opened_ms) < 2 * c.retry_ms() {
            return vec![];
        }
        let Some(last) = c.views.last_key_value().map(|v| *v.0) else { return vec![] };
        let lacks: Vec<u64> = (last.saturating_sub(LAST - 1)..=last).rev().filter(|s| c.course(*s).is_none()).collect();
        self.opened_ms = c.now_ms;
        let turn = c.now_ms / c.retry_ms().max(1);
        // One that nobody has any more does not keep it from the others.
        let Some(seq) = lacks.get((turn / 2) as usize % lacks.len().max(1)) else { return vec![] };
        vec![send(c.maker(turn), WireMsg::FetchOpened { seq: *seq })]
    }

    pub(super) fn on_opened(&mut self, c: &mut Common, batch: &str, lock: &str, part: Option<&str>) -> Result<Effects, String> {
        c.on_opened(batch, lock, part).map(|()| vec![])
    }
}

#[cfg(test)]
mod tests {
    use super::needed;
    use dsig_solana_wire::finality::quorum;

    #[test]
    fn light_agent_and_account_advance_together_on_funding() {
        use crate::agent::{DESK_LAMPORTS, word};
        use crate::book::{Entry, PLAIN, PublicPart, address_of, assemble};
        use crate::cli::{KeygenOptions, generate_cluster_configs};
        use crate::config::{RoleConfig, load_ed25519_signing_key};
        use crate::core::{Certificate, NodeCore, View, cert_message, digest_of};
        use crate::wire::{AgentAct, AgentParty, MempoolAction};
        use ed25519_dalek::Signer as _;
        use panzk_zkvm::solana_squared::{Deposit, agent::Move, solana_key, step::{Keys, home_of, wide}};

        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            pool: false, ticket_bits: 0, max_seqs: 4, max_rounds: 1, agent_lamports: DESK_LAMPORTS,
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let m = &made.manifest;
        let mut node = NodeCore::open(&RoleConfig::load(&made.light_client).unwrap(), m).unwrap();
        let mut state = node.common.state().clone();
        let (&key, _) = state.agents.first_key_value().unwrap();
        assert!(node.agent_opening(&key).is_err(), "no certified state yet");
        let payer = Keys::new([73; 32]);
        let account = home_of(&payer.vk(), None, &PLAIN, 0);
        let deposit = |(to, n)| Entry { of: Deposit::value(n, solana_key(&to)), brings: vec![] }.to_bytes().into();
        let mut public = PublicPart {
            slot: 1, prices: [1, 1, 1_000],
            deposits: vec![deposit(m.genesis_agent.as_ref().unwrap().deposit().unwrap()), deposit((address_of(&account), 10_000))],
            items: vec![MempoolAction::CreateAccount { vk: payer.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None }.into()],
            ..Default::default()
        };
        let certify = |node: &mut NodeCore, state: &mut crate::book::DeskState, public: &PublicPart| {
            let b = assemble(&mut node.common.env, state, public, &[], false).unwrap();
            assert!(b.results[0].is_ok(), "{:?}", b.results);
            let msg = cert_message(&digest_of(&b.header));
            let signatures = (0..m.members.len()).map(|i| {
                let sk = load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap();
                (i as u32, sk.sign(&msg).to_bytes())
            }).collect();
            let cert = Certificate { members: m.member_pubkeys().unwrap(), stakes: m.stakes(), signatures };
            *state = b.after;
            node.common.show(View { header: b.header, cert, availability: b.availability, state: state.clone().into() });
        };
        certify(&mut node, &mut state, &public);
        assert!(node.agent_opening(&account).unwrap().is_null(), "a regular account is not an agent");
        let before = node.agent_opening(&key).unwrap();
        let old = state.agents[&key].clone();
        let nonce = state.ledger.get(&account).unwrap().as_vk().unwrap().nonce;
        let fund = Move::Fund { from: wide(&account), lamports: 5_000 };
        let msg = word(&node.common.env.inst, &key, &old.agent, &fund, 1, &account, -5_000, (PLAIN, nonce, 2), payer.vk()).unwrap();
        let with = Some(AgentParty { account, new_commitment: PLAIN, auth_hex: hex::encode(payer.sign(nonce, &msg).unwrap().to_bytes()), signer_pubkey_hex: None });
        public.slot = 2;
        public.inbox = state.ledger.inbox;
        public.deposits.clear();
        public.items = vec![MempoolAction::AgentMove { address_hex: hex::encode(address_of(&key)), what: AgentAct::Fund { lamports: 5_000 }, number: 1, with }.into()];
        certify(&mut node, &mut state, &public);
        let after = node.agent_opening(&key).unwrap();
        for (v, seq, held) in [(&before, "0", DESK_LAMPORTS), (&after, "1", DESK_LAMPORTS + 5_000)] {
            assert_eq!(v["account"]["seq"], seq);
            assert_eq!(v["account"]["lamports"], held.to_string());
            assert_eq!(v["agent"]["held"], v["account"]["lamports"]);
            assert_eq!(v["agent"]["address"], v["account"]["key_hex"]);
        }
        assert_ne!(before["account"]["nonce"], after["account"]["nonce"]);
        assert_ne!(before["account"]["commitment_hex"], after["account"]["commitment_hex"]);
        // Reproduce the exact mismatch the old pair of HTTP reads could return.
        let latest = node.common.views.get_mut(&1).unwrap();
        std::sync::Arc::make_mut(&mut latest.state).agents.insert(key, old);
        assert!(node.agent_opening(&key).unwrap_err().contains("does not match"));
    }

    #[test]
    fn signer_positions_keep_roster_order_and_duplicate_keys() {
        let keys = [3, 1, 2, 3].map(|i| [i; 32]);
        assert_eq!(super::signer_positions(&keys, [2, 3, 2, 5].map(|i| [i; 32]).into_iter()), [0, 2, 3]);
    }

    #[test]
    fn what_is_needed_is_the_least_quorum() {
        for total in (0..2_000).chain([u64::MAX - 2, u64::MAX - 1, u64::MAX]) {
            assert!(quorum(needed(total), total) && (needed(total) == 0 || !quorum(needed(total) - 1, total)), "{total}");
        }
    }
}
