// SPDX-License-Identifier: AGPL-3.0-or-later
//! A counter's trip: made on Solana, into the network, down into the child, counted there, and home.
//!
//! The desk is the child's **collector** as well: it takes messages for the child, runs each at once ([`Desk::act`]) and settles them together. What it has run and not settled is its word
//! alone. A visitor may do without it ([`Desk::vanish`]): from then on their account is brought home by what a node of the network has of the child, and the account's holder's signature, as anybody
//! could ([`Desk::home`]).

use std::collections::{BTreeMap, VecDeque};
use std::time::{Duration, Instant};

use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::bridge_vault as vault;
use dsig_solana_wire::crossing::{BELOW, MOVER_SEED, SHELL_SEED, SIGNER_SEED, marked};
use panzk_zkvm::solana_squared::evidence::{BRIDGE_PROGRAM, Instruction, deposit_data, down_data, release_data, up_data};
use panzk_zkvm::solana_squared::solana_key;
use serde_json::{Value, json};
use solana_address::Address as Pubkey;
use solana_instruction::{AccountMeta, Instruction as L1Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer as _;

use super::{Desk, MOST, fresh_name, hex32, lock, text};
use crate::book::{Held, address_of, dec, unhex};
use crate::child::{Brought, Kept, batch_hex, prove};
use crate::config::decode_hex_exact;
use crate::l1::{L1Adapter as _, L1Rpc as _};
use crate::wire::{MempoolAction, SignedMessage};

const SYSTEM: [u8; 32] = [0; 32];
/// Lamports of a counter, and what the holder takes along into the child for each trip.
const HAS: u64 = 5_000_000;
const PURSE: u64 = 1_000_000;
/// How long a message waits in the child before the collector settles it by itself.
const WAITS: Duration = Duration::from_secs(20);

#[derive(Default)]
pub(super) struct Trips {
    of: BTreeMap<String, Trip>,
    order: VecDeque<String>,
    /// The child's messages that have run and are not settled, each with whose it is.
    pub(super) waiting: Vec<(String, SignedMessage)>,
    since: Option<Instant>,
}

struct Trip {
    at: [u8; 32],
    /// The visitor does without the collector.
    alone: bool,
    /// The count as the collector showed it last.
    told: Option<u64>,
    log: Vec<Value>,
}

/// The count in a counter's data.
fn count_of(data: &[u8]) -> Option<u64> {
    Some(u64::from_le_bytes(data.get(32..40)?.try_into().ok()?))
}

impl Desk {
    fn counters(&self) -> Result<[u8; 32], String> {
        decode_hex_exact("a program", &self.m.programs.first().ok_or("no program")?.address_hex)
    }

    fn there(&self) -> [u8; 32] {
        address_of(&self.child.key)
    }

    fn with<R>(&self, id: &str, f: impl FnOnce(&mut Trip) -> R) -> Result<R, String> {
        lock(&self.trips).of.get_mut(id).map(f).ok_or("no such trip: begin another".into())
    }

    fn note(&self, id: &str, what: &str, begun: Instant, more: Value) -> Result<(), String> {
        let mut v = json!({ "what": what, "ms": dec(begun.elapsed().as_millis() as u64) });
        v.as_object_mut().expect("an object").extend(more.as_object().cloned().unwrap_or_default());
        self.with(id, |t| t.log.push(v))
    }

    // --- Instructions ---

    fn count(&self, at: [u8; 32], n: u8) -> Result<Instruction, String> {
        Ok(Instruction { program: self.counters()?, accounts: vec![(at, false, true), (self.me, true, false)], data: vec![n] })
    }

    /// The program's own instruction for a crossing, to the child, or to the bridge for home.
    fn leave(&self, at: [u8; 32], to: [u8; 32]) -> Result<Instruction, String> {
        let program = self.counters()?;
        let (signs, bump) = Pubkey::find_program_address(&[SIGNER_SEED], &Pubkey::new_from_array(program));
        let (none, bridge) = ((SYSTEM, false, false), (BRIDGE_PROGRAM, false, false));
        let accounts = vec![(at, false, true), (signs.to_bytes(), false, false), (self.me, true, true), none, (to, false, false), none, none, none, bridge, (self.me, true, true)];
        Ok(Instruction { program, accounts, data: [&b"SSQcross"[..], &[0, bump]].concat() })
    }

    fn between(&self, at: [u8; 32], data: Vec<u8>) -> Instruction {
        Instruction { program: BRIDGE_PROGRAM, accounts: vec![(at, false, true), (self.there(), false, true)], data }
    }

    fn into(&self, lamports: u64) -> Instruction {
        Instruction { program: BRIDGE_PROGRAM, accounts: vec![(self.me, true, true), (self.there(), false, true)], data: deposit_data(lamports, &solana_key(&self.me)) }
    }

    // --- What the network has ---

    fn below(&self) -> Result<Kept, String> {
        Kept::of_told(&self.ask("/child/0", None)?)
    }

    /// The account at `at` in the network's ledger: its lamports, and its program, data and number.
    fn here(&self, at: &[u8; 32]) -> Result<Option<(u64, Held)>, String> {
        let v = self.ask(&format!("/light/account/{}", hex32(*at)), None)?;
        if v.is_null() || v["owner_hex"].is_null() {
            return Ok(None);
        }
        let num = |k: &str| text(&v, k)?.parse::<u64>().map_err(|e| format!("{k}: {e}"));
        Ok(Some((num("lamports")?, Held { owner: decode_hex_exact("a program", text(&v, "owner_hex")?)?, data: unhex("an account", text(&v, "data_hex")?)?, mark: num("number")? })))
    }

    // --- The child's batches ---

    /// Make the child's next batch from what the network has of it, and settle it by the message of `above`. Of `calls`, those that do not run there are left out.
    fn settle(&self, above: &[Instruction], arrivals: &[Brought], calls: Vec<SignedMessage>, last: Option<SignedMessage>) -> Result<Value, String> {
        let above = self.signed(&self.chain, above)?;
        let (message, _) = above.read()?;
        let (kept, mut calls, mut dropped) = (self.below()?, calls, 0u64);
        let mark = |k: &[u8; 32]| self.here(k).ok().flatten().map(|h| h.1.mark);
        let next = loop {
            let all: Vec<_> = calls.iter().cloned().chain(last.clone()).collect();
            match kept.next(&self.child, &message, arrivals, &all, mark) {
                Ok(n) => break n,
                // One that no longer runs, since somebody else settled the child meanwhile.
                Err(e) => match (0..calls.len()).find(|i| e.starts_with(&format!("message {i} below"))) {
                    Some(i) => {
                        calls.remove(i);
                        dropped += 1;
                    }
                    None => return Err(e),
                },
            }
        };
        let (messages, begun) = (calls.len() + last.is_some() as usize, Instant::now());
        let l1_proof_words = crate::core::prove_child_l1(&self.m, &next.batch, crate::cli::fresh_secret()?)?;
        let l1_proof_hex = Some(hex::encode(dsig_solana_wire::semvm::machine::bytes(&l1_proof_words)));
        let (z, after) = prove(&self.child, next, crate::cli::fresh_secret()?)?;
        let (proved, batch_hex) = (begun.elapsed(), batch_hex(&z));
        let bytes = batch_hex.len() as u64 / 2;
        let arrivals = arrivals.iter().map(|(o, d)| [hex::encode(o), hex::encode(d)]).collect();
        let seq = self.submit(&MempoolAction::SettleChild {
            child: 0,
            above,
            arrivals,
            calls: calls.into_iter().chain(last).collect(),
            batch_hex,
            l1_proof_hex,
        })?;
        self.until("the child's batch", || Ok((self.below()?.ledger.root() == after.ledger.root()).then_some(())))?;
        Ok(json!({ "seq": dec(seq), "messages": messages, "dropped": dec(dropped), "proved_ms": dec(proved.as_millis() as u64), "proof_bytes": dec(bytes) }))
    }

    /// The messages that wait, but for those of whoever does without the collector.
    fn waiting(&self) -> Vec<SignedMessage> {
        let mut t = lock(&self.trips);
        t.since = None;
        let (all, of) = (std::mem::take(&mut t.waiting), &t.of);
        all.into_iter().filter(|(id, _)| of.get(id).is_some_and(|t| !t.alone)).map(|w| w.1).collect()
    }

    /// Settle what waits, for as long as the process runs.
    pub(super) fn collect(&self) {
        loop {
            std::thread::sleep(Duration::from_secs(1));
            if lock(&self.trips).since.is_none_or(|s| s.elapsed() < WAITS) {
                continue;
            }
            let _one = lock(&self.settles);
            let calls = self.waiting();
            if !calls.is_empty() {
                // A batch settles in a message of the ledger above, which sends the child one lamport.
                if let Err(e) = self.settle(&[self.into(1)], &[], calls, None) {
                    eprintln!("the child's batch: {e}");
                }
            }
        }
    }

    // --- A trip ---

    /// Make a counter on Solana, count it to 3, and send it to the network.
    pub(super) fn begin(&self) -> Result<Value, String> {
        self.provided()?;
        let (id, begun, program) = (fresh_name()?, Instant::now(), self.counters()?);
        let seed: [u8; 32] = digest50_framed(b"solana-squared.trip/v1", &[&self.key.to_bytes(), id.as_bytes()])[..32].try_into().expect("32 bytes");
        let counter = Keypair::new_from_array(seed);
        let (at, me, programs) = (counter.pubkey(), Pubkey::new_from_array(self.me), Pubkey::new_from_array(program));
        {
            let _one = lock(&self.sends);
            let bridge = Pubkey::new_from_array(self.l1.program_id);
            let pda = |seeds: &[&[u8]]| Pubkey::find_program_address(seeds, &bridge).0;
            let entry = self.l1.observe_vault()?.deposits_total_count;
            let (signs, bump) = Pubkey::find_program_address(&[SIGNER_SEED], &programs);
            let (w, r) = (|k| AccountMeta::new(k, false), |k| AccountMeta::new_readonly(k, false));
            let count = |n: u8| L1Instruction { program_id: programs, accounts: vec![w(at), AccountMeta::new_readonly(me, true)], data: vec![n] };
            let leave = L1Instruction {
                program_id: programs,
                accounts: vec![
                    w(at), r(signs), AccountMeta::new(me, true), w(pda(&[SHELL_SEED, at.as_ref()])), w(Pubkey::new_from_array(self.l1.vault_address)),
                    r(pda(&[MOVER_SEED, &self.l1.vault_address, &program])), w(pda(&[vault::DEPOSIT_SEED, &self.l1.vault_address, &entry.to_le_bytes()])),
                    r(Pubkey::new_from_array(SYSTEM)), r(bridge), AccountMeta::new_readonly(me, true),
                ],
                data: [&b"SSQcross"[..], &[0, bump]].concat(),
            };
            let make = solana_system_interface::instruction::create_account(&me, &at, HAS, 40, &programs);
            self.on_l1(&[make, count(0), count(3), leave], &[&counter])?;
        }
        {
            let mut t = lock(&self.trips);
            if t.order.len() >= MOST {
                if let Some(old) = t.order.pop_front() {
                    t.of.remove(&old);
                }
            }
            t.order.push_back(id.clone());
            t.of.insert(id.clone(), Trip { at: at.to_bytes(), alone: false, told: None, log: vec![] });
        }
        self.until("the counter to arrive", || self.here(&at.to_bytes()))?;
        self.note(&id, "arrive", begun, json!({}))?;
        self.trip(&id)
    }

    /// Where the counter is, as each layer says it.
    pub(super) fn trip(&self, id: &str) -> Result<Value, String> {
        let (at, alone, told, log) = self.with(id, |t| (t.at, t.alone, t.told, t.log.clone()))?;
        let above = self.l1.rpc.accounts(&[Pubkey::new_from_array(at)])?.remove(0);
        let (here, below) = (self.here(&at)?, self.below()?);
        let down = below.svm.get(&at);
        let shell = here.as_ref().filter(|h| h.1.owner == BELOW).map(|h| json!({
            "number": dec(h.1.mark), "child": hex::encode(&h.1.data[..32]), "program": hex::encode(&h.1.data[32..64]), "left_as": hex::encode(&h.1.data[64..]),
        }));
        let waiting = lock(&self.trips).waiting.iter().filter(|w| w.0 == id).count();
        Ok(json!({
            "id": id, "address": hex32(at), "alone": alone, "waiting": waiting, "log": log,
            "solana": above.map(|a| json!({ "owner": hex::encode(a.owner), "bridge": a.owner == self.l1.program_id, "lamports": dec(a.lamports) })),
            "here": here.filter(|h| h.1.owner != BELOW).map(|h| json!({ "count": count_of(&h.1.data).map(dec), "lamports": dec(h.0), "number": dec(h.1.mark) })),
            "shell": shell,
            "below": down.map(|h| json!({ "count": count_of(&h.data).map(dec), "number": dec(h.mark), "told": told.map(dec) })),
        }))
    }

    pub(super) fn go(&self, id: &str, what: &str, asked: &Value) -> Result<Value, String> {
        match what {
            "down" => self.down(id)?,
            "count" => self.act(id, asked["by"].as_u64().unwrap_or(1).clamp(1, 100) as u8)?,
            "touch" => self.touch(id)?,
            "vanish" => self.vanish(id)?,
            "home" => self.home(id)?,
            _ => return Err("no such thing here".into()),
        }
        self.trip(id)
    }

    /// Into the child, on one message of the holder's.
    fn down(&self, id: &str) -> Result<(), String> {
        let (at, begun) = (self.with(id, |t| t.at)?, Instant::now());
        let (has, h) = self.here(&at)?.filter(|h| h.1.owner != BELOW).ok_or("the account is not here")?;
        let x = marked(h.mark, &h.owner, &h.data);
        let _one = lock(&self.settles);
        let done = self.settle(&[self.leave(at, self.there())?, self.into(PURSE), self.between(at, down_data(has, &x))], &[(h.owner, h.data)], self.waiting(), None)?;
        self.with(id, |t| t.told = None)?;
        self.note(id, "down", begun, done)
    }

    /// A message for the child, which the collector runs at once and settles later.
    fn act(&self, id: &str, by: u8) -> Result<(), String> {
        let (at, alone) = self.with(id, |t| (t.at, t.alone))?;
        if alone {
            return Err("you do without the child's collector, and nobody else takes messages for it here".into());
        }
        let _one = lock(&self.settles);
        let (m, begun, kept) = (self.signed(&self.child.chain, &[self.count(at, by)?])?, Instant::now(), self.below()?);
        let calls: Vec<SignedMessage> = lock(&self.trips).waiting.iter().map(|w| w.1.clone()).chain([m.clone()]).collect();
        // Nothing goes down or comes up by a message that does nothing.
        let nothing = panzk_zkvm::solana_squared::evidence::message(&self.chain, 0, &self.me, &[]);
        let next = kept.next(&self.child, &nothing, &[], &calls, |_| None)?;
        let count = next.after.svm.get(&at).and_then(|h| count_of(&h.data)).ok_or("the counter is not in the child")?;
        {
            let mut t = lock(&self.trips);
            t.waiting.push((id.into(), m));
            t.since.get_or_insert_with(Instant::now);
        }
        self.with(id, |t| t.told = Some(count))?;
        self.note(id, "count", begun, json!({ "by": by, "count": dec(count) }))
    }

    /// Try to count it in the ledger above, where its shell is.
    fn touch(&self, id: &str) -> Result<(), String> {
        let (at, begun) = (self.with(id, |t| t.at)?, Instant::now());
        let m = self.signed(&self.chain, &[self.count(at, 1)?])?;
        let r = self.submit(&MempoolAction::Message { message_hex: m.message_hex, signatures_hex: m.signatures_hex });
        let said = match &r {
            Ok(seq) => {
                let was = self.here(&at)?;
                self.until("the count", || Ok((self.here(&at)? != was).then_some(()))).ok();
                json!({ "seq": dec(*seq) })
            }
            Err(e) => json!({ "refused": e }),
        };
        self.note(id, "touch", begun, said)
    }

    /// The visitor does without the collector from now on: what it ran of theirs and did not settle has not happened.
    fn vanish(&self, id: &str) -> Result<(), String> {
        let lost = {
            let mut t = lock(&self.trips);
            let had = t.waiting.len();
            t.waiting.retain(|w| w.0 != id);
            had - t.waiting.len()
        };
        self.with(id, |t| (t.alone, t.told) = (true, None))?;
        self.note(id, "vanish", Instant::now(), json!({ "lost": lost }))
    }

    /// Home, by the collector, with all that it has run; or without it, by what a node of the network has of the child.
    fn home(&self, id: &str) -> Result<(), String> {
        let (at, alone, begun) = (self.with(id, |t| t.at)?, self.with(id, |t| t.alone)?, Instant::now());
        let _one = lock(&self.settles);
        let calls = if alone { vec![] } else { self.waiting() };
        let nothing = panzk_zkvm::solana_squared::evidence::message(&self.chain, 0, &self.me, &[]);
        let kept = self.below()?;
        // As it is once what waits has run.
        let now = if calls.is_empty() { kept } else { kept.next(&self.child, &nothing, &[], &calls, |_| None)?.after };
        let h = now.svm.get(&at).ok_or("the account is not in the child")?;
        let x = marked(h.mark, &h.owner, &h.data);
        // What the holder signs for the child, and what anybody sends above.
        let release = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(at, false, true)], data: release_data(HAS, &x) };
        let last = self.signed(&self.child.chain, &[self.leave(at, BRIDGE_PROGRAM)?, release])?;
        let done = self.settle(&[self.between(at, up_data(HAS, &x))], &[], calls, Some(last))?;
        self.with(id, |t| t.told = None)?;
        self.note(id, if alone { "escape" } else { "home" }, begun, done)
    }
}
