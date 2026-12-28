// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared agent`: agents that nobody has the key of ([`panzk_zkvm::solana_squared::agent`]), by hand. `create` makes one, `mail` writes to it with a fee,
//! `keep` cuts off letters and makes episodes for the fees, for as long as it runs, `collect` has a payment leave, and `fulfil` answers a call that an agent
//! offers money for. A separate keyless `deliver` loop carries letters between proved agents.
//! `fund` and `collect-asset` are the same for assets other than lamports, and `brain` reads a brain that the network has by its key.
//!
//! A network can begin with an agent ([`GenesisAgentConfig`]).
//!
//! Whoever runs `keep` has no part in what the agent does: its command line has no choice in it. What a node says of an agent is taken at its word here, as by the other
//! commands: these are the tools of whoever runs one. Accounts are under one-time keys, at the address that `journey` and the web app make them.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};
use std::time::Duration;

use clap::Subcommand;
use panzk_zkvm::solana_squared::agent::brain_book::HidingBrain;
use panzk_zkvm::solana_squared::agent::{AgentLeg, book, provable};
use panzk_zkvm::solana_squared::agent::brain::{GIVEN, letter};
use panzk_zkvm::solana_squared::evidence::agent_vk;
use panzk_zkvm::solana_squared::agent::call::{Call, context};
use panzk_zkvm::residual_membrane::{BushelMembraneSpec, canonical_dark_fba_clearing_spec, canonical_vault_caveat_spec, capture_membrane};
use panzk_zkvm::solana_squared::agent::{Act, Agent, Amount, Ask, AssetCap, AssetVault, Beacon, Brain, BrainAsks, Does, Due, Host, Letter, Mind, Move, Opening, Receipt, Rule, Terms, Way, Whom, residual_mosaic_vk_digest};
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of};
use panzk_zkvm::solana_squared::step::{LIMIT, Moves, Root, home_of, narrow, short, wide};
use panzk_zkvm::solana_squared::{Account, Asset, Digest, NATIVE, VkAccount, net};
use panzk_zkvm::soonvar::{IntervalBound, PipelineMode, SoonPortHeader, full_membrane_stack_root};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::book::{AgentKept, DeskState, Env, address_of, unhex};
use crate::cli::fresh_secret;
use crate::config::{NetworkManifest, decode_hex_exact};
use crate::holder::Holder;
use crate::wire::{AgentAct, AgentParty, BrainWire, MempoolAction};

/// Load the descriptor from the same local installation used by the prover.
/// Network data selects the pin. It never supplies executable verifier code.
pub(crate) fn rebalancer() -> Result<Arc<Brain>, String> {
    static CHECKED: std::sync::Mutex<Option<Arc<Brain>>> = std::sync::Mutex::new(None);
    let mut cache = CHECKED.lock().map_err(|e| e.to_string())?;
    if let Some(brain) = &*cache { return Ok(brain.clone()); }
    let local = HidingBrain::installed(&crate::core::sem_vm_dir()?.join("verifier"))?;
    Ok(cache.insert(Arc::new(Brain::of(local))).clone())
}

/// A verifier sent with an agent, or read from a snapshot, must match the
/// checked installation byte for byte, including its circuit and run order.
pub(crate) fn load_parts(first: Vec<u8>, order: Vec<u8>) -> Result<Arc<Brain>, String> {
    if !first.starts_with(panzk_zkvm::solana_squared::agent::brain::HIDING) {
        return Brain::load(first, order).map(Arc::new);
    }
    let local = rebalancer()?;
    if local.parts() != (&first[..], &order[..]) {
        return Err("the circuit, run order or verifier.desc differs from the installed brain".into());
    }
    Ok(local)
}

/// The ordinary ProvedAgent wire already carries the complete signed move,
/// thought and opening. Resolve only its committed program, also on a prover
/// without the sequencer's in-memory agent map.
pub(crate) fn for_leg(leg: &AgentLeg) -> Result<Option<Arc<Brain>>, String> {
    let Mind::Vk(key) = &leg.before.mind else { return Ok(None) };
    let local = rebalancer()?;
    if local.digest() != *key { return Err("the installed brain has another pin".into()); }
    provable(&leg.terms, &leg.before.mind, Some(&local))?;
    Ok(Some(local))
}

/// An agent as wallets and keepers read it, where the next batch is the ledger's slot `slot`.
pub fn shown(k: &Root, a: &AgentKept, slot: u64, beacon: &crate::beacon::Beacon) -> Value {
    let (t, s, dec) = (&a.terms, &a.agent, |n: u64| Value::String(n.to_string()));
    let at = |k: &[u8; 50]| hex::encode(&k[..32]);
    let letters = |l: &[Letter]| l.iter().map(|l| json!({ "from": at(&l.sender), "words": l.words.iter().map(|w| dec(*w)).collect::<Vec<_>>(), "fee": dec(l.fee) })).collect::<Vec<_>>();
    let dues = s.dues.iter().map(|d| {
        let (way, words) = match &d.way {
            Way::Here => ("here", None),
            Way::Above => ("above", None),
            Way::Letter(w) => ("letter", Some(w)),
            Way::Call(_) => ("call", None),
        };
        // The number that a call for it has to be made for.
        let ask = if let Way::Call(a) = &d.way { Some(json!({ "episode": dec(a.episode), "place": dec(a.place) })) } else { None };
        json!({ "to": at(&d.to), "lamports": dec(d.lamports), "way": way, "words": words, "ask": ask, "last_slot": dec(d.last) })
    });
    // Every asset that its terms name, and what it has of each.
    let assets = t.asset_caps.iter().map(|c| {
        let v = s.asset_vaults.iter().find(|v| v.asset == c.asset);
        json!({
            "asset": dec(c.asset), "treasury": dec(v.map_or(0, |v| v.treasury)), "spent": dec(v.map_or(0, |v| v.spent)), "reserve": dec(c.reserve), "epoch_cap": dec(c.epoch_cap),
            "held": s.held_of(c.asset).to_string(),
        })
    });
    let asset_dues = s.asset_dues.iter().map(|d| json!({ "to": at(&d.to), "deltas": amounts(&d.deltas), "last_slot": dec(d.last) }));
    // The keys that it promises under, each with the promise that the last episode made under it.
    let made = |vk: &Digest| a.last.iter().flat_map(|e| &e.outcome.acts).find_map(|x| if let Act::Soon(p) = x { (p.constraint_book_vk == *vk).then(|| promise(p)) } else { None });
    let ports = t.soon_vks.iter().map(|vk| json!({ "key": hex::encode(vk), "name": port_name(vk), "last": made(vk) }));
    // What anybody can do now to have it go on.
    let next = match &s.cut {
        Some(c) if slot > c.slot + t.lapse => Some("pass"),
        // The slot after the cut is settled and its beacon secrets are here (or the agent uses another beacon).
        Some(c) if c.slot + 2 <= slot && (t.beacon != *beacon.terms() || beacon.opening(c.slot + 1).is_some()) => Some("crank"),
        None if s.waits(t, slot) => Some("cut"),
        _ => None,
    };
    let beacon_json = json!({ "depth": t.beacon.depth, "roots": t.beacon.roots.iter().map(|r| hex::encode(address_of(r))).collect::<Vec<_>>() });
    let pays_for_brains = t.asks.map(|a| json!({ "reward": dec(a.reward), "now": dec(s.spare(t, slot)) }));
    let cut_json = s.cut.as_ref().map(|c| json!({ "slot": dec(c.slot), "letters": letters(&c.letters), "reward": dec(c.reward), "woke": c.woke }));
    let last_json = a.last.as_ref().map(|e| json!({
        "episode": dec(e.number), "letters": letters(&e.letters), "reward": dec(e.reward), "woke": e.woke, "proof_bytes": e.proof, "places": e.places, "seed": hex::encode(e.outcome.seed),
        "done": e.outcome.acts.iter().map(act).collect::<Vec<_>>(), "refused": e.outcome.refused.iter().map(act).collect::<Vec<_>>(),
    }));
    let next_mind = s.next.map(|(d, from)| json!({ "mind": hex::encode(d), "from_slot": dec(from) }));
    json!({
        "address": hex::encode(address_of(k)), "terms_hex": hex::encode(t.to_bytes()), "agent_hex": hex::encode(s.to_bytes()), "mind": mind(&s.mind),
        "episodes": dec(s.episode), "memory": s.memory.iter().map(|w| dec(*w)).collect::<Vec<_>>(), "treasury": dec(s.treasury), "reserve": dec(t.reserve), "spent": dec(s.spent), "epoch_cap": dec(t.epoch_cap),
        "least_fee": dec(t.least), "epoch": dec(slot / t.epoch_slots), "epoch_slots": dec(t.epoch_slots), "spent_epoch": dec(s.epoch), "room": t.room, "words": t.words, "lapse": dec(t.lapse),
        "bounty": dec(t.bounty), "terms": hex::encode(t.digest()), "held": s.held().to_string(), "inbox": letters(&s.inbox), "dues": dues.collect::<Vec<_>>(), "next": next,
        "asset_treasury": assets.collect::<Vec<_>>(), "asset_dues": asset_dues.collect::<Vec<_>>(), "soon_ports": ports.collect::<Vec<_>>(),
        "draw_slot": s.awaits().map(dec), "beacon": beacon_json,
        "wake_at": s.wake_at.map(dec), "pays_for_brains": pays_for_brains,
        "cut": cut_json, "last": last_json, "next_mind": next_mind,
    })
}

fn amounts(deltas: &[(Asset, u64)]) -> Vec<Value> {
    deltas.iter().map(|(a, n)| json!({ "asset": a.to_string(), "amount": n.to_string() })).collect()
}

fn promise(p: &SoonPortHeader) -> Value {
    json!({
        "id": p.soon_id.to_string(), "mode": if p.mode == PipelineMode::Arg { "arg" } else { "callee" }, "key": hex::encode(p.constraint_book_vk), "name": port_name(&p.constraint_book_vk),
        "from_era": p.open_era.to_string(), "to_era": p.expiry_era.to_string(), "header": p.payload_words().map(|w| format!("{w:016x}")).concat(),
    })
}

/// The brain that an agent pays to have cheaper, as [`crate::bounty_hunter_service`] reads it, where the next batch is the ledger's slot `slot`.
pub fn brain_offered(k: &Root, a: &AgentKept, brains: &BTreeMap<Digest, Arc<Brain>>, slot: u64) -> Option<Value> {
    let (asks, Mind::Vk(key)) = (a.terms.asks?, &a.agent.mind) else { return None };
    let dec = |n: u64| n.to_string();
    let (slbc, slrn) = brains.get(key).or_else(|| Some(Brain::letters()).filter(|b| b.digest() == *key))?.parts();
    let w = asks.weights;
    Some(json!({
        "kind": "agent", "address": hex::encode(address_of(k)), "slbc": hex::encode(slbc), "slrn": hex::encode(slrn), "given": dec(GIVEN as u64),
        "weights": { "mul": dec(w.mul), "and": dec(w.and), "shifted": dec(w.shifted), "shout": dec(w.shout) },
        "reward": dec(asks.reward), "bounty": dec(a.agent.spare(&a.terms, slot)),
    }))
}

/// [`shown`], and of a brain whose thoughts a batch's proof takes in what it reads. One was kept only if its circuit fixes every word that it gives.
pub fn shown_with(k: &Root, a: &AgentKept, slot: u64, beacon: &crate::beacon::Beacon, brains: &BTreeMap<Digest, Arc<Brain>>) -> Value {
    let mut v = shown(k, a, slot, beacon);
    if let Mind::Vk(key) = &a.agent.mind
        && brains.get(key).is_some_and(|b| b.hiding().is_some())
        && let Some(mind) = v["mind"].as_object_mut()
    {
        mind.insert("determinism".into(), json!("checked_unique"));
        mind.insert("obs_scope".into(), json!("summary_and_first_letter"));
    }
    v
}

/// A brain that the network has, by its key. Compare its digest after [`load_parts`].
pub fn brain_shown(s: &DeskState, key: &Digest) -> Value {
    let b = s.brains.get(key).or_else(|| Some(Brain::letters()).filter(|b| b.digest() == *key));
    b.map_or(Value::Null, |b| {
        let (slbc, slrn) = b.parts();
        json!({ "key": hex::encode(key), "slbc_hex": hex::encode(slbc), "slrn_hex": hex::encode(slrn) })
    })
}

/// A mind for people: the rules of a reflex, or the key of a brain and, of the network that reads letters, its name.
fn mind(m: &Mind) -> Value {
    let dec = |n: &u64| Value::String(n.to_string());
    let digest = hex::encode(m.digest());
    match m {
        Mind::Reflex(rules) => {
            let rules: Vec<Value> = rules.iter().map(|r| json!({ "tag": r.tag.as_ref().map(dec), "odds": r.odds, "times": dec(&r.times), "does": r.does.iter().map(does).collect::<Vec<_>>() })).collect();
            json!({ "is": "reflex", "digest": digest, "rules": rules })
        }
        Mind::Vk(key) => json!({ "is": "brain", "digest": digest, "key": hex::encode(key), "name": (*key == Brain::letters().digest()).then_some("letters") }),
    }
}

/// An act: what it is, for whom, and the lamports.
fn act(a: &Act) -> Value {
    let (is, to, n) = match a {
        Act::Pay { to, lamports } => ("pay", Some(to), *lamports),
        Act::Send { to, lamports } => ("send", Some(to), *lamports),
        Act::Write { to, fee, .. } => ("write", Some(to), *fee),
        Act::Ask { request, lamports } => ("ask", Some(request), *lamports),
        Act::Wake { .. } => ("wake", None, 0),
        Act::Become { mind } => ("become", Some(mind), 0),
        Act::Soon(promise) => ("promise", Some(&promise.constraint_book_vk), 0),
        Act::PayVec { to, .. } => ("pay assets", Some(to), 0),
    };
    let mut v = json!({ "is": is, "to": to.map(|k| hex::encode(&k[..32])), "lamports": n.to_string() });
    match a {
        Act::Soon(p) => v["promise"] = promise(p),
        Act::PayVec { deltas, .. } => v["deltas"] = amounts(deltas).into(),
        _ => {}
    }
    v
}

fn does(d: &Does) -> String {
    let amount = |n: &Amount| match n {
        Amount::Lit(n) => format!("{n} lamports"),
        Amount::Word(k) => format!("the lamports in word {k} of the letter"),
    };
    let whom = |w: &Whom| match w {
        Whom::Sender => "whoever wrote".into(),
        Whom::Lit(k) => hex::encode(&k[..32]),
    };
    match d {
        Does::Pay { to, lamports } => format!("pay {} {}", whom(to), amount(lamports)),
        Does::Send { to, lamports } => format!("pay {} {} on Solana", whom(to), amount(lamports)),
        Does::Write { to, fee, .. } => format!("write to {} with {}", whom(to), amount(fee)),
        Does::Wake { after } => format!("wake up {after} slots later"),
        Does::Become { mind } => format!("take the mind {}", hex::encode(&mind[..8])),
        Does::Soon(promise) if promise.soon_id == 0 => format!("make a fresh promise under the key {}", hex::encode(&promise.constraint_book_vk[..8])),
        Does::Soon(promise) => format!("make promise {} under the key {}", promise.soon_id, hex::encode(&promise.constraint_book_vk[..8])),
        Does::PayVec { to, deltas } => {
            let parts: Vec<String> = deltas.iter().map(|(asset, n)| format!("{} of asset {asset}", amount(n).trim_end_matches(" lamports"))).collect();
            format!("pay {} {}", whom(to), parts.join(" and "))
        }
        Does::Ask { request, lamports } => format!("offer {} for the answer to call {}", amount(lamports), hex::encode(&request[..8])),
    }
}

// --- The agent that a network begins with ---

/// Lamports of the agent that a network of `localnet up` begins with.
pub const DESK_LAMPORTS: u64 = 12_500_000_000;

/// The policies that the agent promises under, by the names that people read. Each key is of the policy specialized to its public words, and of nobody's private ones
/// (Lean `futamuraSoonGate_two_owners`): a payment that leaves half a floor of 100 in a vault, one that leaves half of 200, and a uniform price that an order takes.
fn ports() -> &'static [(&'static str, Digest); 3] {
    static P: OnceLock<[(&str, Digest); 3]> = OnceLock::new();
    P.get_or_init(|| {
        let key = |(tables, spec): (Vec<Vec<u64>>, BushelMembraneSpec), public: &[u64]| {
            let m = capture_membrane(&tables, &spec, public, &vec![0; spec.num_hidden_state], [0; 4]).expect("a policy that Lean emits");
            residual_mosaic_vk_digest(&m.vk_residual)
        };
        [
            ("grant", key(canonical_vault_caveat_spec(), &[0, 3, 100])),
            ("market", key(canonical_dark_fba_clearing_spec(), &[256])),
            ("patronage", key(canonical_vault_caveat_spec(), &[0, 3, 200])),
        ]
    })
}

fn port_name(vk: &Digest) -> Option<&'static str> {
    ports().iter().find(|p| p.1 == *vk).map(|p| p.0)
}

/// A promise under `key` that is open for good, of an amount up to `most`.
fn promises(key: Digest, most: u64) -> Does {
    // Zero asks the reflex to number this promise by episode, firing and rule.
    Does::Soon(SoonPortHeader {
        soon_id: 0, mode: PipelineMode::Arg, constraint_book_vk: key, full_membrane_root: full_membrane_stack_root(&[]), open_era: 0, expiry_era: u64::MAX,
        stapled_value_digest: [0; 32], lattice_bound_digest: IntervalBound::range(0, i128::from(most)).digest(),
    })
}

/// `[genesis_agent]` of a network's manifest: an agent that nobody has the key of, which is there from the first batch on.
///
/// Its lamports are the network's as the pool's are: a deposit on L1 to its address, in the queue before anybody else's. The assets beside them are the ledger's own test
/// tokens, which its account has in the genesis ledger.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenesisAgentConfig {
    /// [`Terms::to_bytes`] and [`Mind::to_bytes`].
    pub terms_hex: String,
    pub mind_hex: String,
    pub lamports: u64,
    #[serde(default)]
    pub assets: Vec<(Asset, u64)>,
    /// The manifest's `agent_shape_hex`: its key names the proofs of its moves. Empty where members make them.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub shape_hex: String,
}

impl GenesisAgentConfig {
    /// One that keeps four fifths of what it has for good, and gives an eighth of the rest and less in an epoch: 10 SOL and 1.5 of 12.5. A letter `1 <lamports>` asks for a grant, `2 <amount>`
    /// for tokens of the market and `3 <lamports>` for the pay of somebody who found an improvement. It says yes to each, and its terms say how much there is.
    pub fn desk(lamports: u64, (asset, tokens): (Asset, u64), beacon: Beacon) -> Self {
        let part = |n: u64, of: [u64; 2]| (u128::from(n) * u128::from(of[0]) / u128::from(of[1])) as u64;
        let (reserve, cap) = ([4, 5], [3, 25]);
        let [grant, market, patronage] = ports().map(|p| p.1);
        let (epoch_cap, asset_cap) = (part(lamports, cap), part(tokens, cap));
        let terms = Terms {
            least: 5_000, reserve: part(lamports, reserve), epoch_cap, epoch_slots: 1_800, bounty: 5_000, room: 8, words: 16, lapse: 3_600, delay: 1_800,
            asset_caps: vec![AssetCap { asset, reserve: part(tokens, reserve), epoch_cap: asset_cap }], soon_vks: vec![grant, market, patronage], asks: None, beacon,
        };
        let rule = |tag, does| Rule { tag: Some(tag), odds: 256, times: u64::MAX, does };
        let pay = || Does::Pay { to: Whom::Sender, lamports: Amount::Word(1) };
        let mind = Mind::Reflex(vec![
            rule(1, vec![pay(), promises(grant, epoch_cap)]),
            rule(2, vec![Does::PayVec { to: Whom::Sender, deltas: vec![(asset, Amount::Word(1))] }, promises(market, asset_cap)]),
            rule(3, vec![pay(), promises(patronage, epoch_cap)]),
        ]);
        GenesisAgentConfig { terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(mind.to_bytes()), lamports, assets: vec![(asset, tokens)], shape_hex: String::new() }
    }

    /// The same of a network that settles by proofs, whose proofs of an agent's moves have the shape `shape`: of lamports alone, and it promises nothing. A letter `1 <lamports>` asks for a grant and
    /// `3 <lamports>` for the pay of somebody who found an improvement.
    pub fn proved(lamports: u64, beacon: Beacon, shape: Root) -> Self {
        let rule = |tag| Rule { tag: Some(tag), odds: 256, times: u64::MAX, does: vec![Does::Pay { to: Whom::Sender, lamports: Amount::Word(1) }] };
        let terms = Terms { asset_caps: vec![], soon_vks: vec![], ..Terms::from_bytes(&hex::decode(Self::desk(lamports, (1, 1), beacon).terms_hex).expect("hex")).expect("the desk's terms") };
        let mind = Mind::Reflex(vec![rule(1), rule(3)]);
        GenesisAgentConfig { terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(mind.to_bytes()), lamports, assets: vec![], shape_hex: hex::encode(address_of(&shape)) }
    }

    fn shape(&self) -> Result<Option<Root>, String> {
        if self.shape_hex.is_empty() { Ok(None) } else { Ok(Some(key_of(&decode_hex_exact("genesis_agent.shape_hex", &self.shape_hex)?))) }
    }

    /// Its account, and the agent as it begins. The address is the one that the same agent would have if somebody made it later.
    pub fn first(&self) -> Result<(Root, AgentKept), String> {
        let terms = Terms::from_bytes(&unhex("genesis_agent.terms_hex", &self.terms_hex)?).filter(Terms::fits).ok_or("genesis_agent.terms_hex: not an agent's terms")?;
        let mind = Mind::from_bytes(&unhex("genesis_agent.mind_hex", &self.mind_hex)?).filter(|m| terms.suits(m)).ok_or("genesis_agent.mind_hex: not a mind for these terms")?;
        if matches!(&mind, Mind::Vk(k) if *k != Brain::letters().digest()) {
            return Err("genesis_agent.mind_hex: a brain that a node does not have before anybody brought it".into());
        }
        let good = |i: usize, (a, n): &(Asset, u64)| *n > 0 && *n < LIMIT && terms.asset_caps.iter().any(|c| c.asset == *a) && self.assets[..i].iter().all(|b| b.0 != *a);
        if self.lamports >= LIMIT || !self.assets.iter().enumerate().all(|(i, a)| good(i, a)) {
            return Err("genesis_agent: some of each asset that its terms name, once".into());
        }
        let shape = self.shape()?;
        if shape.is_some() {
            book::provable(&terms, &mind).map_err(|e| format!("genesis_agent: {e}"))?;
        }
        let key = home(&terms, &mind, 0, shape);
        let asset_vaults = self.assets.iter().map(|&(asset, treasury)| AssetVault { asset, treasury, spent: 0 }).collect();
        Ok((key, AgentKept { terms, agent: Agent { treasury: self.lamports, asset_vaults, ..Agent::new(mind) }, last: None }))
    }

    /// The account in the genesis ledger. Its lamports come with [`Self::deposit`].
    pub fn account(&self) -> Result<(Root, Account), String> {
        let (key, k) = self.first()?;
        let port = std::iter::once((NATIVE, 0)).chain(self.assets.iter().map(|&(a, n)| (a, i128::from(n)))).collect();
        let shape = self.shape()?;
        let (vk, floor) = (wide(&short(&agent_vk(&k.terms, shape))), shape.is_none().then(|| wide(&short(&k.terms.floor_digest()))));
        Ok((key, Account::Vk(VkAccount { vk, floor, commitment: wide(&short(&k.agent.commitment())), port, nonce: 0 })))
    }

    /// What L1 deposits for it, at its address, for the ledger's first batch.
    pub fn deposit(&self) -> Result<([u8; 32], u64), String> {
        Ok((address_of(&self.first()?.0), self.lamports))
    }
}

/// Each Step leg carries lamports and at most one other asset. A multi-asset
/// [`Act::PayVec`] reserves one [`Move::CollectAsset`] per distinct asset at the crank.
pub(crate) fn moves_of(lamports: i64, others: &[(Asset, i128)]) -> Result<Moves, String> {
    let mut sums = BTreeMap::<Asset, i128>::new();
    others.iter().for_each(|(a, n)| *sums.entry(*a).or_default() += n);
    sums.retain(|_, n| *n != 0);
    let (asset, n) = sums.pop_first().unwrap_or((NATIVE, 0));
    if !sums.is_empty() {
        return Err("a leg of this ledger moves lamports and one other asset, and this is of more".into());
    }
    let amount = i64::try_from(n).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount")?;
    Ok(Moves { lamports, asset, amount })
}

/// Cache by agent and the complete committed prompt, including the draw. A fork can repeat the episode number.
#[derive(Default)]
pub struct Thoughts(BTreeMap<(Root, Root), String>);

impl Thoughts {
    /// Thoughts that are kept: more than are asked for in the time of one batch.
    const KEPT: usize = 64;

    /// Add the draw to a [`AgentAct::Crank`] that has none, by the secrets that members gave out, and what the agent's brain thinks. Every brain that the ledger knows is here.
    pub fn add(&mut self, env: &Env, head: &DeskState, beacon: &crate::beacon::Beacon, a: &mut MempoolAction) -> Result<(), String> {
        let MempoolAction::AgentMove { address_hex, what: AgentAct::Crank { opening_hex, shown_hex: shown }, .. } = a else { return Ok(()) };
        let key = key_of(&decode_hex_exact("address_hex", address_hex)?);
        let Some(k) = head.agents.get(&key) else { return Ok(()) };
        if opening_hex.is_none() {
            let slot = k.agent.awaits().ok_or("no episode is under way")?;
            if k.terms.beacon != *beacon.terms() {
                return Err("this agent's beacon is not the network's: bring the secrets of the slot after its cut".into());
            }
            let opening = beacon.opening(slot).ok_or_else(|| format!("the members have not given out all secrets of slot {slot} yet (GET /agents/beacon/{slot})"))?;
            *opening_hex = Some(hex::encode(opening.to_bytes()));
        }
        if shown.is_some() || !matches!(k.agent.mind, Mind::Vk(_)) {
            return Ok(());
        }
        let opening = opening_hex.as_deref().and_then(|h| Opening::from_bytes(&hex::decode(h).ok()?)).ok_or("not the secrets of a slot")?;
        let cut = k.agent.cut.as_ref().ok_or("no episode is under way")?;
        let draw = k.terms.beacon.draw(cut.slot + 1, &opening)?;
        let at = (key, k.agent.seed_of(&k.terms, &wide(&key), cut, &draw));
        if !self.0.contains_key(&at) {
            let mut host = env.world.agents.clone();
            host.brains.extend(head.brains.iter().map(|(k, b)| (*k, b.clone())));
            let made = k.agent.prove(&k.terms, &wide(&key), head.ledger.slot + 1, &opening, &host)?.ok_or("a mind without a proof")?;
            while self.0.len() >= Self::KEPT {
                self.0.pop_first();
            }
            self.0.insert(at, hex::encode(made.to_bytes()));
        }
        *shown = self.0.get(&at).cloned();
        Ok(())
    }
}

#[derive(Debug, Subcommand)]
pub enum AgentCmd {
    /// Make an agent that answers letters that begin with the word 1 and then lamports. With `--reads` a network reads their text and pays those that it likes. Without, one is paid by
    /// `odds` chances of 256, `times` at most.
    Create {
        #[command(flatten)]
        at: At,
        #[arg(long, default_value_t = 5_000)]
        least_fee: u64,
        /// Lamports that no episode takes.
        #[arg(long)]
        reserve: u64,
        #[arg(long)]
        epoch_cap: u64,
        #[arg(long, default_value_t = 7_200)]
        epoch_slots: u64,
        #[arg(long, default_value_t = 128)]
        odds: u64,
        #[arg(long, default_value_t = 1_000)]
        times: u64,
        /// The mind is the network that reads letters ([`Brain::letters`]), or the brain in `--brain`.
        #[arg(long)]
        reads: bool,
        /// A brain directory with `mind.slbc`, `mind.slrn` and, for the installed rebalancer, `verifier.desc`.
        #[arg(long)]
        brain: Option<PathBuf>,
        /// Slots in which an episode can be proved and a payment collected.
        #[arg(long, default_value_t = 720_000)]
        lapse: u64,
        /// Agents that are the same are told apart by it.
        #[arg(long, default_value_t = 0)]
        number: u64,
        /// `<asset>:<reserve>:<cap of an epoch>`, once for each asset other than lamports that it may spend. Without `--reads` and `--brain`, a letter that begins with 2 and an amount
        /// is paid of the first of them, one with 3 of the second, and so on.
        #[arg(long = "asset", value_parser = asset_cap)]
        assets: Vec<AssetCap>,
        /// A key that it may promise under, as 100 hex digits (`residual_mosaic_vk_digest`), or `grant`, `market` or `patronage`.
        #[arg(long = "promises-under", value_parser = port_key)]
        ports: Vec<Port>,
        /// Lamports that the agent pays out of its own money for each unit of weight that somebody takes off its brain ([`panzk_zkvm::solana_squared::bounty_hunter::Weights`]). Without
        /// it, it pays for none.
        #[arg(long)]
        brain_reward: Option<u64>,
    },
    /// Give an agent some of an asset that its terms name, or lamports.
    Fund {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        agent: String,
        #[arg(long)]
        key: PathBuf,
        /// The asset's number; 0 is lamports.
        #[arg(long, default_value_t = NATIVE)]
        asset: u64,
        #[arg(long)]
        amount: u64,
    },
    /// Have a payment of an asset other than lamports leave, for the account under `--key` that it is to.
    CollectAsset {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        agent: String,
        #[arg(long, default_value_t = 0)]
        place: u64,
        #[arg(long)]
        key: PathBuf,
        /// Credit this separate account when the beneficiary already holds another token.
        /// Both accounts authorize the transaction.
        #[arg(long)]
        into_key: Option<PathBuf>,
    },
    /// Have a payment that nobody collected in time go back to the agent.
    Lapse {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        agent: String,
        #[arg(long, default_value_t = 0)]
        place: u64,
        /// One of the payments of assets other than lamports.
        #[arg(long)]
        asset: bool,
    },
    /// Put in the brain that an agent chose, and bring it to the network if that does not have it.
    Adopt {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        agent: String,
        /// A directory with `mind.slbc` and `mind.slrn`.
        #[arg(long)]
        brain: PathBuf,
    },
    /// Read a brain that the network has into a directory, as `mind.slbc` and `mind.slrn`. It is checked against the key.
    Brain {
        #[command(flatten)]
        at: At,
        /// 100 hex digits, as `show` has it.
        #[arg(long)]
        key: String,
        #[arg(long)]
        out: PathBuf,
    },
    /// Write to an agent, or with no words pay lamports into its treasury.
    Mail {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        agent: String,
        /// The seed of the account's one-time keys.
        #[arg(long)]
        key: PathBuf,
        /// The fee, or the payment.
        #[arg(long)]
        lamports: u64,
        /// Ask for so many lamports with a `--text`, as the network that reads letters has it.
        #[arg(long, requires = "text")]
        asks: Option<u64>,
        #[arg(long, requires = "asks")]
        text: Option<String>,
        #[arg(conflicts_with = "text")]
        words: Vec<u64>,
    },
    /// Cut waiting letters and run episodes for their fees. Use `agent deliver` for outgoing letters.
    Keep {
        #[command(flatten)]
        at: At,
        /// All that the network has, when none is named.
        #[arg(long)]
        agent: Option<String>,
        #[arg(long)]
        key: PathBuf,
        /// Look once, and do what can be done.
        #[arg(long)]
        once: bool,
    },
    /// Deliver letters between agents on a proof network without a key.
    ///
    /// Run alongside `agent keep`, which still makes the episodes. Each round
    /// tries at most one letter, rotating among senders. Skip blocked inboxes,
    /// payments, calls and sources with Solana sends. After a missing reply,
    /// check `agent show` before restarting. This run waits for the outgoing
    /// count of that letter to fall before trying the sender again.
    Deliver {
        #[command(flatten)]
        at: At,
        /// Only letters from this agent (64 hex digits). By default scan all senders.
        #[arg(long)]
        agent: Option<String>,
        /// Run 1 to 3600 scans, waiting two seconds between them. Empty scans also count.
        #[arg(long, default_value_t = 1, value_parser = clap::value_parser!(u32).range(1..=3600))]
        rounds: u32,
    },
    /// Have a payment of an agent leave. One to an account here needs its holder's key; anybody can send off one to L1 or to another agent.
    Collect {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        agent: String,
        #[arg(long, default_value_t = 0)]
        place: u64,
        #[arg(long)]
        key: Option<PathBuf>,
    },
    /// What an agent offers for a call, and the context that the origin-authenticated session has to be made with for the account under `--key` to be paid.
    Offers {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        agent: String,
        #[arg(long)]
        key: PathBuf,
        /// The call ([`Call::to_bytes`]).
        #[arg(long)]
        call: PathBuf,
    },
    /// Be paid for the answer to a call that an agent offers money for. The call and its WitnessedCall proof and origin signature are in files.
    Fulfil {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        agent: String,
        #[arg(long)]
        key: PathBuf,
        /// The call ([`Call::to_bytes`]).
        #[arg(long)]
        call: PathBuf,
        #[arg(long)]
        receipt: PathBuf,
    },
    /// Give a network an agent with lamports from L1, whose mind is the network that reads letters.
    Seed {
        /// The directory `keygen` wrote.
        #[arg(long)]
        dir: PathBuf,
        /// Pays for the deposit on L1.
        #[arg(long)]
        payer_key: PathBuf,
        #[arg(long, default_value_t = 2_000_000_000)]
        lamports: u64,
    },
    /// The agents of a network.
    Show {
        #[command(flatten)]
        at: At,
    },
}

/// A key of promises.
#[derive(Clone, Copy, Debug)]
pub struct Port(Digest);

fn asset_cap(s: &str) -> Result<AssetCap, String> {
    let n = s.split(':').map(|n| n.parse::<u64>().map_err(|e| format!("{n}: {e}"))).collect::<Result<Vec<_>, _>>()?;
    let [asset, reserve, epoch_cap] = n[..] else { return Err("<asset>:<reserve>:<cap of an epoch>".into()) };
    if asset == NATIVE { Err("lamports have --reserve and --epoch-cap".into()) } else { Ok(AssetCap { asset, reserve, epoch_cap }) }
}

fn port_key(s: &str) -> Result<Port, String> {
    ports().iter().find(|p| p.0 == s).map_or_else(|| decode_hex_exact("a key of promises", s), |p| Ok(p.1)).map(Port)
}

/// The network, and the node to ask: the manifest's light client if none is named.
#[derive(Debug, clap::Args)]
pub struct At {
    #[arg(long)]
    network: PathBuf,
    #[arg(long)]
    node: Option<String>,
}

struct Desk {
    inst: Root,
    node: String,
    /// The network's beacon, and the shape of the proofs of agents' moves where proofs show them.
    beacon: Option<Beacon>,
    shape: Option<Root>,
    brain_shape: Option<Root>,
}

fn text<'a>(v: &'a Value, what: &str) -> Result<&'a str, String> {
    v[what].as_str().ok_or_else(|| format!("no {what}"))
}

fn num(v: &Value, what: &str) -> Result<u64, String> {
    v[what].as_u64().or_else(|| v[what].as_str()?.parse().ok()).ok_or_else(|| format!("no number {what}"))
}

fn number() -> Result<u64, String> {
    Ok(u64::from_le_bytes(fresh_secret()?[..8].try_into().expect("8 bytes")))
}

/// The other account's word for `action` of the agent at `me`, which is as it is `before`: its holder signs the transaction of the move, and that has all of it.
pub fn word(
    inst: &Root, me: &Root, before: &Agent, action: &Move, number: u64, account: &Root, lamports: i64, at: (Root, u64, u64), vk: Root,
) -> Result<Root, String> {
    word_moving(inst, me, before, action, number, account, Moves::lamports(lamports), at, vk)
}

/// [`word`] for a move by which the account gains `moves`.
pub fn word_moving(
    inst: &Root, me: &Root, before: &Agent, action: &Move, number: u64, account: &Root, moves: Moves, (commitment, nonce, slot): (Root, u64, u64), vk: Root,
) -> Result<Root, String> {
    let tx = action.step_asks(&wide(me), before, number, None)?.tx();
    word_for_tx(inst, tx, account, moves, (commitment, nonce, slot), vk)
}

pub(crate) fn word_for_tx(
    inst: &Root, tx: Root, account: &Root, moves: Moves, (commitment, nonce, slot): (Root, u64, u64), vk: Root,
) -> Result<Root, String> {
    let leg = Claim::Leg { tx, key: *account, commitment, moves, before: commitment, vk, nonce, slot };
    leg.digest(inst).ok_or_else(|| "a leg".into())
}

/// The proof-backed agents in a single /state snapshot. Read their exact
/// bytes because a letter word can be wider than a JSON safe integer.
struct MailView {
    batches: u64,
    slot: u64,
    agents: BTreeMap<Root, (Terms, Agent)>,
}

impl MailView {
    fn read(state: Value) -> Result<Self, String> {
        if state["l1Proved"] != true {
            return Err("letter delivery needs a proof network".into());
        }
        let mut proved = BTreeMap::new();
        for row in state["venueProofs"].as_array().ok_or("no venue proofs")?.iter().filter(|r| r["venue"] == "agent") {
            if let Some(address) = row["address"].as_str() {
                // A second policy for one address is ambiguous, even if one is proved.
                proved.entry(address).and_modify(|p| *p = false).or_insert(row["l1Proved"] == true && row["proofMode"] == "l1_proof");
            }
        }
        let mut agents = BTreeMap::new();
        for row in state["agents"].as_array().ok_or("no list of agents")? {
            let address = text(row, "address")?;
            if proved.get(address) != Some(&true) {
                continue;
            }
            let key = key_of(&decode_hex_exact("agent address", address)?);
            let terms = Terms::from_bytes(&unhex("terms", text(row, "terms_hex")?)?).ok_or("invalid terms")?;
            let agent = Agent::from_bytes(&unhex("agent", text(row, "agent_hex")?)?).ok_or("invalid agent")?;
            if book::provable(&terms, &agent.mind).is_err() {
                continue;
            }
            if key == [0; 4] || agents.insert(key, (terms, agent)).is_some() {
                return Err(format!("invalid or repeated agent {address}"));
            }
        }
        Ok(Self { batches: num(&state, "batches")?, slot: num(&state, "slot")?.checked_add(1).ok_or("slot overflow")?, agents })
    }

    fn fits(&self, from: Root, due: &Due) -> bool {
        let Way::Letter(words) = &due.way else { return false };
        let Some(to) = narrow(&due.to).filter(|to| *to != from) else { return false };
        let Some((terms, target)) = self.agents.get(&to) else { return false };
        let mail = Move::Mail(Letter { sender: wide(&from), words: words.clone(), fee: due.lamports });
        target.step(terms, &due.to, self.slot, &Host::default(), &mail).is_ok()
    }

    fn sender(&self, from: &Root) -> Option<&Agent> {
        let (_, agent) = self.agents.get(from)?;
        // Collect names a position, not a due. Even after our last read an
        // earlier removal could shift a Solana exit into that position. A
        // proved reflex cannot change minds, so exclude sources that have
        // or can make exits. Here still requires its holder's signature.
        let Mind::Reflex(rules) = &agent.mind else { return None };
        let sends = rules.iter().flat_map(|r| &r.does).any(|d| matches!(d, Does::Send { .. }));
        (!sends && agent.next.is_none() && !agent.dues.iter().any(|d| d.way == Way::Above)).then_some(agent)
    }
}

struct PendingLetter {
    due: Due,
    copies: usize,
    batch: u64,
}

/// One operator's bounded run. A receipt can precede the batch on the
/// read node. A lost reply can also mean success.
#[derive(Default)]
pub struct LetterKeeper {
    after: Option<Root>,
    batches: u64,
    pending: BTreeMap<Root, PendingLetter>,
}

impl LetterKeeper {
    /// Try at most one unsigned letter. Re-read both agents before submitting.
    /// Continue from the next sender even on a race or a lost reply.
    pub fn round(
        &mut self, only: Option<Root>, mut read: impl FnMut() -> Result<Value, String>,
        submit: impl FnOnce(&MempoolAction) -> Result<Value, String>,
    ) -> Result<Option<String>, String> {
        let view = MailView::read(read()?)?;
        if view.batches < self.batches {
            return Err("the node is behind the last letter scan".into());
        }
        self.batches = view.batches;
        // Count equal copies, including two identical Writes in one episode.
        // An unrelated batch or a shift of the index is no acknowledgement.
        self.pending.retain(|from, p| {
            view.batches <= p.batch || view.agents.get(from).is_none_or(|(_, a)| a.dues.iter().filter(|d| **d == p.due).count() >= p.copies)
        });
        use std::ops::Bound::{Excluded, Unbounded};
        let after = self.after.unwrap_or_default();
        let mut order = view.agents.range((Excluded(after), Unbounded)).chain(view.agents.range(..=after));
        let candidate = order.find_map(|(&from, _)| {
            if only.is_some_and(|a| a != from) || self.pending.contains_key(&from) {
                return None;
            }
            let sender = view.sender(&from)?;
            let place = sender.dues.iter().position(|d| view.fits(from, d))?;
            Some((from, sender, place))
        });
        let Some((from, sender, place)) = candidate else { return Ok(None) };
        self.after = Some(from);
        let due = &sender.dues[place];
        let now = MailView::read(read()?)?;
        if now.batches < view.batches || now.slot < view.slot {
            return Err("the node went backwards before delivery".into());
        }
        self.batches = now.batches;
        if now.sender(&from).is_none_or(|a| a.dues != sender.dues || a.episode != sender.episode) || !now.fits(from, due) {
            return Ok(None);
        }
        let address = hex::encode(address_of(&from));
        let action = unsigned(&address, AgentAct::Collect { place: place as u64 })?;
        let copies = sender.dues.iter().filter(|d| *d == due).count();
        let reply = submit(&action).and_then(|v| num(&v, "seq"));
        let batch = reply.as_ref().map_or(now.batches, |&seq| now.batches.max(seq));
        self.pending.insert(from, PendingLetter { due: due.clone(), copies, batch });
        let seq = reply.map_err(|e| format!("{address} position {place}: unconfirmed ({e}). Waiting for fewer copies before another delivery from this agent"))?;
        Ok(Some(format!("{address} position {place}: letter to {} submitted for batch {seq}", hex::encode(&due.to[..32]))))
    }
}

fn unsigned(agent: &str, what: AgentAct) -> Result<MempoolAction, String> {
    Ok(MempoolAction::AgentMove { address_hex: agent.into(), what, number: number()?, with: None })
}

impl Desk {
    fn new(at: &At) -> Result<Self, String> {
        let m = NetworkManifest::load(&at.network)?;
        let node = at.node.as_ref().unwrap_or(&m.light_client_url).trim_end_matches('/').to_string();
        Ok(Desk { inst: m.step_chain()?.instance(), node, beacon: m.agent_beacon.as_ref().map(|b| b.beacon()).transpose()?, shape: m.agent_shape()?, brain_shape: m.agent_brain_shape()? })
    }

    fn ask(&self, path: &str, body: Option<&Value>) -> Result<Value, String> {
        let url = format!("{}{path}", self.node);
        let r = ureq::request(if body.is_some() { "POST" } else { "GET" }, &url).timeout(Duration::from_secs(300));
        let sent = match body {
            Some(b) => r.set("Content-Type", "application/json").send_string(&b.to_string()),
            None => r.call(),
        };
        let mut v: Value = match sent {
            Ok(r) | Err(ureq::Error::Status(_, r)) => r.into_json().map_err(|e| format!("{url}: {e}"))?,
            Err(e) => return Err(e.to_string()),
        };
        v.get_mut("ok").map(Value::take).ok_or_else(|| v["error"].as_str().map_or_else(|| format!("{url}: no answer"), str::to_owned))
    }

    fn submit(&self, a: &MempoolAction) -> Result<Value, String> {
        self.ask("/submit", Some(&serde_json::to_value(a).map_err(|e| e.to_string())?))
    }

    fn check_delivery_network(&self) -> Result<(), String> {
        let shape = self.shape.ok_or("this manifest has no agent proofs")?;
        let network = self.ask("/network", None)?;
        if network["instance"] != hex::encode(address_of(&self.inst)) || network["agentShape"] != hex::encode(address_of(&shape))
            || network["settledBy"] != "proof" || network["l1Proved"] != true || network["agents"] != true
            || self.ask("/status", None)?["settled_by"] != "proof"
        {
            return Err("the node does not serve this proof network's agents".into());
        }
        Ok(())
    }

    fn agents(&self) -> Result<Vec<Value>, String> {
        Ok(self.ask("/agents", None)?.as_array().cloned().unwrap_or_default())
    }

    fn agent(&self, address: &str) -> Result<Agent, String> {
        let v = self.agents()?.into_iter().find(|a| a["address"] == address).ok_or("no agent there")?;
        Agent::from_bytes(&unhex("an agent", text(&v, "agent_hex")?)?).ok_or_else(|| "not an agent".into())
    }

    fn step(&self, agent: &str, what: AgentAct) -> Result<Value, String> {
        self.submit(&unsigned(agent, what)?)
    }

    /// A move with the account of `who`, which gains `lamports` by it, and has its next key first when that is due.
    fn step_with(&self, agent: &str, before: &Agent, what: AgentAct, of: impl Fn([u8; 50]) -> Move, who: &Holder, lamports: i64) -> Result<Value, String> {
        self.step_moving(agent, before, what, of, who, Moves::lamports(lamports))
    }

    fn step_moving(&self, agent: &str, before: &Agent, what: AgentAct, of: impl Fn([u8; 50]) -> Move, who: &Holder, moves: Moves) -> Result<Value, String> {
        self.step_receiving(agent, before, what, &of(wide(&who.account)), who, moves, None)
    }

    fn holding(&self, account: &Root) -> Result<VkAccount, String> {
        let v = self.ask(&format!("/light/account/{}", hex::encode(address_of(account))), None)?;
        let bytes = unhex("an account", text(&v, "account_hex").map_err(|_| "no account under this key")?)?;
        let a = Account::read(&mut &bytes[..]).ok_or("not an account")?;
        a.as_vk().cloned().ok_or_else(|| "not an account of a key".into())
    }

    fn step_receiving(&self, agent: &str, before: &Agent, what: AgentAct, action: &Move, who: &Holder, moves: Moves, into: Option<&Holder>) -> Result<Value, String> {
        let me = key_of(&decode_hex_exact("an agent's address", agent)?);
        let account = who.account;
        let k = self.holding(&account)?;
        let receiving = into.map(|r| self.holding(&r.account)).transpose()?;
        let target = receiving.as_ref().unwrap_or(&k);
        if moves.amount != 0 && target.port.iter().any(|(a, _)| *a != NATIVE && *a != moves.asset) {
            return Err("this account holds another token. Collect into a separate account with --into-key".into());
        }
        if [(NATIVE, moves.lamports), (moves.asset, moves.amount)].iter().any(|(asset, n)| net(&target.port, *asset) + i128::from(*n) < 0) {
            return Err("more than the account has".into());
        }
        let (slot, number) = (num(&self.ask("/next", None)?, "slot")?, number()?);
        let asks = action.step_asks(&wide(&me), before, number, into.map(|r| wide(&r.account)))?;
        if !asks.touched.contains(&wide(&account)) {
            return Err("this payment is for another account".into());
        }
        let done = who.send(|choice| {
            let sign = |holder: &Holder, v: &VkAccount, gain| {
                let commitment = narrow(&v.commitment).ok_or("a commitment")?;
                let turn = holder.turn(v, choice)?;
                let auth_hex = turn.sign(&word_for_tx(&self.inst, asks.tx(), &holder.account, gain, (commitment, turn.nonce, slot), turn.vk())?)?;
                Ok::<_, String>((turn, AgentParty { account: holder.account, new_commitment: commitment, auth_hex, signer_pubkey_hex: None }))
            };
            let (turn, party) = sign(who, &k, if into.is_some() { Moves::default() } else { moves })?;
            let make = |what| MempoolAction::AgentMove { address_hex: agent.into(), what, number, with: Some(party) };
            let send = if let (Some(holder), AgentAct::CollectAsset { place }) = (into, &what) {
                let (other, receiver) = sign(holder, target, moves)?;
                other.then(make(AgentAct::CollectAssetInto { place: *place, receiver }))
            } else {
                make(what.clone())
            };
            self.submit(&turn.then(send))
        })?;
        // The key has signed. Until the light client has the batch with it, the account looks as if it had not, and the next message would use it again.
        for _ in 0..120 {
            let v = self.ask(&format!("/light/account/{}", hex::encode(address_of(&account))), None)?;
            let now = Account::read(&mut &unhex("an account", text(&v, "account_hex")?)?[..]).and_then(|a| a.as_vk().map(|k| k.nonce));
            if now.is_some_and(|n| n > k.nonce) {
                return Ok(done);
            }
            std::thread::sleep(Duration::from_millis(500));
        }
        Err("handed in, and in no batch that the light client has after a minute: look at the account before anything else is signed with its key".into())
    }

    /// Do for the agent `v` what can be done now.
    fn keep(&self, v: &Value, who: &Holder) -> Result<Option<String>, String> {
        let address = text(v, "address")?;
        match v["next"].as_str() {
            Some("cut") => {
                self.step(address, AgentAct::Cut)?;
                Ok(Some(format!("{address}: {} letters are cut off", v["inbox"].as_array().map_or(0, Vec::len))))
            }
            Some("pass") => {
                self.step(address, AgentAct::Pass)?;
                Ok(Some(format!("{address}: nobody made episode {} in time", num(v, "episodes")? + 1)))
            }
            Some("crank") => {
                let (before, reward) = (self.agent(address)?, num(&v["cut"], "reward")?);
                let gains = i64::try_from(reward).map_err(|_| "an amount")?;
                self.step_with(address, &before, AgentAct::Crank { opening_hex: None, shown_hex: None }, |keeper| Move::Crank { keeper, opening: Opening::default(), shown: None }, who, gains)?;
                Ok(Some(format!("{address}: episode {} is made, for {reward} lamports", num(v, "episodes")? + 1)))
            }
            _ => Ok(None),
        }
    }
}

/// The mind that [`AgentCmd::Create`] gives an agent.
pub fn answers(odds: u64, times: u64) -> Mind {
    let rule = |odds, times, does| Rule { tag: Some(1), odds, times, does: vec![does] };
    Mind::Reflex(vec![
        rule(odds, times, Does::Pay { to: Whom::Sender, lamports: Amount::Word(1) }),
        // A lamport beside what the letter asked is the answer to one that lost.
        rule(256, u64::MAX, Does::Pay { to: Whom::Sender, lamports: Amount::Lit(1) }),
    ])
}

pub fn run(cmd: AgentCmd) -> Result<(), String> {
    match cmd {
        AgentCmd::Create { at, least_fee, reserve, epoch_cap, epoch_slots, odds, times, reads, brain, lapse, number, assets, ports, brain_reward } => {
            let d = Desk::new(&at)?;
            let beacon = d.beacon.clone().ok_or("this network has no beacon, so nobody could make an agent's episodes")?;
            let soon_vks = ports.iter().map(|p| p.0).collect();
            let terms = Terms { least: least_fee, reserve, epoch_cap, epoch_slots, bounty: least_fee, room: 8, words: 16, lapse, delay: epoch_slots, asset_caps: assets, soon_vks, asks: brain_reward.map(|reward| BrainAsks { reward, weights: Default::default() }), beacon };
            if !terms.fits() {
                return Err("terms that no node takes".into());
            }
            let (mind, brain, had) = match brain {
                Some(d) => read_brain(&d).map(|(b, wire)| (Mind::Vk(b.digest()), b.hiding().is_none().then_some(wire), Some(b)))?,
                None if reads => (Mind::Vk(Brain::letters().digest()), None, None),
                None => (answers_of(&terms, odds, times), None, None),
            };
            let shape = if matches!(mind, Mind::Vk(_)) { d.brain_shape } else { d.shape };
            if !terms.suits(&mind) {
                return Err("more assets than the agent has words of memory to count by".into());
            }
            if (d.shape.is_some() && shape.is_none()) || (had.as_ref().is_some_and(|b| b.hiding().is_some()) && d.brain_shape.is_none()) {
                return Err("this network does not prove brain moves".into());
            }
            if d.shape.is_some() {
                provable(&terms, &mind, had.as_deref())?;
            }
            let made = MempoolAction::AgentCreate { terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(mind.to_bytes()), number, brain };
            d.submit(&made)?;
            println!("{}", json!({ "agent": hex::encode(address_of(&home(&terms, &mind, number, shape))) }));
        }
        AgentCmd::Fund { at, agent, key, asset, amount } => {
            let d = Desk::new(&at)?;
            let (before, who, pays) = (d.agent(&agent)?, Holder::load(&key, &d.inst)?, -i64::try_from(amount).map_err(|_| "an amount")?);
            let done = if asset == NATIVE {
                d.step_with(&agent, &before, AgentAct::Fund { lamports: amount }, |from| Move::Fund { from, lamports: amount }, &who, pays)?
            } else {
                let deltas = vec![(asset, amount)];
                let moves = Moves { lamports: 0, asset, amount: pays };
                d.step_moving(&agent, &before, AgentAct::FundVec { deltas: deltas.clone() }, |from| Move::FundVec { from, deltas: deltas.clone() }, &who, moves)?
            };
            println!("{done}");
        }
        AgentCmd::CollectAsset { at, agent, place, key, into_key } => {
            let d = Desk::new(&at)?;
            let before = d.agent(&agent)?;
            let paid = Move::CollectAsset { place }.gains(&before);
            if paid.is_empty() {
                return Err("no payment at this place".into());
            }
            let gains = moves_of(0, &paid.iter().map(|(a, n)| (*a, -n)).collect::<Vec<_>>())?;
            let who = Holder::load(&key, &d.inst)?;
            let into = into_key.map(|p| Holder::load(&p, &d.inst)).transpose()?;
            println!("{}", d.step_receiving(&agent, &before, AgentAct::CollectAsset { place }, &Move::CollectAsset { place }, &who, gains, into.as_ref())?);
        }
        AgentCmd::Lapse { at, agent, place, asset } => {
            println!("{}", Desk::new(&at)?.step(&agent, if asset { AgentAct::LapseAsset { place } } else { AgentAct::Lapse { place } })?);
        }
        AgentCmd::Adopt { at, agent, brain } => {
            let (b, wire) = read_brain(&brain)?;
            println!("{}", Desk::new(&at)?.step(&agent, AgentAct::Adopt { mind_hex: hex::encode(Mind::Vk(b.digest()).to_bytes()), brain: Some(wire) })?);
        }
        AgentCmd::Brain { at, key, out } => {
            let asked: Digest = decode_hex_exact("a brain's key", &key)?;
            let v = Desk::new(&at)?.ask(&format!("/agents/brain/{}", hex::encode(asked)), None)?;
            if v.is_null() {
                return Err("the network has no brain with this key".into());
            }
            let parts = [("mind.slbc", unhex("a circuit", text(&v, "slbc_hex")?)?), ("mind.slrn", unhex("a run order", text(&v, "slrn_hex")?)?)];
            if load_parts(parts[0].1.clone(), parts[1].1.clone())?.digest() != asked {
                return Err("the node gave another brain than the one with this key".into());
            }
            std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
            for (name, bytes) in parts {
                std::fs::write(out.join(name), bytes).map_err(|e| format!("{name}: {e}"))?;
            }
            println!("{}", json!({ "key": hex::encode(asked), "out": out }));
        }
        AgentCmd::Mail { at, agent, key, lamports, asks, text, words } => {
            let words = asks.zip(text).map_or(words, |(n, t)| letter(n, &t));
            let d = Desk::new(&at)?;
            let who = Holder::load(&key, &d.inst)?;
            let (before, pays) = (d.agent(&agent)?, i64::try_from(lamports).map_err(|_| "an amount")?);
            let done = if words.is_empty() {
                d.step_with(&agent, &before, AgentAct::Fund { lamports }, |from| Move::Fund { from, lamports }, &who, -pays)?
            } else {
                let letter = |sender| Move::Mail(Letter { sender, words: words.clone(), fee: lamports });
                d.step_with(&agent, &before, AgentAct::Mail { words: words.clone(), fee: lamports }, letter, &who, -pays)?
            };
            println!("{done}");
        }
        AgentCmd::Keep { at, agent, key, once } => {
            let d = Desk::new(&at)?;
            let who = Holder::load(&key, &d.inst)?;
            loop {
                let all = d.agents().unwrap_or_else(|e| {
                    eprintln!("{e}");
                    vec![]
                });
                for v in all.iter().filter(|v| agent.as_ref().is_none_or(|a| v["address"] == **a)) {
                    match d.keep(v, &who) {
                        Ok(did) => did.iter().for_each(|x| println!("{x}")),
                        // Another keeper was first, or a batch went without it: the agent is as good for that.
                        Err(e) => eprintln!("{}: {e}", v["address"]),
                    }
                }
                if once {
                    break;
                }
                std::thread::sleep(Duration::from_secs(2));
            }
        }
        AgentCmd::Deliver { at, agent, rounds } => {
            let d = Desk::new(&at)?;
            let only = agent.map(|s| decode_hex_exact("agent address", &s).map(|k| key_of(&k))).transpose()?;
            let mut keeper = LetterKeeper::default();
            // Request the agent and proof rows without the shielded account's history.
            let path = format!("/state?leaves={0}&spent={0}&records={0}", u32::MAX);
            let mut last_error = None;
            for i in 0..rounds {
                if i > 0 {
                    std::thread::sleep(Duration::from_secs(2));
                }
                d.check_delivery_network()?;
                match keeper.round(only, || d.ask(&path, None), |action| d.submit(action)) {
                    Ok(Some(msg)) => println!("{msg}"),
                    Ok(None) => (),
                    Err(e) => {
                        eprintln!("{e}");
                        last_error = Some(e);
                    }
                }
            }
            if let Some(e) = last_error {
                return Err(e);
            }
        }
        AgentCmd::Collect { at, agent, place, key } => {
            let d = Desk::new(&at)?;
            let before = d.agent(&agent)?;
            let due = usize::try_from(place).ok().and_then(|i| before.dues.get(i)).ok_or("no payment at this place")?;
            let done = match (&due.way, key) {
                (Way::Here, Some(key)) => {
                    let gains = i64::try_from(due.lamports).map_err(|_| "an amount")?;
                    d.step_with(&agent, &before, AgentAct::Collect { place }, |_| Move::Collect { place }, &Holder::load(&key, &d.inst)?, gains)?
                }
                (Way::Here, None) => return Err("the payment is to an account here: its holder's --key is needed".into()),
                _ => d.step(&agent, AgentAct::Collect { place })?,
            };
            println!("{done}");
        }
        AgentCmd::Offers { at, agent, key, call } => {
            let d = Desk::new(&at)?;
            let (call, keeper) = (read_call(&call)?, wide(&Holder::load(&key, &d.inst)?.account));
            for (ask, due) in offers(&d.agent(&agent)?, &call) {
                let made_with = context(&wide(&key_of(&decode_hex_exact("agent", &agent)?)), &ask, &call.digest(), &keeper);
                println!("{}", json!({ "episode": ask.episode, "place": ask.place, "lamports": due.lamports, "last_slot": due.last, "context": hex::encode(made_with) }));
            }
        }
        AgentCmd::Fulfil { at, agent, key, call, receipt } => {
            let d = Desk::new(&at)?;
            let (call, who) = (read_call(&call)?, Holder::load(&key, &d.inst)?);
            let receipt = std::fs::read(&receipt).map_err(|e| format!("{}: {e}", receipt.display()))?;
            let v = d.agents()?.into_iter().find(|a| a["address"] == *agent).ok_or("no agent there")?;
            let (before, me, keeper) = (d.agent(&agent)?, wide(&key_of(&decode_hex_exact("agent", &agent)?)), wide(&who.account));
            let (_, made) = call.read(&receipt)?;
            let (ask, due) = offers(&before, &call).find(|(ask, _)| context(&me, ask, &call.digest(), &keeper) == made).ok_or("the agent offers this account nothing for this session")?;
            let gains = i64::try_from(due.lamports - num(&v, "least_fee")?.min(due.lamports)).map_err(|_| "an amount")?;
            let shown = call.with(&ask, &keeper, &receipt);
            let what = AgentAct::Fulfil { receipt_hex: hex::encode(&shown) };
            let done = d.step_with(&agent, &before, what, |keeper| Move::Fulfil { keeper, receipt: Receipt(shown.clone()) }, &who, gains)?;
            println!("{done}");
        }
        AgentCmd::Seed { dir, payer_key, lamports } => {
            println!("{}", json!({ "agent": crate::journey::seed_agent(&dir, &payer_key, lamports, Duration::from_secs(600))? }));
        }
        AgentCmd::Show { at } => println!("{}", serde_json::to_string_pretty(&Desk::new(&at)?.agents()?).expect("JSON")),
    }
    Ok(())
}

/// [`answers`], and for each asset of the terms a rule by which a letter is paid of it. With each payment goes a promise under each key of the terms.
fn answers_of(t: &Terms, odds: u64, times: u64) -> Mind {
    let Mind::Reflex(mut rules) = answers(odds, times) else { unreachable!("rules") };
    for (tag, c) in (2..).zip(&t.asset_caps) {
        rules.push(Rule { tag: Some(tag), odds, times, does: vec![Does::PayVec { to: Whom::Sender, deltas: vec![(c.asset, Amount::Word(1))] }] });
    }
    let soons: Vec<Does> = t.soon_vks.iter().map(|vk| promises(*vk, t.epoch_cap)).collect();
    rules.iter_mut().for_each(|r| r.does.extend(soons.iter().cloned()));
    Mind::Reflex(rules)
}

/// The brain in a directory: its key, and what a node takes.
fn read_brain(dir: &Path) -> Result<(Arc<Brain>, BrainWire), String> {
    let read = |name: &str| std::fs::read(dir.join(name)).map_err(|e| format!("{name}: {e}"));
    let (slbc, slrn) = (read("mind.slbc")?, read("mind.slrn")?);
    let b = if dir.join("verifier.desc").is_file() {
        let n = u32::try_from(slbc.len()).map_err(|_| "circuit too long")?;
        let first = [&panzk_zkvm::solana_squared::agent::brain::HIDING[..], &n.to_le_bytes(), &slbc, &read("verifier.desc")?].concat();
        load_parts(first, slrn)?
    } else { load_parts(slbc, slrn)? };
    let (first, second) = b.parts();
    let wire = BrainWire { slbc_hex: hex::encode(first), slrn_hex: hex::encode(second) };
    Ok((b, wire))
}

fn read_call(path: &Path) -> Result<Call, String> {
    let b = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    Call::from_bytes(&b).ok_or_else(|| "not a call".into())
}

/// The payments of an agent that wait for a receipt of `call`, with their numbers.
fn offers<'a>(a: &'a Agent, call: &Call) -> impl Iterator<Item = (Ask, &'a Due)> {
    let request = call.digest();
    a.dues.iter().filter(move |d| d.to == request).filter_map(|d| if let Way::Call(ask) = d.way { Some((ask, d)) } else { None })
}

/// The beacon and the shape of the proofs of agents' moves, as `/network` has them.
pub fn network_names(network: &Value) -> Result<(Beacon, Option<Root>), String> {
    let root = |v: &Value| decode_hex_exact::<32>("a digest", v.as_str().ok_or("not a digest")?).map(|b| key_of(&b));
    let b = &network["agentBeacon"];
    let roots = b["roots"].as_array().ok_or("the network names no beacon")?.iter().map(root).collect::<Result<_, _>>()?;
    let shape = Some(&network["agentShape"]).filter(|v| !v.is_null()).map(root).transpose()?;
    Ok((Beacon { depth: num(b, "depth")?, roots }, shape))
}

/// The address of an agent when it is made, on a network whose manifest has `agent_shape_hex` as `shape`.
pub fn home(terms: &Terms, mind: &Mind, number: u64, shape: Option<Root>) -> Root {
    let floor = short(&terms.floor_digest());
    home_of(&short(&agent_vk(terms, shape)), Some(&floor).filter(|_| shape.is_none()), &short(&Agent::new(mind.clone()).commitment()), number)
}
