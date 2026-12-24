// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared agent`: agents that nobody has the key of ([`panzk_zkvm::solana_squared::agent`]), by hand. `create` makes one, `mail` writes to it with a fee,
//! `keep` cuts off letters and makes episodes for the fees, for as long as it runs, `collect` has a payment leave, and `fulfil` answers a call that an agent
//! offers money for.
//!
//! Whoever runs `keep` has no part in what the agent does: its command line has no choice in it. What a node says of an agent is taken at its word here, as by the other
//! commands: these are the tools of whoever runs one. Accounts are under one-time keys, at the address that `journey` and the web app make them.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

use clap::Subcommand;
use panzk_zkvm::solana_squared::agent::brain::letter;
use panzk_zkvm::solana_squared::agent::call::{Call, context};
use panzk_zkvm::solana_squared::agent::{Act, Agent, Amount, Ask, Brain, Does, Due, Letter, Mind, Move, Receipt, Rule, Terms, Way, Whom};
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of};
use panzk_zkvm::solana_squared::step::{Keys, Moves, Root, home_of, narrow, short, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE, net};
use serde_json::{Value, json};

use crate::book::{AgentKept, DeskState, Env, PLAIN, address_of, unhex};
use crate::cli::fresh_secret;
use crate::config::{NetworkManifest, decode_hex_exact, load_secret_32};
use crate::wire::{AgentAct, AgentParty, BrainWire, MempoolAction};

/// An agent as wallets and keepers read it, where the next batch is the ledger's slot `slot`.
pub fn shown(k: &Root, a: &AgentKept, slot: u64) -> Value {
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
    // What anybody can do now to have it go on.
    let next = match &s.cut {
        Some(c) if matches!(s.mind, Mind::Vk(_)) && slot > c.slot + t.lapse => Some("pass"),
        // The block after the cut is there, and its draw is with the batch that is being made.
        Some(c) if c.slot + 2 <= slot => Some("crank"),
        None if s.waits(t, slot) => Some("cut"),
        _ => None,
    };
    json!({
        "address": hex::encode(address_of(k)), "terms_hex": hex::encode(t.to_bytes()), "agent_hex": hex::encode(s.to_bytes()), "mind": mind(&s.mind),
        "episodes": dec(s.episode), "memory": s.memory.iter().map(|w| dec(*w)).collect::<Vec<_>>(), "treasury": dec(s.treasury), "reserve": dec(t.reserve), "spent": dec(s.spent), "epoch_cap": dec(t.epoch_cap),
        "least_fee": dec(t.least), "epoch": dec(slot / t.epoch_slots), "epoch_slots": dec(t.epoch_slots), "spent_epoch": dec(s.epoch), "room": t.room, "words": t.words, "lapse": dec(t.lapse),
        "bounty": dec(t.bounty), "terms": hex::encode(t.digest()), "held": s.held().to_string(), "inbox": letters(&s.inbox), "dues": dues.collect::<Vec<_>>(), "next": next, "wake_at": s.wake_at.map(dec),
        "cut": s.cut.as_ref().map(|c| json!({ "slot": dec(c.slot), "letters": letters(&c.letters), "reward": dec(c.reward), "woke": c.woke })),
        "last": a.last.as_ref().map(|e| json!({
            "episode": dec(e.number), "letters": letters(&e.letters), "reward": dec(e.reward), "woke": e.woke, "proof_bytes": e.proof, "places": e.places, "seed": hex::encode(e.outcome.seed),
            "done": e.outcome.acts.iter().map(act).collect::<Vec<_>>(), "refused": e.outcome.refused.iter().map(act).collect::<Vec<_>>(),
        })),
        "next_mind": s.next.map(|(d, from)| json!({ "mind": hex::encode(d), "from_slot": dec(from) })),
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
        Act::Tool { .. } => ("tool", None, 0),
    };
    json!({ "is": is, "to": to.map(|k| hex::encode(&k[..32])), "lamports": n.to_string() })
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
        Does::Tool { intent } => format!("make call {intent} of its tool plan"),
        Does::Ask { request, lamports } => format!("offer {} for the answer to call {}", amount(lamports), hex::encode(&request[..8])),
    }
}

/// The thoughts that this producer proved, by agent and episode. There is one for each, so whoever asks for it next has the same.
#[derive(Default)]
pub struct Thoughts(BTreeMap<(Root, u64), String>);

impl Thoughts {
    /// Thoughts that are kept: more than are asked for in the time of one batch.
    const KEPT: usize = 64;

    /// Show what the agent's brain thinks in a [`AgentAct::Crank`] that does not. Every brain that the ledger knows is here.
    pub fn add(&mut self, env: &Env, head: &DeskState, a: &mut MempoolAction) -> Result<(), String> {
        let MempoolAction::AgentMove { address_hex, what: AgentAct::Crank { shown_hex: shown @ None }, .. } = a else { return Ok(()) };
        let key = key_of(&decode_hex_exact("address_hex", address_hex)?);
        let Some(k) = head.agents.get(&key).filter(|k| matches!(k.agent.mind, Mind::Vk(_))) else { return Ok(()) };
        let at = (key, k.agent.episode);
        if !self.0.contains_key(&at) {
            let c = k.agent.cut.as_ref().ok_or("no episode is under way")?;
            let mut host = env.world.agents.clone();
            host.brains.extend(head.brains.iter().map(|(k, b)| (*k, b.clone())));
            // The last block's draw is in the state from the next batch on.
            if let Some(d) = k.draw.or_else(|| env.draw_after(head).filter(|_| c.slot + 1 == head.ledger.slot)) {
                host.draws.insert(c.slot + 1, wide(&d));
            }
            let made = k.agent.prove(&k.terms, &wide(&key), head.ledger.slot + 1, &host)?.ok_or("a mind without a proof")?;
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
        /// A brain of your own: a directory with `mind.slbc` and `mind.slrn`.
        #[arg(long)]
        brain: Option<PathBuf>,
        /// Slots in which an episode can be proved and a payment collected.
        #[arg(long, default_value_t = 720_000)]
        lapse: u64,
        /// Agents that are the same are told apart by it.
        #[arg(long, default_value_t = 0)]
        number: u64,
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
    /// Run agents for their fees: cut off the letters that wait, and make the episodes.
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
    /// What an agent offers for a call, and the context that the notarized session of it has to be made with for the account under `--key` to be paid.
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
    /// Be paid for the answer to a call that an agent offers money for. The call and its notarized receipt are in files.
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

fn keys(path: &Path) -> Result<Keys, String> {
    Ok(Keys::new(load_secret_32(path)?))
}

/// The account under a holder's keys.
fn home_under(keys: &Keys) -> Root {
    home_of(&keys.vk(), None, &PLAIN, 0)
}

/// The other account's word for `action` of the agent at `me`, which is as it is `before`: its holder signs the transaction of the move, and that has all of it.
pub fn word(
    inst: &Root, me: &Root, before: &Agent, action: &Move, number: u64, account: &Root, moves: i64, (commitment, nonce, slot): (Root, u64, u64), vk: Root,
) -> Result<Root, String> {
    let tx = action.asks(&wide(me), before, number)?.tx();
    let leg = Claim::Leg { tx, key: *account, commitment, moves: Moves::lamports(moves), before: commitment, vk, nonce, slot };
    leg.digest(inst).ok_or_else(|| "a leg".into())
}

impl Desk {
    fn new(at: &At) -> Result<Self, String> {
        let m = NetworkManifest::load(&at.network)?;
        let node = at.node.as_ref().unwrap_or(&m.light_client_url).trim_end_matches('/').to_string();
        Ok(Desk { inst: m.step_chain()?.instance(), node })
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

    fn agents(&self) -> Result<Vec<Value>, String> {
        Ok(self.ask("/agents", None)?.as_array().cloned().unwrap_or_default())
    }

    fn agent(&self, address: &str) -> Result<Agent, String> {
        let v = self.agents()?.into_iter().find(|a| a["address"] == address).ok_or("no agent there")?;
        Agent::from_bytes(&unhex("an agent", text(&v, "agent_hex")?)?).ok_or_else(|| "not an agent".into())
    }

    fn step(&self, agent: &str, what: AgentAct) -> Result<Value, String> {
        self.submit(&MempoolAction::AgentMove { address_hex: agent.into(), what, number: number()?, with: None })
    }

    /// A move with the account under `keys`, which gains `lamports` by it.
    fn step_with(&self, agent: &str, before: &Agent, what: AgentAct, of: impl Fn([u8; 50]) -> Move, keys: &Keys, lamports: i64) -> Result<Value, String> {
        let me = key_of(&decode_hex_exact("an agent's address", agent)?);
        let account = home_under(keys);
        let v = self.ask(&format!("/light/account/{}", hex::encode(address_of(&account))), None)?;
        let bytes = unhex("an account", text(&v, "account_hex").map_err(|_| "no account under this key")?)?;
        let a = Account::read(&mut &bytes[..]).ok_or("not an account")?;
        let k = a.as_vk().ok_or("not an account of a key")?;
        let (commitment, slot, number) = (narrow(&k.commitment).ok_or("a commitment")?, num(&self.ask("/next", None)?, "slot")?, number()?);
        if lamports < 0 && net(&a.holds(), NATIVE) < i128::from(lamports.unsigned_abs()) {
            return Err("more than the account has".into());
        }
        let signed = word(&self.inst, &me, before, &of(wide(&account)), number, &account, lamports, (commitment, k.nonce, slot), keys.vk())?;
        let auth_hex = hex::encode(keys.sign(k.nonce, &signed).ok_or("no one-time key is left")?.to_bytes());
        let with = Some(AgentParty { account, new_commitment: commitment, auth_hex, signer_pubkey_hex: None });
        let done = self.submit(&MempoolAction::AgentMove { address_hex: agent.into(), what, number, with })?;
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
    fn keep(&self, v: &Value, keys: &Keys) -> Result<Option<String>, String> {
        let address = text(v, "address")?;
        match v["next"].as_str() {
            Some("cut") => {
                self.step(address, AgentAct::Cut)?;
                Ok(Some(format!("{address}: {} letters are cut off", v["inbox"].as_array().map_or(0, Vec::len))))
            }
            Some("pass") => {
                self.step(address, AgentAct::Pass)?;
                Ok(Some(format!("{address}: nobody proved episode {} in time", num(v, "episodes")? + 1)))
            }
            Some("crank") => {
                let (before, reward) = (self.agent(address)?, num(&v["cut"], "reward")?);
                let gains = i64::try_from(reward).map_err(|_| "an amount")?;
                self.step_with(address, &before, AgentAct::Crank { shown_hex: None }, |keeper| Move::Crank { keeper, shown: None }, keys, gains)?;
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
        AgentCmd::Create { at, least_fee, reserve, epoch_cap, epoch_slots, odds, times, reads, brain, lapse, number } => {
            let terms = Terms { least: least_fee, reserve, epoch_cap, epoch_slots, bounty: least_fee, room: 8, words: 16, lapse, delay: epoch_slots };
            if !terms.fits() {
                return Err("terms that no node takes".into());
            }
            let read = |dir: &Path, name: &str| std::fs::read(dir.join(name)).map_err(|e| format!("{name}: {e}"));
            let own = brain.map(|d| Ok::<_, String>((read(&d, "mind.slbc")?, read(&d, "mind.slrn")?))).transpose()?;
            let (mind, brain) = match own {
                Some((slbc, slrn)) => {
                    let wire = BrainWire { slbc_hex: hex::encode(&slbc), slrn_hex: hex::encode(&slrn) };
                    (Mind::Vk(Brain::load(slbc, slrn)?.digest()), Some(wire))
                }
                None if reads => (Mind::Vk(Brain::letters().digest()), None),
                None => (answers(odds, times), None),
            };
            let made = MempoolAction::AgentCreate { terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(mind.to_bytes()), number, brain };
            Desk::new(&at)?.submit(&made)?;
            println!("{}", json!({ "agent": hex::encode(address_of(&home(&terms, &mind, number))) }));
        }
        AgentCmd::Mail { at, agent, key, lamports, asks, text, words } => {
            let words = asks.zip(text).map_or(words, |(n, t)| letter(n, &t));
            let (d, keys) = (Desk::new(&at)?, keys(&key)?);
            let (before, pays) = (d.agent(&agent)?, i64::try_from(lamports).map_err(|_| "an amount")?);
            let done = if words.is_empty() {
                d.step_with(&agent, &before, AgentAct::Fund { lamports }, |from| Move::Fund { from, lamports }, &keys, -pays)?
            } else {
                let letter = |sender| Move::Mail(Letter { sender, words: words.clone(), fee: lamports });
                d.step_with(&agent, &before, AgentAct::Mail { words: words.clone(), fee: lamports }, letter, &keys, -pays)?
            };
            println!("{done}");
        }
        AgentCmd::Keep { at, agent, key, once } => {
            let (d, keys) = (Desk::new(&at)?, keys(&key)?);
            loop {
                let all = d.agents().unwrap_or_else(|e| {
                    eprintln!("{e}");
                    vec![]
                });
                for v in all.iter().filter(|v| agent.as_ref().is_none_or(|a| v["address"] == **a)) {
                    match d.keep(v, &keys) {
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
        AgentCmd::Collect { at, agent, place, key } => {
            let d = Desk::new(&at)?;
            let before = d.agent(&agent)?;
            let due = usize::try_from(place).ok().and_then(|i| before.dues.get(i)).ok_or("no payment at this place")?;
            let done = match (&due.way, key) {
                (Way::Here, Some(key)) => {
                    let gains = i64::try_from(due.lamports).map_err(|_| "an amount")?;
                    d.step_with(&agent, &before, AgentAct::Collect { place }, |_| Move::Collect { place }, &keys(&key)?, gains)?
                }
                (Way::Here, None) => return Err("the payment is to an account here: its holder's --key is needed".into()),
                _ => d.step(&agent, AgentAct::Collect { place })?,
            };
            println!("{done}");
        }
        AgentCmd::Offers { at, agent, key, call } => {
            let (d, call, keeper) = (Desk::new(&at)?, read_call(&call)?, wide(&home_under(&keys(&key)?)));
            for (ask, due) in offers(&d.agent(&agent)?, &call) {
                let made_with = context(&wide(&key_of(&decode_hex_exact("agent", &agent)?)), &ask, &call.digest(), &keeper);
                println!("{}", json!({ "episode": ask.episode, "place": ask.place, "lamports": due.lamports, "last_slot": due.last, "context": hex::encode(made_with) }));
            }
        }
        AgentCmd::Fulfil { at, agent, key, call, receipt } => {
            let (d, call, keys) = (Desk::new(&at)?, read_call(&call)?, keys(&key)?);
            let receipt = std::fs::read(&receipt).map_err(|e| format!("{}: {e}", receipt.display()))?;
            let v = d.agents()?.into_iter().find(|a| a["address"] == *agent).ok_or("no agent there")?;
            let (before, me, keeper) = (d.agent(&agent)?, wide(&key_of(&decode_hex_exact("agent", &agent)?)), wide(&home_under(&keys)));
            let (_, made) = call.read(&receipt)?;
            let (ask, due) = offers(&before, &call).find(|(ask, _)| context(&me, ask, &call.digest(), &keeper) == made).ok_or("the agent offers this account nothing for this session")?;
            let gains = i64::try_from(due.lamports - num(&v, "least_fee")?.min(due.lamports)).map_err(|_| "an amount")?;
            let shown = call.with(&ask, &keeper, &receipt);
            let what = AgentAct::Fulfil { receipt_hex: hex::encode(&shown) };
            let done = d.step_with(&agent, &before, what, |keeper| Move::Fulfil { keeper, receipt: Receipt(shown.clone()) }, &keys, gains)?;
            println!("{done}");
        }
        AgentCmd::Seed { dir, payer_key, lamports } => {
            println!("{}", json!({ "agent": crate::journey::seed_agent(&dir, &payer_key, lamports, Duration::from_secs(600))? }));
        }
        AgentCmd::Show { at } => println!("{}", serde_json::to_string_pretty(&Desk::new(&at)?.agents()?).expect("JSON")),
    }
    Ok(())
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

/// The address of an agent when it is made.
pub fn home(terms: &Terms, mind: &Mind, number: u64) -> Root {
    home_of(&short(&terms.digest()), Some(&short(&terms.floor_digest())), &short(&Agent::new(mind.clone()).commitment()), number)
}
