// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared agent`: agents that nobody has the key of ([`panzk_zkvm::solana_squared::agent`]), by hand. `create` makes one, `mail` writes to it with a fee,
//! `keep` cuts off letters and makes episodes for the fees, for as long as it runs, and `collect` has a payment leave.
//!
//! Whoever runs `keep` has no part in what the agent does: its command line has no choice in it. What a node says of an agent is taken at its word here, as by the other
//! commands: these are the tools of whoever runs one. Accounts are under one-time keys, at the address that `journey` and the web app make them.

use std::path::{Path, PathBuf};
use std::time::Duration;

use clap::Subcommand;
use panzk_zkvm::solana_squared::agent::{Agent, Amount, Does, Letter, Mind, Move, Rule, Terms, Way, Whom};
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of};
use panzk_zkvm::solana_squared::step::{Keys, Moves, Root, home_of, narrow, short, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE, net};
use serde_json::{Value, json};

use crate::book::{AgentKept, PLAIN, address_of, unhex};
use crate::cli::fresh_secret;
use crate::config::{NetworkManifest, decode_hex_exact, load_secret_32};
use crate::wire::{AgentAct, AgentParty, MempoolAction};

/// An agent as wallets and keepers read it, where the next batch is the ledger's slot `slot`.
pub fn shown(k: &Root, a: &AgentKept, slot: u64) -> Value {
    let (t, s, dec) = (&a.terms, &a.agent, |n: u64| Value::String(n.to_string()));
    let at = |k: &[u8; 50]| hex::encode(&k[..32]);
    let letters = |l: &[Letter]| l.iter().map(|l| json!({ "from": at(&l.sender), "words": l.words, "fee": dec(l.fee) })).collect::<Vec<_>>();
    let dues = s.dues.iter().map(|d| {
        let (way, words) = match &d.way {
            Way::Here => ("here", None),
            Way::Above => ("above", None),
            Way::Letter(w) => ("letter", Some(w)),
        };
        json!({ "to": at(&d.to), "lamports": dec(d.lamports), "way": way, "words": words, "last_slot": dec(d.last) })
    });
    // What anybody can do now to have it go on.
    let next = match &s.cut {
        Some(c) if c.slot + 2 <= slot && a.draw.is_some() => Some("crank"),
        None if s.waits(t, slot) => Some("cut"),
        _ => None,
    };
    json!({
        "address": hex::encode(address_of(k)), "terms_hex": hex::encode(t.to_bytes()), "agent_hex": hex::encode(s.to_bytes()), "mind": hex::encode(s.mind.digest()),
        "episodes": dec(s.episode), "memory": s.memory, "treasury": dec(s.treasury), "reserve": dec(t.reserve), "spent": dec(s.spent), "epoch_cap": dec(t.epoch_cap),
        "least_fee": dec(t.least), "inbox": letters(&s.inbox), "dues": dues.collect::<Vec<_>>(), "next": next, "wake_at": s.wake_at.map(dec),
        "cut": s.cut.as_ref().map(|c| json!({ "slot": dec(c.slot), "letters": letters(&c.letters), "reward": dec(c.reward), "woke": c.woke })),
        "next_mind": s.next.map(|(d, from)| json!({ "mind": hex::encode(d), "from_slot": dec(from) })),
    })
}

#[derive(Debug, Subcommand)]
pub enum AgentCmd {
    /// Make an agent that answers letters: one that begins with the word 1 is paid what its second word says, up to `most` lamports of `times` in all, by `odds` chances of 256, and
    /// is told so otherwise.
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
        Ok(self.ask("/state", None)?["agents"].as_array().cloned().unwrap_or_default())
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
        let account = home_of(&keys.vk(), None, &PLAIN, 0);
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
        self.submit(&MempoolAction::AgentMove { address_hex: agent.into(), what, number, with })
    }

    /// Do for the agent `v` what can be done now.
    fn keep(&self, v: &Value, keys: &Keys) -> Result<Option<String>, String> {
        let address = text(v, "address")?;
        match v["next"].as_str() {
            Some("cut") => {
                self.step(address, AgentAct::Cut)?;
                Ok(Some(format!("{address}: {} letters are cut off", v["inbox"].as_array().map_or(0, Vec::len))))
            }
            Some("crank") => {
                let (before, reward) = (self.agent(address)?, num(&v["cut"], "reward")?);
                let gains = i64::try_from(reward).map_err(|_| "an amount")?;
                self.step_with(address, &before, AgentAct::Crank, |keeper| Move::Crank { keeper }, keys, gains)?;
                Ok(Some(format!("{address}: episode {} is made, for {reward} lamports", num(v, "episodes")? + 1)))
            }
            _ => Ok(None),
        }
    }
}

/// The mind that [`AgentCmd::Create`] gives an agent.
pub fn answers(odds: u64, times: u64) -> Mind {
    let rule = |odds, times, does| Rule { tag: Some(1), odds, times, does: vec![does] };
    Mind(vec![
        rule(odds, times, Does::Pay { to: Whom::Sender, lamports: Amount::Word(1) }),
        // A lamport beside what the letter asked is the answer to one that lost.
        rule(256, u64::MAX, Does::Pay { to: Whom::Sender, lamports: Amount::Lit(1) }),
    ])
}

pub fn run(cmd: AgentCmd) -> Result<(), String> {
    match cmd {
        AgentCmd::Create { at, least_fee, reserve, epoch_cap, epoch_slots, odds, times, number } => {
            let terms = Terms { least: least_fee, reserve, epoch_cap, epoch_slots, bounty: least_fee, room: 48, words: 16, lapse: 100 * epoch_slots, delay: epoch_slots };
            if !terms.fits() {
                return Err("terms that no node takes".into());
            }
            let mind = answers(odds, times);
            let made = MempoolAction::AgentCreate { terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(mind.to_bytes()), number };
            Desk::new(&at)?.submit(&made)?;
            println!("{}", json!({ "agent": hex::encode(address_of(&home(&terms, &mind, number))) }));
        }
        AgentCmd::Mail { at, agent, key, lamports, words } => {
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
        AgentCmd::Show { at } => println!("{}", serde_json::to_string_pretty(&Desk::new(&at)?.agents()?).expect("JSON")),
    }
    Ok(())
}

/// The address of an agent when it is made.
pub fn home(terms: &Terms, mind: &Mind, number: u64) -> Root {
    home_of(&short(&terms.digest()), Some(&short(&terms.floor_digest())), &short(&Agent::new(mind.clone()).commitment()), number)
}
