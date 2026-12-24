// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared journey`: what a user does, done on a network that runs, with what a user has: a key with lamports on L1, and the address that the network shows strangers. It asks nobody inside,
//! so it fails where a visitor would, and other people may use the network meanwhile. Two accounts are opened, one is paid from L1, pays the other, and that one takes
//! lamports out to L1. After each step the account is asked of the light client and checked against the committee's certificate, and at the end L1's own
//! numbers are.

use std::path::Path;
use std::time::{Duration, Instant};

use dsig_solana_wire::bridge_vault::Header;
use panzk_zkvm::solana_squared::evidence::Exit;
use dsig_solana_wire::ledger_run::Crossing;
use ed25519_dalek::SigningKey;
use panzk_zkvm::solana_squared::agent::{Agent, Brain, Mind, Move, Terms};
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of};
use panzk_zkvm::solana_squared::step::settle::{LightProof, Opening, light_verify};
use panzk_zkvm::solana_squared::step::{Moves, Root, narrow, tx_of, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE, net};
use serde_json::{Value, json};
use solana_address::Address as Pubkey;

use crate::book::{PLAIN as COMMITMENT, address_of, flows_of};
use crate::cli::fresh_secret;
use crate::config::{NetworkManifest, load_secret_32, write_secret_0600};
use crate::holder::Holder;
use crate::l1::{L1Action, L1Adapter as _, SolanaRpcL1Client};
use crate::wire::{AgentAct, AgentParty, BinReader, MempoolAction, decode_availability, read_op_cert};

/// Lamports paid in, paid on, and taken out.
const IN: u64 = 20_000_000;
const ON: u64 = 5_000_000;
const OUT: u64 = 3_000_000;

struct Journey {
    m: NetworkManifest,
    l1: SolanaRpcL1Client,
    patience: Duration,
    begun: Instant,
}

fn num(v: &Value) -> Result<u64, String> {
    v.as_u64().or_else(|| v.as_str()?.parse().ok()).ok_or_else(|| format!("not a number: {v}"))
}

fn unhex(v: &Value) -> Result<Vec<u8>, String> {
    hex::decode(v.as_str().ok_or("not a text")?).map_err(|e| e.to_string())
}

/// A user: an address of L1, and an account here under one-time keys, at the address those make. Those a vault of any kind takes, and an Ed25519 key only one that takes its committee's word.
struct User {
    address: [u8; 32],
    keys: Holder,
}

impl User {
    fn account(&self) -> Root {
        self.keys.account
    }
}

impl Journey {
    fn open(manifest: &Path, payer_key: &Path, patience: Duration) -> Result<Self, String> {
        let m = NetworkManifest::load(manifest)?;
        let l1 = SolanaRpcL1Client::from_manifest(&m, Some(payer_key), None)?;
        Ok(Journey { m, l1, patience, begun: Instant::now() })
    }

    /// The user whose key is kept in `dir` under `name`, with an account.
    fn user(&self, dir: &Path, name: &str) -> Result<User, String> {
        let path = dir.join("keys").join(format!("user-{name}.key"));
        if !path.exists() {
            write_secret_0600(&path, &fresh_secret()?)?;
        }
        let seed = load_secret_32(&path)?;
        let k = User { address: SigningKey::from_bytes(&seed).verifying_key().to_bytes(), keys: Holder::load(&path, &self.m.step_chain()?.instance())? };
        let make = MempoolAction::CreateAccount { vk: k.keys.first, commitment: COMMITMENT, number: 0, signer_pubkey_hex: None };
        if self.made(&make, || Ok(self.shown(&k)?.is_some()))? {
            k.keys.opened()?;
            self.say(format_args!("{name} has an account"));
        }
        Ok(k)
    }

    /// Have what `make` makes, unless it is `there`: whether it had to be made. An answer can be lost though the network took the action, and then asking again is refused; so it is
    /// looked for each time.
    fn made(&self, make: &MempoolAction, there: impl Fn() -> Result<bool, String>) -> Result<bool, String> {
        let body = serde_json::to_value(make).map_err(|e| e.to_string())?;
        let mut asked = false;
        self.until("it to be made", || {
            self.certified()?;
            if there()? {
                return Ok(Some(asked));
            }
            asked = true;
            self.ask("/submit", Some(&body)).map(|_| None)
        })
    }

    /// Pay `lamports` into the vault for `k`, and wait until they are here.
    fn pay_in(&self, k: &User, lamports: u64) -> Result<u64, String> {
        self.certified()?;
        let had = self.holds(k)?;
        let units = self.l1.deposit(lamports, &wide(&k.account()), None)?;
        self.until("the deposit to be taken in", || Ok((self.holds(k)? == had + lamports).then_some(())))?;
        Ok(units)
    }

    fn ask(&self, path: &str, body: Option<&Value>) -> Result<Value, String> {
        let url = format!("{}{path}", self.m.light_client_url.trim_end_matches('/'));
        let r = ureq::request(if body.is_some() { "POST" } else { "GET" }, &url).timeout(Duration::from_secs(60));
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

    fn until<T>(&self, what: &str, mut f: impl FnMut() -> Result<Option<T>, String>) -> Result<T, String> {
        let begun = Instant::now();
        let mut last = String::new();
        loop {
            match f() {
                Ok(Some(x)) => return Ok(x),
                Ok(None) => {}
                Err(e) if e == last => {}
                Err(e) => {
                    self.say(format_args!("{what}: {e}"));
                    last = e;
                }
            }
            if begun.elapsed() > self.patience {
                return Err(format!("{what}: not in {:?}. {last}", self.patience));
            }
            std::thread::sleep(Duration::from_secs(1));
        }
    }

    fn say(&self, what: std::fmt::Arguments<'_>) {
        println!("{:>5}s {what}", self.begun.elapsed().as_secs());
    }

    /// Wait until the gateway has every batch there is: the number of the next, and its slot.
    fn certified(&self) -> Result<(u64, u64), String> {
        self.until("the batches to be certified", || {
            let s = self.ask("/next", None)?;
            let seen = num(&self.ask("/state", None)?["batches"])?;
            let next = num(&s["seq"])?;
            Ok((seen == next).then_some((next, num(&s["slot"])?)))
        })
    }

    /// Submit what `make` makes for the slot of the next batch, again if the batch went without it: the number of its batch.
    fn act(&self, make: impl Fn(u64) -> Result<MempoolAction, String>) -> Result<u64, String> {
        self.until("the action to be taken", || {
            let (_, slot) = self.certified()?;
            let body = serde_json::to_value(make(slot)?).map_err(|e| e.to_string())?;
            Ok(Some(num(&self.ask("/submit", Some(&body))?["seq"])?))
        })
    }

    /// A batch as it is served to everybody.
    fn served(&self, seq: u64) -> Result<(Header, LightProofParts, Vec<u8>), String> {
        let v = self.until("the batch to be served", || self.ask(&format!("/light/batch/{seq}"), None).map(Some))?;
        let header = Header::from_bytes(&unhex(&v["header_hex"])?.try_into().map_err(|_| "not a header")?);
        let cert = read_op_cert(&mut BinReader::new(&unhex(&v["cert_hex"])?)).ok_or("not a certificate")?;
        let availability = decode_availability(&unhex(&v["availability_hex"])?).ok_or("not a sample")?;
        Ok((header, (cert, availability), unhex(&v["data_hex"])?))
    }

    /// The account of `k` by the light client, checked under the manifest's committee; `None` when there is none.
    fn shown(&self, k: &User) -> Result<Option<(Account, u64)>, String> {
        let (handoff, key) = (self.m.handoff()?, k.account());
        let v = match self.ask(&format!("/light/account/{}", hex::encode(address_of(&key))), None) {
            // The light client says so when nothing is at the address.
            Ok(Value::Null) => return Ok(None),
            Ok(v) => v,
            Err(e) if e.contains("no certified batch yet") => return Ok(None),
            Err(e) => return Err(e),
        };
        let bytes = unhex(&v["account_hex"])?;
        let mut rest = &bytes[..];
        let account = Account::read(&mut rest).filter(|_| rest.is_empty()).ok_or("not an account")?;
        let (header, (cert, availability), _) = self.served(num(&v["seq"])?)?;
        let opening = Opening::from_bytes(&unhex(&v["opening_hex"])?).ok_or("not an opening")?;
        let walk = crate::terms::read_steps(&unhex(&v["walk_hex"])?).ok_or("not hand-overs")?;
        light_verify(&handoff, &LightProof { walk, header, cert, availability, opening }, &key, &account).map_err(|e| format!("the light proof: {e:?}"))?;
        let lamports = net(&account.holds(), NATIVE) as u64;
        Ok(Some((account, lamports)))
    }

    fn holds(&self, k: &User) -> Result<u64, String> {
        Ok(self.shown(k)?.map_or(0, |a| a.1))
    }

    /// `from` pays `to` here, whose key signs too, or its own address on L1.
    fn pays(&self, salt: Root, from: &User, to: Option<&User>, lamports: u64, slot: u64) -> Result<MempoolAction, String> {
        let above = from.address;
        let exits: Vec<Crossing> = if to.is_none() { vec![Crossing::value(key_of(&above), lamports)] } else { vec![] };
        let tx = tx_of(&salt, &exits, std::iter::once(from.account()).chain(to.map(User::account)));
        let (inst, n) = (self.m.step_chain()?.instance(), lamports as i64);
        let mut turns = vec![];
        let mut sign = |k: &User, n: i64| -> Result<String, String> {
            let (account, _) = self.shown(k)?.ok_or("no account")?;
            let a = account.as_vk().ok_or("not an account of a key")?;
            let before = narrow(&a.commitment).ok_or("a commitment")?;
            let turn = k.keys.turn(a, 0)?;
            let leg = Claim::Leg { tx, key: k.account(), commitment: COMMITMENT, moves: Moves::lamports(n), before, vk: turn.vk(), nonce: turn.nonce, slot };
            let auth = turn.sign(&leg.digest(&inst).ok_or("a leg")?)?;
            turns.push(turn);
            Ok(auth)
        };
        let mut auth = vec![sign(from, -n)?];
        if let Some(t) = to {
            auth.push(sign(t, n)?);
        }
        let pays = MempoolAction::TransferOrExit {
            salt,
            from: from.account(),
            from_new_commitment: COMMITMENT,
            to: to.map(User::account),
            to_new_commitment: to.map(|_| COMMITMENT),
            to_new_vk: None,
            exit_recipient_hex: to.is_none().then(|| hex::encode(above)),
            lamports,
            asset: NATIVE,
            token_amount: 0,
            fee: 0,
            auth_hex: auth.join(","),
            signer_pubkey_hex: None,
        };
        Ok(turns.into_iter().fold(pays, |a, t| t.then(a)))
    }
}

type LightProofParts = (panzk_zkvm::solana_squared::operator::Certificate, panzk_zkvm::solana_squared::batch::Availability);

fn is(what: &str, got: u64, want: u64) -> Result<(), String> {
    if got == want { Ok(()) } else { Err(format!("{what}: {got}, and it should be {want}")) }
}

/// Take it on the network of `manifest`. The two users' keys are kept in `dir`, so that nothing they hold is lost.
pub fn journey(manifest: &Path, dir: &Path, payer_key: &Path, patience: Duration) -> Result<(), String> {
    let j = Journey::open(manifest, payer_key, patience)?;
    let (alice, bob) = (j.user(dir, "alice")?, j.user(dir, "bob")?);
    let salt = |n: u64| Ok::<Root, String>([n, u64::from_le_bytes(fresh_secret()?[..8].try_into().expect("8 bytes")), 0, 0]);

    j.certified()?;
    let (a, b) = (j.holds(&alice)?, j.holds(&bob)?);

    let units = j.pay_in(&alice, IN)?;
    j.say(format_args!("{IN} lamports are paid into the vault for alice, for {units} units, and she has them"));

    let s = salt(1)?;
    let seq = j.act(|slot| j.pays(s, &alice, Some(&bob), ON, slot))?;
    j.certified()?;
    is("alice", j.holds(&alice)?, a + IN - ON)?;
    is("bob", j.holds(&bob)?, b + ON)?;
    j.say(format_args!("alice paid bob {ON}, in batch {seq}"));

    let to = bob.address;
    let was = j.l1.balance(&to)?;
    let s = salt(2)?;
    let last = j.act(|slot| j.pays(s, &bob, None, OUT, slot))?;
    j.certified()?;
    is("bob", j.holds(&bob)?, b + ON - OUT)?;
    j.say(format_args!("bob takes {OUT} out to L1, in batch {last}"));

    j.until("L1 to settle the batch", || Ok((j.l1.observe_vault()?.seq > last).then_some(())))?;
    let paid = |n: u64| -> Result<_, String> {
        let (header, _, data) = j.served(n)?;
        Ok((header, flows_of(&data).ok_or("published data that is no batch's")?.1))
    };
    let is_his = |e: &Exit| e.recipient == to && e.amount == OUT;
    if !paid(last)?.1.iter().any(is_his) {
        return Err("the batch pays bob nothing".into());
    }
    j.say(format_args!("L1 settled batch {last}"));
    // Anybody may have L1 pay an exit, and on many networks the faucet does it for everybody.
    j.until("L1 to pay bob", || {
        let Some(all) = j.l1.settled_with(last, paid)? else { return Ok(Some(())) };
        let index = all.own.clone().find(|i| is_his(&all.exits[*i])).ok_or("the settlement pays bob nothing")?;
        if !j.l1.unclaimed(all.first, all.exits.len())?.contains(&index) {
            return Ok(Some(()));
        }
        j.l1.execute_action(&L1Action::ClaimExit { first: all.first, exits: all.exits, index }).map(|_| None)
    })?;
    let now = j.l1.balance(&to)?;
    if now < was + OUT {
        return Err(format!("L1 paid bob {} lamports of {OUT}", now.saturating_sub(was)));
    }
    j.say(format_args!("L1 paid bob at {}", Pubkey::new_from_array(to)));

    let end = j.l1.observe_vault()?;
    println!("{}", json!({ "batches_settled": end.seq, "vault": Pubkey::new_from_array(j.m.vault_address()?).to_string(), "vault_lamports": end.vault_lamports, "seconds": j.begun.elapsed().as_secs() }));
    Ok(())
}

/// Give the network an agent that nobody has the key of, with lamports of its own: its address. Somebody has to pay them in, and that is a user who is made for it. The agent's mind is
/// the network that reads letters.
pub fn seed_agent(dir: &Path, payer_key: &Path, lamports: u64, patience: Duration) -> Result<String, String> {
    let j = Journey::open(&dir.join("network.toml"), payer_key, patience)?;
    let patron = j.user(dir, "patron")?;
    let terms = Terms { least: 5_000, reserve: lamports / 2, epoch_cap: lamports / 20, epoch_slots: 1_800, bounty: 5_000, room: 8, words: 16, lapse: 3_600, delay: 1_800 };
    let mind = Mind::Vk(Brain::letters().digest());
    let key = crate::agent::home(&terms, &mind, 0);
    let made = MempoolAction::AgentCreate { terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(mind.to_bytes()), number: 0, brain: None };
    let address = hex::encode(address_of(&key));
    j.made(&made, || Ok(j.ask("/agents", None)?.as_array().is_some_and(|l| l.iter().any(|a| a["address"] == address))))?;
    j.pay_in(&patron, lamports)?;
    let (from, agent) = (wide(&patron.account()), Agent::new(mind));
    let number = u64::from_le_bytes(fresh_secret()?[..8].try_into().expect("8 bytes"));
    let seq = j.act(|slot| {
        let (account, _) = j.shown(&patron)?.ok_or("no account")?;
        let a = account.as_vk().ok_or("not an account of a key")?;
        let inst = j.m.step_chain()?.instance();
        let turn = patron.keys.turn(a, 0)?;
        let at = (narrow(&a.commitment).ok_or("a commitment")?, turn.nonce, slot);
        let m = crate::agent::word(&inst, &key, &agent, &Move::Fund { from, lamports }, number, &patron.account(), -(lamports as i64), at, turn.vk())?;
        let auth_hex = turn.sign(&m)?;
        let with = Some(AgentParty { account: patron.account(), new_commitment: COMMITMENT, auth_hex, signer_pubkey_hex: None });
        Ok(turn.then(MempoolAction::AgentMove { address_hex: hex::encode(address_of(&key)), what: AgentAct::Fund { lamports }, number, with }))
    })?;
    j.certified()?;
    j.say(format_args!("the agent {} has {lamports} lamports, in batch {seq}, and nobody has a key of it", Pubkey::new_from_array(address_of(&key))));
    Ok(address)
}
