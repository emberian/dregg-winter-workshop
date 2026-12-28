// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared bounty`: contracts that pay whoever makes their circuit cheaper ([`panzk_zkvm::solana_squared::bounty`]), by hand. `offers` makes the
//! certificates; the other commands make a contract with them on a network that runs, pay into it, improve it, and release its principal.
//!
//! What a node says of an account is taken at its word here: these are the tools of whoever runs one. Accounts are under one-time keys, at the address that
//! `journey` and the web app make them.

use std::path::{Path, PathBuf};
use std::time::Duration;

use clap::Subcommand;
use dsig_solana_wire::ledger_run::Crossing;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::ratchet_floor::Measure;
use panzk_zkvm::solana_squared::bounty::{Contract, Offers, Ratchets, Terms, circuit_name, obligations};
use panzk_zkvm::solana_squared::evidence::VkDesc;
use panzk_zkvm::solana_squared::self_upgrade::interface;
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of, vk_of};
use panzk_zkvm::solana_squared::step::{Moves, Root, home_of, narrow, short, tx_of, wide};
use panzk_zkvm::solana_squared::vault::FloorSpec;
use panzk_zkvm::solana_squared::{Account, VkAccount};
use panzk_zkvm::vk_refine::{CircuitDesc, Gate, VkError, Wire};
use serde_json::{Value, json};

use crate::book::{PLAIN, address_of, unhex};
use crate::cli::fresh_secret;
use crate::config::{NetworkManifest, decode_hex_exact, load_secret_32};
use crate::holder::Holder;
use crate::wire::{BinWriter, MempoolAction, write_bounty_terms};

#[derive(Debug, Subcommand)]
pub enum BountyCmd {
    /// Prove the certificates of a contract and of what is offered to it, and write them where the web app and the other commands read them. It takes minutes and
    /// some 14 GB, unless `kept` has them.
    Offers {
        /// Where `scripts/emit-all panzk/zklean-vaultfloor` wrote the statements.
        #[arg(long)]
        artifacts: PathBuf,
        /// Certificates made before, and where new ones are kept.
        #[arg(long)]
        kept: Option<PathBuf>,
        #[arg(long)]
        out: PathBuf,
    },
    /// Make a contract with the first circuit of `offers`.
    Create {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        offers: PathBuf,
        /// The Ed25519 key that may release the principal.
        #[arg(long)]
        owner_key: PathBuf,
        /// Lamports for each constraint row that somebody saves.
        #[arg(long)]
        reward: u64,
        /// Contracts with the same terms are told apart by it.
        #[arg(long, default_value_t = 0)]
        number: u64,
        #[arg(long)]
        artifacts: PathBuf,
    },
    /// See to it that there is always a contract that nobody has improved yet: make and fund another when the last one was.
    Keep {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        offers: PathBuf,
        #[arg(long)]
        artifacts: PathBuf,
        #[arg(long)]
        owner_key: PathBuf,
        /// The seed of the one-time keys of the account that pays.
        #[arg(long)]
        key: PathBuf,
        #[arg(long)]
        reward: u64,
        #[arg(long)]
        principal: u64,
        #[arg(long)]
        bounty: u64,
        /// Contracts to make in all.
        #[arg(long, default_value_t = 200)]
        most: u64,
    },
    /// Pay lamports of an account into a contract.
    Fund {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        contract: String,
        /// The seed of the account's one-time keys.
        #[arg(long)]
        key: PathBuf,
        #[arg(long, default_value_t = 0)]
        principal: u64,
        #[arg(long, default_value_t = 0)]
        bounty: u64,
    },
    /// Offer a contract a circuit of `offers`, for the prize.
    Improve {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        contract: String,
        #[arg(long)]
        key: PathBuf,
        #[arg(long)]
        offers: PathBuf,
        /// Its name in `offers.json`.
        #[arg(long)]
        name: String,
    },
    /// Release lamports of a contract's principal to an address on L1.
    Pay {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        contract: String,
        #[arg(long)]
        owner_key: PathBuf,
        /// In hex.
        #[arg(long)]
        to: String,
        #[arg(long)]
        lamports: u64,
    },
    /// The contracts of a network.
    Show {
        #[command(flatten)]
        at: At,
    },
}

/// The network, and the node to ask: the manifest's light client if none is named.
#[derive(Debug, clap::Args)]
pub struct At {
    #[arg(long)]
    pub(crate) network: PathBuf,
    #[arg(long)]
    pub(crate) node: Option<String>,
}

pub(crate) struct Desk {
    pub(crate) inst: Root,
    pub(crate) tickets: Option<[u8; 32]>,
    node: String,
}

pub(crate) fn text<'a>(v: &'a Value, what: &str) -> Result<&'a str, String> {
    v[what].as_str().ok_or_else(|| format!("no {what}"))
}

pub(crate) fn num(v: &Value, what: &str) -> Result<u64, String> {
    v[what].as_u64().or_else(|| v[what].as_str()?.parse().ok()).ok_or_else(|| format!("no number {what}"))
}

impl Desk {
    pub(crate) fn new(at: &At) -> Result<Self, String> {
        Self::from_manifest(&NetworkManifest::load(&at.network)?, at.node.as_deref())
    }

    pub(crate) fn from_manifest(m: &NetworkManifest, node: Option<&str>) -> Result<Self, String> {
        let tickets = m.ticket_slab.as_ref().map(|t| t.slab()).transpose()?.map(|s| s.digest());
        let node = node.unwrap_or(&m.light_client_url).trim_end_matches('/').to_string();
        Ok(Desk { inst: m.step_chain()?.instance(), tickets, node })
    }

    pub(crate) fn ask(&self, path: &str, body: Option<&Value>) -> Result<Value, String> {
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

    /// Hand in what `make` makes for the slot of the next batch, again if that batch went without it.
    pub(crate) fn act(&self, path: &str, make: impl Fn(u64) -> Result<MempoolAction, String>) -> Result<Value, String> {
        let mut tries = 0;
        loop {
            let slot = num(&self.ask("/next", None)?, "slot")?;
            let body = serde_json::to_value(make(slot)?).map_err(|e| e.to_string())?;
            match self.ask(path, Some(&body)) {
                Err(e) if tries < 1 && num(&self.ask("/next", None)?, "slot")? != slot => {
                    eprintln!("the batch went without it, once more: {e}");
                    tries += 1;
                }
                r => return r,
            }
        }
    }

    /// An account of a key, and its state.
    pub(crate) fn account(&self, key: &Root) -> Result<(VkAccount, Root), String> {
        let v = self.ask(&format!("/light/account/{}", hex::encode(address_of(key))), None)?;
        let bytes = unhex("an account", text(&v, "account_hex")?)?;
        let k = Account::read(&mut &bytes[..]).as_ref().and_then(Account::as_vk).cloned().ok_or("not an account of a key")?;
        let state = narrow(&k.commitment).ok_or("a commitment")?;
        Ok((k, state))
    }

    fn contract(&self, address: &str) -> Result<Value, String> {
        let s = self.ask("/state", None)?;
        s["contracts"].as_array().into_iter().flatten().find(|c| c["address"] == address).cloned().ok_or_else(|| "no contract there".into())
    }

    /// Hand in what `make` makes of the slot of the next batch: the account that `who` holds gains `lamports` in the transaction of `accounts` with `salt`, and signs that. Before it the account
    /// has its next key, when that is due.
    pub(crate) fn act_as(
        &self, path: &str, who: &Holder, salt: &Root, accounts: [Root; 2], make: impl Fn(u64) -> Result<(i64, Box<dyn FnOnce(String) -> MempoolAction>), String>,
    ) -> Result<Value, String> {
        who.send(|choice| {
            self.act(path, |slot| {
                let (lamports, action) = make(slot)?;
                let (v, before) = self.account(&who.account)?;
                let turn = who.turn(&v, choice)?;
                let tx = tx_of(salt, &[], accounts.into_iter());
                let leg = Claim::Leg { tx, key: who.account, commitment: PLAIN, moves: Moves::lamports(lamports), before, vk: turn.vk(), nonce: turn.nonce, slot };
                let auth = turn.sign(&leg.digest(&self.inst).ok_or("a leg")?)?;
                Ok(turn.then(action(auth)))
            })
        })
    }
}

impl Desk {
    /// Make a contract with the first circuit of the offers `o`: its address.
    fn create(&self, o: &Value, dir: &Path, artifacts: &Path, owner: &SigningKey, reward: u64, number: u64) -> Result<String, String> {
        let circuit = crate::book::circuit("the first circuit", text(&o["genesis"], "circuit")?)?;
        let terms = Terms {
            owner: owner.verifying_key().to_bytes(),
            floor: FloorSpec { unit: num(o, "unit")?, count: num(o, "count")? },
            reward,
            genesis: circuit_name(&circuit),
            admits: interface(artifacts)?.digest(),
            ratchets: Ratchets::read(artifacts)?.digest(),
            number,
        };
        let mut w = BinWriter::new();
        write_bounty_terms(&mut w, &terms);
        let action = MempoolAction::BountyCreate {
            terms_hex: hex::encode(w.finish()),
            circuit_code_hex: hex::encode(circuit.code()),
            statement_words: serde_json::from_value(o["genesis"]["statement"].clone()).map_err(|e| e.to_string())?,
            zolean_cert_hex: hex::encode(read(dir, text(&o["genesis"], "certificate")?)?),
        };
        self.act("/submit", |_| Ok(action.clone()))?;
        let key = home_of(&vk_of(&VkDesc::Bounty(terms)), Some(&short(&terms.floor_digest())), &short(&terms.first()), 0);
        Ok(hex::encode(address_of(&key)))
    }

    /// Pay out of the account of `who` into the contract at `contract`.
    fn fund(&self, who: &Holder, contract: &str, principal: u64, bounty: u64) -> Result<Value, String> {
        let (from, to, salt) = (who.account, key_of(&decode_hex_exact("a contract's address", contract)?), salt()?);
        let all = i64::try_from(principal as u128 + bounty as u128).map_err(|_| "an amount")?;
        self.act_as("/submit", who, &salt, [from, to], |_| {
            let address_hex = contract.to_string();
            Ok((-all, Box::new(move |auth_hex| MempoolAction::BountyFund { address_hex, salt, principal, bounty, fee: 0, from, from_new_commitment: PLAIN, auth_hex, signer_pubkey_hex: None })))
        })
    }

    /// One look of `keep`: the contract that it made or funded, if there was none that waits for improvements.
    #[allow(clippy::too_many_arguments)]
    fn kept(
        &self, o: &Value, dir: &Path, artifacts: &Path, by: &SigningKey, who: &Holder, (mine, first): (&str, &str), reward: u64, principal: u64, bounty: u64, most: u64,
    ) -> Result<Option<String>, String> {
        let s = self.ask("/state", None)?;
        let all: Vec<&Value> = s["contracts"].as_array().into_iter().flatten().filter(|c| c["owner"] == *mine).collect();
        let new: Vec<_> = all.iter().filter(|c| c["circuit"] == *first).collect();
        if new.iter().any(|c| num(c, "bounty").is_ok_and(|b| b > 0)) || (new.is_empty() && all.len() as u64 >= most) {
            return Ok(None);
        }
        // One that was made and not funded, when this was stopped in between, is used first.
        let at = match new.first() {
            Some(c) => text(c, "address")?.to_string(),
            None => self.create(o, dir, artifacts, by, reward, all.len() as u64)?,
        };
        std::thread::sleep(Duration::from_secs(5));
        self.fund(who, &at, principal, bounty)?;
        Ok(Some(at))
    }
}

/// What the ledger asks before it takes `principal` and `bounty` more into `c`: that they can leave it. The owner has no other way to the principal than the circuit's payments, and nobody has
/// one to the bounty than a prize (Lean `ParetoBountyAccount.surplus_stays`).
pub(crate) fn may_fund(floor: &FloorSpec, reward: u64, c: &Contract, principal: u64, bounty: u64) -> Result<(), String> {
    let sum = |a: u64, b: u64| a.checked_add(b).ok_or("more lamports than there are");
    if principal != 0 {
        comes_out(&c.circuit, c.released, sum(c.principal, principal)?, floor.unit.saturating_mul(floor.count))?;
    }
    if bounty != 0 {
        let most = u128::from(reward).saturating_mul(Measure::of(&c.circuit).cost);
        if u128::from(sum(c.bounty, bounty)?) > most {
            return Err(format!("no improvements of this contract earn more than {most} lamports together, and it has {}: nobody could ever take the rest out", c.bounty));
        }
    }
    Ok(())
}

/// Whether the owner can take all of `principal` out, by payments of `most` lamports and one of what is then left. A circuit that pays one amount alone
/// would keep the rest for good, until somebody pays in what is missing.
fn comes_out(circuit: &CircuitDesc, released: u64, principal: u64, most: u64) -> Result<(), String> {
    let left = principal.checked_rem(most).ok_or("a contract that pays nothing")?;
    let last = (released.checked_add(principal - left), released.checked_add(principal));
    let (Some(before), Some(after)) = last else { return Err("an amount".into()) };
    if left != 0 && matches!(circuit.solve(before, after), Err(VkError::Violated(_))) {
        return Err(format!("the circuit makes no payment of {left} lamports, so they could not be taken out: the principal has to be a multiple of {most}"));
    }
    Ok(())
}

pub(crate) fn salt() -> Result<Root, String> {
    let s = fresh_secret()?;
    Ok(std::array::from_fn(|i| u64::from_le_bytes(s[8 * i..8 * i + 8].try_into().expect("8 bytes"))))
}

fn owner(path: &Path) -> Result<SigningKey, String> {
    Ok(SigningKey::from_bytes(&load_secret_32(path)?))
}

pub(crate) fn read(dir: &Path, name: &str) -> Result<Vec<u8>, String> {
    std::fs::read(dir.join(name)).map_err(|e| format!("{}: {e}", dir.join(name).display()))
}

fn offers(dir: &Path) -> Result<Value, String> {
    serde_json::from_slice(&read(dir, "offers.json")?).map_err(|e| e.to_string())
}

fn described(c: &CircuitDesc) -> Value {
    let m = Measure::of(c);
    json!({ "circuit": hex::encode(c.code()), "rows": c.rows, "cost": m.cost.to_string(), "steps": m.steps.to_string(), "reads": m.reads.to_string() })
}

/// Write `offers.json` and the certificates that it names.
fn write_offers(o: &Offers, out: &Path) -> Result<(), String> {
    std::fs::create_dir_all(out).map_err(|e| e.to_string())?;
    let put = |name: &str, b: &[u8]| std::fs::write(out.join(name), b).map_err(|e| format!("{name}: {e}"));
    let dead = CircuitDesc { rows: 1, gates: vec![Gate::Add(Wire::Lit(1), Wire::Lit(0), Wire::Lit(0))] };
    for (name, cert) in [("genesis", &o.genesis.cert), ("first", &o.first.cert), ("second", &o.second.cert), ("back", &o.back.cert), ("over", &o.over.cert)] {
        put(&format!("{name}.zolean"), cert)?;
    }
    let one = |name: &str, c: &CircuitDesc, certificate: &str| {
        let mut v = described(c);
        v["name"] = name.into();
        v["certificate"] = format!("{certificate}.zolean").into();
        v
    };
    let mut first = one("genesis", &o.genesis.circuit, "genesis");
    first["statement"] = json!(o.genesis.statement);
    let all = [
        one("two-rows", &o.first.new, "first"),
        one("one-row", &o.second.new, "second"),
        one("four-rows", &o.back.new, "back"),
        one("one-lamport-over", &o.over.new, "over"),
        // Nobody can prove anything of use about it: it comes with somebody else's certificate.
        one("never-pays", &dead, "first"),
    ];
    let v = json!({ "unit": o.genesis.floor.unit, "count": o.genesis.floor.count, "genesis": first, "offers": all });
    put("offers.json", serde_json::to_string_pretty(&v).expect("JSON").as_bytes())
}

pub fn run(cmd: BountyCmd) -> Result<(), String> {
    match cmd {
        BountyCmd::Offers { artifacts, kept, out } => {
            let o = Offers::load(&artifacts, kept.as_deref())?;
            for (name, i) in [("first", &o.first), ("second", &o.second), ("back", &o.back), ("over", &o.over)] {
                let bad = obligations(&i.old, &i.new).into_iter().find(|o| o.holds == Some(false)).map(|o| format!(", but {}: {}", o.name, o.shown));
                println!("{name}: {} bytes{}{}", i.cert.len(), i.proving.map_or(String::new(), |t| format!(", proved in {t:.1?}")), bad.unwrap_or_default());
            }
            write_offers(&o, &out)
        }
        BountyCmd::Create { at, offers: dir, owner_key, reward, number, artifacts } => {
            let (d, o) = (Desk::new(&at)?, offers(&dir)?);
            let made = d.create(&o, &dir, &artifacts, &owner(&owner_key)?, reward, number)?;
            println!("{}", json!({ "contract": made }));
            Ok(())
        }
        BountyCmd::Fund { at, contract, key, principal, bounty } => {
            let d = Desk::new(&at)?;
            println!("{}", d.fund(&Holder::load(&key, &d.inst)?, &contract, principal, bounty)?);
            Ok(())
        }
        BountyCmd::Keep { at, offers: dir, artifacts, owner_key, key, reward, principal, bounty, most } => {
            let d = Desk::new(&at)?;
            let (o, by, who) = (offers(&dir)?, owner(&owner_key)?, Holder::load(&key, &d.inst)?);
            let (mine, first) = (hex::encode(by.verifying_key().to_bytes()), text(&o["genesis"], "circuit")?.to_string());
            let circuit = crate::book::circuit("the first circuit", &first)?;
            may_fund(&FloorSpec { unit: num(&o, "unit")?, count: num(&o, "count")? }, reward, &Contract::new(circuit), principal, bounty)?;
            loop {
                match d.kept(&o, &dir, &artifacts, &by, &who, (&mine, &first), reward, principal, bounty, most) {
                    Ok(Some(made)) => println!("{made} is open to improvements"),
                    Ok(None) => {}
                    Err(e) => eprintln!("{e}"),
                }
                std::thread::sleep(Duration::from_secs(10));
            }
        }
        BountyCmd::Improve { at, contract, key, offers: dir, name } => {
            let d = Desk::new(&at)?;
            let (who, salt, o) = (Holder::load(&key, &d.inst)?, salt()?, offers(&dir)?);
            let next = o["offers"].as_array().into_iter().flatten().find(|x| x["name"] == *name).ok_or("no such offer")?;
            let (circuit, cert) = (text(next, "circuit")?.to_string(), hex::encode(read(&dir, text(next, "certificate")?)?));
            let said = d.ask("/improve/check", Some(&json!({ "address": contract, "circuit": circuit, "certificate": cert })))?;
            if let Some(why) = said["why"].as_str() {
                return Err(why.into());
            }
            let c = d.contract(&contract)?;
            let prize = num(&c, "reward")?.saturating_mul(num(&c, "cost")?.saturating_sub(num(next, "cost")?)).min(num(&c, "bounty")?);
            let (to, from) = (who.account, key_of(&decode_hex_exact("a contract's address", &contract)?));
            let r = d.act_as("/improve", &who, &salt, [from, to], |_| {
                let (address_hex, next_circuit_code_hex, zolean_cert_hex) = (contract.clone(), circuit.clone(), cert.clone());
                Ok((prize as i64, Box::new(move |auth_hex| MempoolAction::BountyImprove { address_hex, salt, next_circuit_code_hex, zolean_cert_hex, to, to_new_commitment: PLAIN, auth_hex, signer_pubkey_hex: None })))
            })?;
            println!("{}", json!({ "prize": prize, "batch": r["seq"] }));
            Ok(())
        }
        BountyCmd::Pay { at, contract, owner_key, to, lamports } => {
            let (d, by) = (Desk::new(&at)?, owner(&owner_key)?);
            let (key, above) = (key_of(&decode_hex_exact("a contract's address", &contract)?), key_of(&decode_hex_exact("--to", &to)?));
            let r = d.act("/submit", |slot| {
                let c = d.contract(&contract)?;
                let circuit = crate::book::circuit("the circuit in force", text(&c, "circuit")?)?;
                let now = Contract { circuit, released: num(&c, "released")?, principal: num(&c, "principal")?, bounty: num(&c, "bounty")? };
                let wires = now.wires(lamports)?;
                let after = Contract {
                    released: now.released + lamports,
                    principal: now.principal.checked_sub(lamports).ok_or("more than the principal")?,
                    ..now.clone()
                };
                let (k, before) = d.account(&key)?;
                let (nonce, vk) = (k.nonce, narrow(&k.vk).ok_or("a key")?);
                let tx = tx_of(&[nonce, 0, 0, 0], &[Crossing::value(above, lamports)], std::iter::once(key));
                let leg = Claim::Leg { tx, key, commitment: short(&after.commitment()), moves: Moves::lamports(-(lamports as i64)), before, vk, nonce, slot };
                let signature = by.sign(&wide(&leg.digest(&d.inst).ok_or("a leg")?)).to_bytes();
                Ok(MempoolAction::BountyPay {
                    address_hex: contract.clone(), to_hex: to.clone(), lamports, wires_hex: Some(hex::encode(wires)), signature_hex: hex::encode(signature),
                })
            })?;
            println!("{r}");
            Ok(())
        }
        BountyCmd::Show { at } => {
            println!("{}", serde_json::to_string_pretty(&Desk::new(&at)?.ask("/state", None)?["contracts"]).expect("JSON"));
            Ok(())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn no_principal_goes_in_that_cannot_come_out() {
        let gates = vec![Gate::Mul(Wire::Lit(1_000_000), Wire::Lit(5), Wire::Wit(0)), Gate::Add(Wire::Inp, Wire::Wit(0), Wire::Out)];
        let c = CircuitDesc { rows: 4, gates };
        let most = 20_000_000;
        for n in [0, most, 5 * most] {
            comes_out(&c, 3 * most, n, most).unwrap();
        }
        for n in [1, 2_000_000, most - 1, most + 1] {
            assert!(comes_out(&c, 0, n, most).unwrap_err().contains("multiple of 20000000"), "{n}");
        }
        assert!(comes_out(&c, 0, 1, 0).is_err() && comes_out(&c, u64::MAX, most, most).is_err());

        // 100 for each constraint row is all that a bounty can pay, however it comes in.
        let (floor, mut c) = (FloorSpec { unit: 1_000_000, count: 20 }, Contract::new(c));
        let all = 100 * u64::try_from(Measure::of(&c.circuit).cost).unwrap();
        may_fund(&floor, 100, &c, most, all).unwrap();
        assert!(may_fund(&floor, 100, &c, most + 1, 0).is_err() && may_fund(&floor, 100, &c, 0, all + 1).is_err());
        c.bounty = all - 100;
        may_fund(&floor, 100, &c, 0, 100).unwrap();
        assert!(may_fund(&floor, 100, &c, 0, 101).unwrap_err().contains("nobody could ever take the rest out"));
    }
}
