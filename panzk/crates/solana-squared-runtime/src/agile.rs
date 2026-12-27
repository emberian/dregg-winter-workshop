// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared agile`: accounts whose verifier can be replaced ([`panzk_zkvm::solana_squared::agile`]), by hand. `offers` makes the certificates and the
//! file that the web app reads; the other commands make an account on a network that runs, pay into it, take what was paid in into its balance, and put another
//! verifier in force, as its holder or for the prize.

use std::path::{Path, PathBuf};

use clap::Subcommand;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::agile_verifier::Cell;
use panzk_zkvm::solana_squared::agile::{Held, Move, Offers, Payee, Store, Terms, Wallet, context, impl_bytes, impl_of, defer, improve, mig_bytes, read_words, readings, steps, translation_bytes, write_words};
use panzk_zkvm::solana_squared::bounty::KernelPayout;
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of};
use panzk_zkvm::solana_squared::step::{Moves, Root, home_of, short, tx_of, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE};
use serde_json::{Value, json};

use crate::book::{PLAIN, address_of, unhex};
use crate::bounty::{At, Desk, num, read, salt, text};
use crate::config::{decode_hex_exact, load_secret_32};
use crate::holder::Holder;
use crate::wire::MempoolAction;

#[derive(Debug, Subcommand)]
pub enum AgileCmd {
    /// Prove the certificates, and write them where the web app and the other commands read them. Unless `kept` has them it takes more memory than most machines
    /// have: a statement about a verifier has some four times the facts of one about a floor, and one about two verifiers more.
    Offers {
        /// Where `scripts/emit-all panzk/zklean-agile` wrote the statements.
        #[arg(long)]
        artifacts: PathBuf,
        #[arg(long)]
        kept: Option<PathBuf>,
        /// The account that is paid for the improvements, in hex. Their certificates name it, and nobody else is paid for them.
        #[arg(long)]
        finder: String,
        #[arg(long)]
        out: PathBuf,
    },
    /// Make an account of two assets and a key, under the chain's verifier.
    Create {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        artifacts: PathBuf,
        #[arg(long)]
        kept: PathBuf,
        /// The Ed25519 key at its guard.
        #[arg(long)]
        holder_key: PathBuf,
        /// The asset at its second port.
        #[arg(long, default_value_t = 1)]
        token: u64,
        /// Lamports for each step fewer that a verifier takes. With none, only the holder replaces it.
        #[arg(long, default_value_t = 0)]
        reward: u64,
        #[arg(long, default_value_t = 0)]
        number: u64,
        /// Only the root of its state is public, and the holder signs every step.
        #[arg(long)]
        committed: bool,
    },
    /// Pay lamports of an account into one: to its inbox, or to its bounty.
    Fund {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        address: String,
        /// The seed of the paying account's one-time keys.
        #[arg(long)]
        key: PathBuf,
        #[arg(long)]
        lamports: u64,
        #[arg(long)]
        bounty: bool,
    },
    /// Take all that waits in the inbox into the balances, signed by the holder.
    Sweep {
        #[command(flatten)]
        of: Of,
        #[arg(long)]
        holder_key: PathBuf,
    },
    /// Put another verifier of `offers` in force, signed by the holder. It earns nothing.
    Replace {
        #[command(flatten)]
        of: Of,
        #[arg(long)]
        offers: PathBuf,
        /// `chain`, `tree` or `rounds`.
        #[arg(long)]
        name: String,
        #[arg(long)]
        holder_key: PathBuf,
    },
    /// Put another verifier of `offers` in force, for the prize.
    Improve {
        #[command(flatten)]
        of: Of,
        #[arg(long)]
        offers: PathBuf,
        /// `tree`.
        #[arg(long)]
        name: String,
        /// The seed of the one-time keys of the account that earns.
        #[arg(long)]
        key: PathBuf,
    },
}

/// An account of a network, as somebody who can open its root knows it.
#[derive(Debug, clap::Args)]
pub struct Of {
    #[command(flatten)]
    at: At,
    #[arg(long)]
    address: String,
    /// The words of its state in hex, 32 bytes each, in the layout in force. Of an account that is open the node has them.
    #[arg(long)]
    state: Option<String>,
}

/// Write `verifiers.json` and the certificates that it names.
fn write_offers(o: &Offers, out: &Path) -> Result<(), String> {
    std::fs::create_dir_all(out).map_err(|e| e.to_string())?;
    let put = |name: &str, b: &[u8]| std::fs::write(out.join(name), b).map_err(|e| format!("{name}: {e}"));
    let one = |x: &panzk_zkvm::solana_squared::agile::Offer| -> Result<Value, String> {
        let file = format!("verifier-{}.zolean", x.name);
        put(&file, &x.cert)?;
        Ok(json!({ "name": x.name, "bytes": hex::encode(impl_bytes(&x.by)), "steps": steps(&x.by.code).to_string(), "rounds": x.by.rounds, "certificate": file }))
    };
    let good = o.good.iter().map(one).collect::<Result<Vec<_>, _>>()?;
    let bad = o.bad.iter().map(one).collect::<Result<Vec<_>, _>>()?;
    // What the holder signs, and what anybody hands in.
    let (mut moves, mut improvements) = (Vec::new(), Vec::new());
    for a in &o.good {
        for b in o.good.iter().filter(|b| b.name != a.name) {
            let m = Wallet { balances: [0; 2], key: Cell::ZERO }.replace(&a.by, &b.by).ok_or("no change of layout")?;
            let Move::Replace { by, .. } = m else { return Err("no change of layout".into()) };
            let file = if a.by.com == b.by.com { "carries-stay.zolean" } else if b.name == "chain" { "carries-to-chain.zolean" } else { "carries-to-tree.zolean" };
            put(file, o.carries(&a.by, &b.by))?;
            moves.push(json!({ "from": a.name, "to": b.name, "by": hex::encode(mig_bytes(&by)), "certificate": file }));
            if let Some((by, cert)) = o.same(&a.by, &b.by).filter(|_| steps(&b.by.code) < steps(&a.by.code)) {
                let file = format!("same-{}-{}.zolean", a.name, b.name);
                put(&file, cert)?;
                improvements.push(json!({ "from": a.name, "to": b.name, "by": hex::encode(translation_bytes(&by)), "certificate": file }));
            }
        }
    }
    let v = json!({ "statements": hex::encode(o.statements), "finder": hex::encode(o.finder), "verifiers": good, "backdoors": bad, "moves": moves, "improvements": improvements });
    put("verifiers.json", serde_json::to_string_pretty(&v).expect("JSON").as_bytes())
}

/// An account as a node shows it, and its state.
struct Shown {
    key: Root,
    terms: Terms,
    held: Held,
    state: Vec<Cell>,
    wallet: Wallet,
    nonce: u64,
}

fn word(v: &Value) -> Result<Cell, String> {
    Ok(Cell::from_be_bytes(&decode_hex_exact("a word", v.as_str().ok_or("a word")?)?))
}

fn all_of<T>(v: &Value, one: impl Fn(&Value) -> Result<T, String>) -> Result<Vec<T>, String> {
    v.as_array().ok_or("not a list")?.iter().map(one).collect()
}

impl Desk {
    /// The account as anybody sees it: its key, its terms, what it holds, its count and the node's words of it.
    fn seen(&self, address: &str) -> Result<(Root, Terms, Held, u64, Value), String> {
        let s = self.ask("/state", None)?;
        let c = s["cells"].as_array().into_iter().flatten().find(|c| c["address"] == address).ok_or("no such account there")?;
        let terms = Terms::read(&mut &unhex("terms", text(c, "terms")?)?[..]).ok_or("not the terms of such an account")?;
        let by = impl_of(&unhex("a verifier", text(&c["by"], "bytes")?)?).ok_or("not a verifier")?;
        let count = |v: &Value| v.as_str().and_then(|n| n.parse().ok()).ok_or_else(|| "a count".to_string());
        let written = match &c["written"] {
            Value::Null => None,
            w => Some(Box::new(impl_of(&unhex("a verifier", text(w, "bytes")?)?).ok_or("not a verifier")?)),
        };
        let held = Held { by, root: word(&c["root"])?, bounty: num(c, "bounty")?, inbox: all_of(&c["inbox"], count)?, stewards: all_of(&c["stewards"], word)?, written };
        let v = self.ask(&format!("/light/account/{address}"), None)?;
        let bytes = unhex("an account", text(&v, "account_hex")?)?;
        let nonce = Account::read(&mut &bytes[..]).as_ref().and_then(Account::as_vk).ok_or("not an account of a key")?.nonce;
        Ok((key_of(&decode_hex_exact("an address", address)?), terms, held, nonce, c.clone()))
    }

    fn cell(&self, address: &str, state: Option<&str>) -> Result<Shown, String> {
        let (account, terms, held, nonce, c) = self.seen(address)?;
        let state = match state {
            Some(h) => {
                let b = unhex("a state", h)?;
                let (words, []) = b.as_chunks::<32>() else { return Err("not words of 32 bytes".into()) };
                words.iter().map(Cell::from_be_bytes).collect()
            }
            None if c["state"].is_null() => return Err("the state of this account is not public: say what it is with --state".into()),
            None => all_of(&c["state"], word)?,
        };
        let [a, b, key] = readings(&terms, held.layout(), &state)?[..] else { return Err("not an account of two assets and a key".into()) };
        let amount = |c: Cell| c.as_u64().ok_or("an amount");
        let wallet = Wallet { balances: [amount(a)?, amount(b)?], key };
        if wallet.laid(held.layout()).as_ref() != Some(&state) {
            return Err("not a state that these verifiers have".into());
        }
        Ok(Shown { key: account, terms, held, state, wallet, nonce })
    }
}

impl Shown {
    /// The state, if a leg with `m` has it.
    fn shown(&self, m: &Move) -> Option<&[Cell]> {
        (self.terms.store == Store::Opened || matches!(m, Move::Improve { .. })).then_some(&self.state[..])
    }

    /// The digest that the holder signs of the leg by which this account makes the move `m` alone in the transaction of `salt`, for `slot`; and the place of his
    /// signature.
    fn leg(&self, inst: &Root, m: &Move, salt: &Root, by: &SigningKey, slot: u64) -> Result<(Root, u16), String> {
        let after = self.held.after(&self.terms, self.shown(m), m)?;
        if after.gains.iter().any(|g| g.1 != 0) {
            return Err("a move that somebody else has a part in".into());
        }
        let leg = Claim::Leg {
            tx: tx_of(salt, &[], std::iter::once(self.key)), key: self.key, commitment: short(&after.held.commitment()), moves: Moves::lamports(0),
            before: short(&self.held.commitment()), vk: short(&self.terms.digest()), nonce: self.nonce, slot,
        };
        let me = Cell::from_be_bytes(&by.verifying_key().to_bytes());
        let place = after.needs.iter().find(|n| n.1 == me).map_or(0, |n| n.0);
        Ok((leg.digest(inst).ok_or("a leg")?, place))
    }

    /// `m`, which this account makes alone, as an action. The other fields are of whoever gives or gets, and here nobody does.
    fn alone(&self, address: &str, salt: Root, m: &Move) -> MempoolAction {
        MempoolAction::AgileMove {
            address_hex: address.into(), salt, move_hex: hex::encode(m.to_bytes()), shown_hex: self.told(m), exits: vec![], fee: 0, other: None, other_new_commitment: PLAIN,
            auth_hex: String::new(), signer_pubkey_hex: None,
        }
    }

    /// The state for the node, if a leg with `m` has it and the node does not.
    fn told(&self, m: &Move) -> String {
        if self.terms.store == Store::Opened || self.shown(m).is_none() {
            return String::new();
        }
        let mut w = Vec::new();
        write_words(&mut w, &self.state);
        hex::encode(w)
    }
}

/// The state that a request has for a move, if it has one.
pub(crate) fn state_of(hex: &str) -> Result<Option<Vec<Cell>>, String> {
    if hex.is_empty() {
        return Ok(None);
    }
    let b = unhex("a state", hex)?;
    let r = &mut &b[..];
    read_words(r).filter(|_| r.is_empty()).map(Some).ok_or_else(|| "not a state".into())
}

/// `verifiers.json` of a directory, and the entry of `list` in it that `is` holds of.
fn found(o: &Value, list: &str, is: impl Fn(&Value) -> bool) -> Result<Value, String> {
    o[list].as_array().into_iter().flatten().find(|x| is(x)).cloned().ok_or_else(|| format!("no such thing among the {list}"))
}

/// The verifier `name` of the offers `o` in `dir`, its certificate, and the certificate of the entry of `list` that leads there from the one that the root is written for.
fn way(o: &Value, dir: &Path, list: &str, held: &Held, name: &str) -> Result<(panzk_zkvm::agile_verifier::Impl, Vec<u8>, Vec<u8>), String> {
    let next = found(o, "verifiers", |x| x["name"] == *name)?;
    let from = found(o, "verifiers", |x| x["bytes"] == hex::encode(impl_bytes(held.layout())))?;
    let way = found(o, list, |x| x["from"] == from["name"] && x["to"] == *name)?;
    let to = impl_of(&unhex("a verifier", text(&next, "bytes")?)?).ok_or("not a verifier")?;
    Ok((to, read(dir, text(&next, "certificate")?)?, read(dir, text(&way, "certificate")?)?))
}

pub fn run(cmd: AgileCmd) -> Result<(), String> {
    match cmd {
        AgileCmd::Offers { artifacts, kept, finder, out } => {
            let o = Offers::load(&artifacts, &decode_hex_exact("--finder", &finder)?, kept.as_deref())?;
            o.good.iter().chain(&o.bad).for_each(|x| println!("{}: {} steps, {} bytes of certificate", x.name, steps(&x.by.code), x.cert.len()));
            o.proving.iter().for_each(|(n, t)| println!("{n}: proved in {t:.1?}"));
            write_offers(&o, &out)
        }
        AgileCmd::Create { at, artifacts, kept, holder_key, token, reward, number, committed } => {
            let (d, o) = (Desk::new(&at)?, Offers::load(&artifacts, &[0; 32], Some(&kept))?);
            let holder = SigningKey::from_bytes(&load_secret_32(&holder_key)?);
            let first = o.first(Cell::from_be_bytes(&holder.verifying_key().to_bytes()), token, if committed { Store::Committed } else { Store::Opened }, reward, number)?;
            let action = MempoolAction::AgileCreate { first_hex: hex::encode(first.to_bytes()) };
            d.act("/improve", |_| Ok(action.clone()))?;
            let key = home_of(&short(&first.terms.digest()), Some(&short(&first.terms.floor_digest())), &short(&first.terms.first), 0);
            println!("{}", json!({ "address": hex::encode(address_of(&key)) }));
            Ok(())
        }
        AgileCmd::Fund { at, address, key, lamports, bounty } => {
            let d = Desk::new(&at)?;
            let (who, salt) = (Holder::load(&key, &d.inst)?, salt()?);
            let (from, to) = (who.account, key_of(&decode_hex_exact("an address", &address)?));
            let less = i64::try_from(lamports).map_err(|_| "an amount")?;
            let s = d.ask("/state", None)?;
            let c = found(&s, "cells", |c| c["address"] == *address)?;
            let terms = Terms::read(&mut &unhex("terms", text(&c, "terms")?)?[..]).ok_or("not the terms of such an account")?;
            let m = if bounty { Move::Fund { bounty: lamports } } else { Move::Deposit { amounts: terms.assets.iter().map(|a| if *a == NATIVE { lamports } else { 0 }).collect() } };
            let r = d.act_as("/submit", &who, &salt, [from, to], |_| {
                let (address_hex, move_hex) = (address.clone(), hex::encode(m.to_bytes()));
                Ok((-less, Box::new(move |auth_hex| MempoolAction::AgileMove {
                    address_hex, salt, move_hex, shown_hex: String::new(), exits: vec![], fee: 0, other: Some(from), other_new_commitment: PLAIN, auth_hex, signer_pubkey_hex: None,
                })))
            })?;
            println!("{r}");
            Ok(())
        }
        AgileCmd::Sweep { of, holder_key } => {
            let (d, by, salt) = (Desk::new(&of.at)?, SigningKey::from_bytes(&load_secret_32(&holder_key)?), salt()?);
            let r = d.act("/submit", |slot| {
                let s = d.cell(&of.address, of.state.as_deref())?;
                let inn = [s.held.inbox[0], s.held.inbox[1]];
                let step = |ctx| -> Result<Move, String> {
                    let (_, m) = s.wallet.step(s.held.layout(), inn, [0; 2], None, ctx).ok_or("an amount")?;
                    Ok(m.stored(&s.terms, s.held.layout(), &s.held.stewards)?.sweeping(inn.to_vec()))
                };
                let (leg, place) = s.leg(&d.inst, &step(None)?, &salt, &by, slot)?;
                let m = step(Some((&by, context(&wide(&leg)))))?.signed(vec![(place, by.sign(&wide(&leg)).to_bytes())]);
                Ok(s.alone(&of.address, salt, &m))
            })?;
            println!("{r}");
            Ok(())
        }
        AgileCmd::Replace { of, offers, name, holder_key } => {
            let (d, by, salt) = (Desk::new(&of.at)?, SigningKey::from_bytes(&load_secret_32(&holder_key)?), salt()?);
            let o: Value = serde_json::from_slice(&read(&offers, "verifiers.json")?).map_err(|e| e.to_string())?;
            let r = d.act("/improve", |slot| {
                let s = d.cell(&of.address, of.state.as_deref())?;
                let (to, cert, carried) = way(&o, &offers, "moves", &s.held, &name)?;
                let mut m = s.wallet.replace(s.held.layout(), &to).ok_or("no change of layout")?.stored(&s.terms, &to, &[])?;
                if let Move::Replace { admits, carries, .. } = &mut m {
                    (*admits, *carries) = (cert, carried);
                }
                let (leg, place) = s.leg(&d.inst, &m, &salt, &by, slot)?;
                Ok(s.alone(&of.address, salt, &m.signed(vec![(place, by.sign(&wide(&leg)).to_bytes())])))
            })?;
            println!("{r}");
            Ok(())
        }
        AgileCmd::Improve { of, offers, name, key } => {
            let d = Desk::new(&of.at)?;
            let (who, salt) = (Holder::load(&key, &d.inst)?, salt()?);
            let o: Value = serde_json::from_slice(&read(&offers, "verifiers.json")?).map_err(|e| e.to_string())?;
            let finder: [u8; 32] = decode_hex_exact("the finder of these offers", text(&o, "finder")?)?;
            if key_of(&finder) != who.account {
                return Err(format!("these offers are of the account {}, and nobody else is paid for them", hex::encode(finder)));
            }
            let (me, address) = (who.account, key_of(&decode_hex_exact("an address", &of.address)?));
            let r = d.act_as("/improve", &who, &salt, [address, me], |_| {
                let (_, terms, held, _, _) = d.seen(&of.address)?;
                let (to, cert, shows) = way(&o, &offers, "improvements", &held, &name)?;
                // Of an account whose state the caller does not have, the root waits for its stewards.
                let blind = terms.store == Store::Committed && of.state.is_none();
                let make = if blind { defer } else { improve };
                let mut m = make(held.layout(), &to).ok_or("no programs from the verifier that the root is written for to this one")?;
                match &mut m {
                    Move::Improve { admits, same, .. } => (*admits, *same) = (cert, shows),
                    Move::Defer { admits, same, carries, .. } => (*admits, *same, *carries) = (cert, shows, way(&o, &offers, "moves", &held, &name)?.2),
                    _ => return Err("not an improvement".into()),
                }
                let m = m.paying(Payee { finder, salt, payout: KernelPayout::Here(me) });
                let told = if blind { String::new() } else { d.cell(&of.address, of.state.as_deref())?.told(&m) };
                let prize = i64::try_from(held.prize(&terms, &to)).map_err(|_| "a prize")?;
                let (address_hex, move_hex) = (of.address.clone(), hex::encode(m.to_bytes()));
                Ok((prize, Box::new(move |auth_hex| MempoolAction::AgileMove {
                    address_hex, salt, move_hex, shown_hex: told, exits: vec![], fee: 0, other: Some(me), other_new_commitment: PLAIN, auth_hex, signer_pubkey_hex: None,
                })))
            })?;
            println!("{r}");
            Ok(())
        }
    }
}
