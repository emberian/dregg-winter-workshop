// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared agile`: accounts whose verifier can be replaced ([`panzk_zkvm::solana_squared::agile`]), by hand. `offers` makes the certificates and the
//! file that the web app reads; the other commands make an account on a network that runs, pay into it, and put another verifier in force.

use std::path::{Path, PathBuf};

use clap::Subcommand;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::agile_verifier::Cell;
use panzk_zkvm::solana_squared::agile::{Held, Move, Offers, Wallet, impl_bytes, impl_of, mig_bytes, steps};
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of};
use panzk_zkvm::solana_squared::step::{Keys, Moves, home_of, short, tx_of, wide};
use panzk_zkvm::solana_squared::Account;
use serde_json::{Value, json};

use crate::book::{PLAIN, address_of, unhex};
use crate::bounty::{At, Desk, num, read, salt, text};
use crate::config::{decode_hex_exact, load_secret_32};
use crate::wire::MempoolAction;

#[derive(Debug, Subcommand)]
pub enum AgileCmd {
    /// Prove the certificates, and write them where the web app and the other commands read them. It takes minutes and some 14 GB, unless `kept` has them.
    Offers {
        /// Where `scripts/emit-all panzk/zklean-agile` wrote the statements.
        #[arg(long)]
        artifacts: PathBuf,
        #[arg(long)]
        kept: Option<PathBuf>,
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
        /// Lamports for each step fewer that a verifier takes. With none, the holder signs every replacement.
        #[arg(long, default_value_t = 0)]
        reward: u64,
        #[arg(long, default_value_t = 0)]
        number: u64,
    },
    /// Pay lamports of an account into one: to its first port, or to its bounty.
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
    /// Put another verifier of `offers` in force, signed by the holder.
    Replace {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        address: String,
        #[arg(long)]
        offers: PathBuf,
        /// `chain`, `tree` or `rounds`.
        #[arg(long)]
        name: String,
        #[arg(long)]
        holder_key: PathBuf,
    },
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
    let mut moves = Vec::new();
    for a in &o.good {
        for b in o.good.iter().filter(|b| b.name != a.name) {
            let m = Wallet { balances: [0; 2], key: Cell::ZERO }.replace(&a.by, &b.by).ok_or("no change of layout")?;
            let Move::Replace { by, .. } = m else { return Err("no change of layout".into()) };
            let file = if a.by.com == b.by.com { "carries-stay.zolean" } else if b.name == "chain" { "carries-to-chain.zolean" } else { "carries-to-tree.zolean" };
            put(file, o.carries(&a.by, &b.by))?;
            moves.push(json!({ "from": a.name, "to": b.name, "by": hex::encode(mig_bytes(&by)), "certificate": file }));
        }
    }
    let v = json!({ "statements": hex::encode(o.statements), "verifiers": good, "backdoors": bad, "moves": moves });
    put("verifiers.json", serde_json::to_string_pretty(&v).expect("JSON").as_bytes())
}

/// An account as a node shows it.
struct Shown {
    terms: Vec<u8>,
    held: Held,
    wallet: Wallet,
    nonce: u64,
}

impl Desk {
    fn cell(&self, address: &str) -> Result<Shown, String> {
        let s = self.ask("/state", None)?;
        let c = s["cells"].as_array().into_iter().flatten().find(|c| c["address"] == address).ok_or("no such account there")?;
        let word = |v: &Value| -> Result<Cell, String> { Ok(Cell::from_be_bytes(&decode_hex_exact("a word", v.as_str().ok_or("a word")?)?)) };
        let ports = c["ports"].as_array().ok_or("no ports")?;
        let reads = ports.iter().map(|p| word(&p["reads"])).collect::<Result<Vec<_>, _>>()?;
        let [a, b, key] = reads[..] else { return Err("not an account of two assets and a key".into()) };
        let by = impl_of(&unhex("a verifier", text(&c["by"], "bytes")?)?).ok_or("not a verifier")?;
        let v = self.ask(&format!("/light/account/{address}"), None)?;
        let bytes = unhex("an account", text(&v, "account_hex")?)?;
        let nonce = Account::read(&mut &bytes[..]).as_ref().and_then(Account::as_vk).ok_or("not an account of a key")?.nonce;
        let amount = |c: Cell| c.as_u64().ok_or("an amount");
        Ok(Shown {
            terms: unhex("an identity", text(c, "identity")?)?,
            held: Held { by, root: word(&c["root"])?, bounty: num(c, "bounty")? },
            wallet: Wallet { balances: [amount(a)?, amount(b)?], key },
            nonce,
        })
    }
}

/// `m` with the holder's signature over the ledger's leg of the account at `address`, in the transaction `tx` for `slot`.
fn signed(d: &Desk, s: &Shown, address: &str, m: Move, after: &Held, moves: Moves, tx: panzk_zkvm::solana_squared::step::Root, by: &SigningKey, slot: u64) -> Result<Move, String> {
    let vk = short(s.terms[..].try_into().map_err(|_| "an identity")?);
    let leg = Claim::Leg {
        tx, key: key_of(&decode_hex_exact("an address", address)?), commitment: short(&after.commitment()), moves, before: short(&s.held.commitment()), vk, nonce: s.nonce, slot,
    };
    let sig = vec![(2, by.sign(&wide(&leg.digest(&d.inst).ok_or("a leg")?)).to_bytes())];
    Ok(match m {
        Move::Replace { next, by, state, proof, admits, carries, .. } => Move::Replace { next, by, state, proof, admits, carries, holders: sig },
        m => m,
    })
}

pub fn run(cmd: AgileCmd) -> Result<(), String> {
    match cmd {
        AgileCmd::Offers { artifacts, kept, out } => {
            let o = Offers::load(&artifacts, kept.as_deref())?;
            o.good.iter().chain(&o.bad).for_each(|x| println!("{}: {} steps, {} bytes of certificate", x.name, steps(&x.by.code), x.cert.len()));
            o.proving.iter().for_each(|(n, t)| println!("{n}: proved in {t:.1?}"));
            write_offers(&o, &out)
        }
        AgileCmd::Create { at, artifacts, kept, holder_key, token, reward, number } => {
            let (d, o) = (Desk::new(&at)?, Offers::load(&artifacts, Some(&kept))?);
            let holder = SigningKey::from_bytes(&load_secret_32(&holder_key)?);
            let first = o.first(Cell::from_be_bytes(&holder.verifying_key().to_bytes()), token, reward, number)?;
            let action = MempoolAction::AgileCreate { first_hex: hex::encode(first.to_bytes()) };
            d.act("/improve", |_| Ok(action.clone()))?;
            let key = home_of(&short(&first.terms.digest()), Some(&short(&first.terms.floor_digest())), &short(&first.terms.first), 0);
            println!("{}", json!({ "address": hex::encode(address_of(&key)) }));
            Ok(())
        }
        AgileCmd::Fund { at, address, key, lamports, bounty } => {
            let (d, keys, salt) = (Desk::new(&at)?, Keys::new(load_secret_32(&key)?), salt()?);
            let (from, to) = (home_of(&keys.vk(), None, &PLAIN, 0), key_of(&decode_hex_exact("an address", &address)?));
            let less = i64::try_from(lamports).map_err(|_| "an amount")?;
            let r = d.act("/submit", |slot| {
                let s = d.cell(&address)?;
                let m = if bounty { Move::Fund { bounty: lamports } } else { s.wallet.step(&s.held.by, [lamports, 0], [0; 2], None, None).ok_or("an amount")?.1 };
                Ok(MempoolAction::AgileMove {
                    address_hex: address.clone(), salt, move_hex: hex::encode(m.to_bytes()), exits: vec![], fee: 0, other: Some(from), other_new_commitment: PLAIN,
                    auth_hex: d.signed(&keys, &salt, [from, to], -less, slot)?, signer_pubkey_hex: None,
                })
            })?;
            println!("{r}");
            Ok(())
        }
        AgileCmd::Replace { at, address, offers, name, holder_key } => {
            let (d, by, salt) = (Desk::new(&at)?, SigningKey::from_bytes(&load_secret_32(&holder_key)?), salt()?);
            let o: Value = serde_json::from_slice(&read(&offers, "verifiers.json")?).map_err(|e| e.to_string())?;
            let find = |list: &str, is: &dyn Fn(&Value) -> bool| o[list].as_array().into_iter().flatten().find(|x| is(x)).cloned().ok_or_else(|| format!("no such thing among the {list}"));
            let next = find("verifiers", &|x| x["name"] == *name)?;
            let to = impl_of(&unhex("a verifier", text(&next, "bytes")?)?).ok_or("not a verifier")?;
            let r = d.act("/improve", |slot| {
                let s = d.cell(&address)?;
                let from = find("verifiers", &|x| x["bytes"] == hex::encode(impl_bytes(&s.held.by)))?;
                let way = find("moves", &|x| x["from"] == from["name"] && x["to"] == *name)?;
                let Some(Move::Replace { next: n, by: mig, state, proof, .. }) = s.wallet.replace(&s.held.by, &to) else { return Err("no change of layout".into()) };
                let m = Move::Replace { next: n, by: mig, state, proof, admits: read(&offers, text(&next, "certificate")?)?, carries: read(&offers, text(&way, "certificate")?)?, holders: vec![] };
                // Without anybody else in the transaction nothing is paid for it.
                let after = Held { by: to.clone(), root: panzk_zkvm::agile_verifier::root(&panzk_zkvm::agile_verifier::Production, &to.com, m.leaves().unwrap_or(&[])).map_err(|_| "a root")?, bounty: s.held.bounty };
                let tx = tx_of(&salt, &[], std::iter::once(key_of(&decode_hex_exact("an address", &address)?)));
                let m = signed(&d, &s, &address, m, &after, Moves::lamports(0), tx, &by, slot)?;
                Ok(MempoolAction::AgileMove {
                    address_hex: address.clone(), salt, move_hex: hex::encode(m.to_bytes()), exits: vec![], fee: 0, other: None, other_new_commitment: PLAIN, auth_hex: String::new(), signer_pubkey_hex: None,
                })
            })?;
            println!("{r}");
            Ok(())
        }
    }
}
