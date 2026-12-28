// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared solana-program`: deploy a Solana program on a network that runs, call one, and read what is there.
//!
//! What is signed is made here out of the file and the network's manifest, and not of what a node says of them.

use std::fs;
use std::path::{Path, PathBuf};

use clap::{Args, Subcommand};
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::{Account, deployed};
use panzk_zkvm::solana_squared::evidence::{Instruction, message, message_accounts};
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of};
use panzk_zkvm::solana_squared::step::{Moves, Root, narrow, program_witness::check_program, settle::Opening, tx_of};
use serde_json::{Value, json};
use solana_address::Address as Pubkey;

use crate::book::deployments::{ReservedAddress, quote};
use crate::book::{PLAIN, address_of, unhex};
use crate::bounty::{At, Desk, text};
use crate::cli::fresh_secret;
use crate::config::{NetworkManifest, load_ed25519_signing_key, write_secret_0600};
use crate::front::{DEPLOY, DEPLOYED};
use crate::holder::Holder;
use crate::l1::{L1Adapter as _, SolanaRpcL1Client};
use crate::wire::MempoolAction;

#[derive(Debug, Subcommand)]
pub enum Operation {
    /// Say what a program's file would be on a network, and what it would cost. Nothing is sent.
    Check {
        file: PathBuf,
        #[arg(long, default_value_t = 0)]
        number: u64,
    },
    /// Check that the local file loads as the program deployed at this address under the settled vault root.
    Verify {
        #[command(flatten)]
        at: At,
        program: String,
        file: PathBuf,
    },
    /// Make an address for a program that has its address compiled in (`declare_id!`). Build it for the address that this prints, and deploy it with `--at`.
    Reserve {
        #[command(flatten)]
        at: At,
        /// Where to write the address's secret. `deploy --at` uses it, and after that it is good for nothing.
        #[arg(long)]
        secret: PathBuf,
    },
    /// Deploy a program for good: nobody can change it, take it back or have the lamports again.
    Deploy {
        #[command(flatten)]
        at: At,
        file: PathBuf,
        /// The secret of the account that pays.
        #[arg(long)]
        key_file: PathBuf,
        /// Another number is another address of the same program.
        #[arg(long, default_value_t = 0, conflicts_with = "reserved")]
        number: u64,
        /// The secret that `reserve` wrote.
        #[arg(long = "at")]
        reserved: Option<PathBuf>,
        /// Lamports that it may cost. Without this it says what it costs and stops.
        #[arg(long)]
        pay: Option<u64>,
    },
    /// Send a program one instruction.
    Call(Call),
    /// The programs that were deployed on the network, or one of them.
    Show {
        #[command(flatten)]
        at: At,
        program: Option<String>,
    },
    /// The owner, lamports and data of an account.
    Account {
        #[command(flatten)]
        at: At,
        address: String,
        /// Verify the account against the vault root read independently over Solana RPC.
        #[arg(long)]
        settled: bool,
        /// Read another address at that same root. May be repeated.
        #[arg(long, requires = "settled")]
        also: Vec<String>,
    },
}

#[derive(Debug, Args)]
pub struct Call {
    #[command(flatten)]
    at: At,
    program: String,
    /// The instruction's accounts in order: an address, `payer` or `system`, and after it `:w` where the program may write to it, `:s` where it signs, `:ws` for both.
    #[arg(long = "account")]
    accounts: Vec<String>,
    /// The instruction's data in hex.
    #[arg(long, default_value = "")]
    data: String,
    /// The Solana key that pays the fee and signs first.
    #[arg(long)]
    payer: PathBuf,
    /// Keys of the other accounts that sign.
    #[arg(long = "signer")]
    signers: Vec<PathBuf>,
}

/// An address in base58, as Solana writes it, or in hex, as the ledger does.
fn address(s: &str) -> Result<[u8; 32], String> {
    if s.len() == 64 && let Ok(b) = hex::decode(s) {
        return Ok(b.try_into().expect("32 bytes"));
    }
    s.parse::<Pubkey>().map(|a| a.to_bytes()).map_err(|_| format!("not an address: {s}"))
}

fn shown(a: &[u8; 32]) -> String {
    Pubkey::new_from_array(*a).to_string()
}

fn read(path: &Path) -> Result<Vec<u8>, String> {
    fs::read(path).map_err(|e| format!("{}: {e}", path.display()))
}

/// One account of an instruction: its address, and whether it signs and is written.
fn account(s: &str, payer: &[u8; 32]) -> Result<([u8; 32], bool, bool), String> {
    let (name, flags) = s.split_once(':').unwrap_or((s, ""));
    if !matches!(flags, "" | "w" | "s" | "ws" | "sw") {
        return Err(format!("{s}: after the address goes :w, :s or :ws"));
    }
    let k = match name {
        "payer" => *payer,
        "system" => [0; 32],
        a => address(a)?,
    };
    Ok((k, flags.contains('s'), flags.contains('w')))
}

fn say(v: &Value) {
    println!("{}", serde_json::to_string_pretty(v).expect("JSON"));
}

const FROZEN: &str = "If the vault of this network ever freezes, lamports in accounts that a program made on the ledger, and in the program's own account, cannot be taken out of it.";

fn priced(file: &Path, number: u64, at: Option<Root>) -> Result<(Vec<u8>, crate::book::deployments::Quote), String> {
    let elf = read(file)?;
    let (_, q) = quote(&elf, number, at)?;
    eprintln!("{} bytes, sBPF version {}, at {}", q.bytes, q.version, shown(&address_of(&q.account)));
    eprintln!("costs {} lamports, which are not given back, and can never be changed", q.price);
    if !q.lacks.is_empty() {
        eprintln!("the ledger does not answer {}: a run that comes to one of them fails", q.lacks.join(", "));
    }
    eprintln!("{FROZEN}");
    Ok((elf, q))
}

fn read_opening(view: &Value) -> Result<(Account, Opening), String> {
    if view.is_null() {
        return Err("the node supplied no account at this address".into());
    }
    let bytes = unhex("account", text(view, "account_hex")?)?;
    let mut rest = bytes.as_slice();
    let record = Account::read(&mut rest).filter(|_| rest.is_empty()).ok_or("invalid program account")?;
    let opening = Opening::from_bytes(&unhex("opening", text(view, "opening_hex")?)?).ok_or("invalid program opening")?;
    Ok((record, opening))
}

/// The record commits to a digest. Check the account bytes behind that
/// digest before showing them, including the crossing number when present.
fn native_view(who: &[u8; 32], view: &Value, record: &Account) -> Result<Value, String> {
    use crate::book::Held;
    use crate::bounty::num;
    use dsig_solana_wire::ledger_run::EMPTY_DATA;
    use panzk_zkvm::solana_squared::step::wide;

    let Account::Svm { lamports, token: None, data } = record else {
        return Err("expected a native wallet or program-owned data account".into());
    };
    if unhex("key", text(view, "key_hex")?)?.as_slice() != who || num(view, "lamports")? != *lamports {
        return Err("account address or balance disagrees with the opened record".into());
    }
    let mut row = json!({
        "address": shown(who), "lamports": lamports.to_string(),
        "owner": null, "data_hex": null, "number": null,
    });
    if view["owner_hex"].is_null() && view["data_hex"].is_null() && view["number"].is_null() {
        if *data != wide(&EMPTY_DATA) { return Err("missing owner and account data".into()); }
    } else {
        let held = Held {
            owner: unhex("owner", text(view, "owner_hex")?)?.try_into().map_err(|_| "invalid owner length")?,
            data: unhex("data", text(view, "data_hex")?)?,
            mark: if view["number"].is_null() { Held::BORN } else { num(view, "number")? },
        };
        if wide(&held.digest()) != *data {
            return Err("owner, data or crossing number disagrees with the opened record".into());
        }
        row["owner"] = json!(shown(&held.owner));
        row["data_hex"] = json!(hex::encode(held.data.as_slice()));
        row["number"] = json!(held.came().map(|n| n.to_string()));
    }
    Ok(row)
}

/// All rows must open at the same independent L1 observation. If the
/// vault advances during the reads, discard the entire previous set.
fn settled_accounts(
    addresses: &[[u8; 32]],
    mut fetch: impl FnMut(&[u8; 32]) -> Result<Value, String>,
    mut observe: impl FnMut() -> Result<(u64, Vec<u8>), String>,
) -> Result<(Vec<Value>, u64, Vec<u8>), String> {
    if addresses.is_empty() { return Err("expected an account address".into()); }
    for attempt in 0..4 {
        if attempt > 1 {
            std::thread::sleep(std::time::Duration::from_millis(200));
        }
        let mut rows = Vec::with_capacity(addresses.len());
        let mut roots = Vec::with_capacity(addresses.len());
        for who in addresses {
            let view = fetch(who)?;
            let (record, opening) = read_opening(&view)?;
            let root = opening.root(&key_of(who), &record).ok_or("invalid account opening")?;
            rows.push(native_view(who, &view, &record)?);
            roots.push(root);
        }
        let (settlements, state) = observe()?;
        let root = narrow(state.as_slice().try_into().map_err(|_| "invalid vault state length")?).ok_or("invalid step ledger root")?;
        if roots.iter().all(|r| *r == root) {
            return Ok((rows, settlements, state));
        }
    }
    Err("the account openings do not match the same settled vault root".into())
}

/// The light client names a logical batch. A custody vault counts settlements,
/// which can each cover several batches. Match the opening to the full state
/// observed on L1, even if both readers happen to report the same number.
fn verify_settled(
    program: &[u8; 32],
    file: &[u8],
    mut account: impl FnMut() -> Result<Value, String>,
    mut observe: impl FnMut() -> Result<(u64, Vec<u8>), String>,
) -> Result<(Root, u64, Vec<u8>), String> {
    let key = key_of(program);
    let mut attempt = 0;
    loop {
        if attempt > 1 {
            std::thread::sleep(std::time::Duration::from_millis(200));
        }
        let view = account()?;
        let (record, opening) = read_opening(&view)?;
        let (settlements, state) = observe()?;
        let root = narrow(state.as_slice().try_into().map_err(|_| "invalid vault state length")?).ok_or("invalid step ledger root")?;
        match check_program(&key, file, &record, &opening, &root) {
            Ok(checked) => return Ok((checked.name, settlements, state)),
            Err(e) if attempt == 3 || opening.root(&key, &record) == Some(root) => return Err(e),
            // One reader may have advanced since the other was sampled.
            Err(_) => attempt += 1,
        }
    }
}

impl Operation {
    pub fn run(self) -> Result<(), String> {
        match self {
            Operation::Check { file, number } => {
                let (_, q) = priced(&file, number, None)?;
                say(&serde_json::to_value(q).map_err(|e| e.to_string())?);
                Ok(())
            }
            Operation::Verify { at, program, file } => {
                let key = address(&program)?;
                let elf = read(&file)?;
                let manifest = NetworkManifest::load(&at.network)?;
                let l1 = SolanaRpcL1Client::from_manifest(&manifest, None, None)?;
                let desk = Desk::from_manifest(&manifest, at.node.as_deref())?;
                let path = format!("/light/account/{}", hex::encode(key));
                let (name, settlements, root) = verify_settled(&key, &elf, || desk.ask(&path, None), || {
                    let v = l1.observe_vault()?;
                    Ok((v.seq, v.state))
                })?;
                say(&json!({
                    "address": shown(&key), "name_hex": hex::encode(address_of(&name)),
                    "vault": shown(&manifest.vault_address()?), "settlements": settlements.to_string(),
                    "ledger_root_hex": hex::encode(root),
                }));
                Ok(())
            }
            Operation::Reserve { at, secret } => {
                let desk = Desk::new(&at)?;
                if secret.exists() {
                    return Err(format!("{} is there already", secret.display()));
                }
                write_secret_0600(&secret, &fresh_secret()?)?;
                let h = Holder::load(&secret, &desk.inst)?;
                h.opened()?;
                desk.act("/submit", |_| Ok(MempoolAction::CreateAccount { vk: h.first, commitment: PLAIN, number: 0, signer_pubkey_hex: None }))?;
                println!("{}", shown(&address_of(&h.account)));
                Ok(())
            }
            Operation::Deploy { at, file, key_file, number, reserved, pay } => {
                let desk = Desk::new(&at)?;
                let who = Holder::load(&key_file, &desk.inst)?;
                let place = reserved.map(|p| Holder::load(&p, &desk.inst)).transpose()?;
                let (elf, q) = priced(&file, number, place.as_ref().map(|p| p.account))?;
                let price = deployed::price(elf.len());
                let there = desk.ask(DEPLOYED, None)?;
                if there["runs"] != true {
                    return Err(crate::book::deployments::NO_PROGRAMS.into());
                }
                if there["calls"] != true {
                    eprintln!("the proof of this network's batches does not take calls of programs yet: until it does, nobody can call this one");
                }
                if pay.is_none_or(|most| most < price) {
                    return Err(format!("nothing was sent: say --pay {price} to deploy it"));
                }
                let elf_hex = hex::encode(&elf);
                let accounts = std::iter::once(who.account).chain(place.iter().map(|p| p.account)).collect::<Vec<_>>();
                let tx = tx_of(&q.salt, &[], accounts.into_iter());
                let made = who.send(|choice| desk.act(DEPLOY, |slot| {
                    let (v, before) = desk.account(&who.account)?;
                    let turn = who.turn(&v, choice)?;
                    let leg = Claim::Leg { tx, key: who.account, commitment: before, moves: Moves::lamports(-(price as i64)), before, vk: turn.vk(), nonce: turn.nonce, slot };
                    let auth_hex = turn.sign(&leg.digest(&desk.inst).ok_or("a leg")?)?;
                    let at = place.as_ref().map(|p| {
                        let (v, before) = desk.account(&p.account)?;
                        let (auth_hex, key_auth_hex) = p.gives_up(&v, &deployed::vk(), |nonce, vk| Claim::Leg { tx, key: p.account, commitment: q.name, moves: Moves::lamports(0), before, vk, nonce, slot })?;
                        Ok::<_, String>(ReservedAddress { account: p.account, auth_hex, key_auth_hex })
                    }).transpose()?;
                    Ok(turn.then(MempoolAction::DeployProgram {
                        elf_hex: elf_hex.clone(), number, fee: price, payer: who.account, payer_new_commitment: before, auth_hex, signer_pubkey_hex: None, at,
                    }))
                }))?;
                say(&made);
                println!("{}", shown(&address_of(&q.account)));
                Ok(())
            }
            Operation::Call(c) => c.run(),
            Operation::Show { at, program } => {
                let desk = Desk::new(&at)?;
                let path = program.map(|p| address(&p).map(|a| format!("{DEPLOYED}/{}", hex::encode(a)))).transpose()?;
                let mut v = desk.ask(path.as_deref().unwrap_or(DEPLOYED), None)?;
                if v.is_null() {
                    return Err("no program was deployed there".into());
                }
                if let Some(o) = v.as_object_mut() {
                    o.remove("elf_hex");
                }
                say(&v);
                Ok(())
            }
            Operation::Account { at, address: a, settled, also } => {
                if settled {
                    let addresses = std::iter::once(&a).chain(&also).map(|s| address(s)).collect::<Result<Vec<_>, _>>()?;
                    let m = NetworkManifest::load(&at.network)?;
                    let l1 = SolanaRpcL1Client::from_manifest(&m, None, None)?;
                    let execution = crate::l1::execution_name(&m)?;
                    let desk = Desk::from_manifest(&m, at.node.as_deref())?;
                    let (accounts, settlements, root) = settled_accounts(&addresses,
                        |who| desk.ask(&format!("/light/account/{}", hex::encode(who)), None),
                        || {
                            let v = l1.observe_vault()?;
                            crate::l1::is_opened_for(&execution, &v)?;
                            Ok((v.seq, v.state))
                        },
                    )?;
                    say(&json!({
                        "vault": shown(&m.vault_address()?), "settlements": settlements.to_string(),
                        "ledger_root_hex": hex::encode(root), "accounts": accounts,
                    }));
                    return Ok(());
                }
                let v = Desk::new(&at)?.ask(&format!("/light/account/{}", hex::encode(address(&a)?)), None)?;
                if v.is_null() {
                    return Err("nothing is at that address".into());
                }
                let owner = v["owner_hex"].as_str().map(address).transpose()?.map(|o| shown(&o));
                say(&json!({ "lamports": v["lamports"], "owner": owner, "data_hex": v["data_hex"] }));
                Ok(())
            }
        }
    }
}

impl Call {
    fn run(self) -> Result<(), String> {
        let chain = NetworkManifest::load(&self.at.network)?.solana_chain()?.ok_or("this network runs no Solana programs")?;
        let payer = load_ed25519_signing_key(&self.payer)?;
        let me = payer.verifying_key().to_bytes();
        let accounts = self.accounts.iter().map(|s| account(s, &me)).collect::<Result<_, _>>()?;
        let i = Instruction { program: address(&self.program)?, accounts, data: unhex("--data", &self.data)? };
        // Two equal instructions are two messages by this number.
        let nonce = u64::from_le_bytes(fresh_secret()?[..8].try_into().expect("8 bytes"));
        let m = message(&chain, nonce, &me, &[i]);
        let mut keys: Vec<SigningKey> = self.signers.iter().map(|p| load_ed25519_signing_key(p)).collect::<Result<_, _>>()?;
        keys.push(payer);
        let signs = |k: &[u8; 32]| {
            let by = keys.iter().find(|s| s.verifying_key().to_bytes() == *k).ok_or_else(|| format!("{} signs, and no --signer has its key", shown(k)))?;
            Ok(hex::encode(by.sign(&m).to_bytes()))
        };
        let signatures_hex = message_accounts(&m)?.iter().take(m[0] as usize).map(signs).collect::<Result<_, String>>()?;
        say(&Desk::new(&self.at)?.act("/submit", |_| Ok(MempoolAction::Message { message_hex: hex::encode(&m), signatures_hex: Clone::clone(&signatures_hex) }))?);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verify_uses_the_local_program_and_the_vault_root() {
        use panzk_zkvm::solana_squared::step::{Ledger, account};

        let file = include_bytes!("../../../../solana-lift/programs/spl_token.so");
        let name = deployed::check(file).unwrap().name;
        // A reserved address need not be derived from this program's name.
        let address = [0x55; 32];
        let key = key_of(&address);
        let record = account(&deployed::vk(), &name);
        let ledger = Ledger::genesis(vec![(key, record.clone())], &[]).unwrap();
        let mut view = json!({
            "account_hex": hex::encode(record.to_bytes()), "opening_hex": hex::encode(ledger.open(&key).to_bytes()),
            "name_hex": "unrelated", "elf_hex": "00",
        });
        let root = ledger.commitment();
        let verified_name = |k: &[u8; 32], elf: &[u8], v: &Value, state: &[u8]| {
            verify_settled(k, elf, || Ok(v.clone()), || Ok((1, state.to_vec()))).map(|r| r.0)
        };
        assert_eq!(verified_name(&address, file, &view, &root), Ok(name));
        assert!(verified_name(&address, b"no ELF", &view, &root).is_err());
        assert!(verified_name(&[0x56; 32], file, &view, &root).is_err());
        assert!(verified_name(&address, file, &view, &root[..32]).is_err());
        for byte in [0, 49] {
            let mut other = root;
            other[byte] ^= 1;
            assert!(verified_name(&address, file, &view, &other).is_err());
        }
        // The same program after a different account was opened. A stale opening
        // fails even if its reported sequence was edited to match the vault.
        let newer = Ledger::genesis(vec![(key, record.clone()), (key_of(&[0x56; 32]), record.clone())], &[]).unwrap();
        // One single batch followed by a span of eight, as in custody_span_settles_01_and_08_closed_batches.
        view["seq"] = json!("0");
        let mut fresh = view.clone();
        fresh["seq"] = json!("1");
        let newest = (2, newer.commitment().to_vec());
        assert!(verify_settled(&address, file, || Ok(fresh.clone()), || Ok(newest.clone())).is_err());
        fresh["seq"] = json!("8");
        fresh["opening_hex"] = json!(hex::encode(newer.open(&key).to_bytes()));
        let mut views = [view.clone(), fresh.clone()].into_iter();
        let mut vaults = [(1, root.to_vec()), newest.clone()].into_iter();
        let want = (name, newest.0, newest.1.clone());
        assert_eq!(verify_settled(&address, file, || Ok(views.next().unwrap()), || Ok(newest.clone())), Ok(want.clone()));
        assert_eq!(verify_settled(&address, file, || Ok(fresh.clone()), || Ok(vaults.next().unwrap())), Ok(want));
        view["account_hex"] = json!(format!("{}00", hex::encode(record.to_bytes())));
        assert!(verified_name(&address, file, &view, &root).is_err());
    }

    #[test]
    fn settled_read_requires_one_root_and_the_committed_data() {
        use crate::book::Held;
        use panzk_zkvm::solana_squared::step::{Batch, Ledger, wide};
        let (program, wallet, born) = ([41; 32], [42; 32], [43; 32]);
        let held = Held { owner: [7; 32], data: vec![9, 1, 2], mark: 1 };
        let local = Held { owner: [8; 32], data: vec![], mark: Held::BORN };
        let account = |h: &Held| Account::Svm { lamports: 0, token: None, data: wide(&h.digest()) };
        let initial = Ledger::genesis(vec![(key_of(&program), account(&held)), (key_of(&born), account(&local))], &[]).unwrap();
        let mut batch = Batch::new([1; 4], &initial);
        batch.deposit(key_of(&program), 5_000_000).unwrap();
        batch.deposit(key_of(&wallet), 4_995_000).unwrap();
        let ledger = batch.ledger();
        let root = ledger.commitment().to_vec();
        let view = |l: &Ledger, who: &[u8; 32], held: Option<&Held>| {
            let k = key_of(who);
            let record = l.get(&k).unwrap();
            let Account::Svm { lamports, .. } = record else { unreachable!() };
            json!({
                "seq": "91", "key_hex": hex::encode(who), "lamports": lamports.to_string(),
                "account_hex": hex::encode(record.to_bytes()), "opening_hex": hex::encode(l.open(&k).to_bytes()),
                "owner_hex": held.map(|h| hex::encode(h.owner)), "data_hex": held.map(|h| hex::encode(&h.data)),
                "number": held.map(|h| h.mark.to_string()),
            })
        };
        let first = view(ledger, &program, Some(&held));
        let second = view(ledger, &wallet, None);
        let third = view(ledger, &born, Some(&local));
        let mut probes = 0;
        let (rows, n, state) = settled_accounts(&[program, wallet, born], |key| {
            probes += 1;
            if probes == 1 { return Ok(view(&initial, &program, Some(&held))); }
            Ok(if key == &program { first.clone() } else if key == &wallet { second.clone() } else { third.clone() })
        }, || Ok((2, root.clone()))).unwrap();
        assert_eq!(probes, 6);
        assert_eq!((n, state), (2, root.clone()));
        assert_eq!(rows[0]["data_hex"], "090102");
        assert_eq!(rows[0]["number"], "1");
        assert_eq!(rows[1]["lamports"], "4995000");
        assert!(rows[1]["owner"].is_null());
        assert!(rows[2]["number"].is_null());
        assert_eq!(rows[2]["owner"], shown(&local.owner));
        let read = |v: &Value, state: &[u8]| settled_accounts(&[program], |_| Ok(v.clone()), || Ok((91, state.to_vec())));
        for (field, altered) in [
            ("lamports", json!("4999999")), ("owner_hex", json!(hex::encode([8; 32]))),
            ("key_hex", json!(hex::encode(wallet))), ("number", json!("2")), ("data_hex", json!("090103")),
            ("number", Value::Null), ("opening_hex", second["opening_hex"].clone()),
            ("account_hex", json!(format!("{}00", first["account_hex"].as_str().unwrap()))),
        ] {
            let mut wrong = first.clone();
            wrong[field] = altered;
            assert!(read(&wrong, &root).is_err(), "accepted {field}");
        }
        assert!(read(&Value::Null, &root).is_err());
        assert!(read(&first, &root[..32]).is_err());
        let mut wrong = root.clone();
        wrong[49] ^= 1;
        assert!(read(&first, &wrong).is_err());
        assert!(read(&view(&initial, &program, Some(&held)), &root).is_err());
    }

    #[test]
    fn accounts_are_read_as_they_are_written() {
        let me = [7; 32];
        let a = [9; 32];
        assert_eq!(account("payer:ws", &me), Ok((me, true, true)));
        assert_eq!(account("system", &me), Ok(([0; 32], false, false)));
        assert_eq!(account(&format!("{}:w", shown(&a)), &me), Ok((a, false, true)));
        assert_eq!(account(&hex::encode(a), &me), Ok((a, false, false)));
        assert!(account("payer:x", &me).is_err() && account("nobody", &me).is_err());
    }
}
