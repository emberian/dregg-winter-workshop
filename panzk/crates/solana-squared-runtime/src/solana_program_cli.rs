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
use crate::bounty::{At, Desk, num, text};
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

/// Read only the account and its opening from the light client. The root comes from the vault
/// and the program from the caller's file, even when the node also supplies a name or an ELF.
fn verified_name(program: &[u8; 32], file: &[u8], view: &Value, state: &[u8]) -> Result<Root, String> {
    let state = state.try_into().map_err(|_| "invalid vault state length")?;
    let root = narrow(state).ok_or("invalid step ledger root")?;
    let bytes = unhex("account", text(view, "account_hex")?)?;
    let mut rest = bytes.as_slice();
    let account = Account::read(&mut rest).filter(|_| rest.is_empty()).ok_or("invalid program account")?;
    let opening = Opening::from_bytes(&unhex("opening", text(view, "opening_hex")?)?).ok_or("invalid program opening")?;
    Ok(check_program(&key_of(program), file, &account, &opening, &root)?.name)
}

/// A light view names its last batch, the vault counts batches. While the two
/// are catching up, refresh the older side. Equal numbers never replace the
/// check of the opening against the full root.
fn verify_settled(
    program: &[u8; 32],
    file: &[u8],
    mut account: impl FnMut() -> Result<Value, String>,
    mut observe: impl FnMut() -> Result<(u64, Vec<u8>), String>,
) -> Result<(Root, u64, Vec<u8>), String> {
    let mut view = account()?;
    let (mut settled, mut root) = observe()?;
    let mut retries = 0;
    loop {
        if view.is_null() {
            return Err("the node supplied no account at this address".into());
        }
        let seen = num(&view, "seq")?.checked_add(1).ok_or("invalid account batch")?;
        if seen == settled {
            let name = verified_name(program, file, &view, &root)?;
            return Ok((name, settled, root));
        }
        if retries == 3 {
            return Err(format!("the node has {seen} batches and the vault has settled {settled}. Try again when they agree"));
        }
        if retries > 0 {
            std::thread::sleep(std::time::Duration::from_millis(200));
        }
        retries += 1;
        if seen < settled {
            view = account()?;
        } else {
            (settled, root) = observe()?;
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
                let (name, batches, root) = verify_settled(&key, &elf, || desk.ask(&path, None), || {
                    let v = l1.observe_vault()?;
                    Ok((v.seq, v.state))
                })?;
                say(&json!({
                    "address": shown(&key), "name_hex": hex::encode(address_of(&name)),
                    "vault": shown(&manifest.vault_address()?), "settled_batches": batches.to_string(),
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
            Operation::Account { at, address: a } => {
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
        view["seq"] = json!("3");
        let mut fresh = view.clone();
        fresh["seq"] = json!("4");
        let newest = (5, newer.commitment().to_vec());
        assert!(verify_settled(&address, file, || Ok(fresh.clone()), || Ok(newest.clone())).is_err());
        fresh["opening_hex"] = json!(hex::encode(newer.open(&key).to_bytes()));
        let mut views = [view.clone(), fresh.clone()].into_iter();
        let mut vaults = [(4, root.to_vec()), newest.clone()].into_iter();
        let want = (name, newest.0, newest.1.clone());
        assert_eq!(verify_settled(&address, file, || Ok(views.next().unwrap()), || Ok(newest.clone())), Ok(want.clone()));
        assert_eq!(verify_settled(&address, file, || Ok(fresh.clone()), || Ok(vaults.next().unwrap())), Ok(want));
        view["account_hex"] = json!(format!("{}00", hex::encode(record.to_bytes())));
        assert!(verified_name(&address, file, &view, &root).is_err());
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
