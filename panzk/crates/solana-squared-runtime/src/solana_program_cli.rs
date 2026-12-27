// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared solana-program`: deploy a Solana program on a network that runs, call one, and read what is there.
//!
//! What is signed is made here out of the file and the network's manifest, and not of what a node says of them.

use std::fs;
use std::path::{Path, PathBuf};

use clap::{Args, Subcommand};
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::deployed;
use panzk_zkvm::solana_squared::evidence::{Instruction, message, message_accounts};
use panzk_zkvm::solana_squared::step::claims::Claim;
use panzk_zkvm::solana_squared::step::{Moves, Root, tx_of};
use serde_json::{Value, json};
use solana_address::Address as Pubkey;

use crate::book::deployments::{ReservedAddress, quote};
use crate::book::{PLAIN, address_of, unhex};
use crate::bounty::{At, Desk};
use crate::cli::fresh_secret;
use crate::config::{NetworkManifest, load_ed25519_signing_key, write_secret_0600};
use crate::front::{DEPLOY, DEPLOYED};
use crate::holder::Holder;
use crate::wire::MempoolAction;

#[derive(Debug, Subcommand)]
pub enum Operation {
    /// Say what a program's file would be on a network, and what it would cost. Nothing is sent.
    Check {
        file: PathBuf,
        #[arg(long, default_value_t = 0)]
        number: u64,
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

impl Operation {
    pub fn run(self) -> Result<(), String> {
        match self {
            Operation::Check { file, number } => {
                let (_, q) = priced(&file, number, None)?;
                say(&serde_json::to_value(q).map_err(|e| e.to_string())?);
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
