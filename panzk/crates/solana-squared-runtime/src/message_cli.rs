// SPDX-License-Identifier: AGPL-3.0-or-later
//! Call a Solana program of the ledger. The message goes into the inbox of the network's vault, in a transaction that its signer signs on Solana, so no node can
//! leave it out or change it. A node is asked first whether the message runs and has a proof.

use std::path::PathBuf;
use std::time::{Duration, Instant};

use clap::Subcommand;
use panzk_zkvm::solana_squared::evidence::{Instruction, message};
use serde_json::{Value, json};
use solana_address::Address as Pubkey;
use solana_signer::Signer as _;

use crate::bounty::{At, Desk, num, text};
use crate::config::{NetworkManifest, load_solana_keypair};
use crate::l1::SolanaRpcL1Client;
use crate::l1::clean::Kind;

type Address = [u8; 32];

#[derive(Debug, Subcommand)]
pub enum Operation {
    /// Send a program one instruction.
    Call {
        #[command(flatten)]
        at: At,
        /// The Solana keypair that signs and pays, on Solana and below.
        #[arg(long)]
        key_file: PathBuf,
        #[arg(long, value_parser = address)]
        program: Pubkey,
        /// The instruction's accounts in its order, each as `<address>`, with `:w` if it is written, `:s` if it signs, or `:ws`. `me` is the key's own address, the only one that can sign.
        #[arg(long = "account")]
        accounts: Vec<String>,
        /// The instruction's data in hex.
        #[arg(long, default_value = "")]
        data: String,
        /// Lamports that go with the message to the key's own account below, which pays its fee.
        #[arg(long, default_value_t = 0)]
        lamports: u64,
        /// Only ask the node what the message would do.
        #[arg(long)]
        dry_run: bool,
        /// Wait until the batch that ran it is settled, for so many seconds at most.
        #[arg(long)]
        wait: Option<u64>,
    },
    /// Where an entry of the vault's queue is: waiting, in a batch, or settled.
    Status {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        entry: u64,
    },
}

fn address(s: &str) -> Result<Pubkey, String> {
    s.parse().map_err(|e| format!("{s}: {e}"))
}

/// An account of an instruction: its address, whether it signs, and whether it is written.
fn account(s: &str, me: &Address) -> Result<(Address, bool, bool), String> {
    let (key, how) = s.split_once(':').unwrap_or((s, ""));
    if how.chars().any(|c| !matches!(c, 'w' | 's')) {
        return Err(format!("{s}: write :w, :s or :ws after the address"));
    }
    let key = if key == "me" { *me } else { address(key)?.to_bytes() };
    let signs = how.contains('s');
    if signs && key != *me {
        return Err(format!("{s}: only the key itself signs a message for the ledger"));
    }
    Ok((key, signs, how.contains('w')))
}

/// Put `payload` into the queue of the vault of `m`, signed and paid for by `l1`'s payer `me`, and return the number of its entry.
pub fn enqueue(l1: &SolanaRpcL1Client, me: &Address, lamports: u64, payload: &[u8]) -> Result<u64, String> {
    let from = l1.head()?.total;
    l1.enqueue(Kind::Public, *me, lamports, Some(*me), payload, None)?;
    // Others may have put entries there in the same moment.
    for seq in from..l1.head()?.total {
        if l1.inbox_record(seq).is_ok_and(|r| r.payload == payload && r.recipient == *me) {
            return Ok(seq);
        }
    }
    Err("the transaction landed, and its entry is taken in already: look at the accounts".into())
}

fn wait(desk: &Desk, entry: u64, seconds: u64) -> Result<Value, String> {
    let begun = Instant::now();
    loop {
        // Whoever has just sent it may be ahead of the node.
        let v = desk.ask(&format!("/messages/{entry}"), None).unwrap_or(Value::Null);
        if v["status"] == "settled" {
            return Ok(v);
        }
        if begun.elapsed() >= Duration::from_secs(seconds) {
            return Err(format!("entry {entry} is not settled after {seconds} s: {v}"));
        }
        std::thread::sleep(Duration::from_secs(1));
    }
}

pub fn run(what: Operation) -> Result<(), String> {
    match what {
        Operation::Call { at, key_file, program, accounts, data, lamports, dry_run, wait: seconds } => {
            let (m, desk) = (NetworkManifest::load(&at.network)?, Desk::new(&at)?);
            let me = load_solana_keypair(&key_file)?.pubkey().to_bytes();
            let accounts = accounts.iter().map(|a| account(a, &me)).collect::<Result<_, _>>()?;
            let ix = Instruction { program: program.to_bytes(), accounts, data: hex::decode(&data).map_err(|e| format!("--data: {e}"))? };
            let nonce = crate::bounty::salt()?[0];
            let bytes = message(&m.programs_chain()?, nonce, &me, &[ix]);
            let would = desk.ask("/messages/check", Some(&json!({ "message_hex": hex::encode(&bytes), "lamports": lamports })))?;
            if dry_run {
                println!("{would}");
                return Ok(());
            }
            let l1 = SolanaRpcL1Client::from_manifest(&m, Some(&key_file), None)?;
            let entry = enqueue(&l1, &me, lamports, &bytes)?;
            let status = match seconds {
                Some(s) => wait(&desk, entry, s)?,
                None => json!({ "entry": entry, "status": "waiting" }),
            };
            println!("{}", json!({ "entry": num(&status, "entry")?, "status": text(&status, "status")?, "units": would["units"], "message_hex": hex::encode(&bytes) }));
            Ok(())
        }
        Operation::Status { at, entry } => {
            println!("{}", Desk::new(&at)?.ask(&format!("/messages/{entry}"), None)?);
            Ok(())
        }
    }
}

#[test]
fn only_the_key_itself_signs() {
    let me = [7; 32];
    let other = Pubkey::new_from_array([9; 32]).to_string();
    assert_eq!(account("me:ws", &me), Ok((me, true, true)));
    assert_eq!(account(&other, &me), Ok(([9; 32], false, false)));
    assert_eq!(account(&format!("{other}:w"), &me), Ok(([9; 32], false, true)));
    assert!(account(&format!("{other}:s"), &me).is_err());
    assert!(account("me:x", &me).is_err());
}
