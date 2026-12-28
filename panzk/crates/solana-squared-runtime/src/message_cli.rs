// SPDX-License-Identifier: AGPL-3.0-or-later
//! Call a Solana program of the ledger. The message goes into the inbox of the network's vault, in a transaction that its signer signs on Solana, so no node can
//! leave it out or change it. A node is asked first whether the message runs and has a proof.

use std::path::PathBuf;
use std::time::{Duration, Instant};

use clap::Subcommand;
use dsig_solana_wire::bridge_vault::Header;
use panzk_zkvm::solana_squared::evidence::{Exit, Instruction, message};
use serde_json::{Value, json};
use solana_address::Address as Pubkey;
use solana_signer::Signer as _;

use crate::bounty::{At, Desk, num, text};
use crate::config::{NetworkManifest, load_solana_keypair};
use crate::l1::{L1Rpc, SolanaRpcL1Client, VaultClient};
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
    /// Preview or post two instructions to the same program on the isolated test network.
    #[cfg(feature = "node-tests")]
    Pair {
        #[arg(long)]
        network: PathBuf,
        /// The existing System wallet that signs and pays once.
        #[arg(long)]
        key_file: PathBuf,
        #[arg(long, value_parser = address)]
        program: Pubkey,
        /// Accounts of the first instruction in order, with the same flags as message call.
        #[arg(long = "account")]
        accounts: Vec<String>,
        /// First instruction data in hex.
        #[arg(long)]
        data: String,
        /// Second instruction accounts in order. Repeated addresses are significant.
        #[arg(long = "then-account")]
        then_accounts: Vec<String>,
        /// Second instruction data in hex.
        #[arg(long)]
        then_data: String,
        /// Positive credit for the whole message in lamports.
        #[arg(long)]
        lamports: u64,
        /// Reuse the nonce from a preview to construct the same message. Random if omitted.
        #[arg(long)]
        nonce: Option<u64>,
        /// Report the bytes and the node's predicted effects without posting.
        #[arg(long)]
        dry_run: bool,
    },
    /// Where an entry of the vault's queue is: waiting, in a batch, or settled.
    Status {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        entry: u64,
        /// Look for a native refund still open in the custody outbox. Requires batch history and Solana RPC.
        #[arg(long)]
        refund: bool,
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

/// Return the position confirmed by Solana, even if the entry has
/// already been consumed or another call carries the same message.
pub fn enqueue<R: L1Rpc>(l1: &VaultClient<R>, me: &Address, lamports: u64, payload: &[u8]) -> Result<u64, String> {
    l1.enqueue_with_position(Kind::Public, *me, lamports, Some(*me), payload, None).map(|(seq, _)| seq)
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

/// First batch whose exclusive inbox cursor passed this entry. Several
/// batches may have identical cursors, or one proof may cover many batches.
fn batch_of(entry: u64, last: u64, mut through: impl FnMut(u64) -> Result<u64, String>) -> Result<u64, String> {
    let (mut low, mut high) = (0, last);
    while low < high {
        let mid = low + (high - low) / 2;
        if through(mid)? > entry { high = mid } else { low = mid + 1 }
    }
    if through(low)? <= entry {
        return Err(format!("this node has no batch for entry {entry} yet"));
    }
    Ok(low)
}

/// The node supplies the BACK tag and entry number. Solana's outbox binds
/// the native payment and its position, and records whether it is still due.
/// A closed outbox has no payment left to show.
fn open_refund(m: &NetworkManifest, node: &str, desk: &Desk, entry: u64) -> Result<Option<Value>, String> {
    if !m.execution.custody_span() {
        return Err("refund lookup needs a proof custody span".into());
    }
    let l1 = SolanaRpcL1Client::from_manifest(m, None, None)?;
    let head = l1.head()?;
    if entry >= head.consumed { return Ok(None); }
    let vault = m.vault_address()?;
    let read = |seq| {
        let (header, exits, _) = crate::ops::paid_by(node, seq)?;
        if header.instance != vault || header.seq != seq {
            return Err("a header of another batch or vault".to_string());
        }
        Ok((header, exits))
    };
    let last = num(&desk.ask("/status", None)?, "certified_seq")?;
    refund_from_batches(&l1, entry, last, read)
}

fn refund_from_batches<R: L1Rpc>(
    l1: &VaultClient<R>, entry: u64, last: u64, read: impl Fn(u64) -> Result<(Header, Vec<Exit>), String>,
) -> Result<Option<Value>, String> {
    use dsig_solana_wire::ledger_run::BACK;
    let seq = batch_of(entry, last, |n| Ok(read(n)?.0.inbox))?;
    let Some(payout) = l1.settled_with(seq, read)? else { return Ok(None) };
    let mut matches = payout.own.clone().filter(|&i| {
        let x = &payout.exits[i];
        x.kind == BACK && x.data == [entry, 0, 0, 0]
    });
    let Some(i) = matches.next() else { return Ok(None) };
    if matches.next().is_some() { return Err("more than one return for the same entry".into()); }
    if !l1.unclaimed(payout.outbox, payout.exits.len())?.contains(&i) { return Ok(None); }
    let exit = &payout.exits[i];
    Ok(Some(json!({
        "batch": seq, "outbox": payout.outbox, "index": i, "lamports": exit.amount,
        "recipient": Pubkey::new_from_array(exit.recipient).to_string(),
    })))
}

#[test]
fn refund_batch_uses_the_first_strictly_larger_cursor() {
    let cursors = [0, 0, 2, 2, 2, 3, 3, 7];
    let find = |entry| batch_of(entry, 7, |n| Ok(cursors[n as usize]));
    for (entry, seq) in [2, 2, 5, 7, 7, 7, 7].into_iter().enumerate() {
        assert_eq!(find(entry as u64), Ok(seq));
    }
    assert!(find(7).is_err());
    assert_eq!(batch_of(0, 0, |_| Ok(2)), Ok(0));
    assert!(batch_of(0, 7, |_| Err("missing history".into())).is_err());
}

#[cfg(feature = "litesvm-backend")]
#[test]
fn refund_uses_its_batch_range_and_the_settlement_claim_bit() {
    use crate::cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
    use crate::config::{KeygenRoom, L1ExecutionKind};
    use crate::l1::{L1Adapter as _, clean};
    use crate::vault_program::LEAN;
    use dsig_solana_wire::{bridge_vault::HEADER_BYTES, claim_run::dg, ledger_run::Crossing};

    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        custody: true, pool: false, relays: Some(0), tickets: 0, ticket_bits: 0, max_seqs: 4, max_rounds: 1,
        execution: KeygenRoom::Pinned(L1ExecutionKind::custody_span_of(&hex::encode([1; 32])).unwrap()),
        batch_circuit: Some([1; 32]), escape_circuit: Some([2; 32]),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let m = &made.manifest;
    let l1 = bootstrap_l1_with_verifier(m, LEAN, &made.keys_dir, Some(LEAN)).unwrap();
    let reader = VaultClient::new(l1.rpc.clone(), m, None, None).unwrap();
    let (other, to) = (m.operator_pubkey().unwrap(), m.finder_pubkey().unwrap());
    for (who, amount) in [(other, 800), (other, 731), (to, 5007)] {
        l1.enqueue(Kind::Deposit, who, amount, Some(who), &[], None).unwrap();
    }

    // One fixture receipt, no prover. The vault writes the actual outbox
    // for seven exits from batch 0 and three from batch 1.
    let back = |who: Address, amount, entry| Exit::of(&Crossing::given_back(dg(&who), amount, entry));
    let mut exits = [Exit::pay(other, 100); 10];
    exits[7] = back(other, 731, 1);
    exits[8] = back(to, 5007, 2);
    let leaves = clean::leaves(&exits).unwrap();
    let frame = l1.settlement_frame([0x72; 32], &leaves, 3, None).unwrap();
    let p = m.custody.as_ref().unwrap();
    let payer = l1.payer_keypair().unwrap().pubkey().to_bytes();
    let receipt = frame.statement.to_verified_receipt(&p.batch_circuit, &[1; 32], &[2; 32], &payer);
    l1.rpc.put(&[0x81; 32], &p.decider, receipt.to_vec()).unwrap();
    l1.settle_receipt([0x81; 32], &frame).unwrap();

    let roots = [frame.statement.pre_root, [0x71; 32], frame.statement.post_root];
    let lookup = |entry, shown: &[Exit]| refund_from_batches(&reader, entry, 1, |seq| {
        let mut h = Header::from_bytes(&[0; HEADER_BYTES]);
        h.instance = l1.vault_address;
        h.seq = seq;
        h.prev_state[..32].copy_from_slice(&roots[seq as usize]);
        h.post_state[..32].copy_from_slice(&roots[seq as usize + 1]);
        h.inbox = if seq == 0 { 1 } else { 3 };
        let own = if seq == 0 { &shown[..7] } else { &shown[7..] };
        Ok((h, own.to_vec()))
    });

    // Entry 2 is local exit 1 but global exit 8, in a different bitmap byte.
    l1.claim_exit(0, &leaves, 1, None).unwrap();
    let snapshot = || (l1.balance(&to).unwrap(), l1.balance(&other).unwrap(), l1.rpc.spent(&l1.program_id).len());
    let before = snapshot();
    let expected = Some(json!({
        "batch": 1, "outbox": 0, "index": 8, "lamports": 5007, "recipient": Pubkey::new_from_array(to).to_string(),
    }));
    assert_eq!(lookup(0, &exits).unwrap(), None, "ordinary payments also have zero data");
    assert_eq!(lookup(2, &exits).unwrap(), expected);

    // Only the node associates a BACK with an entry. Even a matching
    // label in the other batch must neither conflict nor suffice.
    let mut shown = exits;
    shown[0] = back(other, 100, 2);
    assert_eq!(lookup(2, &shown).unwrap(), expected);
    shown[8] = Exit::pay(to, 5007);
    assert_eq!(lookup(2, &shown).unwrap(), None);
    shown = exits;
    shown[7] = back(other, 731, 2);
    assert!(lookup(2, &shown).is_err(), "two matches inside the batch are ambiguous");
    shown = exits;
    shown[8].amount += 1;
    assert!(lookup(2, &shown).is_err(), "the outbox binds the payment");
    assert_eq!(snapshot(), before);
    assert_eq!(l1.unclaimed(0, exits.len()).unwrap(), [0, 2, 3, 4, 5, 6, 7, 8, 9]);

    l1.claim_exit(0, &leaves, 8, None).unwrap();
    assert_eq!(lookup(2, &exits).unwrap(), None);
    assert_eq!(l1.balance(&to).unwrap(), before.0 + 5007);
    assert_eq!(l1.unclaimed(0, exits.len()).unwrap(), [0, 2, 3, 4, 5, 6, 7, 9]);
}

/// Bound both lists before calling the legacy short-vector encoder. The
/// message table merges privileges, but each instruction keeps its positions.
#[cfg(any(feature = "node-tests", test))]
fn pair_bytes(
    chain: &panzk_zkvm::solana_squared::evidence::Chain,
    nonce: u64, me: Address, program: Address, calls: [(&[String], &str); 2],
) -> Result<Vec<u8>, String> {
    use dsig_solana_wire::bridge_vault::MAX_INBOX_V3_PAYLOAD;
    if !chain.programs.deployed.iter().any(|(k, _)| *k == program) {
        return Err("expected a program named at startup".into());
    }
    let mut keys = std::collections::BTreeSet::from([me, program]);
    let mut instructions = Vec::with_capacity(2);
    for (i, (names, data)) in calls.into_iter().enumerate() {
        if names.len() >= 128 || data.len() > 2 * MAX_INBOX_V3_PAYLOAD {
            return Err(format!("instruction {} is too large for a paid pair", i + 1));
        }
        let accounts = names.iter().map(|s| account(s, &me)).collect::<Result<Vec<_>, _>>()?;
        keys.extend(accounts.iter().map(|a| a.0));
        let data = hex::decode(data).map_err(|e| format!("instruction {} data: {e}", i + 1))?;
        instructions.push(Instruction { program, accounts, data });
    }
    if keys.len() >= 128 { return Err("a paid pair has at most 127 distinct keys".into()); }
    let payload = message(chain, nonce, &me, &instructions);
    if payload.len() > MAX_INBOX_V3_PAYLOAD { return Err("pair exceeds the vault payload limit".into()); }
    Ok(payload)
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
        #[cfg(feature = "node-tests")]
        Operation::Pair { network, key_file, program, accounts, data, then_accounts, then_data, lamports, nonce, dry_run } => {
            use crate::core::executions::Profile;
            use crate::l1::{L1Adapter as _, execution_name, is_opened_for};
            let m = NetworkManifest::load(&network)?;
            if !Profile::local(&m)?.paired() {
                return Err("message pair needs the separate local paired installation".into());
            }
            if lamports == 0 { return Err("a paid pair needs a positive credit".into()); }
            let me = load_solana_keypair(&key_file)?.pubkey().to_bytes();
            let nonce = match nonce {
                Some(n) => n,
                None => crate::bounty::salt()?[0],
            };
            let chain = m.programs_chain()?;
            let bytes = pair_bytes(&chain, nonce, me, program.to_bytes(), [(&accounts, &data), (&then_accounts, &then_data)])?;
            let desk = Desk::from_manifest(&m, None)?;
            let mut preview = desk.ask("/messages/check", Some(&json!({ "message_hex": hex::encode(&bytes), "lamports": lamports })))?;
            let l1 = SolanaRpcL1Client::from_manifest(&m, Some(&key_file), None)?;
            let vault = l1.observe_vault()?;
            is_opened_for(&execution_name(&m)?, &vault)?;
            if vault.frozen || !vault.allow_forced_public_tx {
                return Err("the vault is closed to paid messages".into());
            }
            if dry_run {
                preview["nonce"] = json!(nonce.to_string());
                preview["message_hex"] = json!(hex::encode(&bytes));
                preview["lamports"] = json!(lamports);
                println!("{preview}");
            } else {
                let entry = enqueue(&l1, &me, lamports, &bytes)?;
                println!("{}", json!({
                    "entry": entry, "nonce": nonce.to_string(), "message_hex": hex::encode(&bytes),
                    "lamports": lamports, "units": preview["units"], "fee": preview["fee"]
                }));
            }
            Ok(())
        }
        Operation::Status { at, entry, refund } => {
            let m = NetworkManifest::load(&at.network)?;
            let desk = Desk::from_manifest(&m, at.node.as_deref())?;
            let mut v = desk.ask(&format!("/messages/{entry}"), None)?;
            if refund {
                if num(&v, "entry")? != entry { return Err("another inbox entry".into()); }
                let node = at.node.as_deref().unwrap_or(&m.light_client_url).trim_end_matches('/');
                v["open_refund"] = json!(open_refund(&m, node, &desk, entry)?);
            }
            println!("{v}");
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

#[test]
fn pair_keeps_both_account_orders_and_checks_both_inputs() {
    use panzk_zkvm::sbpf_zk_exec::{SbpfVersion, cpi::Program, insn};
    let me = [11; 32];
    let target = [22; 32];
    let key = [33; 32];
    let mut chain = crate::config::deployed_chain([44; 50], dsig_binfield::BinZkProfile::Common128, &[]).unwrap().unwrap();
    chain.programs.deployed.push((target, Program::new(SbpfVersion::V0, vec![insn::exit()], 0, vec![])));
    let address = Pubkey::new_from_array(key).to_string();
    let first = [format!("{address}:w"), "me:s".into()];
    let second = [address.clone(), "me:s".into(), address.clone()];
    let make = |names: &[String], data: &str| pair_bytes(&chain, 101, me, target, [(&first, "00"), (names, data)]);
    let expected = message(&chain, 101, &me, &[
        Instruction { program: target, accounts: vec![(key, false, true), (me, true, false)], data: vec![0] },
        Instruction { program: target, accounts: vec![(key, false, false), (me, true, false), (key, false, false)], data: vec![7] },
    ]);
    assert_eq!(make(&second, "07").unwrap(), expected);
    assert!(make(&[format!("{address}:s")], "07").is_err());
    assert!(make(&second, "0x07").is_err());
    assert!(make(&vec![address; 128], "07").is_err());
    assert!(make(&second, &"00".repeat(1 << 14)).is_err());
    assert!(pair_bytes(&chain, 101, me, target, [(&first, &"00".repeat(1800)), (&second, &"00".repeat(1800))]).is_err());
    assert!(pair_bytes(&chain, 101, me, [77; 32], [(&first, "00"), (&second, "07")]).is_err());
}
