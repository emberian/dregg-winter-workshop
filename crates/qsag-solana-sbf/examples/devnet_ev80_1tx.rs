//! Live Solana Devnet `Everyday80-1TX` Post-Quantum Treasury Demo (`qsag-solana-sbf`).
//!
//! Reads `DEPLOYER_KEYPAIR` and `QSAG_PROGRAM_ID` from environment variables (never hardcoded,
//! never logs secret bytes!), strictly blocks Solana Mainnet-Beta, and executes:
//! 1. `INIT_PQ_TREASURY` (`op 0`): creates a 360-byte `PQVAULT2` PDA (`1,024` `h = 10` leaves,
//!    2-of-3 Cut-the-Hash `Rss256Engine` Mode 3B committee).
//! 2. System Program `Transfer`: deposits `10,000,000` lamports (`0.01 SOL`) into the vault PDA.
//! 3. `SPEND_ATOMIC_1TX` (`op 1`): settles a full `868 B` `JortsKeccak256` threshold signature
//!    in **1 single atomic transaction (`<= 1,113 B`, `< 90k CU` inside default 200k CU budget,
//!    `0` staging PDAs, `0` staging rent)**, returning all `10,000,000` lamports cleanly back to
//!    the deployer wallet.
//!
//! Usage:
//!   DEPLOYER_KEYPAIR=/path/to/deployer.json \
//!   QSAG_PROGRAM_ID=<DEVNET_PROGRAM_ID> \
//!   cargo run --manifest-path crates/qsag-solana-sbf/Cargo.toml --locked --release --example devnet_ev80_1tx

#[allow(dead_code)]
#[path = "../src/wire.rs"]
mod wire;

use qsag_core::{
    belt_latch::{BeltLatchFixedState, MemoryWal},
    jorts_keccak::{JortsKeccakProfile, JortsKeccakRssSigner, jorts_keccak_keygen_mpc},
    keccak_mpc::run_dealerless_rss_dkg_2of3,
    preprocessing::PartyPrivateRng,
    rss256::Rss256Engine,
};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::env;
use std::process::Command;
use std::thread;
use std::time::{Duration, Instant};
use wire::*;

const MAINNET_GENESIS: &str = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d";
const SYSTEM: Address = Address::new_from_array([0; 32]);
const DEPOSIT_LAMPORTS: u64 = 10_000_000; // 0.01 SOL, returned in full to deployer on spend!

fn rpc_call(url: &str, payload: &str) -> Result<String, String> {
    let mut backoff_ms = 500u64;
    for attempt in 0..6 {
        let out = Command::new("curl")
            .args([
                "-sS",
                "-X",
                "POST",
                "-H",
                "Content-Type: application/json",
                "--max-time",
                "30",
                "-d",
                payload,
                url,
            ])
            .output()
            .map_err(|e| format!("curl spawn failed: {e}"))?;
        if !out.status.success() {
            if attempt < 5 {
                thread::sleep(Duration::from_millis(backoff_ms));
                backoff_ms = (backoff_ms * 2).min(6_000);
                continue;
            }
            return Err(format!("curl failed: {}", String::from_utf8_lossy(&out.stderr)));
        }
        let body = String::from_utf8(out.stdout).map_err(|e| format!("utf8: {e}"))?;
        if (body.contains("429") || body.contains("Too Many Requests")) && attempt < 5 {
            thread::sleep(Duration::from_millis(backoff_ms));
            backoff_ms = (backoff_ms * 2).min(6_000);
            continue;
        }
        return Ok(body);
    }
    Err("RPC retries exhausted".into())
}

fn json_str_field<'a>(json: &'a str, key: &str) -> Option<&'a str> {
    let needle = format!("\"{key}\":\"");
    let start = json.find(&needle)? + needle.len();
    let rest = &json[start..];
    let end = rest.find('"')?;
    Some(&rest[..end])
}

fn json_u64_field(json: &str, key: &str) -> Option<u64> {
    let needle = format!("\"{key}\":");
    let start = json.find(&needle)? + needle.len();
    let rest = json[start..].trim_start();
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse().ok()
}

fn load_keypair_silent(path: &str) -> Result<Keypair, String> {
    let raw = std::fs::read_to_string(path).map_err(|e| format!("read keypair failed: {e}"))?;
    let mut bytes = Vec::with_capacity(64);
    for tok in raw
        .trim()
        .trim_start_matches('[')
        .trim_end_matches(']')
        .split(',')
    {
        let t = tok.trim();
        if !t.is_empty() {
            bytes.push(
                t.parse::<u8>()
                    .map_err(|_| "malformed keypair JSON byte".to_string())?,
            );
        }
    }
    if bytes.len() != 64 {
        return Err("keypair JSON must have exactly 64 bytes".into());
    }
    Keypair::try_from(bytes.as_slice()).map_err(|e| format!("invalid keypair: {e}"))
}

fn base64_encode(input: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(input.len().div_ceil(3) * 4);
    for chunk in input.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
        let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
        let n = (b0 << 16) | (b1 << 8) | b2;
        out.push(TABLE[((n >> 18) & 63) as usize] as char);
        out.push(TABLE[((n >> 12) & 63) as usize] as char);
        out.push(if chunk.len() > 1 {
            TABLE[((n >> 6) & 63) as usize] as char
        } else {
            '='
        });
        out.push(if chunk.len() > 2 {
            TABLE[(n & 63) as usize] as char
        } else {
            '='
        });
    }
    out
}

fn base64_decode(s: &str) -> Result<Vec<u8>, String> {
    fn val(b: u8) -> Option<u32> {
        match b {
            b'A'..=b'Z' => Some((b - b'A') as u32),
            b'a'..=b'z' => Some((b - b'a' + 26) as u32),
            b'0'..=b'9' => Some((b - b'0' + 52) as u32),
            b'+' => Some(62),
            b'/' => Some(63),
            _ => None,
        }
    }
    let bytes: Vec<u8> = s.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    if bytes.len() % 4 != 0 {
        return Err("bad base64 length".into());
    }
    let mut out = Vec::with_capacity(bytes.len() / 4 * 3);
    for c in bytes.chunks_exact(4) {
        let v0 = val(c[0]).ok_or("bad b64")?;
        let v1 = val(c[1]).ok_or("bad b64")?;
        let v2 = if c[2] == b'=' { 0 } else { val(c[2]).ok_or("bad b64")? };
        let v3 = if c[3] == b'=' { 0 } else { val(c[3]).ok_or("bad b64")? };
        let n = (v0 << 18) | (v1 << 12) | (v2 << 6) | v3;
        out.push(((n >> 16) & 0xff) as u8);
        if c[2] != b'=' {
            out.push(((n >> 8) & 0xff) as u8);
        }
        if c[3] != b'=' {
            out.push((n & 0xff) as u8);
        }
    }
    Ok(out)
}

fn base58_decode_32(s: &str) -> Result<[u8; 32], String> {
    const ALPHABET: &[u8] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let mut out = [0u8; 32];
    for ch in s.bytes() {
        let mut carry = ALPHABET
            .iter()
            .position(|&c| c == ch)
            .ok_or_else(|| format!("invalid base58 char in '{s}'"))? as u32;
        for byte in out.iter_mut().rev() {
            carry += (*byte as u32) * 58;
            *byte = (carry & 0xff) as u8;
            carry >>= 8;
        }
        if carry != 0 {
            return Err("base58 overflow".into());
        }
    }
    Ok(out)
}

fn get_blockhash(url: &str) -> Result<[u8; 32], String> {
    let body = rpc_call(
        url,
        r#"{"jsonrpc":"2.0","id":1,"method":"getLatestBlockhash","params":[{"commitment":"confirmed"}]}"#,
    )?;
    let bh = json_str_field(&body, "blockhash")
        .ok_or_else(|| format!("missing blockhash in {body}"))?;
    base58_decode_32(bh)
}

struct TxOutcome {
    sig: String,
    slot: u64,
    cu: u64,
    fee: u64,
    tx_bytes: usize,
}

fn send_and_finalize(
    url: &str,
    ixs: &[Instruction],
    payer: &Keypair,
) -> Result<TxOutcome, String> {
    let bh = get_blockhash(url)?;
    let tx = Transaction::new_signed_with_payer(ixs, Some(&payer.pubkey()), &[payer], bh.into());
    let wire = wincode::serialize(&tx).map_err(|e| format!("wincode serialize: {e}"))?;
    let tx_bytes = wire.len();
    if tx_bytes > 1232 {
        return Err(format!("tx size {tx_bytes} B exceeds Solana 1,232 B MTU!"));
    }
    let b64 = base64_encode(&wire);
    let req = format!(
        r#"{{"jsonrpc":"2.0","id":1,"method":"sendTransaction","params":["{b64}",{{"encoding":"base64","preflightCommitment":"confirmed","skipPreflight":false}}]}}"#
    );
    let resp = rpc_call(url, &req)?;
    if resp.contains("\"error\"") {
        return Err(format!("sendTransaction error: {resp}"));
    }
    let sig = json_str_field(&resp, "result")
        .ok_or_else(|| format!("missing sig in {resp}"))?
        .to_string();

    let start = Instant::now();
    let mut slot = 0u64;
    while start.elapsed() < Duration::from_secs(90) {
        let st_req = format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"getSignatureStatuses","params":[["{sig}"],{{"searchTransactionHistory":true}}]}}"#
        );
        let st = rpc_call(url, &st_req)?;
        if st.contains("\"err\":{") || st.contains("\"err\":[") {
            return Err(format!("tx {sig} failed on-chain: {st}"));
        }
        if st.contains("\"confirmationStatus\":\"finalized\"") {
            slot = json_u64_field(&st, "slot").unwrap_or(0);
            break;
        }
        thread::sleep(Duration::from_millis(800));
    }
    if slot == 0 {
        return Err(format!("timed out waiting for finalized tx {sig}"));
    }

    let mut cu = 0u64;
    let mut fee = 5_000u64;
    for _ in 0..10 {
        let tx_req = format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"getTransaction","params":["{sig}",{{"encoding":"json","commitment":"finalized","maxSupportedTransactionVersion":0}}]}}"#
        );
        let tx_json = rpc_call(url, &tx_req)?;
        if !tx_json.contains("\"result\":null") {
            cu = json_u64_field(&tx_json, "computeUnitsConsumed").unwrap_or(0);
            fee = json_u64_field(&tx_json, "fee").unwrap_or(5_000);
            break;
        }
        thread::sleep(Duration::from_millis(400));
    }

    Ok(TxOutcome {
        sig,
        slot,
        cu,
        fee,
        tx_bytes,
    })
}

fn fetch_account_data(url: &str, pubkey: &Address) -> Result<Vec<u8>, String> {
    let req = format!(
        r#"{{"jsonrpc":"2.0","id":1,"method":"getAccountInfo","params":["{pubkey}",{{"encoding":"base64","commitment":"finalized"}}]}}"#
    );
    let body = rpc_call(url, &req)?;
    let needle = "\"data\":[\"";
    let start = body
        .find(needle)
        .ok_or_else(|| format!("account {pubkey} missing data in {body}"))?
        + needle.len();
    let end = body[start..].find('"').ok_or("unterminated base64")?;
    base64_decode(&body[start..start + end])
}

fn system_transfer_ix(from: Address, to: Address, lamports: u64) -> Instruction {
    let mut data = Vec::with_capacity(12);
    data.extend_from_slice(&2u32.to_le_bytes());
    data.extend_from_slice(&lamports.to_le_bytes());
    Instruction {
        program_id: SYSTEM,
        accounts: vec![AccountMeta::new(from, true), AccountMeta::new(to, false)],
        data,
    }
}

fn make_rss_engine(tag: u8) -> Rss256Engine {
    let sid = [tag; 32];
    let mut rngs: [PartyPrivateRng; 3] = core::array::from_fn(|p| {
        PartyPrivateRng::from_seed([tag ^ ((p as u8) << 4); 32], b"qsag-devnet-ev80")
    });
    let (keys, _) = run_dealerless_rss_dkg_2of3(sid, 32, &mut rngs).unwrap();
    Rss256Engine::new(sid, keys, rngs).unwrap()
}

fn main() -> Result<(), String> {
    let rpc_url =
        env::var("RPC_URL").unwrap_or_else(|_| "https://api.devnet.solana.com".to_string());
    if rpc_url.to_ascii_lowercase().contains("mainnet") {
        return Err(format!("REFUSED: mainnet RPC URL forbidden: {rpc_url}"));
    }
    let keypair_path =
        env::var("DEPLOYER_KEYPAIR").map_err(|_| "set DEPLOYER_KEYPAIR env var")?;
    let program_str =
        env::var("QSAG_PROGRAM_ID").map_err(|_| "set QSAG_PROGRAM_ID env var")?;
    let program: Address = program_str
        .parse()
        .map_err(|e| format!("invalid QSAG_PROGRAM_ID: {e}"))?;

    let genesis_resp = rpc_call(
        &rpc_url,
        r#"{"jsonrpc":"2.0","id":1,"method":"getGenesisHash","params":[]}"#,
    )?;
    let genesis_hash = json_str_field(&genesis_resp, "result")
        .ok_or_else(|| format!("bad getGenesisHash: {genesis_resp}"))?;
    if genesis_hash == MAINNET_GENESIS {
        return Err("REFUSED: cluster genesis hash is Solana Mainnet-Beta!".into());
    }

    let payer = load_keypair_silent(&keypair_path)?;
    let deployer_pk = payer.pubkey();
    println!("qsag Everyday80-1TX Devnet Demo");
    println!("  rpc={rpc_url} genesis={genesis_hash}");
    println!("  program={program}");
    println!("  deployer={deployer_pk}");

    // Deterministic unique genesis seed for the canonical Devnet Everyday80-1TX demo vault.
    let genesis: [u8; 32] = *b"qsag-devnet-ev80-1tx-vault-v2-01";
    let (vault, _) = Address::find_program_address(
        &[VAULT_SEED, deployer_pk.as_ref(), &genesis],
        &program,
    );
    println!("  vault_pda={vault}");

    // Run real 2-of-3 Cut-the-Hash RSS256 DKG + Mode 3B rolling window pre-staging.
    let mut engine = make_rss_engine(0x41);
    let key = jorts_keccak_keygen_mpc(&mut engine, JortsKeccakProfile::Ev80_1TX, 2)
        .map_err(|e| format!("keygen_mpc: {e:?}"))?;
    let pk_bytes = key.pk.to_bytes();
    let pk_seed = key.pk.pk_seed.clone();
    let pk_root = key.pk.pk_root.clone();
    let wals = [MemoryWal::new(), MemoryWal::new(), MemoryWal::new()];
    let mut signer = JortsKeccakRssSigner::new(key, wals, engine.keys())
        .map_err(|e| format!("signer init: {e:?}"))?;
    signer
        .stage_window(&mut engine, 0, 2)
        .map_err(|e| format!("stage_window: {e:?}"))?;

    // 1. Initialize 360 B PQVAULT2 PDA (`op 0`).
    let mut init_data = vec![INIT_PQ_TREASURY];
    init_data.extend_from_slice(&genesis);
    init_data.push(VAULT_PROFILE_EV80_1TX);
    init_data.extend_from_slice(&pk_bytes);
    let init_ix = Instruction {
        program_id: program,
        accounts: vec![
            AccountMeta::new(deployer_pk, true),
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(SYSTEM, false),
        ],
        data: init_data,
    };
    let init_res = send_and_finalize(&rpc_url, &[init_ix], &payer)?;
    println!(
        "INIT_PQ_TREASURY finalized | sig={} slot={} cu={} fee={} tx_bytes={}",
        init_res.sig, init_res.slot, init_res.cu, init_res.fee, init_res.tx_bytes
    );

    // 2. Deposit 0.01 SOL (`10,000,000` lamports) into the PQ vault PDA.
    let dep_ix = system_transfer_ix(deployer_pk, vault, DEPOSIT_LAMPORTS);
    let dep_res = send_and_finalize(&rpc_url, &[dep_ix], &payer)?;
    println!(
        "DEPOSIT finalized | amount={DEPOSIT_LAMPORTS} sig={} slot={} cu={} fee={} tx_bytes={}",
        dep_res.sig, dep_res.slot, dep_res.cu, dep_res.fee, dep_res.tx_bytes
    );

    // 3. Execute atomic 1-TX Everyday80 PQ threshold spend returning all 10,000,000 lamports
    //    back to deployer (`0` staging PDAs, `0` staging rent, default 200k CU limit!).
    let domain = migration_domain(&genesis, program.as_array(), vault.as_array());
    let digest = spend_digest_1tx(
        &domain,
        vault.as_array(),
        VAULT_PROFILE_EV80_1TX,
        &pk_seed,
        &pk_root,
        deployer_pk.as_array(),
        DEPOSIT_LAMPORTS,
        0,
    );
    let sig = signer
        .sign_mode3b(&mut engine, 0, &digest)
        .map_err(|e| format!("sign_mode3b: {e:?}"))?;
    let sig_bytes = sig.to_bytes();
    assert_eq!(sig_bytes.len(), 868, "Ev80-1TX signature must be 868 B");

    let mut spend_data = Vec::with_capacity(1 + 8 + sig_bytes.len());
    spend_data.push(SPEND_ATOMIC_1TX);
    spend_data.extend_from_slice(&DEPOSIT_LAMPORTS.to_le_bytes());
    spend_data.extend_from_slice(&sig_bytes);
    let spend_ix = Instruction {
        program_id: program,
        accounts: vec![
            AccountMeta::new(vault, false),
            AccountMeta::new(deployer_pk, false),
        ],
        data: spend_data,
    };
    let spend_res = send_and_finalize(&rpc_url, &[spend_ix], &payer)?;
    println!(
        "SPEND_ATOMIC_1TX finalized | amount={DEPOSIT_LAMPORTS} sig_bytes={} tx_bytes={} cu={} fee={} slot={} sig={}",
        sig_bytes.len(),
        spend_res.tx_bytes,
        spend_res.cu,
        spend_res.fee,
        spend_res.slot,
        spend_res.sig
    );

    // Verify BeltLatchFixedState advanced monotonically to next_epoch == 1 on Devnet!
    let vault_data = fetch_account_data(&rpc_url, &vault)?;
    if vault_data.len() != VAULT_BYTES || &vault_data[..8] != VAULT_MAGIC {
        return Err(format!(
            "unexpected vault account layout (len={})",
            vault_data.len()
        ));
    }
    let latch_len =
        u16::from_le_bytes(vault_data[LATCH_LEN..LATCH].try_into().unwrap()) as usize;
    let latch = BeltLatchFixedState::decode_exact(&vault_data[LATCH..LATCH + latch_len])
        .ok_or("failed to decode on-chain BeltLatchFixedState")?;
    assert_eq!(latch.next_epoch, 1, "expected BeltLatch next_epoch == 1");
    println!(
        "VERIFIED ON DEVNET | vault={vault} magic=PQVAULT2 profile=Ev80-1TX next_leaf={} remaining_leaves={}",
        latch.next_epoch,
        MAX_LEAVES as u64 - latch.next_epoch
    );
    Ok(())
}
