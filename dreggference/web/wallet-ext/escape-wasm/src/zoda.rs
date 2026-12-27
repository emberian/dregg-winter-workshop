// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-node ZODA stripe replay (`SSQZODA1`) for frozen-vault recovery in the browser.
//!
//! Reuses `wallet-wasm/src/frozen_reader.rs` (`Ledger`, `stripes::Collector`, `Account`) and
//! extracts:
//! 1. Verified account openings, balances, nonces, and bridged-token `bridge_opening`s for
//!    any requested addresses (user's Ed25519/OTK accounts AND un-opened payment links);
//! 2. The shielded notes account opening AND complete `SSQEXIT1` `Told` private-note history
//!    (leaves, spent nullifiers, records, reserve, pending clearings) directly from the batch tapes.

use std::collections::BTreeMap;

use dsig_solana_wire::bridge_vault::Header;
use dsig_solana_wire::claim_run::dg;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::frozen_reader::{Account, Ledger, stripes};
use crate::tx::{decode_hex_exact, decode_hex_vec};

const EXIT_MAGIC: &[u8; 8] = b"SSQEXIT1";
const MAX_TOLD_BYTES: usize = 64 << 20;

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct BridgedMintSpec {
    pub mint_hex: String,
    pub decimals: u8,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ReplayZodaInput {
    pub accounts: Vec<String>,
    #[serde(default)]
    pub notes_account_hex: Option<String>,
    #[serde(default)]
    pub bridged_mints: Vec<BridgedMintSpec>,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ReplayedBridged {
    pub mint_hex: String,
    pub decimals: u8,
    pub asset: String,
    pub amount: String,
    pub bridge_opening_hex: String,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct BridgeOpeningEntry {
    pub mint_hex: String,
    pub decimals: u8,
    pub asset: String,
    pub bridge_opening_hex: String,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ReplayedAccount {
    pub address_hex: String,
    pub lamports: String,
    pub nonce: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub vk_hex: Option<String>,
    pub tag: u64,
    pub opening_hex: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bridged: Option<ReplayedBridged>,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ReplayedNotes {
    pub address_hex: String,
    pub opening_hex: String,
    pub told: Value,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ReplayZodaOutput {
    pub state_root_hex: String,
    pub inbox: u64,
    pub seq: u64,
    pub accounts: Vec<ReplayedAccount>,
    pub bridge_openings: Vec<BridgeOpeningEntry>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub notes: Option<ReplayedNotes>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
struct ToldWire {
    seq: u64,
    epoch: u64,
    anchors: Vec<String>,
    leaves: Vec<String>,
    spent: Vec<(String, u64)>,
    records: Vec<Value>,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    flow: String,
}

fn extra_tail(b: &[u8]) -> Option<&[u8]> {
    fn end(b: &[u8]) -> Option<usize> {
        usize::try_from(u64::from_le_bytes(*b.last_chunk::<8>()?)).ok()
    }
    fn strip_if_exit(slice: &[u8]) -> Option<&[u8]> {
        let tail = slice.last_chunk::<16>()?;
        if &tail[..8] != EXIT_MAGIC {
            return None;
        }
        let len = end(slice)?;
        let padded = len.checked_add(16)?.checked_next_multiple_of(32)?;
        let start = slice.len().checked_sub(padded)?;
        slice.get(start..start.checked_add(len)?)
    }
    if let Some(found) = strip_if_exit(b) {
        return Some(found);
    }
    // Check ssq-dir2 directly
    if b.last_chunk::<16>().is_some_and(|t| &t[..8] == b"ssq-dir2") {
        let n = end(b)?.checked_add(2)?.checked_mul(8)?;
        if let Some(sub) = b.get(..b.len().checked_sub(n)?) {
            if let Some(found) = strip_if_exit(sub) {
                return Some(found);
            }
        }
    }
    // Check after stripping Solana account-images trailer (count u64 at end)
    if let Some(cnt) = end(b) {
        if let Some(n) = cnt.checked_add(1).and_then(|c| c.checked_mul(8)) {
            if let Some(mut sub) = b.get(..b.len().checked_sub(n)?) {
                if sub.last_chunk::<16>().is_some_and(|t| &t[..8] == b"ssq-dir2") {
                    if let Some(dn) = end(sub).and_then(|c| c.checked_add(2)).and_then(|c| c.checked_mul(8)) {
                        if let Some(sub2) = sub.get(..sub.len().checked_sub(dn)?) {
                            sub = sub2;
                        }
                    }
                }
                if let Some(found) = strip_if_exit(sub) {
                    return Some(found);
                }
            }
        }
    }
    None
}

fn read_u32(b: &mut &[u8]) -> Option<u32> {
    let (a, rest) = b.split_first_chunk::<4>()?;
    *b = rest;
    Some(u32::from_le_bytes(*a))
}

fn read_u64(b: &mut &[u8]) -> Option<u64> {
    let (a, rest) = b.split_first_chunk::<8>()?;
    *b = rest;
    Some(u64::from_le_bytes(*a))
}

fn read_slice<'a>(b: &mut &'a [u8], max: usize) -> Option<&'a [u8]> {
    let n = read_u32(b)? as usize;
    if n > max {
        return None;
    }
    let (a, rest) = b.split_at_checked(n)?;
    *b = rest;
    Some(a)
}

fn extend_told(
    seq: u64,
    bytes: &[u8],
    notes: &mut Option<ToldWire>,
    reserve: &mut [u64; 2],
    pending: &mut BTreeMap<[u8; 32], [u8; 33]>,
) -> Result<(), String> {
    if bytes.is_empty() {
        return Ok(());
    }
    let mut r = bytes;
    let (&has_notes, rest) = r.split_first().ok_or("truncated SSQEXIT1 header")?;
    r = rest;
    if has_notes == 1 {
        let json_bytes = read_slice(&mut r, MAX_TOLD_BYTES).ok_or("truncated SSQEXIT1 notes JSON")?;
        let mut next: ToldWire = serde_json::from_slice(json_bytes).map_err(|e| format!("invalid SSQEXIT1 notes: {e}"))?;
        if next.seq != seq + 1 {
            return Err(format!("SSQEXIT1 sequence mismatch at batch {seq}: got {}", next.seq));
        }
        if let Some(mut old) = notes.take() {
            old.leaves.append(&mut next.leaves);
            old.spent.append(&mut next.spent);
            old.records.append(&mut next.records);
            (next.leaves, next.spent, next.records) = (old.leaves, old.spent, old.records);
        }
        *notes = Some(next);
        *reserve = [
            read_u64(&mut r).ok_or("truncated reserve[0]")?,
            read_u64(&mut r).ok_or("truncated reserve[1]")?,
        ];
        pending.clear();
        let n_pending = read_u32(&mut r).ok_or("truncated pending count")?;
        for _ in 0..n_pending {
            let (cm, r1) = r.split_first_chunk::<32>().ok_or("truncated pending cm")?;
            let (cl, r2) = r1.split_first_chunk::<33>().ok_or("truncated pending clear")?;
            r = r2;
            pending.insert(*cm, *cl);
        }
    }
    Ok(())
}

/// The account that `data` opens, whole, under the root that the vault has settled.
pub(crate) fn opened(state_root: &[u8; 32], inbox: u64, data: &[u8]) -> Option<[[u64; 4]; 6]> {
    let mut r = dsig_solana_wire::claim_run::Reader(data);
    let root = dsig_solana_wire::ledger_run::wide(&dg(state_root));
    dsig_solana_wire::wind_out::account(&root, inbox, &mut r).ok().filter(|_| r.0.is_empty())
}

/// What opens the account under the ledger's root: the data of its escape without the byte that says who shows it.
fn opening(ledger: &Ledger, key: &[u64; 4]) -> Option<Vec<u8>> {
    ledger.escape(key, 0).map(|mut data| data.split_off(1))
}

/// Replay a verified `SSQZODA1` stripe blob and return account openings, bridged-token
/// openings, and private-note history directly from the coded batches.
pub fn replay_zoda(inp: &ReplayZodaInput, blob: &[u8]) -> Result<ReplayZodaOutput, String> {
    fn take<'a, const N: usize>(b: &mut &'a [u8]) -> Result<&'a [u8; N], String> {
        let (a, rest) = b.split_first_chunk().ok_or("truncated SSQZODA1 job")?;
        *b = rest;
        Ok(a)
    }
    fn frame<'a>(b: &mut &'a [u8]) -> Result<&'a [u8], String> {
        let n = u32::from_le_bytes(*take(b)?) as usize;
        let (a, rest) = b.split_at_checked(n).ok_or("truncated SSQZODA1 frame")?;
        *b = rest;
        Ok(a)
    }
    if let Some(end) = blob.strip_prefix(b"SSQEND01") {
        let (settled, ledger, told) = read_end(end)?;
        return shown(inp, &ledger, settled, told);
    }
    let mut b = blob.strip_prefix(b"SSQZODA1").ok_or("this is neither a network's last state nor its coded stripes")?;
    let root = take::<32>(&mut b)?;
    let inbox = u64::from_le_bytes(*take(&mut b)?);
    let _primary_account = take::<32>(&mut b)?;
    let mut ledger = Ledger::from_snapshot_bytes(frame(&mut b)?).ok_or("invalid genesis snapshot")?;
    let mut seq = 0u64;
    let mut notes_told: Option<ToldWire> = None;
    let mut reserve = [0u64; 2];
    let mut pending: BTreeMap<[u8; 32], [u8; 33]> = BTreeMap::new();

    while !b.is_empty() {
        let h = Header::from_bytes(take(&mut b)?);
        if h.prev_state != ledger.commitment() || h.seq != seq {
            return Err(format!("discontinuous replay at batch {seq}"));
        }
        let mut rows = stripes::Collector::new(&h.zoda);
        for _ in 0..u32::from_le_bytes(*take(&mut b)?) {
            rows.take(frame(&mut b)?);
        }
        let data = rows.finish().map_err(|e| format!("batch {seq} ZODA decode: {e:?}"))?;
        ledger.replay(&data).map_err(|e| format!("batch {seq} replay: {e:?}"))?;
        if h.post_state != ledger.commitment() || h.inbox != ledger.inbox {
            return Err(format!("batch {seq} leaves another state"));
        }
        if let Some(ex) = extra_tail(&data) {
            extend_told(seq, ex, &mut notes_told, &mut reserve, &mut pending)?;
        }
        seq += 1;
    }
    if &ledger.commitment()[..32] != root || ledger.inbox != inbox {
        return Err("replayed ledger differs from the frozen vault".into());
    }
    if let Some(told) = &mut notes_told && (!pending.is_empty() || reserve != [0, 0]) {
        let mut flow = reserve.map(u64::to_le_bytes).concat();
        for (cm, cl) in &pending {
            flow.extend_from_slice(cm);
            flow.extend_from_slice(cl);
        }
        told.flow = hex::encode(flow);
    }
    shown(inp, &ledger, seq, notes_told)
}

/// The file that a follower leaves of a frozen network (`solana_squared_runtime::exit_file`): how many batches were settled, the ledger after them, and the notes' history where the network has one. The page
/// compares the ledger's root with the vault's, and the proof of a note its history with the ledger.
fn read_end(mut b: &[u8]) -> Result<(u64, Ledger, Option<ToldWire>), String> {
    let settled = read_u64(&mut b).ok_or("a last state that is cut off")?;
    let mut part = || {
        let n = usize::try_from(read_u64(&mut b)?).ok()?;
        let (a, rest) = b.split_at_checked(n)?;
        b = rest;
        Some(a)
    };
    let (ledger, notes) = (part().ok_or("a last state that is cut off")?, part().ok_or("a last state that is cut off")?);
    if !b.is_empty() {
        return Err("a last state with something after it".into());
    }
    let told = (!notes.is_empty()).then(|| serde_json::from_slice(notes)).transpose().map_err(|e| format!("the notes' history: {e}"))?;
    Ok((settled, Ledger::from_snapshot_bytes(ledger).ok_or("a last state with no ledger")?, told))
}

/// What the page asked for of the ledger.
fn shown(inp: &ReplayZodaInput, ledger: &Ledger, seq: u64, notes_told: Option<ToldWire>) -> Result<ReplayZodaOutput, String> {
    // Resolve bridged mint table & collect every bridge_opening in the replayed ledger (W5)
    let mut mints = Vec::with_capacity(inp.bridged_mints.len());
    let mut bridge_openings = Vec::new();
    for m in &inp.bridged_mints {
        let mint = decode_hex_exact::<32>("bridgedMint", &m.mint_hex)?;
        let asset = crate::l1_asset(&dg(&mint), m.decimals);
        if let Some(bo) = ledger.bridge_opening(&dg(&mint), m.decimals) {
            bridge_openings.push(BridgeOpeningEntry {
                mint_hex: hex::encode(mint),
                decimals: m.decimals,
                asset: asset.to_string(),
                bridge_opening_hex: hex::encode(bo),
            });
        }
        mints.push((mint, m.decimals, asset));
    }

    let mut accounts = Vec::new();
    for addr_hex in &inp.accounts {
        let addr = decode_hex_exact::<32>("account", addr_hex)?;
        let key = dg(&addr);
        let Some(acc) = ledger.get(&key) else { continue };
        let Some(opening) = opening(ledger, &key) else { continue };
        let (lamports, nonce, vk_hex, tag, token_opt) = match acc {
            Account::Svm { lamports, token, .. } => {
                let tag = if token.is_some() { 2 } else { 1 };
                (*lamports, None, None, tag, *token)
            }
            Account::Mint { lamports, .. } => (*lamports, None, None, 3, None),
            Account::Vk(v) => {
                let mut l = 0u64;
                let mut tok = None;
                for &(asset, amt) in &v.port {
                    if asset == 0 && amt > 0 {
                        l = amt as u64;
                    } else if asset != 0 && amt > 0 {
                        tok = Some((asset, amt as u64));
                    }
                }
                (l, Some(v.nonce), Some(hex::encode(&v.vk[..32])), if v.floor.is_some() { 6 } else { 5 }, tok)
            }
        };
        let bridged = token_opt.and_then(|(asset, amt)| {
            let (mint, decimals, _) = mints.iter().find(|(_, _, a)| *a == asset)?;
            let bridge_opening = ledger.bridge_opening(&dg(mint), *decimals)?;
            Some(ReplayedBridged {
                mint_hex: hex::encode(mint),
                decimals: *decimals,
                asset: asset.to_string(),
                amount: amt.to_string(),
                bridge_opening_hex: hex::encode(bridge_opening),
            })
        });
        accounts.push(ReplayedAccount {
            address_hex: hex::encode(addr),
            lamports: lamports.to_string(),
            nonce: nonce.map(|n| n.to_string()),
            vk_hex,
            tag,
            opening_hex: hex::encode(opening),
            bridged,
        });
    }

    let notes = if let Some(na_hex) = &inp.notes_account_hex {
        let na = decode_hex_exact::<32>("notesAccount", na_hex)?;
        if let (Some(opening), Some(told)) = (opening(ledger, &dg(&na)), notes_told) {
            Some(ReplayedNotes {
                address_hex: hex::encode(na),
                opening_hex: hex::encode(opening),
                told: serde_json::to_value(&told).map_err(|e| e.to_string())?,
            })
        } else {
            None
        }
    } else {
        None
    };

    Ok(ReplayZodaOutput {
        state_root_hex: hex::encode(&ledger.commitment()[..32]),
        inbox: ledger.inbox,
        seq,
        accounts,
        bridge_openings,
        notes,
    })
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ParseOpeningInput {
    pub state_root_hex: String,
    pub inbox: u64,
    pub opening_hex: String,
    #[serde(default)]
    pub bridged_mints: Vec<BridgedMintSpec>,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ParsedOpening {
    pub address_hex: String,
    pub lamports: String,
    pub nonce: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub vk_hex: Option<String>,
    pub tag: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bridged_asset: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bridged_amount: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bridged_mint_hex: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bridged_decimals: Option<u8>,
}

/// Verify and decode an account opening against the frozen L1 vault state root and inbox.
pub fn parse_opening(inp: &ParseOpeningInput) -> Result<ParsedOpening, String> {
    let state = decode_hex_exact::<32>("stateRoot", &inp.state_root_hex)?;
    let opening = decode_hex_vec("opening", &inp.opening_hex)?;
    let rec = opened(&state, inp.inbox, &opening).ok_or("account opening does not verify under the frozen vault state root")?;
    let mut addr = [0u8; 32];
    for (i, w) in rec[0].iter().enumerate() {
        addr[8 * i..8 * i + 8].copy_from_slice(&w.to_le_bytes());
    }
    let tag = rec[2][0];
    let (lamports, nonce, vk_hex, tok) = match tag {
        1 | 3 => (rec[2][1], None, None, None),
        2 => (rec[2][1], None, None, if rec[2][3] > 0 { Some((rec[2][2], rec[2][3])) } else { None }),
        5 | 6 => {
            let mut vk = [0u8; 32];
            for (i, w) in rec[1].iter().enumerate() {
                vk[8 * i..8 * i + 8].copy_from_slice(&w.to_le_bytes());
            }
            let l = if rec[5][0] != 0 { rec[5][1] } else { 0 };
            let t = if rec[5][0] == 2 && rec[5][3] > 0 { Some((rec[5][2], rec[5][3])) } else { None };
            (l, Some(rec[2][1]), Some(hex::encode(vk)), t)
        }
        _ => return Err(format!("unsupported account record tag {tag}")),
    };
    let mut bridged_mint_hex = None;
    let mut bridged_decimals = None;
    if let Some((asset, _)) = tok {
        for m in &inp.bridged_mints {
            let mint = decode_hex_exact::<32>("bridgedMint", &m.mint_hex)?;
            if crate::l1_asset(&dg(&mint), m.decimals) == asset {
                bridged_mint_hex = Some(hex::encode(mint));
                bridged_decimals = Some(m.decimals);
                break;
            }
        }
    }
    Ok(ParsedOpening {
        address_hex: hex::encode(addr),
        lamports: lamports.to_string(),
        nonce: nonce.map(|n| n.to_string()),
        vk_hex,
        tag,
        bridged_asset: tok.map(|(a, _)| a.to_string()),
        bridged_amount: tok.map(|(_, amt)| amt.to_string()),
        bridged_mint_hex,
        bridged_decimals,
    })
}
