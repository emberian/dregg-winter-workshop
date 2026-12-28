// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-node ZODA stripe replay (`SSQZODA1`) for frozen-vault recovery in the browser.
//!
//! Reuses `wallet-wasm/src/frozen_reader.rs` (`Ledger`, `stripes::Collector`, `Account`) and
//! extracts:
//! 1. Verified account openings, balances, nonces, and bridged-token `bridge_opening`s for
//!    any requested addresses (user's Ed25519/OTK accounts AND un-opened payment links);
//! 2. The shielded notes account opening AND the complete `Told` private-note history ([`crate::note_frames`])
//!    (leaves, spent nullifiers, records, reserve, pending clearings) directly from the batch tapes.

use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, POOL5_QUAD_ZERO_HASHES};
use dsig_solana_wire::bridge_vault::Header;
use dsig_solana_wire::claim_run::dg;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::frozen_reader::{Account, Ledger, stripes};
use crate::note_frames::{NoteFrames, ToldWire};
use crate::tx::{decode_hex_exact, decode_hex_vec};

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

fn read_u64(b: &mut &[u8]) -> Option<u64> {
    let (a, rest) = b.split_first_chunk::<8>()?;
    *b = rest;
    Some(u64::from_le_bytes(*a))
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

/// An uploaded SSQZODA1 carries rows and headers without their certificates.
/// Replay checks internal continuity. The caller checks the resulting state
/// against Solana. The replay length alone cannot attest to settled history.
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
    let mut trail = [0; 32];
    let mut instance = None;
    let mut notes = NoteFrames::new(&POOL5_QUAD_ZERO_HASHES[POOL5_QUAD_DEPTH]);

    while !b.is_empty() {
        let prev = ledger.commitment();
        if &prev[..32] == root && ledger.inbox == inbox {
            return Err("extra batches after the frozen state".into());
        }
        let h = Header::from_bytes(take(&mut b)?);
        if h.prev_state != prev || h.seq != seq || h.trail != trail || h.instance != *instance.get_or_insert(h.instance) {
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
        notes.batch(seq, &data)?;
        trail = h.leaves(&dsig_solana_wire::keccak::HostKeccak256);
        seq += 1;
    }
    if &ledger.commitment()[..32] != root || ledger.inbox != inbox {
        return Err("replayed ledger differs from the frozen vault".into());
    }
    shown(inp, &ledger, seq, notes.finish())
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
    let told = (!notes.is_empty()).then(|| serde_json::from_slice::<ToldWire>(notes)).transpose().map_err(|e| format!("the notes' history: {e}"))?;
    if told.as_ref().is_some_and(|t| t.seq != settled) {
        return Err("the notes and ledger name different batch counts".into());
    }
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
