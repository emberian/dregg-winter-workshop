// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dedicated lazy-loaded frozen-vault exit module (`escape.wasm` / `escape.threads.wasm`).
//!
//! Keeps `wallet.wasm` (340 kB Brotli cap) and `prover.wasm` (1.6 MB Brotli cap) untouched:
//! browsers also fetch this public reader on demand to check a child payment.
//!
//! Exports the same interface as `names-wasm` and `art-wasm`:
//! * `ssq_prove`: proves private notes (SOL + bridged tokens) from a zeroized `SSQESCN1` job
//!   produced by `wallet.wasm`, or replays an `SSQZODA1` stripe blob;
//! * `ssq_call`: stateless/public JSON+blob planner (`info`, `receiptPdas`, `parseOpening`,
//!   `replayZoda`, `estimateCost`, `planAccount`, `planNoteStep`).

use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::escape_item::{self as item, bridged as wire_bridged};
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::wire;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

pub type Digest = [u8; 50];
pub type Key = Digest;
pub type Asset = u64;
pub const NATIVE: Asset = 0;

pub mod bushel_host {
    pub use dsig_field::keccak::digest50_framed as digest50;
}

#[path = "../../wallet-wasm/src/frozen_reader.rs"]
#[allow(dead_code)]
pub mod frozen_reader;

pub use frozen_reader::{bump, l1_asset, net};

#[path = "../../../../../panzk/crates/panzk-notes/src/solana_squared/tree.rs"]
#[allow(dead_code)]
pub mod tree;

#[path = "../../../../../panzk/crates/panzk-notes/src/solana_squared/global_nullifiers.rs"]
#[allow(dead_code)]
pub mod global_nullifiers;

#[path = "../../../../../panzk/crates/panzk-notes/src/solana_squared/routed_nullifiers.rs"]
#[allow(dead_code)]
pub mod routed_nullifiers;

#[path = "../../../../../panzk/crates/panzk-sequencing/src/solana_squared/tape.rs"]
#[allow(dead_code)]
pub mod tape;

pub mod step {
    pub type Root = [u64; 4];
}

#[path = "../../../../../panzk/crates/panzk-notes/src/solana_squared/shielded_note.rs"]
#[allow(dead_code)]
pub mod shielded_note;

#[cfg(target_arch = "wasm32")]
#[path = "../../../webgpu-prover/wasm/src/device.rs"]
pub mod device;

mod ledger_payment;
pub mod note_frames;
pub mod notes;
pub mod tx;
pub mod zoda;

#[cfg(target_arch = "wasm32")]
getrandom_02::register_custom_getrandom!(no_randomness);
#[cfg(target_arch = "wasm32")]
fn no_randomness(_: &mut [u8]) -> Result<(), getrandom_02::Error> {
    Err(getrandom_02::Error::UNSUPPORTED)
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase", deny_unknown_fields)]
enum Call {
    /// Static escape circuit digests (`noteVkDigest`, `legVkDigest`, optional `circuitId`, optional `scopeHex`).
    Info {
        #[serde(default)]
        instance_hex: Option<String>,
        #[serde(default)]
        exit_verifier_hex: Option<String>,
        #[serde(default)]
        exit_tier: Option<u8>,
        #[serde(default)]
        notes_account_hex: Option<String>,
    },
    /// Check a signed child request or receipt against a finalized vault.
    LedgerPayment(Box<ledger_payment::Input>),
    /// Parse raw on-chain `VaultV3` bytes (blob argument) directly from Solana RPC.
    VaultV3 {
        #[serde(default)]
        current_slot: Option<u64>,
    },
    /// Derive all L1 PDAs (receipt nullifiers, destination ATAs, reserve PDAs, note VK PDA).
    ReceiptPdas(ReceiptPdasInput),
    /// Verify & decode one account opening against the frozen vault state root + inbox.
    ParseOpening(zoda::ParseOpeningInput),
    /// Replay a verified `SSQZODA1` stripe blob (blob argument) with zero network nodes.
    ReplayZoda(zoda::ReplayZodaInput),
    /// Compute exact L1 transaction count, signature fees, peak refundable rent, and ATA rent.
    EstimateCost(tx::CostInput),
    /// Plan all `< 1,232`-byte unsigned legacy Solana transactions for one account or payment link.
    PlanAccount(Box<tx::PlanAccountInput>),
    PlanPort(Box<tx::port::Input>),
    FreezePort(tx::port::Freeze),
    PortRecords(tx::port::Records),
    /// Derive the four PDAs for one proved private note before fetching live RPC state.
    NotePdas(Box<tx::NotePdasInput>),
    /// Plan the next `< 1,232`-byte unsigned legacy transaction(s) for one proved private note.
    PlanNoteStep(Box<tx::PlanNoteStepInput>),
    /// Inspect raw on-chain `WprgVk` bytes using wire's own header offsets (blob argument).
    InspectVk {},
    DirectVault { #[serde(default)] current_slot: Option<u64> },
    DirectPdas(tx::DirectPdasInput),
    CrossToken(Box<tx::cross_token::Input>),
    DirectNotePdas(Box<tx::DirectNotePdasInput>),
    PlanDirectNoteStep(Box<tx::DirectNoteStepInput>),
    InspectDirectVk {},
    /// Stamp a fresh blockhash into an unsigned legacy transaction right before signing.
    SetBlockhash {
        wire_hex: String,
        blockhash_hex: String,
    },
    /// Plan rent-reclaim close transactions for temporary accounts left open by an interrupted run.
    PlanCleanup(tx::PlanCleanupInput),
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct ReceiptPdasInput {
    vault_hex: String,
    bridge_hex: String,
    to_hex: String,
    #[serde(default)]
    payer_hex: Option<String>,
    #[serde(default)]
    sealer_hex: Option<String>,
    #[serde(default)]
    exit_verifier_hex: Option<String>,
    #[serde(default)]
    accounts: Vec<String>,
    #[serde(default)]
    account_tokens: Vec<AccountTokenRef>,
    #[serde(default)]
    note_nullifiers: Vec<String>,
    #[serde(default)]
    mints: Vec<MintProgramRef>,
    /// The account has 4^12 notes or more: its tree is of depth 20, and a proof is under the key for that.
    #[serde(default)]
    grown: bool,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct AccountTokenRef {
    address_hex: String,
    mint_hex: String,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct MintProgramRef {
    mint_hex: String,
    #[serde(default)]
    token_program_hex: Option<String>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct PdaEntry {
    key: String,
    pda_hex: String,
    pda_base58: String,
}

#[derive(Default)]
pub struct Desk;

impl Desk {
    pub fn call(&mut self, request: &[u8], blob: &[u8]) -> Result<(Value, Vec<u8>), String> {
        let req: Call = serde_json::from_slice(request).map_err(|e| format!("Not a request: {e}"))?;
        match req {
            Call::Info { instance_hex, exit_verifier_hex, exit_tier, notes_account_hex } => {
                let cid = match (&instance_hex, &exit_verifier_hex) {
                    (Some(ih), Some(vh)) => {
                        let inst = tx::decode_hex_exact::<32>("instance", ih)?;
                        let ver = tx::decode_hex_exact::<32>("exitVerifier", vh)?;
                        Some(hex::encode(notes::circuit_id(&inst, &ver, exit_tier.unwrap_or(1))))
                    }
                    _ => None,
                };
                let scope_hex = match (&instance_hex, &notes_account_hex) {
                    (Some(ih), Some(nh)) => {
                        let inst = tx::decode_hex_exact::<32>("instance", ih)?;
                        let acct = tx::decode_hex_exact::<32>("notesAccount", nh)?;
                        Some(hex::encode(shielded_note::scope(&dg(&inst), &dg(&acct))))
                    }
                    _ => None,
                };
                Ok((
                    json!({
                        "noteVkDigestHex": hex::encode(notes::note_key().1),
                        "legVkDigestHex": hex::encode(notes::leg_key().1),
                        "circuitIdHex": cid,
                        "scopeHex": scope_hex,
                    }),
                    vec![],
                ))
            }
            Call::LedgerPayment(input) => Ok((ledger_payment::check(*input, blob)?, vec![])),
            Call::VaultV3 { current_slot } => {
                let v = dsig_solana_wire::bridge_vault::VaultV3::from_bytes(blob)
                    .ok_or("account bytes are not a VaultV3 account")?;
                let can_wind_out = v.frozen
                    || current_slot.is_some_and(|slot| {
                        v.wind_slots > 0 && slot >= v.last_settle_slot.saturating_add(v.wind_slots)
                    });
                Ok((
                    json!({
                        "frozen": v.frozen,
                        "canWindOut": can_wind_out,
                        "stateRootHex": hex::encode(v.state_root),
                        "seq": v.batch_seq,
                        "inbox": v.consumed_seq,
                        "solReserve": v.sol_reserve.to_string(),
                        "lastSettleSlot": v.last_settle_slot,
                        "windSlots": v.wind_slots,
                        "escapeCircuitHex": hex::encode(v.escape_vk_hash),
                    }),
                    vec![],
                ))
            }
            Call::ReceiptPdas(inp) => {
                let vault = tx::decode_hex_exact::<32>("vault", &inp.vault_hex)?;
                let bridge = tx::decode_hex_exact::<32>("bridge", &inp.bridge_hex)?;
                let to = tx::decode_hex_exact::<32>("to", &inp.to_hex)?;
                let mut account_pdas = Vec::with_capacity(inp.accounts.len());
                for a in &inp.accounts {
                    let addr = tx::decode_hex_exact::<32>("account", a)?;
                    let id = item::account_id(&HostKeccak256, &dg(&addr));
                    let pda = tx::escape_nullifier_pda(&bridge, &vault, &id);
                    account_pdas.push(PdaEntry {
                        key: a.clone(),
                        pda_hex: hex::encode(pda),
                        pda_base58: tx::base58_encode(&pda),
                    });
                }
                let mut token_pdas = Vec::with_capacity(inp.account_tokens.len());
                for t in &inp.account_tokens {
                    let addr = tx::decode_hex_exact::<32>("account", &t.address_hex)?;
                    let mint = tx::decode_hex_exact::<32>("mint", &t.mint_hex)?;
                    let id = wire_bridged::account_token_id(&HostKeccak256, &dg(&addr), &mint);
                    let pda = tx::escape_nullifier_pda(&bridge, &vault, &id);
                    token_pdas.push(PdaEntry {
                        key: format!("{}:{}", t.address_hex, t.mint_hex),
                        pda_hex: hex::encode(pda),
                        pda_base58: tx::base58_encode(&pda),
                    });
                }
                let mut note_pdas = Vec::with_capacity(inp.note_nullifiers.len());
                for nf in &inp.note_nullifiers {
                    let id = tx::decode_hex_exact::<32>("nullifier", nf)?;
                    let pda = tx::escape_nullifier_pda(&bridge, &vault, &id);
                    note_pdas.push(PdaEntry {
                        key: nf.clone(),
                        pda_hex: hex::encode(pda),
                        pda_base58: tx::base58_encode(&pda),
                    });
                }
                let mut atas = Vec::with_capacity(inp.mints.len());
                for m in &inp.mints {
                    let mint = tx::decode_hex_exact::<32>("mint", &m.mint_hex)?;
                    let prog = match &m.token_program_hex {
                        Some(h) => tx::decode_hex_exact::<32>("tokenProgram", h)?,
                        None => tx::TOKEN_PROGRAM,
                    };
                    let ata = tx::ata_address(&to, &mint, &prog);
                    atas.push(PdaEntry {
                        key: m.mint_hex.clone(),
                        pda_hex: hex::encode(ata),
                        pda_base58: tx::base58_encode(&ata),
                    });
                }
                let note_vk_pda = match (&inp.payer_hex, &inp.exit_verifier_hex) {
                    (Some(ph), Some(vh)) => {
                        let payer = tx::decode_hex_exact::<32>("payer", ph)?;
                        let ver = tx::decode_hex_exact::<32>("exitVerifier", vh)?;
                        let pda = tx::find_program_address(&[wire::VK_SEED, &payer, &notes::note_key_at(inp.grown).1], &ver).0;
                        Some(json!({ "pdaHex": hex::encode(pda), "pdaBase58": tx::base58_encode(&pda) }))
                    }
                    _ => None,
                };
                let sealer_note_vk_pda = match (&inp.sealer_hex, &inp.exit_verifier_hex) {
                    (Some(sh), Some(vh)) if !sh.is_empty() => {
                        let sealer = tx::decode_hex_exact::<32>("sealer", sh)?;
                        let ver = tx::decode_hex_exact::<32>("exitVerifier", vh)?;
                        let pda = tx::find_program_address(&[wire::VK_SEED, &sealer, &notes::note_key_at(inp.grown).1], &ver).0;
                        Some(json!({ "pdaHex": hex::encode(pda), "pdaBase58": tx::base58_encode(&pda) }))
                    }
                    _ => None,
                };
                Ok((
                    json!({
                        "accounts": account_pdas,
                        "accountTokens": token_pdas,
                        "notes": note_pdas,
                        "atas": atas,
                        "noteVk": note_vk_pda,
                        "sealerNoteVk": sealer_note_vk_pda,
                    }),
                    vec![],
                ))
            }
            Call::ParseOpening(inp) => Ok((serde_json::to_value(zoda::parse_opening(&inp)?).map_err(|e| e.to_string())?, vec![])),
            Call::ReplayZoda(inp) => Ok((serde_json::to_value(zoda::replay_zoda(&inp, blob)?).map_err(|e| e.to_string())?, vec![])),
            Call::EstimateCost(inp) => Ok((serde_json::to_value(tx::estimate_cost(&inp)).map_err(|e| e.to_string())?, vec![])),
            Call::PlanPort(inp) => Ok((serde_json::to_value(tx::port::plan(&inp, blob)?).map_err(|e| e.to_string())?, vec![])),
            Call::PortRecords(inp) => Ok((serde_json::to_value(tx::port::records(&inp)?).map_err(|e| e.to_string())?, vec![])),
            Call::FreezePort(inp) => Ok((serde_json::to_value(tx::port::freeze(&inp, blob)?).map_err(|e| e.to_string())?, vec![])),
            Call::PlanAccount(inp) => Ok((serde_json::to_value(tx::plan_account_txs(&inp)?).map_err(|e| e.to_string())?, vec![])),
            Call::NotePdas(inp) => Ok((serde_json::to_value(tx::note_pdas(&inp)?).map_err(|e| e.to_string())?, vec![])),
            Call::PlanNoteStep(inp) => Ok((serde_json::to_value(tx::plan_note_step(&inp)?).map_err(|e| e.to_string())?, vec![])),
            Call::DirectVault { current_slot } => Ok((tx::direct_vault(blob, current_slot)?, vec![])),
            Call::DirectPdas(inp) => Ok((tx::direct_pdas(&inp)?, vec![])),
            Call::CrossToken(inp) => Ok((tx::cross_token::plan(&inp, blob)?, vec![])),
            Call::DirectNotePdas(inp) => Ok((serde_json::to_value(tx::direct_note_pdas(&inp)?).map_err(|e| e.to_string())?, vec![])),
            Call::PlanDirectNoteStep(inp) => Ok((serde_json::to_value(tx::plan_direct_note_step(&inp)?).map_err(|e| e.to_string())?, vec![])),
            Call::InspectDirectVk {} => Ok((serde_json::to_value(tx::inspect_direct_vk(blob)).map_err(|e| e.to_string())?, vec![])),
            Call::InspectVk {} => Ok((serde_json::to_value(tx::inspect_vk(blob)).map_err(|e| e.to_string())?, vec![])),
            Call::SetBlockhash { wire_hex, blockhash_hex } => {
                let (w, m) = tx::replace_blockhash(&wire_hex, &blockhash_hex)?;
                Ok((json!({ "wireHex": w, "messageHex": m }), vec![]))
            }
            Call::PlanCleanup(inp) => Ok((serde_json::to_value(tx::plan_cleanup(&inp)?).map_err(|e| e.to_string())?, vec![])),
        }
    }
}

pub fn prove(job: &[u8]) -> Result<Vec<u8>, String> {
    match job.get(..8) {
        Some(b"SSQESCN1") | Some(b"SSQESCD1") => notes::prove_ssqescn1(job),
        Some(b"SSQZODA1") => frozen_reader::replay_job(job),
        _ => Err("Unknown escape proving job.".into()),
    }
}

#[cfg(target_arch = "wasm32")]
mod exports {
    use std::cell::RefCell;

    use super::Desk;

    thread_local!(static DESK: RefCell<Desk> = RefCell::default());

    fn take(p: *mut u8, n: usize) -> Box<[u8]> {
        unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(p, n)) }
    }

    fn give(b: Vec<u8>) -> u64 {
        let b = b.into_boxed_slice();
        let n = b.len() as u64;
        (Box::into_raw(b).cast::<u8>() as u64) << 32 | n
    }

    #[unsafe(no_mangle)]
    extern "C" fn ssq_alloc(n: usize) -> *mut u8 {
        Box::into_raw(vec![0u8; n].into_boxed_slice()).cast()
    }

    #[unsafe(no_mangle)]
    extern "C" fn ssq_free(p: *mut u8, n: usize) {
        let mut buf = take(p, n);
        zeroize::Zeroize::zeroize(&mut buf);
    }

    #[unsafe(no_mangle)]
    extern "C" fn ssq_prove(p: *mut u8, n: usize) -> u64 {
        let mut job = take(p, n);
        let answer = super::device::public_on_gpu(|| super::prove(&job));
        super::device::set_gpu_active(false);
        zeroize::Zeroize::zeroize(&mut job);
        give(match answer {
            Ok(b) => [&[0][..], &b].concat(),
            Err(e) => [&[1][..], e.as_bytes()].concat(),
        })
    }

    #[unsafe(no_mangle)]
    extern "C" fn ssq_call(p: *mut u8, n: usize, blob: *mut u8, blob_n: usize) -> u64 {
        let (mut request, blob) = (take(p, n), take(blob, blob_n));
        let r = DESK.with_borrow_mut(|d| d.call(&request, &blob));
        zeroize::Zeroize::zeroize(&mut request);
        let (v, b) = match r {
            Ok((v, b)) => (serde_json::json!({ "ok": v }), b),
            Err(e) => (serde_json::json!({ "error": e }), vec![]),
        };
        let v = v.to_string().into_bytes();
        give([&(v.len() as u32).to_le_bytes()[..], &v, &b].concat())
    }
}
