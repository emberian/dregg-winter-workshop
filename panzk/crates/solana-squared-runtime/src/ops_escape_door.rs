// SPDX-License-Identifier: AGPL-3.0-or-later
//! Frozen-vault CLI door for bridged tokens, un-opened payment links, and browser-signed passkey
//! escape bundles (`ssq-frozen-escape/v1`).
//!
//! * `--link <file|-|seed-or-url>`: rescues SOL and bridged tokens from an un-opened payment link.
//! * `--bundle <file>`: executes a signed frozen-escape bundle exported by the browser wallet
//!   (passkey or recovery code), resumable across partial failures and idempotent on replay.
//!   The bundle holds ONLY vault- and recipient-bound signatures and slab proofs — never a passkey
//!   PRF, recovery code, Ed25519 secret, OTK seed, or note spend key.

use std::collections::BTreeMap;
use std::io::Read;
use std::path::Path;

use dsig_solana_wire::claim_run::{bytes, dg};
use dsig_solana_wire::escape_item::{self as item, bridged as wire_bridged};
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::ledger_run::{GENERATION, LAST_KEY, SIG_CHAINS};
use dsig_solana_wire::prover::ProvedSlab;
use dsig_solana_wire::wind_out::{self, Unmade};
use panzk_zkvm::solana_squared::step::{KEY_DEPTH, Keys, Ledger, Root, Signature, home_of, is_l1_asset, l1_asset, seed_in};
use panzk_zkvm::solana_squared::{Account, NATIVE};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use solana_address::Address as Pubkey;

use super::*;
use crate::l1::way_out::bridged::token_balance;
use crate::l1::way_out::{BridgedToken, Holder as WayOutBy, WayOut, amount, escape_pins, opened};

pub const BUNDLE_VERSION: &str = "ssq-frozen-escape/v1";

/// Owned bridged-token opening decoded from JSON or reconstructed from a frozen `Ledger`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnedBridgedToken {
    pub mint: [u8; 32],
    pub decimals: u8,
    pub bridge_opening: Vec<u8>,
}

impl OwnedBridgedToken {
    pub fn as_ref(&self) -> BridgedToken<'_> {
        BridgedToken {
            mint: self.mint,
            decimals: self.decimals,
            bridge_opening: &self.bridge_opening,
            destination: None,
        }
    }

    pub fn from_json(v: &Value) -> Result<Option<Self>, String> {
        let Some(b) = v.get("bridged").filter(|x| !x.is_null()) else { return Ok(None) };
        let mint = decode_hex_exact::<32>("bridged.mint_hex", b["mint_hex"].as_str().ok_or("bridged.mint_hex")?)?;
        let decimals = u8::try_from(b["decimals"].as_u64().ok_or("bridged.decimals")?).map_err(|_| "bridged.decimals")?;
        let bridge_opening = hex::decode(b["bridge_opening_hex"].as_str().ok_or("bridged.bridge_opening_hex")?)
            .map_err(|e| format!("bridged.bridge_opening_hex: {e}"))?;
        Ok(Some(OwnedBridgedToken { mint, decimals, bridge_opening }))
    }

    pub fn from_ledger(
        ledger: &Ledger,
        acc: &Account,
        bridged_mints: &[crate::config::BridgedMint],
        mint_override: Option<Pubkey>,
        decimals_override: Option<u8>,
    ) -> Option<Self> {
        let (asset, _) = match acc {
            Account::Svm { token: Some((a, n)), .. } if *n > 0 => (*a, *n),
            Account::Vk(v) => {
                let &(a, n) = v.port.iter().find(|(a, n)| *a != NATIVE && *n > 0)?;
                (a, u64::try_from(n).ok()?)
            }
            _ => return None,
        };
        if !is_l1_asset(asset) {
            return None;
        }
        if let (Some(m), Some(d)) = (mint_override, decimals_override) {
            let mint = m.to_bytes();
            if l1_asset(&dg(&mint), d) == asset {
                let bridge_opening = ledger.bridge_opening(&dg(&mint), d)?;
                return Some(OwnedBridgedToken { mint, decimals: d, bridge_opening });
            }
        }
        for bm in bridged_mints {
            if bm.asset().ok() == Some(asset) {
                let mint = decode_hex_exact::<32>("bridged_mints", &bm.mint_hex).ok()?;
                let bridge_opening = ledger.bridge_opening(&dg(&mint), bm.decimals)?;
                return Some(OwnedBridgedToken { mint, decimals: bm.decimals, bridge_opening });
            }
        }
        None
    }
}

/// Parse a 64-hex payment-link seed directly or from a full link URL (`.../take/<64-hex>` or `#/take/<64-hex>`).
pub fn parse_link_seed(raw: &str) -> Result<[u8; 32], String> {
    let trimmed = raw.trim();
    let candidate = if let Some(after) = trimmed.rsplit_once("/take/").map(|(_, tail)| tail) {
        after.split(['?', '#', '/', '&']).next().unwrap_or(after)
    } else {
        trimmed
    };
    decode_hex_exact::<32>("payment link seed", candidate)
}

/// Read a payment-link seed or URL from `-` (stdin), a readable file path, or directly from `arg`.
pub fn read_link_seed(arg: &str) -> Result<[u8; 32], String> {
    if arg == "-" {
        let mut s = String::new();
        std::io::stdin().read_to_string(&mut s).map_err(|e| format!("stdin: {e}"))?;
        return parse_link_seed(&s);
    }
    let p = Path::new(arg);
    if p.is_file() {
        let s = std::fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))?;
        return parse_link_seed(&s);
    }
    parse_link_seed(arg)
}

/// Derive the one-time keys, address, and unmade descriptor for an un-opened payment link
/// (`wallet-wasm/src/update.rs::link_keys`).
pub fn link_account(vault: &[u8; 32], seed: &[u8; 32]) -> (Keys, Root, Unmade) {
    let keys = Keys::new(seed_in("link", vault, seed));
    let vk = keys.vk();
    let addr = home_of(&vk, None, &PLAIN, 0);
    let unmade = Unmade { vk, floor: None, commitment: PLAIN, number: 0 };
    (keys, addr, unmade)
}

/// Authorization for a single account (or payment link) in a browser-exported frozen escape bundle.
/// Contains ONLY recipient-bound signatures — never any private key, PRF, or seed.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum SignedAuth {
    Ed25519 {
        public_key_hex: String,
        signature_hex: String,
    },
    OneTime {
        vk_hex: String,
        generation: u64,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        nonce: Option<u64>,
        salt: u64,
        shown_hex: Vec<String>,
        path_hex: Vec<String>,
    },
}

/// Optional bridged-token opening bundled alongside an account escape.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BundledToken {
    pub mint_hex: String,
    pub decimals: u8,
    pub bridge_opening_hex: String,
}

/// One pre-signed account (or un-opened payment link) in a [`FrozenEscapeBundle`].
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SignedAccountEscape {
    pub address_hex: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub opening_hex: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unmade_hex: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bridged: Option<BundledToken>,
    pub auth: SignedAuth,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ProvedSlabWire {
    pub proof_bytes_hex: String,
    pub vk_digest_hex: String,
    pub statements_root_hex: String,
    pub batch_count: u16,
    pub security_tier: u8,
}

impl ProvedSlabWire {
    pub fn from_slab(s: &ProvedSlab) -> Self {
        Self {
            proof_bytes_hex: hex::encode(&s.proof_bytes),
            vk_digest_hex: hex::encode(s.vk_digest),
            statements_root_hex: hex::encode(s.statements_root),
            batch_count: s.batch_count,
            security_tier: s.security_tier,
        }
    }

    pub fn to_slab(&self) -> Result<ProvedSlab, String> {
        Ok(ProvedSlab {
            proof_bytes: hex::decode(self.proof_bytes_hex.trim())
                .map_err(|e| format!("proof.proof_bytes_hex: {e}"))?,
            vk_digest: decode_hex_exact::<32>("proof.vk_digest_hex", &self.vk_digest_hex)?,
            statements_root: decode_hex_exact::<32>("proof.statements_root_hex", &self.statements_root_hex)?,
            batch_count: self.batch_count,
            security_tier: self.security_tier,
        })
    }
}

/// One pre-proved private note (SOL or bridged token) in a [`FrozenEscapeBundle`].
/// Proved inside the browser's `escape.wasm` without ever exporting the spend key.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ProvedNoteEscape {
    pub root_hex: String,
    pub nullifier_hex: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mint_hex: Option<String>,
    #[serde(default)]
    pub decimals: u8,
    pub amount: u64,
    pub proof: ProvedSlabWire,
    /// `OPEN` / `OPEN_TOKEN` header (after `[op, salt(8)]`) and `Crossing.brought` body (`key || opening || bridge_opening?`).
    pub head_hex: String,
    pub body_hex: String,
    /// `ITEMS` pieces (`shown_unspent_of`).
    pub items_hex: Vec<String>,
}

/// Signed frozen-vault escape bundle exported by the browser wallet (passkey or recovery code)
/// for offline submission by `solana-squared escape --bundle <file>`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FrozenEscapeBundle {
    pub version: String,
    pub vault_hex: String,
    pub state_root_hex: String,
    pub inbox: u64,
    pub to: String,
    #[serde(default)]
    pub accounts: Vec<SignedAccountEscape>,
    #[serde(default)]
    pub links: Vec<SignedAccountEscape>,
    #[serde(default)]
    pub notes: Vec<ProvedNoteEscape>,
}

fn decode_root_hex(label: &str, h: &str) -> Result<Root, String> {
    Ok(dg(&decode_hex_exact::<32>(label, h)?))
}

fn decode_otk_sig(
    generation: u64,
    nonce_opt: Option<u64>,
    salt: u64,
    shown_hex: &[String],
    path_hex: &[String],
) -> Result<Signature, String> {
    let expected_nonce = generation
        .checked_mul(GENERATION)
        .and_then(|g| g.checked_add(LAST_KEY))
        .ok_or("one-time key generation overflow")?;
    if let Some(n) = nonce_opt && n != expected_nonce {
        return Err(format!("one-time signature nonce {n} does not match generation {generation} last key ({expected_nonce})"));
    }
    let shown: Vec<Root> = shown_hex.iter().map(|s| decode_root_hex("shown", s)).collect::<Result<_, _>>()?;
    let path: Vec<Root> = path_hex.iter().map(|s| decode_root_hex("path", s)).collect::<Result<_, _>>()?;
    if shown.len() != SIG_CHAINS {
        return Err(format!("expected {SIG_CHAINS} OTK shown digests, got {}", shown.len()));
    }
    if path.len() != KEY_DEPTH {
        return Err(format!("expected {KEY_DEPTH} OTK Merkle siblings, got {}", path.len()));
    }
    Ok(Signature { nonce: expected_nonce, salt, shown, path })
}

pub fn encode_otk_auth(vk: &Root, generation: u64, sig: &Signature) -> SignedAuth {
    SignedAuth::OneTime {
        vk_hex: hex::encode(bytes(vk)),
        generation,
        nonce: Some(sig.nonce),
        salt: sig.salt,
        shown_hex: sig.shown.iter().map(|r| hex::encode(bytes(r))).collect(),
        path_hex: sig.path.iter().map(|r| hex::encode(bytes(r))).collect(),
    }
}

/// Rescue SOL and bridged tokens from an un-opened payment link (`--link <file|-|seed-or-url> --to <to>`).
pub fn escape_link(
    by: &Payer,
    link_raw: &str,
    to: Pubkey,
    from: Option<String>,
    kept: Option<&Path>,
    peers: &[String],
    mint_override: Option<Pubkey>,
) -> Result<(), String> {
    let seed = read_link_seed(link_raw)?;
    let (m, l1) = by.open()?;
    if m.custody.is_none() {
        return Err("payment link frozen escape requires a custody proof vault".into());
    }
    let m = asked_at(m, from.clone());
    let vault_addr = m.vault_address()?;
    let (keys, key, unmade_desc) = link_account(&vault_addr, &seed);
    let addr = *bytes(&key);
    let vault = l1.observe_vault()?;
    let direct = kept.is_none() && from.is_none();

    let (opening, account_opt, bridged_opt) = if !peers.is_empty() || (vault.frozen && direct) {
        let state = recovered(&m, &vault, peers)?;
        let opening = state.ledger.account_opening(&key).ok_or("payment link account not found in frozen state (it may already have been claimed)")?;
        let acc = state.ledger.get(&key).cloned();
        let dec = mint_override.and_then(|pm| l1.token_decimals(&pm.to_bytes()).ok());
        let bridged = acc.as_ref().and_then(|a| OwnedBridgedToken::from_ledger(&state.ledger, a, &m.bridged_mints, mint_override, dec));
        (opening, acc, bridged)
    } else {
        let v = match kept {
            Some(f) => {
                let mut v: Value = std::fs::read(f).map_err(|e| e.to_string()).and_then(|b| serde_json::from_slice(&b).map_err(|e| e.to_string())).map_err(|e| format!("{}: {e}", f.display()))?;
                v.get_mut("ok").map(Value::take).unwrap_or(v)
            }
            None => account(&m, &addr)?,
        };
        let encoded = hex::decode(["one_time", "self"].iter().find_map(|k| v["escape"][k].as_str()).ok_or("payment link account not found in frozen state")?)
            .map_err(|e| e.to_string())?;
        let opening = encoded.get(1..).ok_or("empty account opening")?.to_vec();
        let acc = v["account_hex"].as_str().and_then(|h| hex::decode(h).ok()).and_then(|b| Account::read(&mut b.as_slice()));
        let bridged = OwnedBridgedToken::from_json(&v)?;
        (opening, acc, bridged)
    };

    let head = l1.head()?;
    if !head.can_wind_out() {
        return Err("the vault still settles: leave by an exit".into());
    }
    let rec = opened(&head.state, head.consumed, None, &key, &opening)?;
    let missing_tok = token_balance(&rec).filter(|_| bridged_opt.is_none());
    let has_sol = amount(&rec).ok().is_some_and(|n| n > 0);
    let sol_already_paid = !has_sol || l1.has_paid(&item::account_id(&HostKeccak256, &key))?;

    let unmade = if account_opt.as_ref().and_then(Account::as_vk).is_none() { Some(&unmade_desc) } else { None };
    let w = WayOut {
        key,
        to: to.to_bytes(),
        opening: &opening,
        unmade,
        holder: WayOutBy::OneTime(&keys),
    };
    if !sol_already_paid || bridged_opt.is_some() {
        let report = l1.way_out_all(&m, &w, bridged_opt.as_ref().map(OwnedBridgedToken::as_ref).as_ref(), &[], &[])?;
        println!(
            "payment link {} paid {} lamports and {} token units to {} ({} compute units)",
            Pubkey::new_from_array(addr),
            report.sol_paid,
            report.token_paid,
            to,
            report.units
        );
    }
    if let Some((asset, n)) = missing_tok {
        return Err(format!(
            "payment link {} still holds {n} units of bridged asset {asset:#018x}, but no registry opening was supplied (pass --mint <PUBKEY> with ZODA recovery or a light client listing it)",
            Pubkey::new_from_array(addr)
        ));
    }
    Ok(())
}

/// Submit a browser-signed [`FrozenEscapeBundle`] (`--bundle <file>`), keeping all wallet/passkey secrets in the browser.
pub fn escape_bundle(
    by: &Payer,
    path: &Path,
    from: Option<String>,
    peers: &[String],
) -> Result<(), String> {
    let raw = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let bundle: FrozenEscapeBundle = serde_json::from_str(&raw).map_err(|e| format!("{}: {e}", path.display()))?;
    let (m, l1) = by.open()?;
    let m = asked_at(m, from.clone());
    let summary = execute_bundle(&m, &l1, &bundle, from.as_deref(), peers)?;
    let mints = if summary.token_paid_by_mint.is_empty() {
        "0 tokens".to_string()
    } else {
        summary
            .token_paid_by_mint
            .iter()
            .map(|(mint, amt)| format!("{amt} of {}", Pubkey::new_from_array(*mint)))
            .collect::<Vec<_>>()
            .join(", ")
    };
    println!(
        "frozen escape bundle paid {} lamports, {mints}, and {} private note(s) to {} ({} compute units; {} already paid)",
        summary.sol_paid, summary.notes_paid, bundle.to, summary.units, summary.already_paid
    );
    Ok(())
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BundleSummary {
    pub sol_paid: u64,
    pub token_paid_by_mint: BTreeMap<[u8; 32], u64>,
    pub notes_paid: usize,
    pub already_paid: usize,
    pub units: u64,
}

/// Parse `(vault, root, to, amount, item_id)` from the `OPEN` / `OPEN_TOKEN` header bytes
/// (layout: `kind(1) || vault(32) || root(32) || inbox(8) || pins(136) || to(32) || amount(8) || item(32) || more(33)`).
fn parse_note_head(head: &[u8]) -> Result<(u8, [u8; 32], [u8; 32], [u8; 32], u64, [u8; 32]), String> {
    if head.len() != 1 + 32 + 32 + 8 + 136 + 32 + 8 + 32 + 33 {
        return Err(format!("note head_hex has unexpected length {} (expected 314)", head.len()));
    }
    let kind = head[0];
    let vault: [u8; 32] = head[1..33].try_into().unwrap();
    let root: [u8; 32] = head[33..65].try_into().unwrap();
    let to: [u8; 32] = head[209..241].try_into().unwrap();
    let amount = u64::from_le_bytes(head[241..249].try_into().unwrap());
    let item_id: [u8; 32] = head[249..281].try_into().unwrap();
    Ok((kind, vault, root, to, amount, item_id))
}

/// Resumable, idempotent execution of a [`FrozenEscapeBundle`] against any [`L1Rpc`] (live RPC or LiteSVM).
///
/// Already-paid accounts, links, and notes (checked against on-chain `SSQESCAP` nullifiers) are
/// counted as already done rather than failing. A failure on one entry does not prevent remaining
/// entries from leaving; if any entry fails, all remaining errors are returned at the end.
pub fn execute_bundle<R: L1Rpc>(
    m: &NetworkManifest,
    l1: &VaultClient<R>,
    bundle: &FrozenEscapeBundle,
    from: Option<&str>,
    peers: &[String],
) -> Result<BundleSummary, String> {
    if bundle.version != BUNDLE_VERSION {
        return Err(format!("unsupported bundle version {}; expected {BUNDLE_VERSION}", bundle.version));
    }
    let vault_addr = m.vault_address()?;
    if decode_hex_exact::<32>("vault_hex", &bundle.vault_hex)? != vault_addr {
        return Err("bundle is signed for a different vault".into());
    }
    let head = l1.head()?;
    if !head.can_wind_out() {
        return Err("the vault still settles: leave by an exit".into());
    }
    if decode_hex_exact::<32>("state_root_hex", &bundle.state_root_hex)? != head.state || bundle.inbox != head.consumed {
        return Err("bundle state root or inbox does not match the frozen vault on L1".into());
    }
    let to = address(&bundle.to)?.to_bytes();
    let pins = escape_pins(m)?;
    let mut summary = BundleSummary::default();
    let mut failures: Vec<String> = Vec::new();

    // Lazily fetch ZODA recovered state only if an entry omits its opening.
    let need_lookup = bundle.accounts.iter().chain(&bundle.links).any(|a| a.opening_hex.is_none());
    let zoda = if need_lookup && (!peers.is_empty() || from.is_none()) {
        Some(recovered(m, &l1.observe_vault()?, peers)?)
    } else {
        None
    };

    for (idx, entry) in bundle.accounts.iter().chain(&bundle.links).enumerate() {
        let label = format!("account/link #{idx} ({})", &entry.address_hex[..entry.address_hex.len().min(12)]);
        let step = (|| -> Result<(), String> {
            let addr = decode_hex_exact::<32>("address_hex", &entry.address_hex)?;
            let key = dg(&addr);
            let (opening, bridged_from_lookup) = match &entry.opening_hex {
                Some(h) => (hex::decode(h).map_err(|e| format!("opening_hex: {e}"))?, None),
                None => {
                    if let Some(ref rec) = zoda {
                        let op = rec.ledger.account_opening(&key).ok_or("account missing from recovered ledger")?;
                        let b = rec.ledger.get(&key).and_then(|a| OwnedBridgedToken::from_ledger(&rec.ledger, a, &m.bridged_mints, None, None));
                        (op, b)
                    } else {
                        let v = account(m, &addr)?;
                        let encoded = hex::decode(["one_time", "self"].iter().find_map(|k| v["escape"][k].as_str()).ok_or("account missing from light client")?)
                            .map_err(|e| e.to_string())?;
                        let op = encoded.get(1..).ok_or("empty opening")?.to_vec();
                        let b = OwnedBridgedToken::from_json(&v)?;
                        (op, b)
                    }
                }
            };
            let bridged = match &entry.bridged {
                Some(bt) => Some(OwnedBridgedToken {
                    mint: decode_hex_exact::<32>("bridged.mint_hex", &bt.mint_hex)?,
                    decimals: bt.decimals,
                    bridge_opening: hex::decode(&bt.bridge_opening_hex).map_err(|e| format!("bridged.bridge_opening_hex: {e}"))?,
                }),
                None => bridged_from_lookup,
            };
            let rec = opened(&head.state, head.consumed, None, &key, &opening)?;
            let missing_tok = token_balance(&rec).filter(|_| bridged.is_none());
            let has_sol = amount(&rec).ok().is_some_and(|n| n > 0);
            let sol_paid = !has_sol || l1.has_paid(&item::account_id(&HostKeccak256, &key))?;
            let tok_paid = match &bridged {
                None => missing_tok.is_none(),
                Some(bt) => l1.has_paid(&wire_bridged::account_token_id(&HostKeccak256, &key, &bt.mint))?,
            };
            if sol_paid && tok_paid {
                if has_sol || bridged.is_some() {
                    summary.already_paid += 1;
                }
                return Ok(());
            }
            let unmade_parsed = match &entry.unmade_hex {
                Some(h) => {
                    let raw = hex::decode(h).map_err(|e| format!("unmade_hex: {e}"))?;
                    let mut r = dsig_solana_wire::claim_run::Reader(&raw);
                    let u = Unmade::read(&mut r).map_err(|e| format!("unmade_hex: {e:?}"))?;
                    if !r.0.is_empty() {
                        return Err("trailing bytes in unmade_hex".into());
                    }
                    Some(u)
                }
                None => None,
            };
            let holder = match &entry.auth {
                SignedAuth::Ed25519 { public_key_hex, signature_hex } => WayOutBy::Signer(
                    decode_hex_exact::<64>("signature_hex", signature_hex)?,
                    decode_hex_exact::<32>("public_key_hex", public_key_hex)?,
                ),
                SignedAuth::OneTime { vk_hex, generation, nonce, salt, shown_hex, path_hex } => WayOutBy::OneTimeSigned {
                    vk: decode_root_hex("vk_hex", vk_hex)?,
                    generation: *generation,
                    signature: decode_otk_sig(*generation, *nonce, *salt, shown_hex, path_hex)?,
                },
            };
            if !sol_paid || bridged.is_some() {
                let w = WayOut { key, to, opening: &opening, unmade: unmade_parsed.as_ref(), holder };
                let rep = l1.way_out_all(m, &w, bridged.as_ref().map(OwnedBridgedToken::as_ref).as_ref(), &[], &[])?;
                summary.sol_paid = summary.sol_paid.saturating_add(rep.sol_paid);
                if rep.token_paid > 0
                    && let Some(bt) = &bridged
                {
                    *summary.token_paid_by_mint.entry(bt.mint).or_default() += rep.token_paid;
                }
                summary.units = summary.units.saturating_add(rep.units);
            }
            if let Some((asset, n)) = missing_tok {
                return Err(format!(
                    "account still holds {n} units of bridged asset {asset:#018x}, but no registry opening was bundled"
                ));
            }
            Ok(())
        })();
        if let Err(e) = step {
            failures.push(format!("{label}: {e}"));
        }
    }

    for (idx, note) in bundle.notes.iter().enumerate() {
        let label = format!("note #{idx} ({})", &note.nullifier_hex[..note.nullifier_hex.len().min(12)]);
        let step = (|| -> Result<(), String> {
            let nullifier = decode_hex_exact::<32>("nullifier_hex", &note.nullifier_hex)?;
            let mint = match &note.mint_hex {
                Some(h) if !h.is_empty() => decode_hex_exact::<32>("mint_hex", h)?,
                _ => [0; 32],
            };
            let head_bytes = hex::decode(&note.head_hex).map_err(|e| format!("head_hex: {e}"))?;
            let body_bytes = hex::decode(&note.body_hex).map_err(|e| format!("body_hex: {e}"))?;
            let (kind, h_vault, h_root, h_to, h_amount, h_item) = parse_note_head(&head_bytes)?;
            if kind != 1 {
                return Err(format!("bundled note head has unexpected kind {kind} (expected 1)"));
            }
            if h_vault != vault_addr || h_root != head.state || h_to != to {
                return Err("note header vault, state root, or recipient differs from bundle".into());
            }
            if h_item != nullifier {
                return Err("note header nullifier differs from bundle nullifier_hex".into());
            }
            if l1.has_paid(&nullifier)? {
                summary.already_paid += 1;
                return Ok(());
            }
            let pieces: Vec<Vec<u8>> = note.items_hex.iter().map(|h| hex::decode(h).map_err(|e| format!("items_hex: {e}"))).collect::<Result<_, _>>()?;
            let proof_slab = note.proof.to_slab()?;
            let units = l1.pay_proved_note_parts(&pins, &nullifier, &mint, &to, proof_slab, &head_bytes, &body_bytes, &pieces, None)?;
            if mint == [0; 32] {
                summary.sol_paid = summary.sol_paid.saturating_add(h_amount);
            } else {
                *summary.token_paid_by_mint.entry(mint).or_default() += h_amount;
            }
            summary.notes_paid += 1;
            summary.units = summary.units.saturating_add(units);
            Ok(())
        })();
        if let Err(e) = step {
            failures.push(format!("{label}: {e}"));
        }
    }

    if !failures.is_empty() {
        let mints = if summary.token_paid_by_mint.is_empty() {
            "0 tokens".to_string()
        } else {
            summary
                .token_paid_by_mint
                .iter()
                .map(|(mint, amt)| format!("{amt} of {}", Pubkey::new_from_array(*mint)))
                .collect::<Vec<_>>()
                .join(", ")
        };
        return Err(format!(
            "paid {} lamports, {mints}, and {} note(s), but {} item(s) still owed:\n{}",
            summary.sol_paid,
            summary.notes_paid,
            failures.len(),
            failures.join("\n")
        ));
    }
    Ok(summary)
}

#[cfg(all(test, feature = "litesvm-backend"))]
mod tests {
    use super::*;
    use crate::cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
    use crate::config::BridgedMint;
    use crate::l1::way_out::pinned;
    use crate::vault_program;
    use panzk_zkvm::solana_squared::evidence::VkDesc;
    use panzk_zkvm::solana_squared::note_box::note_box_vk;
    use panzk_zkvm::solana_squared::shielded_amm::Shielded;
    use panzk_zkvm::solana_squared::shielded_note::pay_to;
    use crate::l1::way_out::bridged_tests::paid_inside;
    use dsig_realcrypto::mlkem_diversified::Wallet as NoteWallet;
    use panzk_zkvm::solana_squared::step::child::Code;
    use panzk_zkvm::solana_squared::step::claims::vk_of;
    use panzk_zkvm::solana_squared::step::{Batch, Ledger, account};
    use solana_keypair::Keypair;

    const USDC: [u8; 32] = [0x5C; 32];
    const DEC: u8 = 6;

    fn put_mint(l: &crate::l1::InMemoryLiteSvmL1, mint: &[u8; 32], decimals: u8, supply: u64) {
        let mut data = vec![0u8; 82];
        data[36..44].copy_from_slice(&supply.to_le_bytes());
        data[44] = decimals;
        data[45] = 1;
        l.rpc.put(mint, &panzk_zkvm::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID, data).unwrap();
    }

    fn spl_holding(mint: &[u8; 32], owner: &[u8; 32], amount: u64) -> Vec<u8> {
        let mut d = vec![0u8; 165];
        d[..32].copy_from_slice(mint);
        d[32..64].copy_from_slice(owner);
        d[64..72].copy_from_slice(&amount.to_le_bytes());
        d[108] = 1;
        d
    }

    fn settle_ledger(l: &crate::l1::InMemoryLiteSvmL1, m: &NetworkManifest, ledger: &Ledger) {
        l.settle_unproved(m, *bytes(&ledger.root()), ledger.inbox).unwrap();
    }

    #[test]
    fn parse_link_seed_accepts_hex_urls_and_files_and_matches_wallet_wasm_derivation() {
        let seed = [0xABu8; 32];
        let hex_seed = hex::encode(seed);
        assert_eq!(parse_link_seed(&hex_seed).unwrap(), seed);
        assert_eq!(parse_link_seed(&format!("https://solsqrd.dregg.pro/#/take/{hex_seed}")).unwrap(), seed);
        assert_eq!(parse_link_seed(&format!("http://127.0.0.1:8080/take/{hex_seed}?net=local")).unwrap(), seed);
        assert!(parse_link_seed("not-a-seed").is_err());

        // Reading from a file avoids putting the secret in shell history / ps.
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("link.txt");
        std::fs::write(&file, format!("https://solsqrd.dregg.pro/#/take/{hex_seed}\n")).unwrap();
        assert_eq!(read_link_seed(file.to_str().unwrap()).unwrap(), seed);

        // Exact cross-check against wallet-wasm's `in_vault("link", vault, seed)` -> `Keys::new` -> `home_of(vk, None, PLAIN, 0)`.
        let vault = [0x11u8; 32];
        let (keys, addr, unmade) = link_account(&vault, &seed);
        assert_eq!(keys.vk(), Keys::new(seed_in("link", &vault, &seed)).vk());
        assert_eq!(addr, unmade.address());
    }

    #[test]
    fn passkey_bundle_and_unopened_link_escape_without_secrets_resume_and_refuse_redirect() {
        let dir = tempfile::tempdir().unwrap();
        let mut made = generate_cluster_configs(&KeygenOptions {
            pool: false,
            custody: true,
            bridged_mints: vec![BridgedMint::of(&USDC, DEC)],
            execution: crate::config::L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
            max_rounds: 1,
            max_seqs: 4,
            ticket_bits: 0,
            tickets: 0,
            relays: Some(0),
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let m = &mut made.manifest;
        let (name, prog) = pinned(m, [1; 32], [0; 32], || Ok([0x5E; 32])).unwrap();
        let p = m.custody.as_mut().unwrap();
        (p.batch_circuit, p.escape_circuit, p.escape_verifier) = ([1; 32], name, prog);
        let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
        let payer = l.payer_keypair().unwrap().pubkey().to_bytes();

        put_mint(&l, &USDC, DEC, 5_000_000);
        let payer_ata = Pubkey::new_from_array(crate::l1::associated_token_address(&payer, &USDC));
        l.rpc.put(&payer_ata.to_bytes(), &panzk_zkvm::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID, spl_holding(&USDC, &payer, 5_000_000)).unwrap();

        let prf_secret = [0x77u8; 32];
        let passkey_otk = Keys::new(seed_in("one-time", &l.vault_address, &prf_secret));
        let passkey_addr = home_of(&passkey_otk.vk(), None, &PLAIN, 0);
        let link_seed = [0x42u8; 32];
        let (link_keys, link_addr, link_unmade) = link_account(&l.vault_address, &link_seed);

        let usdc_asset = l1_asset(&dg(&USDC), DEC);
        let genesis = Ledger::genesis_of(
            vec![
                (passkey_addr, account(&passkey_otk.vk(), &PLAIN)),
            ],
            &[],
            &[],
            &[(dg(&USDC), DEC)],
        ).unwrap();
        let mut b = Batch::new(m.step_chain().unwrap().instance(), &genesis);
        l.enqueue(crate::l1::clean::Kind::Deposit, *bytes(&passkey_addr), 3_000_000, None, &[], None).unwrap();
        l.enqueue(crate::l1::clean::Kind::Deposit, *bytes(&passkey_addr), 400_000, None, &[], Some((USDC, payer_ata.to_bytes()))).unwrap();
        b.deposit(passkey_addr, 3_000_000).unwrap();
        assert!(b.tokens(passkey_addr, 400_000, passkey_addr, dg(&USDC), DEC).unwrap());
        paid_inside(&mut b, Some((&l, payer_ata.to_bytes())), (USDC, DEC), &[(link_addr, 1_500_000, 150_000)]);
        let ledger = b.ledger().clone();
        settle_ledger(&l, m, &ledger);
        l.warp_slots(m.wind_slots + 1).unwrap();

        let to = [0xD9; 32];
        l.airdrop(&to, 1_000_000).unwrap();
        let pk_sig = passkey_otk.sign_last(&wind_out::consent(&l.vault_address, &passkey_addr, &to));
        let lk_sig = link_keys.sign_last(&wind_out::consent(&l.vault_address, &link_addr, &to));
        let bo = ledger.bridge_opening(&dg(&USDC), DEC).unwrap();
        let bt = BundledToken { mint_hex: hex::encode(USDC), decimals: DEC, bridge_opening_hex: hex::encode(&bo) };

        let bundle = FrozenEscapeBundle {
            version: BUNDLE_VERSION.into(),
            vault_hex: hex::encode(l.vault_address),
            state_root_hex: hex::encode(bytes(&ledger.root())),
            inbox: ledger.inbox,
            to: Pubkey::new_from_array(to).to_string(),
            accounts: vec![SignedAccountEscape {
                address_hex: hex::encode(bytes(&passkey_addr)),
                opening_hex: Some(hex::encode(ledger.account_opening(&passkey_addr).unwrap())),
                unmade_hex: None,
                bridged: Some(bt.clone()),
                auth: encode_otk_auth(&passkey_otk.vk(), passkey_otk.generation(), &pk_sig),
            }],
            links: vec![SignedAccountEscape {
                address_hex: hex::encode(bytes(&link_addr)),
                opening_hex: Some(hex::encode(ledger.account_opening(&link_addr).unwrap())),
                unmade_hex: Some(hex::encode(link_unmade.bytes())),
                bridged: Some(bt),
                auth: encode_otk_auth(&link_keys.vk(), link_keys.generation(), &lk_sig),
            }],
            notes: vec![],
        };

        // Zero secret material leaks into the serialized bundle!
        let serialized = serde_json::to_string(&bundle).unwrap();
        assert!(!serialized.contains(&hex::encode(prf_secret)));
        assert!(!serialized.contains(&hex::encode(link_seed)));

        // Redirecting the bundle to an attacker address is cryptographically refused on-chain!
        let mut stolen = bundle.clone();
        let attacker = [0xEE; 32];
        l.airdrop(&attacker, 1_000_000).unwrap();
        stolen.to = Pubkey::new_from_array(attacker).to_string();
        assert!(execute_bundle(m, &l, &stolen, None, &[]).is_err());

        // X1 test: bundle with `bridged: None` on an account that holds USDC pays SOL and MUST return Err naming the unpaid tokens (both first AND second run!).
        let mut missing_bridged = FrozenEscapeBundle { links: vec![], ..bundle.clone() };
        missing_bridged.accounts[0].bridged = None;
        let err1 = execute_bundle(m, &l, &missing_bridged, None, &[]).unwrap_err();
        assert!(err1.contains("400000") && err1.contains("bridged asset"), "first run must name unpaid tokens, got: {err1}");
        assert_eq!(l.balance(&to).unwrap(), 1_000_000 + 3_000_000);
        let err2 = execute_bundle(m, &l, &missing_bridged, None, &[]).unwrap_err();
        assert!(err2.contains("400000") && err2.contains("bridged asset"), "second run must still name unpaid tokens, got: {err2}");

        // U5 half-paid resume test: now run the complete bundle — passkey SOL is already paid, so its USDC AND the un-opened link's SOL + USDC all finish cleanly!
        let s2 = execute_bundle(m, &l, &bundle, None, &[]).unwrap();
        assert_eq!(s2.sol_paid, 1_500_000);
        assert_eq!(s2.token_paid_by_mint.get(&USDC).copied(), Some(550_000));
        assert_eq!(s2.already_paid, 0);

        assert_eq!(l.balance(&to).unwrap(), 1_000_000 + 4_500_000);
        let to_ata = Pubkey::new_from_array(crate::l1::associated_token_address(&to, &USDC));
        let ata_data = l.account(&to_ata).unwrap().unwrap().data;
        assert_eq!(u64::from_le_bytes(ata_data[64..72].try_into().unwrap()), 550_000);

        // Second full execution is idempotent: returns Ok with 0 paid and 2 already_paid (zero double-spend!).
        let s3 = execute_bundle(m, &l, &bundle, None, &[]).unwrap();
        assert_eq!(s3.sol_paid, 0);
        assert!(s3.token_paid_by_mint.is_empty());
        assert_eq!(s3.already_paid, 2);
    }

    #[test]
    fn escape_notes_custody_pays_both_sol_and_bridged_token_notes_in_token_pool() {
        // U3 test: a bridged-token shielded pool holding BOTH a native SOL note AND a bridged USDC note;
        // `ops::escape_notes_custody` must withdraw BOTH!
        let dir = tempfile::tempdir().unwrap();
        let mut made = generate_cluster_configs(&KeygenOptions {
            pool: true,
            pool_of_bridged: true,
            bridged_mints: vec![BridgedMint::of(&USDC, DEC)],
            custody: true,
            max_rounds: 1,
            max_seqs: 4,
            ticket_bits: 0,
            tickets: 0,
            relays: Some(0),
            execution: crate::config::L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let m = &mut made.manifest;
        m.genesis_pool.as_mut().unwrap().shown_to_l1 = true;
        let pool = PoolEnv::of(m).unwrap().unwrap();
        let usdc = l1_asset(&dg(&USDC), DEC);
        assert_eq!(pool.shielded.asset, usdc);
        // Verify config::as_named().escape.notesKeyShown matches PoolEnv::of(m).shielded.parts(..) byte-for-byte!
        let named = m.as_named().unwrap();
        let expected_key_shown = hex::encode(
            pool.shielded
                .parts(panzk_zkvm::solana_squared::shielded_note::CIRCUITS.each_ref())
                .concat(),
        );
        assert_eq!(named["escape"]["notesKeyShown"].as_str(), Some(expected_key_shown.as_str()));

        let mut accounts: Vec<_> = m.genesis_ledger().unwrap().accounts().map(|(k, a)| (*k, a.clone())).collect();
        let Account::Vk(notes_acc) = &mut accounts.iter_mut().find(|(k, _)| *k == pool.notes).unwrap().1 else { panic!("notes") };
        notes_acc.vk = panzk_zkvm::solana_squared::step::wide(&vk_of(&VkDesc::Shielded(pool.shielded)));
        let genesis = Ledger::genesis_of(accounts, &[note_box_vk()], &[], &[(dg(&USDC), DEC)]).unwrap();
        m.genesis_ledger_hex = hex::encode(genesis.to_snapshot_bytes());

        let pins = escape_pins(m).unwrap();
        let p = m.custody.as_mut().unwrap();
        (p.batch_circuit, p.escape_circuit, p.escape_verifier) = ([1; 32], pins.circuit_id(), Some([0x5E; 32]));
        let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
        if std::env::var_os("DSIG_SOLANA_SBF_SO").is_none() {
            let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
            let cand = [
                root.join("dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so"),
                std::path::PathBuf::from("/home/ember/mdpool/dww-integ/sbf/current/dsig_solana_sbf.so"),
            ];
            let so = cand
                .iter()
                .find(|p| p.exists())
                .expect("dsig_solana_sbf.so not found; set DSIG_SOLANA_SBF_SO or build dsig-solana-sbf");
            l.rpc.add_program(&pins.verifier, &std::fs::read(so).unwrap()).unwrap();
        }
        let payer = l.payer_keypair().unwrap().pubkey().to_bytes();
        put_mint(&l, &USDC, DEC, 5_000_000);
        let payer_ata = Pubkey::new_from_array(crate::l1::associated_token_address(&payer, &USDC));
        l.rpc.put(&payer_ata.to_bytes(), &panzk_zkvm::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID, spl_holding(&USDC, &payer, 5_000_000)).unwrap();

        let spend_seed = [0x31u8; 32];
        let view_seed = [0x32u8; 32];
        let keys = note_history::Keys::new(spend_seed, &view_seed);
        let wallet = NoteWallet::from_seed(&view_seed, &dreggference_wire::pool5::pool5_pk_prf(&spend_seed));
        let addr = wallet.address(&wallet.index(&[3; 8]));

        let mut shielded = Shielded::new(pool.shielded, pins.instance, pool.notes, 0);
        let (sol_note, sol_rec) = pay_to(&addr, NATIVE, 2_000_000, &[0x41; 32]).unwrap();
        let (tok_note, tok_rec) = pay_to(&addr, usdc, 250_000, &[0x42; 32]).unwrap();
        let sol_cm = sol_note.commitment();
        let tok_cm = tok_note.commitment();
        shielded = shielded.extend_history(&[sol_cm], vec![], &[], 0).unwrap();
        shielded = shielded.extend_history(&[tok_cm], vec![], &[], 0).unwrap();
        let root = shielded.note_root();
        shielded = shielded.extend_history(&[], vec![root], &[], 0).unwrap();

        let told = crate::note_history::Told {
            seq: 1,
            epoch: 0,
            anchors: shielded.anchors().iter().map(hex::encode).collect(),
            leaves: vec![hex::encode(sol_cm), hex::encode(tok_cm)],
            spent: vec![],
            records: vec![
                crate::wire::ShieldedRecordWire {
                    commitment_hex: hex::encode(sol_rec.cm),
                    leaf_index: 0,
                    ciphertext_hex: hex::encode(sol_rec.kem.as_slice()),
                    body_hex: hex::encode(sol_rec.body),
                    sealed_hex: None,
                },
                crate::wire::ShieldedRecordWire {
                    commitment_hex: hex::encode(tok_rec.cm),
                    leaf_index: 1,
                    ciphertext_hex: hex::encode(tok_rec.kem.as_slice()),
                    body_hex: hex::encode(tok_rec.body),
                    sealed_hex: None,
                },
            ],
            flow: String::new(),
        };
        let history = crate::note_history::History::of(&told).unwrap();

        l.enqueue(crate::l1::clean::Kind::Deposit, *bytes(&pool.notes), 5_000_000, None, &[], None).unwrap();
        l.enqueue(crate::l1::clean::Kind::Deposit, *bytes(&pool.notes), 500_000, None, &[], Some((USDC, payer_ata.to_bytes()))).unwrap();
        let mut final_accs: Vec<_> = genesis.accounts().map(|(k, a)| (*k, a.clone())).collect();
        for (k, a) in &mut final_accs {
            if *k == pool.notes
                && let Account::Vk(v) = a
            {
                v.port.clear();
                v.commitment = panzk_zkvm::solana_squared::step::wide(&shielded.commitment());
            }
        }
        let mut b = Batch::new(pins.instance, &Ledger::genesis_of(final_accs, &[note_box_vk()], &[], &[(dg(&USDC), DEC)]).unwrap());
        b.deposit(pool.notes, 5_000_000).unwrap();
        assert!(b.tokens(pool.notes, 500_000, pool.notes, dg(&USDC), DEC).unwrap());
        let final_ledger = b.ledger().clone();
        settle_ledger(&l, m, &final_ledger);
        l.warp_slots(m.wind_slots + 1).unwrap();

        let record = final_ledger.account_opening(&pool.notes).unwrap();
        let bo = final_ledger.bridge_opening(&dg(&USDC), DEC).unwrap();
        let bt = OwnedBridgedToken { mint: USDC, decimals: DEC, bridge_opening: bo };
        let to = [0xC7; 32];
        l.airdrop(&to, 1_000_000).unwrap();

        super::escape_notes_custody(&l, &pins, pool.shielded.asset, &history, &shielded, &record, Some(&bt), &keys, to).unwrap();
        assert_eq!(l.balance(&to).unwrap(), 1_000_000 + 2_000_000);
        let to_ata = Pubkey::new_from_array(crate::l1::associated_token_address(&to, &USDC));
        let ata_data = l.account(&to_ata).unwrap().unwrap().data;
        assert_eq!(u64::from_le_bytes(ata_data[64..72].try_into().unwrap()), 250_000);
    }

    #[test]
    fn leave_sol_only_below_token_holding_account_and_refuse_silent_token_drop() {
        // U4 + U6 test:
        // (a) A SOL-only account below a holding account that holds USDC leaves its SOL cleanly;
        // (b) An account holding a dynamically registered bridged token without a bridge_opening pays SOL
        //     and returns an explicit error naming the asset instead of dropping the tokens silently,
        //     then succeeds when `--mint` + `bridge_ledger` are provided!
        let dir = tempfile::tempdir().unwrap();
        let mut made = generate_cluster_configs(&KeygenOptions {
            pool: false,
            custody: true,
            bridged_mints: vec![], // intentionally empty to simulate dynamically registered mint (U6)!
            // Ledgers inside this one are under the key that names this tree.
            execution: crate::config::L1ExecutionKind::L1ZkProof {
                room: format!("open:{}", hex::encode([7; 32])),
                root: Some(hex::encode([8; 32])),
                tree: Some(hex::encode(bytes(&[55, 5, 5, 5]))),
            },
            max_rounds: 1,
            max_seqs: 4,
            ticket_bits: 0,
            tickets: 0,
            relays: Some(0),
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let m = &mut made.manifest;
        let (name, prog) = pinned(m, [1; 32], [0; 32], || Ok([0x5E; 32])).unwrap();
        let p = m.custody.as_mut().unwrap();
        (p.batch_circuit, p.escape_circuit, p.escape_verifier) = ([1; 32], name, prog);
        let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
        let payer = l.payer_keypair().unwrap().pubkey().to_bytes();
        put_mint(&l, &USDC, DEC, 5_000_000);
        let payer_ata = Pubkey::new_from_array(crate::l1::associated_token_address(&payer, &USDC));
        l.rpc.put(&payer_ata.to_bytes(), &panzk_zkvm::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID, spl_holding(&USDC, &payer, 5_000_000)).unwrap();

        let sol_only_kp = Keypair::new_from_array([61; 32]);
        let tok_kp = Keypair::new_from_array([62; 32]);
        let usdc_asset = l1_asset(&dg(&USDC), DEC);

        let mut cb = Batch::new([9; 4], &Ledger::genesis_of(vec![], &[], &[], &[(dg(&USDC), DEC)]).unwrap());
        cb.deposit(dg(sol_only_kp.pubkey().as_array()), 1_200_000).unwrap();
        let inner = cb.ledger().clone();
        let code = Code { tree: [55, 5, 5, 5] };
        let child_at: Root = [92, 6, 6, 6];
        let parent_gen = Ledger::genesis_of(
            vec![
                (child_at, account(&code.vk(), &inner.root())),
            ],
            &[],
            &[],
            &[(dg(&USDC), DEC)],
        ).unwrap();
        let mut pb = Batch::new(m.step_chain().unwrap().instance(), &parent_gen);
        l.enqueue(crate::l1::clean::Kind::Deposit, *bytes(&child_at), 1_200_000, None, &[], None).unwrap();
        l.enqueue(crate::l1::clean::Kind::Deposit, *bytes(&child_at), 500_000, None, &[], Some((USDC, payer_ata.to_bytes()))).unwrap();
        pb.deposit(child_at, 1_200_000).unwrap();
        assert!(pb.tokens(child_at, 500_000, child_at, dg(&USDC), DEC).unwrap());
        paid_inside(&mut pb, Some((&l, payer_ata.to_bytes())), (USDC, DEC), &[(dg(tok_kp.pubkey().as_array()), 1_100_000, 333_000)]);
        let parent = pb.ledger().clone();
        settle_ledger(&l, m, &parent);
        l.warp_slots(m.wind_slots + 1).unwrap();

        // U4: SOL-only account inside child ledger whose parent holding account holds USDC (and parent JSON has bridged!).
        let parent_json = serde_json::json!({
            "bridged": {
                "mint_hex": hex::encode(USDC),
                "decimals": DEC,
                "asset": usdc_asset.to_string(),
                "amount": "500000",
                "bridge_opening_hex": hex::encode(parent.bridge_opening(&dg(&USDC), DEC).unwrap()),
            }
        });
        let kept_child = crate::below::Kept { batches: 1, ledger: inner.clone(), below: BTreeMap::new() };
        let inside = leaving::Inside::of(m, &[*bytes(&child_at)], &kept_child, parent.account_opening(&child_at).unwrap()).unwrap();
        let sol_key_file = dir.path().join("sol_only.json");
        std::fs::write(&sol_key_file, serde_json::to_string(&sol_only_kp.to_bytes().to_vec()).unwrap()).unwrap();
        let dest_sol = Pubkey::new_from_array([0xF1; 32]);
        l.airdrop(&dest_sol.to_bytes(), 1_000_000).unwrap();
        let by_u4 = leaving::By {
            signer_key: Some(&sol_key_file),
            one_time_key: None,
            recovery_code: None,
            number: 0,
            mint: None,
            bridge_ledger: Some(&parent),
            program_key: None,
            spl_account: None,
            home_below: None,
            treasury: None,
            legs: None,
            lamports: None,
            step: None,
            leaves: None,
        };
        leaving::leave(m, &l, sol_only_kp.pubkey(), Some(dest_sol), by_u4, Some(&inside), Some(&parent_json)).unwrap();
        assert_eq!(l.balance(&dest_sol.to_bytes()).unwrap(), 1_000_000 + 1_200_000);

        // U6: Dynamically registered mint (not in m.bridged_mints) -> without --mint, SOL leaves AND leave() errors loudly naming the unpaid bridged asset!
        let tok_key_file = dir.path().join("tok.json");
        std::fs::write(&tok_key_file, serde_json::to_string(&tok_kp.to_bytes().to_vec()).unwrap()).unwrap();
        let dest_tok = Pubkey::new_from_array([0xF2; 32]);
        l.airdrop(&dest_tok.to_bytes(), 1_000_000).unwrap();
        let tok_json = serde_json::json!({
            "lamports": "1100000",
            "nonce": serde_json::Value::Null,
            "account_hex": hex::encode(parent.get(&dg(tok_kp.pubkey().as_array())).unwrap().to_bytes()),
            "escape": { "self": hex::encode(parent.escape(&dg(tok_kp.pubkey().as_array()), 0).unwrap()) }
        });
        let by_u6_no_mint = leaving::By {
            signer_key: Some(&tok_key_file),
            one_time_key: None,
            recovery_code: None,
            number: 0,
            mint: None,
            bridge_ledger: Some(&parent),
            program_key: None,
            spl_account: None,
            home_below: None,
            treasury: None,
            legs: None,
            lamports: None,
            step: None,
            leaves: None,
        };
        let err = leaving::leave(m, &l, tok_kp.pubkey(), Some(dest_tok), by_u6_no_mint, None, Some(&tok_json)).unwrap_err();
        assert!(err.contains("still holds 333000 units"), "expected explicit unpaid-token error, got: {err}");
        assert_eq!(l.balance(&dest_tok.to_bytes()).unwrap(), 1_000_000 + 1_100_000);

        // Now pass `--mint USDC` with `bridge_ledger`: tokens leave cleanly (SOL already paid)!
        let by_u6_with_mint = leaving::By {
            signer_key: Some(&tok_key_file),
            one_time_key: None,
            recovery_code: None,
            number: 0,
            mint: Some(Pubkey::new_from_array(USDC)),
            bridge_ledger: Some(&parent),
            program_key: None,
            spl_account: None,
            home_below: None,
            treasury: None,
            legs: None,
            lamports: None,
            step: None,
            leaves: None,
        };
        leaving::leave(m, &l, tok_kp.pubkey(), Some(dest_tok), by_u6_with_mint, None, Some(&tok_json)).unwrap();
        let to_ata = Pubkey::new_from_array(crate::l1::associated_token_address(&dest_tok.to_bytes(), &USDC));
        let ata_data = l.account(&to_ata).unwrap().unwrap().data;
        assert_eq!(u64::from_le_bytes(ata_data[64..72].try_into().unwrap()), 333_000);
    }

    /// Kills N22 (`vault_hex != vault_addr`) and N23 (bundled note header vault/root/recipient binding).
    #[test]
    fn execute_bundle_refuses_wrong_vault_and_mismatched_note_header() {
        let dir = tempfile::tempdir().unwrap();
        let mut made = generate_cluster_configs(&KeygenOptions {
            pool: false,
            custody: true,
            bridged_mints: vec![],
            execution: crate::config::L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
            max_rounds: 1,
            max_seqs: 4,
            ticket_bits: 0,
            tickets: 0,
            relays: Some(0),
            ..KeygenOptions::new(dir.path().join("net"))
        })
        .unwrap();
        let m = &mut made.manifest;
        let (name, prog) = pinned(m, [1; 32], [0; 32], || Ok([0x5E; 32])).unwrap();
        let p = m.custody.as_mut().unwrap();
        (p.batch_circuit, p.escape_circuit, p.escape_verifier) = ([1; 32], name, prog);
        let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
        let ledger = m.genesis_ledger().unwrap();
        settle_ledger(&l, m, &ledger);
        l.warp_slots(m.wind_slots + 1).unwrap();

        let to = [0xD9; 32];
        let attacker = [0xEE; 32];
        let mut wrong_vault = l.vault_address;
        wrong_vault[0] ^= 0xFF;

        // Kills N22: wrong vault_hex MUST be rejected immediately.
        let b_vault = FrozenEscapeBundle {
            version: BUNDLE_VERSION.into(),
            vault_hex: hex::encode(wrong_vault),
            state_root_hex: hex::encode(bytes(&ledger.root())),
            inbox: ledger.inbox,
            to: Pubkey::new_from_array(to).to_string(),
            accounts: vec![],
            links: vec![],
            notes: vec![],
        };
        let err_n22 = execute_bundle(m, &l, &b_vault, None, &[]).unwrap_err();
        assert!(err_n22.contains("vault"), "wrong vault_hex MUST fail (N22), got: {err_n22}");

        // Kills N23: bundled note header whose recipient (`h_to = attacker`) differs from `bundle.to` MUST fail!
        let nf = [0x55u8; 32];
        let mut bad_head = Vec::new();
        bad_head.push(1u8); // kind = 1
        bad_head.extend_from_slice(&l.vault_address);
        bad_head.extend_from_slice(bytes(&ledger.root()));
        bad_head.extend_from_slice(&attacker); // != to!
        bad_head.extend_from_slice(&1_000u64.to_le_bytes());
        bad_head.extend_from_slice(&nf);
        let b_note = FrozenEscapeBundle {
            version: BUNDLE_VERSION.into(),
            vault_hex: hex::encode(l.vault_address),
            state_root_hex: hex::encode(bytes(&ledger.root())),
            inbox: ledger.inbox,
            to: Pubkey::new_from_array(to).to_string(),
            accounts: vec![],
            links: vec![],
            notes: vec![BundledNoteEscape {
                nullifier_hex: hex::encode(nf),
                mint_hex: None,
                head_hex: hex::encode(&bad_head),
                body_hex: String::new(),
                items_hex: vec![],
                proof: BundledSlabProof {
                    statement: vec![],
                    proof_hex: String::new(),
                    tier: 1,
                },
            }],
        };
        let err_n23 = execute_bundle(m, &l, &b_note, None, &[]).unwrap_err();
        assert!(
            err_n23.contains("vault, state root, or recipient differs"),
            "mismatched note header recipient MUST be rejected upfront (N23), got: {err_n23}"
        );
    }

}
