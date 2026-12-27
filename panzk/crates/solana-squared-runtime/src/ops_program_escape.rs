// SPDX-License-Identifier: AGPL-3.0-or-later
//! Unified `solana-squared escape --program <JSON>` command for any `boundKey` program, venue,
//! hall, contract, agent, or LP-tracked CPMM pool on a frozen custody vault.

use serde::Deserialize;

use super::*;
use crate::l1::way_out::program::{ProgramEscapeInit, ProgramEscapeLeg, ProgramHolderAuth};

#[derive(Deserialize)]
struct VkPathSpec {
    index: u64,
    siblings_hex: [String; 3],
}

#[derive(Deserialize)]
struct ProgramSpec {
    names_hex: String,
    terms_hex: String,
    #[serde(default)]
    asset: u64,
    mint: Option<String>,
    #[serde(default)]
    decimals: u8,
    reg_opening_hex: Option<String>,
    bound_receipt: String,
    nonce: Option<u64>,
    l1_slot: u64,
    tx_salt_hex: String,
    vk_path: Option<VkPathSpec>,
    holder_address: Option<String>,
    to_ata: Option<String>,
    #[serde(default)]
    lock: bool,
}

fn root_hex(what: &str, s: &str) -> Result<Root, String> {
    let b: [u8; 32] = decode_hex_exact(what, s)?;
    Ok(key_of(&b))
}

fn opening_from(v: &Value) -> Result<Vec<u8>, String> {
    let s = v["escape"]["one_time"]
        .as_str()
        .ok_or("account response is missing escape.one_time opening")?;
    let raw = hex::decode(s).map_err(|e| format!("bad escape opening hex: {e}"))?;
    raw.get(1..).map(|s| s.to_vec()).ok_or_else(|| "empty escape opening".into())
}

#[allow(clippy::too_many_arguments)]
pub(super) fn escape(
    by: &Payer,
    prog_addr: Pubkey,
    to: Pubkey,
    spec_path: &Path,
    signer_key: Option<&Path>,
    one_time_key: Option<&Path>,
    recovery_code: Option<&Path>,
    from: Option<String>,
    kept: Option<&Path>,
) -> Result<(), String> {
    let (m, l1) = by.open()?;
    let m = asked_at(m, from);
    if m.custody.is_none() {
        return Err("universal --program escape requires a custody vault".into());
    }
    let vault = l1.observe_vault()?;
    if !vault.frozen {
        return Err("the vault is not frozen: leave by an exit".into());
    }
    if kept.is_none() {
        sees_the_end(&m);
    }
    let spec: ProgramSpec = std::fs::read(spec_path)
        .map_err(|e| format!("{}: {e}", spec_path.display()))
        .and_then(|b| serde_json::from_slice(&b).map_err(|e| format!("{}: {e}", spec_path.display())))?;

    let key = key_of(prog_addr.as_array());
    let acct_v = match kept {
        Some(f) => account_kept(f, prog_addr.as_array(), &vault.state)?,
        None => account(&m, prog_addr.as_array())?,
    };
    let opening = opening_from(&acct_v)?;
    let names = root_hex("names_hex", &spec.names_hex)?;
    let terms = root_hex("terms_hex", &spec.terms_hex)?;
    let tx_salt = root_hex("tx_salt_hex", &spec.tx_salt_hex)?;
    let bound_receipt = address(&spec.bound_receipt)?;
    let to_ata = spec.to_ata.as_deref().map(address).transpose()?.map(|p| *p.as_array());

    let mint_bytes = spec.mint.as_deref().map(address).transpose()?.map(|p| *p.as_array());
    let reg_opening = spec
        .reg_opening_hex
        .as_deref()
        .map(|s| hex::decode(s).map_err(|e| format!("reg_opening_hex: {e}")))
        .transpose()?;
    let is_l1_asset = (spec.asset >> 48) == dsig_solana_wire::escape_item::program::L1_ASSET_CLASS;
    let bridged = validate_bridged(is_l1_asset, &mint_bytes, &reg_opening, spec.decimals)?;

    let vk_path = match &spec.vk_path {
        Some(vp) => {
            let mut sibs = [[0u8; 32]; 3];
            for (i, s) in vp.siblings_hex.iter().enumerate() {
                sibs[i] = decode_hex_exact("vk_path sibling", s)?;
            }
            Some((vp.index, sibs))
        }
        None => None,
    };

    let signer_kp;
    let ot_keys;
    let holder_opening_buf;
    let auth = match (spec.holder_address.as_deref(), signer_key, one_time_key, recovery_code) {
        (None, None, None, None) => ProgramHolderAuth::Direct,
        (Some(ha), sk, ot, rc) if [sk.is_some(), ot.is_some(), rc.is_some()].into_iter().filter(|&x| x).count() == 1 => {
            let hp = address(ha)?;
            let hk = key_of(hp.as_array());
            let hv = match kept {
                Some(f) => account_kept(f, hp.as_array(), &vault.state)?,
                None => account(&m, hp.as_array())?,
            };
            holder_opening_buf = opening_from(&hv)?;
            let inst = m.step_chain()?.instance();
            match holder_of(&m, &inst, &hk, sk, ot, rc)? {
                Some(HolderKey::Signer(ed)) => {
                    signer_kp = solana_keypair::Keypair::new_from_array(ed.to_bytes());
                    ProgramHolderAuth::Signer { signer: &signer_kp, holder_opening: &holder_opening_buf }
                }
                Some(HolderKey::OneTime(seed)) => {
                    ot_keys = keys_now(seed, false, &hv)?;
                    ProgramHolderAuth::OneTime { keys: &ot_keys, holder_key: hk, holder_opening: &holder_opening_buf }
                }
                None => return Err("missing holder key".into()),
            }
        }
        _ => return Err("Mode 1/2 requires holder_address plus exactly one of --signer-key, --one-time-key, or --recovery-code".into()),
    };

    let req = ProgramEscapeLeg {
        key,
        init: ProgramEscapeInit { opening: &opening, names, terms, asset: spec.asset, bridged },
        bound_receipt,
        nonce: spec.nonce,
        to: *to.as_array(),
        to_ata,
        l1_slot: spec.l1_slot,
        tx_salt,
        vk_path,
        lock: spec.lock,
        auth,
    };
    let res = l1.escape_program(&m, &req)?;
    println!(
        "program {prog_addr} leg {} -> {to}: {} lamports ({}), {} bridged token units ({}) ({} CU)",
        res.nonce,
        res.pay_sol,
        if res.paid_sol { "paid" } else { "already paid or zero" },
        res.pay_tok,
        if res.paid_tok { "paid" } else { "already paid or zero" },
        res.compute_units,
    );
    Ok(())
}

fn validate_bridged<'a>(
    is_l1_asset: bool,
    mint_bytes: &'a Option<[u8; 32]>,
    reg_opening: &'a Option<Vec<u8>>,
    decimals: u8,
) -> Result<Option<(&'a [u8; 32], u8, &'a [u8])>, String> {
    match (mint_bytes, reg_opening) {
        (Some(mint), Some(ro)) if is_l1_asset => Ok(Some((mint, decimals, ro.as_slice()))),
        (None, None) if !is_l1_asset => Ok(None),
        _ => Err("bridged program escape requires mint and reg_opening_hex iff asset >> 48 == 0x351D".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::Parser;
    use crate::cli::Cli;

    #[test]
    fn program_escape_cli_parses_modes_and_rejects_conflicts() {
        let addr = Pubkey::new_from_array([0x11; 32]).to_string();
        let dest = Pubkey::new_from_array([0x22; 32]).to_string();
        // Mode 0 (DirectExit) with --from
        assert!(Cli::try_parse_from([
            "solana-squared", "escape", "--manifest", "m.toml", "--payer-key", "p.key",
            "--address", &addr, "--to", &dest, "--program", "leg.json", "--from", "http://127.0.0.1:9",
        ]).is_ok());
        // Mode 1 (--signer-key) and Mode 2 (--one-time-key / --recovery-code)
        assert!(Cli::try_parse_from([
            "solana-squared", "escape", "--manifest", "m.toml", "--payer-key", "p.key",
            "--address", &addr, "--to", &dest, "--program", "leg.json", "--signer-key", "h.key",
        ]).is_ok());
        assert!(Cli::try_parse_from([
            "solana-squared", "escape", "--manifest", "m.toml", "--payer-key", "p.key",
            "--address", &addr, "--to", &dest, "--program", "leg.json", "--recovery-code", "w.code",
        ]).is_ok());
        // Conflicts refused
        assert!(Cli::try_parse_from([
            "solana-squared", "escape", "--manifest", "m.toml", "--payer-key", "p.key",
            "--address", &addr, "--to", &dest, "--program", "leg.json", "--share", "maker:0",
        ]).is_err());
        assert!(Cli::try_parse_from([
            "solana-squared", "escape", "--manifest", "m.toml", "--payer-key", "p.key",
            "--address", &addr, "--to", &dest, "--program", "leg.json", "--legs", "l.json",
        ]).is_err());
        // Missing --to refused
        assert!(Cli::try_parse_from([
            "solana-squared", "escape", "--manifest", "m.toml", "--payer-key", "p.key",
            "--address", &addr, "--program", "leg.json",
        ]).is_err());
    }

    #[test]
    fn validate_bridged_enforces_l1_asset_class() {
        let mint = Some([0x91; 32]);
        let reg = Some(vec![1, 2, 3]);
        assert!(validate_bridged(false, &None, &None, 0).unwrap().is_none());
        assert!(validate_bridged(true, &mint, &reg, 6).unwrap().is_some());
        assert!(validate_bridged(true, &None, &None, 0).is_err(), "L1 asset class must supply mint & reg_opening");
        assert!(validate_bridged(false, &mint, &reg, 6).is_err(), "non-L1 asset class must not supply mint");
    }
}
