// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exits on a bridge that checks batch proofs itself. The holder signs the
//! same consent as for a receipt, but this bridge reads the opening itself.

use super::*;
use dsig_solana_wire::{claim_run::Reader, note_out};
use serde_json::{Value, json};

/// Read the same account header and strict deadline as the bridge's WIND_OUT.
pub fn direct_vault(bytes: &[u8], current_slot: Option<u64>) -> Result<Value, String> {
    use vault::*;
    if bytes.len() != VAULT_SPACE || !bytes.starts_with(VAULT_SEED) || bytes[V_FROZEN] > 1 {
        return Err("Not a direct bridge vault.".into());
    }
    let word = |at| u64::from_le_bytes(bytes[at..at + 8].try_into().expect("vault word"));
    let (settled, lease, wind) = (word(V_SETTLED), word(V_LEASE_SLOTS), word(V_WIND_SLOTS));
    let frozen = bytes[V_FROZEN] == 1;
    let state = &bytes[V_STATE..V_LAST_BATCH];
    if state != ledger_run::wide(&dg(state)) {
        return Err("The vault does not contain a step ledger root.".into());
    }
    let reserve = word(V_TAKEN).checked_sub(word(V_EXITED)).and_then(|r| r.checked_sub(word(V_ESCAPED)))
        .ok_or("Invalid vault reserve.")?;
    Ok(json!({
        "direct": true,
        "frozen": frozen,
        "canWindOut": frozen || current_slot.is_some_and(|now| abandoned(settled, lease, wind, now)),
        "stateRootHex": hex::encode(&state[..32]),
        "seq": word(V_SEQ),
        "inbox": word(V_INBOX),
        "solReserve": reserve.to_string(),
        "lastSettleSlot": settled,
        "windSlots": wind,
        "leaseSlots": lease,
        "escapeCircuitHex": "",
    }))
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DirectPdasInput {
    vault_hex: String,
    bridge_hex: String,
    #[serde(default)]
    accounts: Vec<String>,
    #[serde(default)]
    unmade: Vec<String>,
    #[serde(default)]
    note_nullifiers: Vec<String>,
    notes_account_hex: Option<String>,
    payer_hex: Option<String>,
    sealer_hex: Option<String>,
    exit_verifier_hex: Option<String>,
}

/// Full payment of an unmade account marks the place itself. A made
/// account instead records the amount paid. Notes have their own marks.
pub fn direct_pdas(inp: &DirectPdasInput) -> Result<Value, String> {
    let vault = decode_hex_exact::<32>("vault", &inp.vault_hex)?;
    let bridge = decode_hex_exact::<32>("bridge", &inp.bridge_hex)?;
    let entry = |key: &str, seeds: &[&[u8]]| {
        let pda = find_program_address(seeds, &bridge).0;
        json!({"key": key, "pdaHex": hex::encode(pda), "pdaBase58": base58_encode(&pda)})
    };
    let mut accounts = Vec::with_capacity(inp.accounts.len());
    for a in &inp.accounts {
        let addr = decode_hex_exact::<32>("account", a)?;
        let tag = if inp.unmade.contains(a) { vault::ESCAPE_SEED } else { vault::WENT_SEED };
        accounts.push(entry(a, &[tag, &vault, &addr]));
    }
    let mut notes = Vec::with_capacity(inp.note_nullifiers.len());
    if !inp.note_nullifiers.is_empty() {
        let key = decode_hex_exact::<32>("notesAccount", inp.notes_account_hex.as_deref().ok_or("missing notes account")?)?;
        for n in &inp.note_nullifiers {
            let nf = decode_hex_exact::<32>("nullifier", n)?;
            notes.push(entry(n, &[note_out::MARK_SEED, &vault, &key, &nf]));
        }
    }
    let vk = |owner: &Option<String>| -> Result<Value, String> {
        let (Some(who), Some(program)) = (owner, &inp.exit_verifier_hex) else { return Ok(Value::Null) };
        if who.is_empty() || program.is_empty() { return Ok(Value::Null); }
        let who = decode_hex_exact::<32>("VK owner", who)?;
        let verifier = decode_hex_exact::<32>("exitVerifier", program)?;
        let pda = find_program_address(&[wire::VK_SEED, &who, &crate::notes::direct_key().1], &verifier).0;
        Ok(json!({"pdaHex": hex::encode(pda), "pdaBase58": base58_encode(&pda)}))
    };
    Ok(json!({
        "accounts": accounts, "accountTokens": [], "notes": notes, "atas": [],
        "noteVk": vk(&inp.payer_hex)?, "sealerNoteVk": vk(&inp.sealer_hex)?,
    }))
}

pub(super) fn plan(inp: &PlanAccountInput) -> Result<PlanAccountOutput, String> {
    use ledger_run::{Run, KEY_DEPTH, KEY_PATH, RUN_SEED, SHOWN, SIG_CHAINS};
    let vault = decode_hex_exact::<32>("vault", &inp.vault_hex)?;
    let bridge = decode_hex_exact::<32>("bridge", &inp.bridge_hex)?;
    let payer = decode_hex_exact::<32>("payer", &inp.payer_hex)?;
    let to = decode_hex_exact::<32>("to", &inp.to_hex)?;
    let blockhash = decode_hex_exact::<32>("blockhash", &inp.blockhash_hex)?;
    let addr = decode_hex_exact::<32>("item.address", &inp.item.address_hex)?;
    let state = decode_hex_exact::<32>("stateRoot", &inp.state_root_hex)?;
    if inp.item.bridged.is_some() || inp.skip_sol {
        return Err("This bridge returns token accounts through the token crossing.".into());
    }
    let SignedAuth::OneTime { vk_hex, generation, salt, shown_hex, path_hex } = &inp.item.auth else {
        return Err("The direct bridge wallet needs one-time consent.".into());
    };
    let vk = decode_hex_exact::<32>("auth.vk", vk_hex)?;
    if shown_hex.len() != SIG_CHAINS || path_hex.len() != KEY_DEPTH {
        return Err("Incomplete one-time consent.".into());
    }

    // Reapply the on-chain reader before the first rent payment. Never
    // trust the address, destination, or key of an imported bundle.
    let mut data = vec![ONE_TIME];
    data.extend(decode_hex_vec("item.opening", inp.item.opening_hex.as_deref().ok_or("missing opening")?)?);
    let op = if let Some(waiting) = &inp.item.unmade_hex {
        data.extend(decode_hex_vec("item.unmade", waiting)?);
        vault::ESCAPE_UNMADE
    } else {
        vault::ESCAPE
    };
    let mut reader = Reader(&data);
    let state = ledger_run::wide(&dg(&state));
    let opened = if op == vault::ESCAPE_UNMADE {
        wind_out::Escape::unmade(&state, inp.inbox, &mut reader)
    } else {
        wind_out::Escape::read(&state, inp.inbox, &mut reader)
    }.map_err(|e| format!("Frozen opening: {e:?}"))?;
    if !reader.0.is_empty() || (opened.key, opened.vk) != (dg(&addr), dg(&vk)) {
        return Err("Opening is not for this account and its key.".into());
    }

    let message = wind_out::consent(&vault, &opened.key, &to);
    let mut check = Run::consent(payer, vault, message, opened.vk, *salt, *generation);
    let run = find_program_address(&[RUN_SEED, &vault, &payer, &inp.salt.to_le_bytes()], &bridge).0;
    let mut txs = Vec::new();
    let open = Ix {
        program_id: bridge,
        accounts: vec![Meta::signer(payer), Meta::ro(vault), Meta::rw(run), Meta::ro(SYSTEM_PROGRAM)],
        data: [
            &[vault::ESCAPE_CONSENT][..], &inp.salt.to_le_bytes(), &addr, &vk, &to,
            &salt.to_le_bytes(), &generation.to_le_bytes(),
        ].concat(),
    };
    txs.push(pack_tx("Open one-time consent run", &payer, &blockhash, &[open], CALL_UNITS)?);
    let mut show = |label: &str, mut bytes: Vec<u8>, words: &[String]| -> Result<(), String> {
        for word in words {
            bytes.extend(decode_hex_exact::<32>("consent word", word)?);
        }
        check.items(&HostKeccak256, &bytes[1..]).map_err(|e| format!("One-time consent: {e:?}"))?;
        let ix = Ix {
            program_id: bridge, accounts: vec![Meta::signer(payer), Meta::rw(run)], data: bytes,
        };
        txs.push(pack_tx(label, &payer, &blockhash, &[ix], HEAVY_UNITS)?);
        Ok(())
    };
    for words in shown_hex.chunks(DIRECT_SHOWN) {
        show("Upload one-time key reveal", vec![vault::RUN_ITEMS, SHOWN, words.len() as u8], words)?;
    }
    show("Verify one-time Merkle path", vec![vault::RUN_ITEMS, KEY_PATH], path_hex)?;
    if !check.consents(&vault, &message, &opened.vk) {
        return Err("The one-time key did not authorize this withdrawal.".into());
    }

    let buffer = direct_buffer::address(&bridge, &payer, &data);
    direct_buffer::with_written(&mut txs, &bridge, &payer, &blockhash, &data, |held| {
        let mut accounts = vec![Meta::signer(payer), Meta::rw(vault)];
        let record = |tag: &[u8]| Meta::rw(find_program_address(&[tag, &vault, &addr], &bridge).0);
        if op == vault::ESCAPE_UNMADE {
            accounts.push(record(vault::ESCAPE_SEED));
        }
        accounts.extend([record(vault::WENT_SEED), Meta::rw(to), Meta::ro(SYSTEM_PROGRAM), Meta::ro(run), Meta::ro(held)]);
        Ix { program_id: bridge, accounts, data: [&[op][..], &direct_buffer::brought_from(0, data.len())].concat() }
    })?;
    let close = Ix { program_id: bridge, accounts: vec![Meta::signer(payer), Meta::rw(run)], data: vec![vault::RUN_CLOSE] };
    txs.push(pack_tx("Reclaim one-time consent rent", &payer, &blockhash, &[close], CALL_UNITS)?);
    Ok(PlanAccountOutput {
        txs,
        consent_runs: vec![hex::encode(run)],
        receipt_runs: vec![],
        buffers: vec![TrackedBuffer { pda_hex: hex::encode(buffer), salt: inp.salt }],
    })
}
