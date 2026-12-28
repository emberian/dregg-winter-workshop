// SPDX-License-Identifier: AGPL-3.0-or-later
//! Frozen port receipts. The fee payer needs only a public, signed handoff.
//! Reopen it before lending rent and spend the receipt in the transaction that
//! makes it. Otherwise a lost receipt would leave the permanent share spent.
use super::*;
use dsig_solana_wire::claim_run::{Reader, Refused};
use dsig_solana_wire::escape_item::port::Exit;
use dsig_solana_wire::ledger_run::{KEY_DEPTH, LAST_KEY, Run, SIG_CHAINS, bytes};

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Freeze {
    bridge: String,
    vault: String,
    payer: String,
    slot: String,
}

fn read_vault(raw: &[u8], bridge: &Address, key: &Address) -> Result<vault::VaultV3, String> {
    let v = vault::VaultV3::from_bytes(raw).ok_or("Invalid vault.")?;
    if find_program_address(&[vault::VAULT_SEED, &v.authority, &v.namespace], bridge) != (*key, v.bump)
        || v.consumed_seq > v.inbox_seq {
        return Err("Wrong vault address or inbox.".into());
    }
    Ok(v)
}

/// A separate, explicit decision before asking for any one-time signature.
/// With the deposit and reclaim together there is never a live empty record.
pub fn freeze(inp: &Freeze, raw: &[u8]) -> Result<PlannedTx, String> {
    let payer = decode_hex_exact("payer", &inp.payer)?;
    let bridge = decode_hex_exact("bridge", &inp.bridge)?;
    let key = decode_hex_exact("vault", &inp.vault)?;
    let v = read_vault(raw, &bridge, &key)?;
    let slot = inp.slot.parse::<u64>().map_err(|_| "Invalid slot.")?;
    if v.frozen || slot <= v.last_settle_slot.saturating_add(v.wind_slots) {
        return Err("The vault is already frozen or its wind deadline has not passed.".into());
    }
    let record = find_program_address(&[vault::INBOX_V3_SEED, &key, &v.inbox_seq.to_le_bytes()], &bridge).0;
    let post = Ix {
        program_id: bridge,
        accounts: wire_metas(&vault::enqueue_sol_v3_accounts(payer, key, record, SYSTEM_PROGRAM)),
        data: vault::encode_enqueue_v3_header(&SYSTEM_PROGRAM, 0, &payer, &payer, vault::INBOX_KIND_DEPOSIT, 0).to_vec(),
    };
    let take = Ix {
        program_id: bridge,
        accounts: wire_metas(&vault::reclaim_unconsumed_sol_v3_accounts(key, record, payer)),
        data: vault::encode_reclaim_unconsumed_inbox_v3().to_vec(),
    };
    pack_tx("Permanently freeze the vault", &payer, &[0; 32], &[post, take], 0)
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Input {
    instance: String,
    vault: String,
    bridge: String,
    verifier: String,
    exit_verifier: String,
    tier: u8,
    root: String,
    inbox: String,
    payer: String,
    salt: u64,
    account: String,
    payload: String,
    signatures: [String; 3],
}

/// Where the receipt program keeps what this port was issued and what of it is counted, for the page to say what is left.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Records {
    vault: String,
    root: String,
    verifier: String,
    account: String,
}

#[derive(Serialize)]
pub struct RecordPdas {
    share: String,
    count: String,
}

pub fn records(inp: &Records) -> Result<RecordPdas, String> {
    let vault: Address = decode_hex_exact("vault", &inp.vault)?;
    let root: Address = decode_hex_exact("root", &inp.root)?;
    let verifier = decode_hex_exact("escape verifier", &inp.verifier)?;
    let account: Address = decode_hex_exact("account", &inp.account)?;
    let at = |tag: &[u8], name: &Address| base58_encode(&find_program_address(&[tag, &vault, &root, name], &verifier).0);
    Ok(RecordPdas { share: at(item::SHARE_SEED, &item::account_id(&HostKeccak256, &dg(&account))), count: at(item::COUNT_SEED, &account) })
}

/// Strict step::Signature::to_bytes, fed through the same Run used by the
/// on-chain consent reader, with no caller-supplied generation or digest.
fn consent(sig: &[u8], payer: Address, vault: Address, e: &Exit<'_>, i: usize, salt: u64) -> Result<Vec<Vec<u8>>, Refused> {
    let mut r = Reader(sig);
    let (nonce, signed, count) = (r.u64()?, r.u64()?, r.u32()?);
    if nonce != LAST_KEY || count as usize != SIG_CHAINS { return Err(Refused::Shape); }
    let shown = r.take(32 * SIG_CHAINS)?;
    if r.u32()? as usize != KEY_DEPTH || r.0.len() != 32 * KEY_DEPTH { return Err(Refused::Shape); }
    let key = &e.devices[i];
    let mut run = Run::consent(payer, vault, e.message, *key, signed, 0);
    let mut ops = vec![item::consent_data(salt, &vault, &e.scope, key, &e.payee, signed, 0)];
    for chunk in shown.chunks(32 * CONSENT_SHOWN_CHUNK) {
        ops.push([&[item::CONSENT_ITEMS, ledger_run::SHOWN, (chunk.len()/32) as u8][..], chunk].concat());
    }
    ops.push([&[item::CONSENT_ITEMS, ledger_run::KEY_PATH][..], r.0].concat());
    for op in &ops[1..] { run.items(&HostKeccak256, &op[1..]).map_err(|_| Refused::Signature)?; }
    if !run.consents(&vault, &e.message, key) { return Err(Refused::Signature); }
    Ok(ops)
}

pub fn plan(inp: &Input, raw: &[u8]) -> Result<PlanAccountOutput, String> {
    let payer = decode_hex_exact("payer", &inp.payer)?;
    let bridge = decode_hex_exact("bridge", &inp.bridge)?;
    let vault = decode_hex_exact("vault", &inp.vault)?;
    let verifier = decode_hex_exact("escape verifier", &inp.verifier)?;
    let root = decode_hex_exact("root", &inp.root)?;
    let pins = pins_bytes(&decode_hex_exact("instance", &inp.instance)?, &decode_hex_exact("exit verifier", &inp.exit_verifier)?, inp.tier);
    let v = read_vault(raw, &bridge, &vault)?;
    if !v.frozen || root != v.state_root || v.consumed_seq.to_string() != inp.inbox || verifier == bridge
        || v.escape_vk_hash != vault::escape_vk_hash_v3(&HostKeccak256, &verifier, &item::pinned_name(&HostKeccak256, &pins), &vault) {
        return Err("The frozen vault, root, inbox or circuit differs from the withdrawal.".into());
    }
    let payload = decode_hex_vec("payload", &inp.payload)?;
    let (opening, tail) = payload.split_last_chunk::<{11 * 32}>().ok_or("Incomplete port opening.")?;
    let e = Exit::open(&vault, &root, v.consumed_seq, opening,
        std::array::from_fn(|i| dg(&tail[32*i..])), std::array::from_fn(|i| dg(&tail[32*(7+i)..])))
        .map_err(|why| format!("Frozen account opening refused ({why:?})."))?;
    if hex::encode(bytes(&e.account)) != inp.account || e.payee == vault {
        return Err("Invalid port account or balance.".into());
    }
    let salt = inp.salt;
    if salt >= 1 << 52 { return Err("Invalid receipt salt.".into()); }
    let bh = [0; 32]; // sendPlanned refreshes before every signature
    let mut txs = vec![];
    let mut runs = vec![];
    let mut accounts = vec![Meta::signer(payer)];
    let receipt = find_program_address(&[item::ACCOUNT_SEED, &payer, &salt.to_le_bytes()], &verifier).0;
    let (buffer, _) = push_buffer_write(&mut txs, &payer, &bh, &verifier, salt, &payload, "Port account")?;
    let id = item::account_id(&HostKeccak256, &e.account);
    let mark = |tag: &[u8], name: &Address| find_program_address(&[tag, &vault, &root, name], &verifier).0;
    accounts.extend([Meta::rw(receipt), Meta::ro(SYSTEM_PROGRAM), Meta::ro(buffer), Meta::ro(vault),
        Meta::rw(mark(item::SHARE_SEED, &id)), Meta::rw(mark(item::COUNT_SEED, &bytes(&e.account)))]);
    for (i, sig) in inp.signatures.iter().enumerate() {
        let s = salt + 1 + i as u64;
        let run = find_program_address(&[ledger_run::RUN_SEED, &vault, &payer, &s.to_le_bytes()], &verifier).0;
        let ops = consent(&decode_hex_vec("signature", sig)?, payer, vault, &e, i, s)
            .map_err(|why| format!("Invalid signature from device {} ({why:?}).", i+1))?;
        for (j, data) in ops.into_iter().enumerate() {
            let mut metas = vec![Meta::signer(payer), Meta::rw(run)];
            if j == 0 { metas.push(Meta::ro(SYSTEM_PROGRAM)); }
            let ix = Ix { program_id: verifier, accounts: metas, data };
            txs.push(pack_tx(format!("Verify device {} · part {}", i+1, j+1), &payer, &bh, &[ix], HEAVY_UNITS)?);
        }
        accounts.push(Meta::ro(run));
        runs.push(hex::encode(run));
    }
    let issue = Ix { program_id: verifier, accounts, data: e.data(salt, &pins) };
    let nullifier = escape_nullifier_pda(&bridge, &vault, &id);
    let pay = Ix {
        program_id: bridge,
        accounts: wire_metas(&vault::escape_frozen_sol_v3_accounts(payer, vault, receipt, nullifier, e.payee, SYSTEM_PROGRAM)),
        data: vault::encode_escape_frozen_v3().to_vec(),
    };
    txs.push(pack_tx("Verify all three devices and withdraw SOL", &payer, &bh, &[issue, pay], HEAVY_UNITS)?);
    // Use the same cleanup operation for a completed withdrawal and an interrupted attempt.
    Ok(PlanAccountOutput { txs, consent_runs: runs, receipt_runs: vec![hex::encode(receipt)],
        buffers: vec![TrackedBuffer { pda_hex: hex::encode(buffer), salt }] })
}
