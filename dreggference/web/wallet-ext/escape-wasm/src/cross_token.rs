// SPDX-License-Identifier: AGPL-3.0-or-later
//! On the direct proof vault, a classic SPL account crosses whole. Its
//! reserve, shell and settled ledger record all name the same account.
//! The shell alone cannot attest to what happened after departure.

use dsig_solana_wire::{bridge_vault as v, claim_run::Reader, crossing as x, wind_out::Went};
use serde::Deserialize;
use serde_json::{Value, json};

use super::{Address, CALL_UNITS, Ix, Meta, SYSTEM_PROGRAM, TOKEN_PROGRAM, ata_address, decode_hex_exact, direct_buffer, find_program_address, pack_tx, reserve_address};

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
enum Action {
    Addresses,
    Deposit,
    Recover,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Input {
    action: Action,
    bridge_hex: String,
    vault_hex: String,
    mint_hex: String,
    owner_hex: String,
    payer_hex: String,
    opening_hex: Option<String>,
}

fn amount(data: &[u8], owner: Address, mint: Address) -> Result<u64, String> {
    let t = x::TokenAccount::leaves(data).map_err(|e| format!("This token account cannot cross ({e:?})."))?;
    if t.owner != owner || t.mint != mint || t.closer.is_some() {
        return Err("The token account has another owner, mint or close authority.".into());
    }
    Ok(t.amount)
}

fn number(data: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(data[at..at + 8].try_into().expect("validated layout"))
}

/// The blob is the vault followed by either the source SPL account
/// (deposit) or its shell (recovery). Stamp a current blockhash at send.
pub fn plan(input: &Input, blob: &[u8]) -> Result<Value, String> {
    let bridge = decode_hex_exact::<32>("bridge", &input.bridge_hex)?;
    let vault = decode_hex_exact::<32>("vault", &input.vault_hex)?;
    let mint = decode_hex_exact::<32>("mint", &input.mint_hex)?;
    let owner = decode_hex_exact::<32>("owner", &input.owner_hex)?;
    let payer = decode_hex_exact::<32>("payer", &input.payer_hex)?;
    let pda = |seeds: &[&[u8]]| find_program_address(seeds, &bridge).0;
    let ata = ata_address(&owner, &mint, &TOKEN_PROGRAM);
    let shell = pda(&[x::SHELL_SEED, &ata]);
    if matches!(input.action, Action::Addresses) {
        return Ok(json!({ "ata": hex::encode(ata), "shell": hex::encode(shell), "program": hex::encode(TOKEN_PROGRAM) }));
    }
    let (head, data) = blob.split_at_checked(v::VAULT_SPACE).filter(|(h, _)| h.starts_with(v::VAULT_SEED))
        .ok_or("Expected a direct proof vault on Solana.")?;
    let reserve = reserve_address(&bridge, &vault, &mint);
    let call = |accounts, data| Ix { program_id: bridge, accounts, data };
    let hash = [0; 32];
    let (ro, rw, signer) = (Meta::ro, Meta::rw, Meta::signer);
    if matches!(input.action, Action::Deposit) {
        if head[v::V_FROZEN] != 0 || owner != payer {
            return Err("A token deposit needs a live vault and the owner's signature.".into());
        }
        let units = amount(data, owner, mint)?;
        let record = pda(&[v::DEPOSIT_SEED, &vault, &number(head, v::V_DEPOSITS).to_le_bytes()]);
        let send = call(vec![
            rw(ata), signer(owner), signer(payer), rw(shell), rw(vault), rw(record),
            ro(SYSTEM_PROGRAM), ro(mint), rw(reserve), ro(TOKEN_PROGRAM),
        ], vec![x::SEND_TOKEN]);
        let tx = pack_tx("Deposit the entire token account", &payer, &hash, &[send], CALL_UNITS)?;
        return Ok(json!({ "amount": units.to_string(), "txs": [tx] }));
    }

    if head[v::V_FROZEN] != 1 || data.len() != x::S_DATA + x::TOKEN_LEN || !data.starts_with(x::SHELL_SEED)
        || data[x::S_VAULT..x::S_KEY] != vault || data[x::S_KEY..x::S_OWNER] != ata || data[x::S_OWNER..x::S_PAYER] != TOKEN_PROGRAM
    {
        return Err("This shell does not belong to the token account and frozen vault.".into());
    }
    let token = &data[x::S_DATA..];
    let units = amount(token, owner, mint)?;
    let mut txs = Vec::new();
    match data[x::S_PHASE] {
        // ESCAPE landed, but FETCH_TOKEN may still be pending after an interruption.
        x::HOME => {}
        x::AWAY => {
            let mark = number(data, x::S_MARK);
            let inbox = number(head, v::V_INBOX);
            if mark >= inbox {
                return Err("The token deposit never settled. Reclaim the pending deposit on Solana.".into());
            }
            let opening = input.opening_hex.as_ref().ok_or("Missing the token account's opening under the frozen root.")?;
            let opening = hex::decode(opening).map_err(|_| "Invalid token opening.")?;
            let path = [&[0][..], &opening].concat();
            let mut r = Reader(&path);
            let found = x::find(&vault, &head[v::V_STATE..v::V_LAST_BATCH], inbox, &ata, mark, Went::default(), &mut r)
                .map_err(|_| "The token account does not open under the frozen root.")?;
            if !r.0.is_empty() || !found.is(mark, &TOKEN_PROGRAM, None, token) {
                return Err("The token account changed after it crossed. The original bytes do not match the settled account.".into());
            }
            let paid = pda(&[v::ESCAPE_SEED, &vault, &ata]);
            let mover = pda(&[x::MOVER_SEED, &vault, &TOKEN_PROGRAM]);
            // Both ranges share a buffer. The second reference (1 + 4 + 4
            // bytes) sits at the end of the first range.
            let mut payload = [&path[..], &[0], &TOKEN_PROGRAM].concat();
            let len = payload.len() + 9;
            payload.extend(direct_buffer::brought_from(len, token.len()));
            payload.extend(token);
            direct_buffer::with_written(&mut txs, &bridge, &payer, &hash, &payload, |from| call(vec![
                signer(payer), rw(vault), rw(paid), rw(ata), rw(shell), ro(SYSTEM_PROGRAM), ro(from), ro(mover),
            ], [&[x::ESCAPE][..], &direct_buffer::brought_from(0, len)].concat()))?;
        }
        _ => return Err("The token account has no outstanding crossing.".into()),
    }
    let rent_to = data[x::S_PAYER..x::S_LANDER].try_into().expect("shell payer");
    let fetch = call(vec![rw(ata), rw(shell), rw(rent_to), rw(vault), rw(reserve), ro(TOKEN_PROGRAM)], vec![x::FETCH_TOKEN]);
    txs.push(pack_tx("Restore token balance and ownership", &payer, &hash, &[fetch], CALL_UNITS)?);
    Ok(json!({ "amount": units.to_string(), "txs": txs }))
}
