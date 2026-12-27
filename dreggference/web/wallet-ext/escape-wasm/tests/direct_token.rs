// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reverse a direct SEND_TOKEN in a ledger that has just that token account.
use dsig_solana_wire::{
    bridge_vault as v, claim_run::dg, crossing as x,
    ledger_run::{ZERO, bytes, chain_from, wide}, places, wire,
};
use serde_json::json;
use solana2_escape::{Desk, tx::{PlannedTx, TOKEN_PROGRAM, ata_address}};

#[test]
fn a_direct_token_returns_only_under_its_opening_and_fetch_can_resume() {
    let (bridge, vault, owner, mint) = ([11; 32], [12; 32], [13; 32], [14; 32]);
    let ata = ata_address(&owner, &mint, &TOKEN_PROGRAM);
    let mut token = [0; x::TOKEN_LEN];
    token[..32].copy_from_slice(&mint);
    token[32..64].copy_from_slice(&owner);
    token[64..72].copy_from_slice(&13_000_000u64.to_le_bytes());
    token[108] = 1;
    let mut head = vec![0; v::VAULT_SPACE];
    head[..8].copy_from_slice(v::VAULT_SEED);
    let plan = |action: &str, head: &[u8], data: &[u8], opening: &[u8]| -> Result<Vec<PlannedTx>, String> {
        let request = json!({ "crossToken": {
            "action": action, "bridgeHex": hex::encode(bridge), "vaultHex": hex::encode(vault),
            "ownerHex": hex::encode(owner), "payerHex": hex::encode(owner), "mintHex": hex::encode(mint),
            "openingHex": hex::encode(opening),
        }});
        let (reply, _) = Desk.call(&serde_json::to_vec(&request).unwrap(), &[head, data].concat())?;
        assert_eq!(reply["amount"], "13000000");
        let txs: Vec<PlannedTx> = serde_json::from_value(reply["txs"].clone()).unwrap();
        for tx in &txs {
            let n = hex::decode(&tx.wire_hex).unwrap().len();
            assert!(n <= wire::SOLANA_LEGACY_TX_MAX_BYTES && n == tx.bytes);
        }
        Ok(txs)
    };
    assert_eq!(plan("deposit", &head, &token, &[]).unwrap().len(), 1);
    // Only a full, nondelegated classic account of this mint and owner.
    assert!(plan("deposit", &head, &token[..164], &[]).is_err());
    for byte in [0, 32, 72, 129] {
        let mut wrong = token;
        wrong[byte] ^= 1;
        assert!(plan("deposit", &head, &wrong, &[]).is_err());
    }
    let mut next = head.clone();
    next[v::V_DEPOSITS] = 1;
    assert_ne!(plan("deposit", &head, &token, &[]).unwrap()[0].wire_hex,
        plan("deposit", &next, &token, &[]).unwrap()[0].wire_hex);

    let record = [dg(&ata), x::marked(0, &TOKEN_PROGRAM, &token), [1, 2_039_280, 0, 0], ZERO, ZERO, ZERO];
    let accounts = places::lone(places::digit(&places::place(&record[0]), 0), chain_from(ZERO, &record));
    let prefix = chain_from(ZERO, &[accounts, ZERO, [0, 1, 0, 0]]);
    let counters = [2_039_280, 0, 0, 0];
    let root = chain_from(ZERO, &[prefix, ZERO, counters]);
    head[v::V_STATE..v::V_LAST_BATCH].copy_from_slice(&wide(&root));
    head[v::V_FROZEN] = 1;
    head[v::V_INBOX] = 1;
    let mut opening = vec![0u8; 64]; // done and registry
    opening.extend(bytes(&counters));
    opening.extend(record.iter().flat_map(bytes));
    opening.extend(1u64.to_le_bytes());
    opening.extend(places::EMPTY.iter().flat_map(bytes));
    let mut shell = vec![0; x::S_DATA];
    shell[..8].copy_from_slice(x::SHELL_SEED);
    shell[x::S_VAULT..x::S_KEY].copy_from_slice(&vault);
    shell[x::S_KEY..x::S_OWNER].copy_from_slice(&ata);
    shell[x::S_OWNER..x::S_PAYER].copy_from_slice(&TOKEN_PROGRAM);
    shell[x::S_PAYER..x::S_LANDER].copy_from_slice(&owner);
    shell[x::S_PHASE] = x::AWAY;
    shell.extend(token);
    let txs = plan("recover", &head, &shell, &opening).unwrap();
    assert_eq!(txs.len(), 5); // init, two writes, escape and close, fetch
    assert_eq!(json!(txs[0])["initializeBuffer"]["owner"], hex::encode(bridge));
    assert!(plan("deposit", &head, &token, &[]).is_err());

    assert!(plan("recover", &head, &shell, &[]).is_err());
    let mut pending = shell.clone();
    pending[x::S_MARK] = 1;
    assert!(plan("recover", &head, &pending, &opening).unwrap_err().contains("never settled"));
    let mut other = shell.clone();
    other[x::S_VAULT] ^= 1;
    assert!(plan("recover", &head, &other, &opening).is_err());
    let mut changed = shell.clone();
    changed[x::S_DATA + 64] ^= 1;
    assert!(plan("recover", &head, &changed, &opening).is_err());
    head[v::V_STATE] ^= 1;
    assert!(plan("recover", &head, &shell, &opening).is_err());
    head[v::V_STATE] ^= 1;
    shell[x::S_PHASE] = x::HOME;
    assert_eq!(plan("recover", &head, &shell, &[]).unwrap().len(), 1);
}
