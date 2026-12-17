// SPDX-License-Identifier: AGPL-3.0-or-later
//! A holder who independently retained the selection can read the public
//! effects without access to either private journal. The transaction pins
//! the original payment. A second block pins the current refund status.
//! The local RPC supplies canonical inclusion and contract state.

use super::*;
use rlp::Rlp;

#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Statement {
    pub chain_id: u64,
    pub escrow: String,
    pub payer: String,
    pub worker: String,
    pub channel: String,
    pub hash: String,
    pub block: u64,
    pub block_hash: String,
    pub as_of: u64,
    pub as_of_hash: String,
    pub expiry: u64,
    pub cap: u64,
    pub tick: u64,
    pub price_wei: u64,
    pub wei: u128,
    pub deposit_wei: u128,
    pub refunded: bool,
    pub refunded_wei: u128,
    pub refundable_wei: u128,
}

/// Recover the public DTIK0001 input from the pinned transaction. The
/// worker verifier rebuilds the canonical EIP-1559 envelope including
/// contract, chain, zero value, fee policy, nonce and precise ABI encoding.
fn signed_call(bank: &Bank, channel: &Word, hash: &Word, lease: &Lease, tick: u64) -> Result<()> {
    let raw = bank.rpc("eth_getRawTransactionByHash", json!([encode(hash)]))?;
    let wire = unhex(text(&raw)?)?;
    ensure!(
        wire.first() == Some(&2) && keccak(&wire) == *hash,
        "wrong selected transaction"
    );
    let tx = Rlp::new(&wire[1..]);
    let data = tx.at(7)?.data()?;
    // collect(bytes32,bytes) has three ABI words before the 108-byte voucher.
    let start = 4 + 3 * 32;
    let voucher = data
        .get(start..start + 108)
        .context("short collection input")?;
    let gas = tx.val_at::<u64>(4)?;
    ensure!(
        (21000..=program::MAX_GAS).contains(&gas),
        "unexpected gas reservation"
    );
    transaction::check_wire(
        bank,
        &collection::calldata(channel, voucher),
        gas,
        tx.val_at(1)?,
        &wire,
    )?;
    lease.verify(voucher, tick, &bank.owner)
}

fn collected(receipt: &Value, channel: &Word) -> Result<(u64, u128)> {
    let signature = encode(&keccak(b"Collected(bytes32,uint64,uint256)"));
    let mut logs = receipt["logs"]
        .as_array()
        .context("missing collection logs")?
        .iter()
        .filter(|log| log["address"] == receipt["to"] && log["topics"][0] == signature);
    let event = logs.next().context("no collection event")?;
    ensure!(
        logs.next().is_none()
            && event["removed"] == false
            && event["topics"] == json!([signature, encode(channel)])
            && [
                "transactionHash",
                "transactionIndex",
                "blockHash",
                "blockNumber"
            ]
            .iter()
            .all(|field| event[*field] == receipt[*field]),
        "ambiguous or noncanonical collection"
    );
    let data = fixed::<64>(text(&event["data"])?)?;
    // The host accepts u64 unit prices and at most 16 ticks.
    ensure!(data[32..48] == [0; 16], "payout exceeds host range");
    Ok((
        number(&data[..32])?,
        u128::from_be_bytes(data[48..].try_into()?),
    ))
}

/// Verify an externally selected collection on a local Anvil chain. The
/// caller supplies all four pins from the original order and selection.
/// No payment credential, signer file, model or submission RPC is used.
pub fn statement(
    bank: &Bank,
    channel: &Word,
    hash: &Word,
    tick: u64,
    price_wei: u64,
) -> Result<Statement> {
    ensure!(bank.chain == CHAIN, "local statement only");
    let head = bank.rpc("eth_getBlockByNumber", json!(["latest", false]))?;
    let as_of = u64::try_from(qty(&head["number"])?)?;
    let anchor = fixed::<32>(text(&head["hash"])?)?;
    ensure!(anchor != [0; 32], "missing canonical head");
    bank.pin()?;
    let hash_text = encode(hash);
    let receipt = collection::receipt(bank, &hash_text)?.context("missing selected receipt")?;
    let block = u64::try_from(qty(&receipt["blockNumber"])?)?;
    ensure!(
        block <= as_of && qty(&receipt["status"])? == 1,
        "collection not confirmed at head"
    );
    let (event_tick, event_wei) = collected(&receipt, channel)?;
    bank.code_at(text(&receipt["blockNumber"])?)?;
    if block != as_of {
        bank.code_at(text(&head["number"])?)?;
    }
    let then = bank
        .lease_at(channel, text(&receipt["blockNumber"])?)?
        .context("missing paid lease")?;
    let now = bank
        .lease_at(channel, text(&head["number"])?)?
        .context("missing current lease")?;
    ensure!(
        then.closed
            && then.same_terms(&now)
            && then.paid == now.paid
            && (!then.refunded || now.refunded),
        "lease changed after collection"
    );
    signed_call(bank, channel, hash, &then, tick)?;
    // Re-read the selected height by number. Head advancement is fine,
    // but an observation crossing a changed branch must be retried.
    let canonical = bank.rpc("eth_getBlockByNumber", json!([head["number"], false]))?;
    ensure!(
        canonical["hash"] == head["hash"] && canonical["number"] == head["number"],
        "statement branch changed during read"
    );
    let verdict = crate::decision::invoke(&[
        "statement".to_owned(),
        tick.to_string(),
        price_wei.to_string(),
        now.ticks.to_string(),
        u8::from(now.closed).to_string(),
        now.paid.to_string(),
        u8::from(now.refunded).to_string(),
        bank.price.to_string(),
        event_tick.to_string(),
        event_wei.to_string(),
    ])?;
    let parts: Vec<_> = verdict.split(' ').collect();
    let [paid, deposit, returned, due] = parts.as_slice() else {
        bail!("unconfirmed payment statement")
    };
    Ok(Statement {
        chain_id: bank.chain,
        escrow: encode(&bank.contract),
        payer: encode(&now.payer),
        worker: encode(&bank.worker),
        channel: encode(channel),
        hash: hash_text,
        block,
        block_hash: text(&receipt["blockHash"])?.into(),
        as_of,
        as_of_hash: encode(&anchor),
        expiry: now.expiry,
        cap: now.ticks,
        tick,
        price_wei,
        wei: paid.parse()?,
        deposit_wei: deposit.parse()?,
        refunded: now.refunded,
        refunded_wei: returned.parse()?,
        refundable_wei: due.parse()?,
    })
}
