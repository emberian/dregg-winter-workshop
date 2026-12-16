//! A local wallet can recover the exact number of paid ticks from a
//! confirmed close, even when the last acknowledgment never arrived.
use super::*;
use dreggference_node::chain::payword::marker_history;
use dreggference_wire::{
    coreceipt_flash::{accounts, ix, SettleOrRefundPool5PayWordArgs as Args},
    pool5::refresh::PREFIX_PROOF_BYTES,
    pool5_payword::{PAYWORD_SETTLE_MODE_REFUND, PAYWORD_SETTLE_MODE_TICKS},
};
use serde_json::Value;

#[derive(Serialize)]
pub(super) struct Status {
    status: &'static str,
    max_ticks: u64,
    paid_ticks: Option<u64>,
    refund_lamports: Option<u64>,
    slot: u64,
    expiry_slot: u64,
    signature: Option<String>,
}

fn close(
    tx: &Value,
    pool: &FundingPool,
    marker: Address,
    nf: [u8; 32],
    expiry: u64,
) -> Option<Args> {
    let msg = &tx["transaction"]["message"];
    let keys = msg["accountKeys"].as_array()?;
    let address = |i: &Value| -> Option<Address> {
        keys.get(usize::try_from(i.as_u64()?).ok()?)?
            .as_str()?
            .parse()
            .ok()
    };
    let expected = pool5_pda(&pool.program, &pool.pool_id).0;
    for instruction in msg["instructions"].as_array()? {
        let account = |i: usize| address(&instruction["accounts"][i]);
        if address(&instruction["programIdIndex"]) != Some(pool.program)
            || account(accounts::PAYWORD_POOL5) != Some(expected)
            || account(accounts::PAYWORD_NULLIFIER) != Some(marker)
            || account(accounts::PAYWORD_ZK_VERIFIER) != Some(pool.verifier)
        {
            continue;
        }
        let bytes = bs58::decode(instruction["data"].as_str()?)
            .into_vec()
            .ok()?;
        let (&opcode, body) = bytes.split_first()?;
        if opcode != ix::SETTLE_OR_REFUND_POOL5_PAYWORD
            || ![Args::BODY_LEN, Args::BODY_LEN + PREFIX_PROOF_BYTES].contains(&body.len())
        {
            continue;
        }
        let args = Args::decode(&body[..Args::BODY_LEN])?;
        if args.nullifier == nf && args.expiry_slot == expiry {
            return Some(args);
        }
    }
    None
}

fn paid(grant: &Grant, pool: &FundingPool, terms: Terms, args: &Args, slot: u64) -> Option<u64> {
    let r = &grant.request;
    let note = terms.channel_note(
        pool.asset,
        terms.registered_amount().ok()?,
        &r.channel_secret.0,
        r.channel_salt.0,
    );
    let n = if args.payer_refund_cm == [0; 32] {
        terms.max_ticks
    } else {
        terms.recover_refund(&note, &args.payer_refund_cm)?.0
    };
    match args.settle_mode {
        PAYWORD_SETTLE_MODE_REFUND
            if n == 0 && slot >= terms.expiry_slot && args.payee_proceeds_cm == [0; 32] =>
        {
            Some(0)
        }
        PAYWORD_SETTLE_MODE_TICKS if n > 0 && args.payee_proceeds_cm != [0; 32] => Some(n),
        _ => None,
    }
}

pub(super) fn status(
    pool: &FundingPool,
    rpc: &mut RpcChainClient,
    grant: &Grant,
    terms: Terms,
    floor: u64,
) -> Result<Status> {
    let mut output = Status {
        status: "spent_unknown",
        max_ticks: terms.max_ticks,
        paid_ticks: None,
        refund_lamports: None,
        slot: 0,
        expiry_slot: terms.expiry_slot,
        signature: None,
    };
    let Some((marker, spent)) = recovery::marker(pool, rpc, grant, terms)? else {
        let r = &grant.request;
        let lease = pool.for_collection(
            rpc,
            floor,
            grant.opening.index,
            terms,
            r.channel_secret.0,
            r.channel_salt.0,
            &grant.path(),
        )?;
        output.slot = lease.observed_slot();
        output.status = if output.slot < terms.expiry_slot {
            "live"
        } else {
            "expired"
        };
        return Ok(output);
    };
    deposit::state(pool, rpc)?;
    output.slot = spent.spent_slot;
    // A marker can outlive RPC history. Do not claim a full payment based
    // on an absent, pruned or undecodable transaction.
    let Ok(history) = marker_history(rpc, marker, spent.spent_slot) else {
        return Ok(output);
    };
    for (sig, tx) in history {
        let Some(args) = close(&tx, pool, marker, spent.nullifier, terms.expiry_slot) else {
            continue;
        };
        let Some(n) = paid(grant, pool, terms, &args, spent.spent_slot) else {
            continue;
        };
        output.status = if n == 0 {
            "refunded"
        } else if n == terms.max_ticks {
            "paid"
        } else {
            "partial"
        };
        output.paid_ticks = Some(n);
        output.refund_lamports = Some((terms.max_ticks - n) * terms.unit_price);
        output.signature = Some(sig);
        break;
    }
    Ok(output)
}

#[test]
fn history_requires_our_marker_and_lease() {
    let (grant, b, payer) = super::tests::fixture(16);
    let terms = *payer.terms();
    let marker = Address::from([32; 32]);
    let pool = pool5_pda(&b.pool.program, &b.pool.pool_id).0;
    let mut a = Args {
        pool_root: b.root,
        nullifier: b.nf,
        expiry_slot: terms.expiry_slot,
        payee_proceeds_cm: [1; 32],
        payer_refund_cm: [0; 32],
        settle_mode: PAYWORD_SETTLE_MODE_TICKS,
        memo_hash: [2; 32],
    };
    let tx = serde_json::json!({"transaction":{"message":{
        "accountKeys":[b.pool.program.to_string(),pool.to_string(),marker.to_string(),b.pool.verifier.to_string()],
        "instructions":[{"programIdIndex":3},{"programIdIndex":0,"accounts":[0,0,1,2,0,3,0],
            "data":bs58::encode(a.encode_bytes()).into_string()}]
    }}});
    assert!(close(&tx, &b.pool, marker, b.nf, terms.expiry_slot).is_some());
    assert!(close(&tx, &b.pool, marker, [8; 32], terms.expiry_slot).is_none());
    assert!(close(&tx, &b.pool, pool, b.nf, terms.expiry_slot).is_none());
    assert!(close(&tx, &b.pool, marker, b.nf, terms.expiry_slot + 1).is_none());
    assert_eq!(paid(&grant, &b.pool, terms, &a, 23), Some(16));
    a.payer_refund_cm = terms
        .payer_refund_note(b.pool.asset, 11, [8; 24])
        .commitment();
    assert_eq!(paid(&grant, &b.pool, terms, &a, 23), Some(5));
    a.payer_refund_cm[0] ^= 1;
    assert_eq!(paid(&grant, &b.pool, terms, &a, 23), None);
    a.settle_mode = PAYWORD_SETTLE_MODE_REFUND;
    a.payee_proceeds_cm = [0; 32];
    a.payer_refund_cm = terms
        .payer_refund_note(b.pool.asset, 16, [8; 24])
        .commitment();
    assert_eq!(paid(&grant, &b.pool, terms, &a, 24), None);
    assert_eq!(paid(&grant, &b.pool, terms, &a, 25), Some(0));
}
