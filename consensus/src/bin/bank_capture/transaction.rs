//! Solana legacy envelope for the fixed private capture.
use super::*;
use ed25519_dalek::Signer;

pub(super) struct Call(pub Key, pub Vec<Key>, pub Vec<u8>);

pub(super) fn transfer(payer: Key, to: Key, n: u64) -> Call {
    Call(
        SYSTEM,
        vec![payer, to],
        [&2u32.to_le_bytes()[..], &n.to_le_bytes()].concat(),
    )
}

fn vector(out: &mut Vec<u8>, data: &[u8]) -> Result<()> {
    let n = u16::try_from(data.len())?;
    require(n <= 1232, "legacy vector")?;
    if n >= 128 {
        out.extend([(n as u8) | 0x80, (n >> 7) as u8]);
    } else {
        out.push(n as u8);
    }
    out.extend(data);
    Ok(())
}

pub(super) fn submit(
    key: &SigningKey,
    writable: &[Key],
    readonly: &[Key],
    calls: &[&Call],
    fail: bool,
) -> Result<u64> {
    let budget = dec("ComputeBudget111111111111111111111111111111")?;
    let limit = Call(
        budget,
        vec![],
        [&[2][..], &1_200_000u32.to_le_bytes()].concat(),
    );
    let keys = [
        &[key.verifying_key().to_bytes()][..],
        writable,
        readonly,
        &[budget],
    ]
    .concat();
    let index = |k: &Key| {
        keys.iter()
            .position(|v| v == k)
            .map(|i| i as u8)
            .ok_or("missing address")
    };
    require(keys.len() < 128 && calls.len() < 127, "legacy packet")?;
    let mut msg = vec![1, 0, (readonly.len() + 1) as u8, keys.len() as u8];
    for (i, k) in keys.iter().enumerate() {
        require(!keys[..i].contains(k), "aliased key")?;
        msg.extend(k)
    }
    let latest = rpc("getLatestBlockhash", json!([{"commitment":"confirmed"}]))?;
    msg.extend(dec(latest["value"]["blockhash"]
        .as_str()
        .ok_or("no recent hash")?)?);
    msg.push((calls.len() + 1) as u8);
    for Call(program, accounts, data) in std::iter::once(&limit).chain(calls.iter().copied()) {
        msg.push(index(program)?);
        vector(
            &mut msg,
            &accounts
                .iter()
                .map(index)
                .collect::<std::result::Result<Vec<_>, _>>()?,
        )?;
        vector(&mut msg, data)?;
    }
    let sig = key.sign(&msg).to_bytes();
    let tx = [&[1][..], &sig, &msg].concat();
    require(tx.len() <= 1232, "oversized transaction")?;
    let receipt = rpc(
        "sendTransaction",
        json!([STANDARD.encode(tx),{
        "encoding":"base64","skipPreflight":fail,"preflightCommitment":"confirmed"}]),
    )?;
    require(
        receipt == bs58::encode(sig).into_string(),
        "wrong transaction signature",
    )?;
    for _ in 0..100 {
        let response = rpc("getSignatureStatuses", json!([[receipt]]))?;
        let s = &response["value"][0];
        if matches!(
            s["confirmationStatus"].as_str(),
            Some("confirmed" | "finalized")
        ) {
            let expected = if fail {
                json!({"InstructionError":[2,{"Custom":1}]})
            } else {
                Value::Null
            };
            require(
                s.get("err") == Some(&expected),
                "unexpected transaction status",
            )?;
            let slot = s["slot"].as_u64().ok_or("missing confirmed slot")?;
            eprintln!("confirmed slot {slot}, status {expected}");
            return Ok(slot);
        }
        sleep(Duration::from_millis(100));
    }
    Err("confirmation timeout".into())
}
