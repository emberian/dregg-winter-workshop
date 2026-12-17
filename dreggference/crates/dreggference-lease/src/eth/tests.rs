// SPDX-License-Identifier: Apache-2.0 OR MIT
use super::*;

#[test]
fn published_channel_is_private_before_custody() -> Result<()> {
    let parent = tempfile::tempdir()?;
    let stage = private_stage(parent.path())?;
    let published = parent.path().join("channel");
    fs::rename(stage.path(), &published)?;
    assert_eq!(published.metadata()?.permissions().mode() & 0o777, 0o700);
    Ok(())
}

#[test]
fn payer_mandate_interoperates_with_cast() -> Result<()> {
    // cast wallet sign, disposable scalar 1. The bytes are EIP-191
    // personal_sign bytes, distinct from a raw transaction signature.
    let key = word(1);
    let expected = fixed::<20>("0x7e5f4552091a69125d5dfcb7b8c2659029395bdf")?;
    let message = b"DWW/ETH/CONDITIONAL-PROJECTION/v1";
    let sig = fixed::<65>(concat!(
        "0x0467af897e97b3598a9f885740539dc88178191832ae9c61a264f09ac9755da8",
        "3bf7055a5bfcc89207cd8004d79455e447311e96cf29c6c99c1322de0a2ac1b21b"
    ))?;
    assert_eq!(address(&key)?, expected);
    assert_eq!(sign_message(&key, message)?, sig);
    assert_eq!(recover_message(message, &sig)?, expected);
    assert_ne!(recover_message(b"other mandate", &sig)?, expected);
    assert!(recover_message(message, &sig[..64]).is_err());
    Ok(())
}

#[test]
fn relay_authenticates_the_entire_envelope() -> Result<()> {
    let key = word(1);
    let bank = Bank {
        chain: 31337,
        worker: address(&key)?,
        contract: [7; 20],
        owner: [8; 32],
        model: [9; 32],
        price: 10,
        p12: [10; 20],
        early_ticks: 0,
        client: client(),
        code_hash: [11; 32],
        url: String::new(),
    };
    let data = b"selected action";
    let check = |raw: &[u8]| transaction::check_wire(&bank, data, 100_000, 3, raw);
    let good = sign_transaction(&key, 31337, &bank.contract, 0, data, 100_000, 3)?;
    check(&good)?;
    for other in [
        sign_transaction(&word(2), 31337, &bank.contract, 0, data, 100_000, 3)?,
        sign_transaction(&key, 31338, &bank.contract, 0, data, 100_000, 3)?,
        sign_transaction(&key, 31337, &[4; 20], 0, data, 100_000, 3)?,
        sign_transaction(&key, 31337, &bank.contract, 1, data, 100_000, 3)?,
        sign_transaction(&key, 31337, &bank.contract, 0, b"earlier tick", 100_000, 3)?,
        sign_transaction(&key, 31337, &bank.contract, 0, data, 100_001, 3)?,
        sign_transaction(&key, 31337, &bank.contract, 0, data, 100_000, 4)?,
        [good.as_slice(), &[0]].concat(),
    ] {
        assert!(check(&other).is_err());
    }
    for end in 0..good.len() {
        assert!(check(&good[..end]).is_err());
    }
    Ok(())
}

#[test]
fn loopback_only_and_strict_quantities() {
    for url in ["http://127.0.0.1:8545", "http://127.0.0.1:8545/"] {
        assert!(loopback(url).is_ok());
    }
    for url in [
        "http://127.0.0.1:0",
        "http://localhost:8545",
        "http://127.0.0.1:8545@elsewhere",
        "http://127.0.0.1:8545/?target=x",
        "http://[::1]:1234",
    ] {
        assert!(loopback(url).is_err());
    }
    for bad in [
        json!("0x"),
        json!("0x01"),
        json!("-0x1"),
        json!("0x+1"),
        json!(0),
        Value::Null,
    ] {
        assert!(qty(&bad).is_err());
    }
    assert_eq!(qty(&json!("0x0")).unwrap(), 0);
}
