// SPDX-License-Identifier: AGPL-3.0-or-later
//! A wallet of three devices, of which this wallet is one (`src/port.rs`). It signs the message of a turn that its terms allow and of no other, with a tree of one-time
//! keys that signs one message a count. `fixtures/port.txt` has what it signed: `panzk-zkvm`'s test `solana_squared_wallet_ext` makes each message again by the program's
//! own `Turn::message`, runs the emitted program on the signatures, and holds the pinned verifier against the emitted descriptor.

use serde_json::{Value, json};
use solana2_wallet::engine::step::{Signature, short, sig_ok};
use solana2_wallet::json::hex;
use solana2_wallet::{call, open};

const VAULT: [u8; 32] = [8; 32];

fn ask(v: Value) -> Result<Value, String> {
    call(v.to_string().as_bytes(), &[]).map(|v| serde_json::from_str(&v.to_string()).unwrap())
}

fn pins() -> Value {
    json!({ "bridge": hex(&[97; 32]), "vault": hex(&VAULT), "chain": hex(&[11; 50]), "instance": hex(&[10; 32]) })
}

fn un(v: &Value) -> Vec<u8> {
    let s = v.as_str().unwrap();
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

/// The keys of three trees of one wallet: three devices, as far as the program can tell.
fn devices() -> [Value; 3] {
    open(&mut [7; 32]);
    [1, 2, 3].map(|tree: u64| ask(json!({ "portDevice": { "vault": hex(&VAULT), "tree": tree.to_string() } })).unwrap())
}

fn terms(devices: &[Value; 3]) -> Value {
    json!({ "charter": hex(&[1; 32]), "devices": devices, "payee": hex(&[5; 32]), "window": "10", "perTx": "5000000", "hot": "8000000", "standard": "12000000",
        "freezeFor": "3", "drawdown": "20000000" })
}

fn opening(slot: u64, frozen_until: u64, spent: u64, times: [u64; 4], amounts: [u64; 4]) -> Value {
    json!({ "wallet": hex(&[0; 32]), "slot": slot.to_string(), "frozenUntil": frozen_until.to_string(), "spent": spent.to_string(),
        "times": times.map(|n| n.to_string()), "amounts": amounts.map(|n| n.to_string()) })
}

fn first() -> Value {
    opening(0, 0, 0, [0; 4], [0; 4])
}

/// A turn for the device of `tree` to sign, which has signed nothing yet.
#[allow(clippy::too_many_arguments)]
fn turn(devices: &[Value; 3], before: &Value, nonce: u64, slot: u64, tier: &str, debit: u64, fee: u64, tree: u64) -> Value {
    json!({ "port": { "terms": terms(devices), "first": first(), "number": "0", "before": before, "nonce": nonce.to_string(), "slot": slot.to_string(), "tier": tier,
        "debit": debit.to_string(), "fee": fee.to_string(), "salt": hex(&[9; 32]), "device": devices[tree as usize - 1], "tree": tree.to_string(), "signed": [],
        "signatures": [null, null, null] } })
}

fn review(request: &Value) -> Value {
    ask(json!({ "review": { "request": request, "pins": pins() } })).unwrap()
}

fn sign(request: &Value, shown: &Value) -> Result<Value, String> {
    ask(json!({ "authorize": { "request": request, "pins": pins(), "shown": shown, "random": hex(&[1; 32]) } }))
}

fn text_of(r: &Value) -> String {
    r["effects"].as_array().unwrap().iter().map(|e| format!("{}: {}\n", e["label"].as_str().unwrap(), e["text"].as_str().unwrap())).collect()
}

/// Have the devices of `trees` sign the turn one after another, as it is handed on. The message, and the signatures by place.
fn signed_by(devices: &[Value; 3], before: &Value, nonce: u64, slot: u64, tier: &str, debit: u64, fee: u64, trees: &[u64]) -> (Value, Value, Value) {
    let (mut signatures, mut message, mut commitment) = (json!([null, null, null]), Value::Null, Value::Null);
    for tree in trees {
        let mut t = turn(devices, before, nonce, slot, tier, debit, fee, *tree);
        t["port"]["signatures"] = signatures;
        let r = review(&t);
        assert_eq!(r["refused"], Value::Null, "{tier} at {slot}: {r}");
        let s = sign(&t, &r["shown"]).unwrap();
        // What was shown is the message, and the signature is of it under the device's key and for the count.
        let m = un(&r["shown"]);
        assert_eq!(m[32..], [0; 18]);
        let sig = Signature::from_bytes(&un(&s["signatures"][*tree as usize - 1])).unwrap();
        assert!(sig_ok(&short(&un(&devices[*tree as usize - 1])), nonce, &short(&m), &sig));
        assert_eq!(s["uses"], json!([{ "account": devices[*tree as usize - 1], "nonce": nonce.to_string(), "digest": hex(&m[..32]) }]));
        (signatures, message, commitment) = (s["signatures"].clone(), json!(hex(&m[..32])), s["commitment"].clone());
    }
    (message, signatures, commitment)
}

/// The commitment of a state, as the account has it.
fn commitment(devices: &[Value; 3], state: &Value) -> Value {
    ask(json!({ "portAccount": { "terms": terms(devices), "first": state, "number": "0" } })).unwrap()["commitment"].clone()
}

#[test]
fn a_device_signs_the_turns_that_the_terms_allow() {
    let d = devices();
    assert!(d[0] != d[1] && d[1] != d[2] && d[0] != d[2]);
    let account = ask(json!({ "portAccount": { "terms": terms(&d), "first": first(), "number": "0" } })).unwrap();
    let mut lines = vec![
        format!("shape {}", hex(&solana2_wallet::port::SHAPE.map(u64::to_le_bytes).concat())),
        format!("devices {} {} {}", d[0].as_str().unwrap(), d[1].as_str().unwrap(), d[2].as_str().unwrap()),
        format!("account {} {} {} {}", account["terms"].as_str().unwrap(), account["key"].as_str().unwrap(), account["address"].as_str().unwrap(), account["commitment"].as_str().unwrap()),
    ];
    let mut line = |name: &str, (message, signatures, after): &(Value, Value, Value)| {
        let sigs = signatures.as_array().unwrap().iter().map(|s| s.as_str().unwrap_or("-").to_string()).collect::<Vec<_>>().join(" ");
        lines.push(format!("{name} {} {} {sigs}", message.as_str().unwrap(), after.as_str().unwrap()));
    };
    // One device pays the cap of a payment.
    let hot = signed_by(&d, &first(), 0, 1, "hot", 5_000_000, 5_000, &[1]);
    let paid = opening(1, 0, 5_000_000, [0, 0, 0, 1], [0, 0, 0, 5_000_000]);
    assert_eq!(hot.2, commitment(&d, &paid));
    line("hot", &hot);
    // Two pay what is left of their window.
    let standard = signed_by(&d, &paid, 1, 2, "standard", 7_000_000, 5_000, &[1, 2]);
    let paid = opening(2, 0, 12_000_000, [0, 0, 1, 2], [0, 0, 5_000_000, 7_000_000]);
    assert_eq!(standard.2, commitment(&d, &paid));
    line("standard", &standard);
    // The third freezes it, all three pay past the caps while it is frozen, and end the freeze.
    let freeze = signed_by(&d, &paid, 2, 3, "freeze", 0, 0, &[3]);
    let frozen = opening(3, 6, 12_000_000, [0, 0, 1, 2], [0, 0, 5_000_000, 7_000_000]);
    assert_eq!(freeze.2, commitment(&d, &frozen));
    line("freeze", &freeze);
    let cold = signed_by(&d, &frozen, 3, 4, "cold", 30_000_000, 5_000, &[3, 1, 2]);
    let swept = opening(4, 6, 12_000_000, [0, 0, 1, 2], [0, 0, 5_000_000, 7_000_000]);
    assert_eq!(cold.2, commitment(&d, &swept));
    line("cold", &cold);
    let thaw = signed_by(&d, &swept, 4, 5, "thaw", 0, 0, &[2, 3, 1]);
    assert_eq!(thaw.2, commitment(&d, &opening(5, 0, 12_000_000, [0, 0, 1, 2], [0, 0, 5_000_000, 7_000_000])));
    line("thaw", &thaw);

    let said = text_of(&review(&turn(&d, &first(), 0, 1, "hot", 5_000_000, 5_000, 1)));
    for part in ["Pays: 0.004995 SOL\n", "Fee: 0.000005 SOL\n", "One device pays: at most 0.005 SOL at once, 0.008 SOL in 10 batches\n",
        "Signed by: device 1 of 3, as 1 of 1, with one-time key 1 of 1022\n", "Good for: the wallet's count 0, in the batch of slot 1 alone\n"] {
        assert!(said.contains(part), "{part} is not in\n{said}");
    }
    let said = text_of(&review(&turn(&d, &paid, 2, 3, "freeze", 0, 0, 3)));
    assert!(said.contains("Freezes the wallet: for 3 batches, up to slot 6") && !said.contains("Pays"), "{said}");

    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/../fixtures/port.txt");
    let made = lines.join("\n") + "\n";
    if std::env::var_os("WRITE_FIXTURES").is_some() {
        std::fs::write(file, &made).unwrap();
    }
    assert!(std::fs::read_to_string(file).unwrap() == made, "fixtures/port.txt: run with WRITE_FIXTURES=1");
}

/// Turns that the terms forbid, each beside the nearest that they allow: the wallet shows neither a message nor a way to approve, and signs nothing.
#[test]
fn a_device_signs_no_turn_that_the_terms_forbid() {
    let d = devices();
    let fresh = first();
    let paid = opening(1, 0, 5_000_000, [0, 0, 0, 1], [0, 0, 0, 5_000_000]);
    let spent = opening(50, 0, 18_000_000, [0; 4], [0; 4]);
    let frozen = opening(7, 10, 0, [0; 4], [0; 4]);
    let cases: [(&Value, u64, &str, u64, u64, bool); 24] = [
        // One device pays the cap of a payment and no more, and a payment pays the address something.
        (&fresh, 1, "hot", 5_000_000, 5_000, true),
        (&fresh, 1, "hot", 5_000_001, 5_000, false),
        (&fresh, 1, "hot", 5_000, 5_000, false),
        // Two pay the window's cap and no more.
        (&fresh, 1, "standard", 12_000_000, 5_000, true),
        (&fresh, 1, "standard", 12_000_001, 5_000, false),
        // What was paid counts for a window, and not after it.
        (&paid, 2, "hot", 3_000_000, 5_000, true),
        (&paid, 2, "hot", 3_000_001, 5_000, false),
        (&paid, 10, "hot", 4_000_000, 5_000, false),
        (&paid, 11, "hot", 4_000_000, 5_000, true),
        (&paid, 2, "standard", 7_000_000, 5_000, true),
        (&paid, 2, "standard", 7_000_001, 5_000, false),
        // One or two devices pay 0.02 SOL ever. All three pay past it.
        (&spent, 100, "hot", 2_000_000, 5_000, true),
        (&spent, 100, "hot", 2_000_001, 5_000, false),
        (&spent, 100, "standard", 2_000_001, 5_000, false),
        (&spent, 100, "cold", 2_000_001, 5_000, true),
        // While it is frozen neither one nor two pay, nobody freezes again, and all three pay or end it.
        (&frozen, 8, "hot", 2_000_000, 5_000, false),
        (&frozen, 8, "standard", 2_000_000, 5_000, false),
        (&frozen, 8, "freeze", 0, 0, false),
        (&frozen, 8, "cold", 2_000_000, 5_000, true),
        (&frozen, 8, "thaw", 0, 0, true),
        (&frozen, 10, "hot", 2_000_000, 5_000, true),
        // A freeze moves nothing, and no turn is for a slot before the account's last.
        (&fresh, 1, "freeze", 1, 0, false),
        (&fresh, 1, "freeze", 0, 0, true),
        (&paid, 0, "hot", 1_000_000, 5_000, false),
    ];
    for (i, (before, slot, tier, debit, fee, allowed)) in cases.into_iter().enumerate() {
        let t = turn(&d, before, 60, slot, tier, debit, fee, 1);
        let r = review(&t);
        assert_eq!(r["refused"] == Value::Null, allowed, "case {i}: {tier} of {debit} at {slot}: {r}");
        if !allowed {
            assert!(r["refused"].as_str().unwrap().contains("the wallet's terms refuse this turn"), "case {i}: {r}");
            assert_eq!(r["shown"], hex(&[0; 50]));
            assert!(r["effects"].as_array().unwrap().is_empty());
            // Whatever the caller says was shown.
            for shown in [r["shown"].clone(), review(&turn(&d, &fresh, 60, 1, "freeze", 0, 0, 1))["shown"].clone()] {
                assert!(sign(&t, &shown).unwrap_err().contains("Blind signing refused"), "case {i}");
            }
        }
    }
}

/// A one-time key signs one message: a device signs for a count that it has signed nothing else for, and the same turn again.
#[test]
fn a_device_signs_one_message_a_count() {
    let d = devices();
    let t = turn(&d, &first(), 7, 1, "hot", 1_000_000, 5_000, 1);
    let r = review(&t);
    let m = &r["shown"].as_str().unwrap()[..64];
    let with = |signed: Value| {
        let mut t = t.clone();
        t["port"]["signed"] = signed;
        review(&t)["refused"].clone()
    };
    assert_eq!(with(json!([["6", hex(&[3; 32])], ["0", hex(&[4; 32])]])), Value::Null);
    assert_eq!(with(json!([["7", m]])), Value::Null, "the same turn again");
    for signed in [json!([["7", hex(&[3; 32])]]), json!([["6", m], ["8", hex(&[3; 32])]])] {
        assert!(with(signed).as_str().unwrap().contains("signed something else for this count, or for a later one"));
    }
    // Another turn for the same count is another message.
    let other = review(&turn(&d, &first(), 7, 1, "hot", 1_000_001, 5_000, 1));
    assert!(other["refused"] == Value::Null && other["shown"] != r["shown"]);
    // The tree's last two one-time keys sign no turn, and a wallet has no other tree.
    let last = turn(&d, &first(), 1_022, 1, "hot", 1_000_000, 5_000, 1);
    assert!(review(&last)["refused"].as_str().unwrap().contains("no one-time key for this count"));
    let last = turn(&d, &first(), 1_021, 1, "hot", 1_000_000, 5_000, 1);
    sign(&last, &review(&last)["shown"]).unwrap();
}

/// Whose signatures a turn has: a device that is none of the three signs nothing, none signs twice, and what another device signed is of this turn.
#[test]
fn a_device_signs_as_itself_beside_the_others() {
    let d = devices();
    let t = turn(&d, &first(), 0, 1, "standard", 6_000_000, 5_000, 1);
    let r = review(&t);
    let s = sign(&t, &r["shown"]).unwrap();
    let mut second = turn(&d, &first(), 0, 1, "standard", 6_000_000, 5_000, 2);
    second["port"]["signatures"] = s["signatures"].clone();
    let r2 = review(&second);
    assert_eq!(r2["shown"], r["shown"], "every device signs the one message");
    assert!(text_of(&r2).contains("Signed by: device 2 of 3, as 2 of 2"), "{}", text_of(&r2));
    // The first again, with its own signature there.
    let mut again = t.clone();
    again["port"]["signatures"] = s["signatures"].clone();
    assert!(review(&again)["refused"].as_str().unwrap().contains("this device has signed the turn"));
    // A signature of another turn in the first device's place.
    let other = turn(&d, &first(), 0, 1, "standard", 6_000_001, 5_000, 1);
    second["port"]["signatures"] = sign(&other, &review(&other)["shown"]).unwrap()["signatures"].clone();
    assert!(review(&second)["refused"].as_str().unwrap().contains("another device's signature is not of this turn"));
    // A key that is none of the three, and a tree that is not the key's.
    let mut stranger = t.clone();
    stranger["port"]["device"] = json!(hex(&[0x44; 32]));
    assert!(review(&stranger)["refused"].as_str().unwrap().contains("none of the three devices"));
    let mut wrong = t.clone();
    wrong["port"]["tree"] = json!("2");
    assert!(sign(&wrong, &review(&wrong)["shown"]).unwrap_err().contains("not of this wallet"));
    // Another ledger's turn is another message, and so is another wallet's: the same devices with another address to pay.
    let elsewhere = ask(json!({ "review": { "request": t, "pins": { "vault": hex(&VAULT), "instance": hex(&[12; 32]) } } })).unwrap();
    assert!(elsewhere["refused"] == Value::Null && elsewhere["shown"] != r["shown"]);
    let mut paying = t.clone();
    paying["port"]["terms"]["payee"] = json!(hex(&[6; 32]));
    assert!(review(&paying)["shown"] != r["shown"]);
    assert!(ask(json!({ "review": { "request": t, "pins": {} } })).unwrap()["refused"].as_str().unwrap().contains("no instance name is pinned"));
}
