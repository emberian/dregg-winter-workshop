use checkpoint_relay::*;
use ed25519_dalek::{Signer, SigningKey};
use std::{fs, process::Command};

macro_rules! fixture {
    ($name:literal) => {
        include_bytes!(concat!(
            "../../dreggference/crates/dreggference-wire/tests/fixtures/solana-fill-evidence/",
            $name
        ))
    };
}
const V4: &[u8] = fixture!("v4-fill.bin");
const ORDER: &[u8; 596] =
    include_bytes!("../../dreggference/crates/dreggference-sdk/tests/fixtures/solana-fill.bin")
        .first_chunk()
        .unwrap();
const NOW: u64 = 1797335913;

fn keys(start: u8) -> [SigningKey; 4] {
    let mut keys = std::array::from_fn(|i| SigningKey::from_bytes(&[start + i as u8; 32]));
    keys.sort_by_key(|k| k.verifying_key().to_bytes());
    keys
}
fn committee(start: u8) -> Committee {
    let keys = keys(start);
    std::array::from_fn(|i| (keys[i].verifying_key().to_bytes(), [2, 2, 1, 1][i]))
}

fn hash(s: &str) -> [u8; 32] {
    std::array::from_fn(|i| u8::from_str_radix(&s[i * 2..i * 2 + 2], 16).unwrap())
}

// Fixed test trust base. Height 8 parent hash transcribed from the Anvil
// capture. Time is a modeled lower bound. The target pin is never input.
fn anchor() -> State {
    let policy = fixture!("pin.bin");
    State {
        network: [42; 32],
        spine_scope: ORDER[156..188].try_into().unwrap(),
        chain_id: 31337,
        vault: policy[40..60].try_into().unwrap(),
        code_hash: policy[60..].try_into().unwrap(),
        height: 8,
        timestamp: NOW - 24,
        block: hash("5570e9f3bae3a1b3d8505277376ff3d97545f9ba475646d73e55d99c0faac4c5"),
        previous: [0; 32],
        committee: committee(1),
    }
}

fn sign(child: &State, start: u8) -> Certificate {
    let mut votes = keys(start).map(|k| k.sign(&child.statement()).to_bytes());
    votes[3] = [0; 64];
    Certificate {
        next: child.committee,
        votes,
    }
}

// V4 has exactly two 613-byte Osaka headers. Fixture extraction only.
fn headers() -> (&'static [u8], &'static [u8]) {
    let mut it = V4
        .windows(616)
        .filter(|w| w.starts_with(&[0xb9, 2, 101, 0xf9, 2, 98]));
    let child = &it.next().unwrap()[3..];
    let parent = &it.next().unwrap()[3..];
    assert!(it.next().is_none());
    (parent, child)
}

#[test]
fn cold_restart_and_competing_rotation() -> Result<(), Box<dyn std::error::Error>> {
    let (a, b) = headers();
    let p = anchor();
    let q = p.proposal(a, committee(10))?;
    let r = q.proposal(b, committee(20))?;
    assert_eq!(
        q.block,
        hash("31f95dfd2d7ab10d2ed5f13c649bdcff384760799bbb8a0b6d323f43f219389a")
    );
    assert_eq!(
        r.adapter_data().as_slice(),
        [&b"DRGXCP01"[..], &ORDER[156..188], fixture!("v4-pin.bin")].concat()
    );
    assert_eq!(q.endpoints().1, r.endpoints().0);
    let alt = p.proposal(a, committee(30))?;
    // Both certificates are individually valid if enough old keys double-sign.
    assert_eq!(p.advance(a, &sign(&alt, 1), NOW, 60)?, alt);
    let dir = std::env::temp_dir().join(format!(
        "relay-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)?
            .as_nanos()
    ));
    fs::create_dir(&dir)?;
    let write = |s: &str, v: &[u8]| fs::write(dir.join(s), v);
    write("8", &borsh::to_vec(&p)?)?;
    write("a", a)?;
    write("b", b)?;
    write("ca", &borsh::to_vec(&sign(&q, 1))?)?;
    write("cb", &borsh::to_vec(&sign(&r, 10))?)?;
    write("old", &borsh::to_vec(&sign(&r, 1))?)?;
    write("fork", &borsh::to_vec(&sign(&alt, 1))?)?;
    write("order", ORDER)?;
    write("bundle", V4)?;
    let run = |args: &str, expected: &str| {
        let out = Command::new(env!("CARGO_BIN_EXE_checkpoint-relay"))
            .current_dir(&dir)
            .arg(".")
            .args(args.split_whitespace())
            .output()
            .unwrap();
        let stdout = String::from_utf8(out.stdout).unwrap();
        let stderr = String::from_utf8(out.stderr).unwrap();
        eprintln!("{args} -> {stdout}{stderr}");
        assert_eq!(out.status.success(), expected.starts_with("height="));
        assert!(format!("{stdout}{stderr}").contains(expected));
    };
    run("8 1797335913 60 a ca step", "height=9 step");
    run("8 1797335913 60 a fork step", "conflicting successor");
    assert_eq!(fs::read(dir.join("9"))?, borsh::to_vec(&q)?);
    run("9 1797335913 60 b old fill order bundle", "vote");
    let mut order = *ORDER;
    order[0] ^= 1;
    write("other", &order)?;
    run("9 1797335913 60 b cb fill other bundle", "reservation");
    let mut bad = V4.to_vec();
    bad[614] ^= 1;
    write("bad", &bad)?;
    run("9 1797335913 60 b cb fill order bad", "untrusted header");
    assert!(!dir.join("10").exists());
    for _ in 0..2 {
        run(
            "9 1797335913 60 b cb fill order bundle",
            "height=10 fill index=5 count=6",
        );
    }
    assert_eq!(fs::read(dir.join("10"))?, borsh::to_vec(&r)?);
    fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn strict_weight_and_authenticated_context() {
    let p = anchor();
    let (a, b) = headers();
    let q = p.proposal(a, committee(10)).unwrap();
    let cert = sign(&q, 1);
    let check = |s: &State, c: &Certificate| s.advance(a, c, NOW, 60);
    let mut changed = cert.clone();
    changed.votes[2] = [0; 64];
    assert_eq!(check(&p, &changed), Err("quorum")); // exactly 4/6
    changed.votes[2] = changed.votes[0];
    assert_eq!(check(&p, &changed), Err("vote"));
    changed = cert.clone();
    changed.next[0].1 += 1;
    assert_eq!(check(&p, &changed), Err("vote"));
    changed.next[1] = changed.next[0];
    assert_eq!(check(&p, &changed), Err("committee order"));
    changed.next = committee(10);
    changed.next[0].0 = [0; 32];
    assert_eq!(check(&p, &changed), Err("invalid member"));
    for altered in [
        State {
            network: [0; 32],
            ..p.clone()
        },
        State {
            chain_id: 1,
            ..p.clone()
        },
        State {
            code_hash: [0; 32],
            ..p.clone()
        },
        State {
            vault: [0; 20],
            ..p.clone()
        },
        State {
            spine_scope: [0; 32],
            ..p.clone()
        },
        State {
            previous: [1; 32],
            ..p.clone()
        },
    ] {
        assert_eq!(check(&altered, &cert), Err("vote"));
    }
    assert_eq!(p.advance(b, &cert, NOW, 60), Err("ancestry"));
    assert_eq!(check(&q, &cert), Err("ancestry"));
    assert_eq!(p.advance(a, &cert, NOW, 23), Err("outside trust window"));
    assert_eq!(
        p.advance(a, &cert, NOW - 13, 60),
        Err("outside trust window")
    );
    let mut fork = a.to_vec();
    *fork.last_mut().unwrap() ^= 1;
    assert_eq!(p.advance(&fork, &cert, NOW, 60), Err("vote"));
}

#[test]
fn authenticated_post_expiry_absence() {
    let bytes = fixture!("empty.bin");
    let header = bytes
        .windows(613)
        .find(|w| w.starts_with(&[0xb9, 2, 98, 0xf9, 2, 95]))
        .unwrap();
    let header = &header[3..];
    let p = State {
        height: 3,
        timestamp: 1797339500,
        block: hash("fb1075a5c591647a00bab16295f67eab147f9e386feaa9c8c14d64a9187ab3d6"),
        ..anchor()
    };
    let q = p.proposal(header, committee(1)).unwrap();
    let cert = sign(&q, 1);
    let run = |b: &[u8]| consume(&p, header, &cert, (1797339502, 60), ORDER, true, b);
    let (child, Outcome::Empty(v)) = run(bytes).unwrap() else {
        panic!()
    };
    assert_eq!(v.timestamp, 1797339502);
    assert_eq!(child.block, fixture!("empty-pin.bin")[..32]);
    assert!(run(fixture!("already-filled.bin")).is_err());
    let mut damaged = bytes.to_vec();
    *damaged.last_mut().unwrap() ^= 1;
    assert!(run(&damaged).is_err());
}

#[test]
fn checked_tip_serves_repeated_requests_without_new_votes() -> Result<(), &'static str> {
    use query::{Plan, Request};

    let anchor = anchor();
    let (a, b) = headers();
    let ca = sign(&anchor.proposal(a, committee(10))?, 1);
    let middle = anchor.advance(a, &ca, NOW, 60)?;
    let cb = sign(&middle.proposal(b, committee(20))?, 10);
    let tip = middle.advance(b, &cb, NOW, 60)?;
    let paid = Request::delivered(ORDER, tip.height);
    let plan = Plan::new(&tip, [paid, paid], 0)?;
    assert_eq!((plan.header_count(), plan.fact_count()), (0, 1));
    let mut count = 0;
    let answers = plan.verify(
        |_| panic!(),
        |_| {
            count += 1;
            Ok(V4.to_vec())
        },
    )?;
    assert_eq!(count, 1);
    assert!(matches!(&answers[&paid], Outcome::Fill(v) if v.index == 5 && v.note.amount == 100));
    // Neither an earlier checkpoint nor an adjacent evidence domain suffices.
    assert!(Plan::new(&middle, [paid], 10).is_err());
    assert!(plan
        .verify(|_| panic!(), |_| Ok(fixture!("empty.bin").to_vec()))
        .is_err());
    let earlier = Request::delivered(ORDER, middle.height);
    assert!(Plan::new(&tip, [earlier], 0).is_err());
    let prior = Plan::new(&tip, [earlier], 1)?;
    assert!(matches!(
        prior.verify(|_| Ok(b.to_vec()), |_| Ok(V4.to_vec())),
        Err("wrong historical block")
    ));
    assert!(matches!(
        prior.verify(|_| Ok(a.to_vec()), |_| panic!()),
        Err("header mismatch")
    ));
    let mut other = *ORDER;
    other[156] ^= 1;
    assert!(Plan::new(&tip, [Request::delivered(&other, 10)], 0).is_err());
    Ok(())
}

#[test]
fn conflicting_histories_identify_shared_signers() {
    let p = anchor();
    let (a, _) = headers();
    let q = p.proposal(a, committee(10)).unwrap();
    let left = sign(&q, 1);
    let mut fork = a.to_vec();
    *fork.last_mut().unwrap() ^= 1;
    let r = p.proposal(&fork, committee(20)).unwrap();
    let mut right = sign(&r, 1);
    right.votes[2] = [0; 64];
    right.votes[3] = keys(1)[3].sign(&r.statement()).to_bytes();
    assert_eq!(
        p.equivocation((a, &left), (&fork, &right), (NOW, 60))
            .unwrap(),
        p.committee[..2]
    );
    assert_eq!(
        p.equivocation((a, &left), (a, &left), (NOW, 60)),
        Err("same successor")
    );
    assert_eq!(
        p.equivocation((a, &left), (a, &right), (NOW, 60)),
        Err("vote")
    );
}
