// SPDX-License-Identifier: AGPL-3.0-or-later
//! What this side of an order with an EVM chain sends there, and what it reads back.
//!
//! `tests/data/evm_crosschain_calls.json` has the calls of a wallet, a solver and somebody who forces an entry. The compiled contracts take them, under Jaune
//! (`evm-crosschain-deploy run`) and on a local node (`dreggference/scripts/crosschain-escrow-e2e.mjs`). That node's inbox, as `eth_getProof` gives it,
//! is `tests/data/evm_crosschain_inbox.txt`, and the vault's rule reads it here.

use dsig_solana_wire::vault_order::{EXPIRED, FILLED, Outcome, escrow};
use panzk_zkvm::solana_squared::evm_onboarding::Plan;
use panzk_zkvm::solana_squared::forced_inbox::{CrossL1ForcedInboxVerifier, Cursor, ForcedEntry, ForcedKind, InboxOpening, force_call};
use panzk_zkvm::solana_squared::market_evidence::{Blocks, Seen};

const PROGRAM: [u8; 32] = [0x11; 32];
const GENESIS: [u8; 32] = [0x22; 32];
const PAYEE: [u8; 20] = [0xee; 20];
const RECIPIENT: [u8; 20] = [0xb1; 20];
const PAYLOAD: &[u8] = b"a trade";
/// When the calls are sent: before the orders' expiry.
const NOW: u64 = 1_799_990_000;

fn hex(b: &[u8]) -> String {
    b.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    assert!(s.len().is_multiple_of(2), "half a byte");
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

/// The order that the page and `evm_onboarding` make alike.
fn plan() -> Plan {
    let v = include_str!("data/evm_onboarding.json");
    let of = |name: &str| {
        let (_, rest) = v.split_once(&format!("\"{name}\": \"")).unwrap();
        unhex(rest.split_once('"').unwrap().0)
    };
    let plan = Plan::read(&of("terms").try_into().unwrap(), &of("invoice").try_into().unwrap(), &of("memo").try_into().unwrap()).unwrap();
    assert_eq!(plan.fund_call().unwrap().to_vec(), of("fundCall"));
    plan
}

/// One order that a solver fills, another that nobody does, and an entry of the inbox. `EVM_CROSSCHAIN_WRITE=1` writes the file.
#[test]
fn evm_crosschain_calls_are_the_recorded_ones() {
    let filled = plan();
    let late = Plan { nullifier: [0x67; 32], ..filled };
    let settle = |p: &Plan, kind: u8, timestamp: u64, payee: [u8; 20]| {
        let o = Outcome { intent_id: p.id().unwrap(), kind, timestamp, payer: [3; 32], payee };
        assert_eq!(p.filled(&PROGRAM, &PROGRAM, &o.encode()), Ok(kind == FILLED));
        escrow::settle(&p.terms().unwrap(), &PROGRAM, &GENESIS, &[0xad; 32], &o)
    };
    let of = [
        ("maker", hex(&filled.maker)),
        ("wei", hex(&filled.wei.to_be_bytes())),
        ("payee", hex(&PAYEE)),
        ("fund", hex(&filled.fund_call().unwrap())),
        ("settle", hex(&settle(&filled, FILLED, filled.expiry, PAYEE))),
        ("fundLate", hex(&late.fund_call().unwrap())),
        ("settleLate", hex(&settle(&late, EXPIRED, late.expiry + 1, [0; 20]))),
        ("user", hex(&[0xb0; 20])),
        ("recipient", hex(&RECIPIENT)),
        ("payload", hex(PAYLOAD)),
        ("force", hex(&force_call(ForcedKind::Trade, &RECIPIENT, PAYLOAD).unwrap())),
    ];
    let lines: String = of.iter().map(|(k, v)| format!(" \"{k}\": \"0x{v}\",\n")).collect();
    let text = format!("{{\n{lines} \"now\": {NOW}\n}}\n");
    let at = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/evm_crosschain_calls.json");
    if std::env::var_os("EVM_CROSSCHAIN_WRITE").is_some() {
        std::fs::write(at, &text).unwrap();
    }
    assert_eq!(std::fs::read_to_string(at).unwrap(), text);
}

/// The inbox of the node after that entry moves a vault's cursor over it, and every part of what the node showed is needed.
#[test]
fn evm_crosschain_inbox_moves_the_cursor() {
    let v = include_str!("data/evm_crosschain_inbox.txt");
    let of = |name: &str| -> Vec<Vec<u8>> {
        let line = v.lines().find_map(|l| l.strip_prefix(name)?.strip_prefix(' ')).unwrap_or_else(|| panic!("no {name}"));
        line.split(' ').map(unhex).collect()
    };
    let one = |name: &str| of(name).remove(0);
    let word = |name: &str| -> [u8; 32] { one(name).try_into().unwrap() };
    let number = |name: &str| u64::from_be_bytes(one(name).try_into().unwrap());
    let (chain, hash, time) = (number("chain"), word("hash"), number("time"));
    let opening = InboxOpening { header: one("header"), account: of("account"), len: of("len"), chain: of("last"), left: None };
    let rule = CrossL1ForcedInboxVerifier::new(chain, one("inbox").try_into().unwrap(), 600, 900).unwrap();
    let mut blocks = Blocks::default();
    blocks.follow(&hash, std::slice::from_ref(&opening.header)).unwrap();
    let seen = Seen { evm: [(chain, blocks)].into(), ..Seen::default() };

    // The entry that was sent, and the chain that the contract answered for it.
    let e = ForcedEntry::of(ForcedKind::Trade, RECIPIENT, PAYLOAD, time);
    let go = |now: u64, entries: &[ForcedEntry], o: &InboxOpening| rule.advance(&seen, &hash, now, &Cursor::default(), entries, o);
    let to = go(time + 600, std::slice::from_ref(&e), &opening).unwrap();
    assert_eq!(to, Cursor { taken: 1, chain: word("head") });

    // The block is one lag old and no older; the entry is taken, whole.
    assert!(go(time + 601, std::slice::from_ref(&e), &opening).unwrap_err().contains("lag"));
    assert!(go(time, &[], &opening).is_err());
    for other in [
        ForcedEntry { kind: ForcedKind::PocketExit, ..e.clone() },
        ForcedEntry { recipient: [0xb2; 20], ..e.clone() },
        ForcedEntry { digest: [1; 32], ..e.clone() },
        ForcedEntry { time: time + 1, ..e.clone() },
    ] {
        assert!(go(time, &[other], &opening).unwrap_err().contains("other entries"));
    }
    let changes: [fn(&mut InboxOpening) -> &mut Vec<u8>; 4] = [|o| &mut o.header, |o| &mut o.account[0], |o| &mut o.len[0], |o| &mut o.chain[0]];
    for part in changes {
        let mut o = opening.clone();
        *part(&mut o).last_mut().unwrap() ^= 1;
        assert!(go(time, std::slice::from_ref(&e), &o).is_err());
    }
}

/// The certificate verifier's compiled bytes, under Jaune, on a certificate of Solana's mainnet: it marks the footer's bank hash, and one change in
/// each part of the call makes it revert. `alpenglow-cert` is an executable of `dreggference/lean`.
#[test]
#[ignore = "needs ALPENGLOW_CERT, the executable alpenglow-cert of dreggference/lean"]
fn a_mainnet_certificate_marks_its_bank_on_the_evm() {
    let exe = std::env::var_os("ALPENGLOW_CERT").expect("ALPENGLOW_CERT: the executable alpenglow-cert of dreggference/lean");
    let run = std::process::Command::new(exe).arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../../..")).output().unwrap();
    let said = String::from_utf8_lossy(&run.stdout);
    println!("{said}{}", String::from_utf8_lossy(&run.stderr));
    assert!(run.status.success() && said.trim_end().ends_with("all checks passed"));
}
