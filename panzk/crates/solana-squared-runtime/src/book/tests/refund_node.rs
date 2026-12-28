// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer, member and certified-script replay of the same paid inbox prefix.

use super::*;
use crate::config::{KeygenRoom, ProgramEntry};
use crate::core::executions::checked_at;
use crate::l1::clean::{Kind, Record};
use panzk_zkvm::sbpf_zk_exec::{SbpfVersion, insn};
use panzk_zkvm::solana_squared::evidence::{Instruction, message};

#[allow(dead_code)]
#[path = "../../../../panzk-zkvm/tests/sbpf_evidence_book/maker.rs"]
mod maker;

#[test]
fn refund_node_only_a_completed_paid_exit_passes_the_queue() {
    let dir = tempfile::tempdir().unwrap();
    let v = SbpfVersion::V0;
    let program = |key: u8, code: &[u64]| ProgramEntry {
        address_hex: hex::encode([key; 32]), elf_hex: hex::encode(maker::v0_elf(code)),
    };
    let m = generate_cluster_configs(&KeygenOptions {
        custody: true, pool: false, relays: Some(0), tickets: 0, ticket_bits: 0, max_seqs: 8, max_rounds: 4,
        execution: KeygenRoom::Pinned(L1ExecutionKind::custody_span_of(&hex::encode([1; 32])).unwrap()),
        programs: vec![
            program(0x33, &[insn::ldxdw(v, 0, 1, 80), insn::add64_imm(0, -1_000_000), insn::exit()]),
            program(0x34, &[insn::mov64_imm(0, 7), insn::ldxdw(v, 1, 2, 0), insn::exit()]),
            program(0x35, &[insn::mov64_imm(0, 7), insn::stxdw(v, 1, 0, 80), insn::exit()]),
        ],
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap().manifest;
    let chain = m.programs_chain().unwrap();
    let mut t = Two::proof(&m, dir.path());
    let payer = SigningKey::from_bytes(&[13; 32]).verifying_key().to_bytes();
    let back = [42; 32];
    let call = |key, amount| Record {
        seq: 1, posted_slot: 1, mint: [0; 32], amount, refund: back, recipient: payer, kind: Kind::Public, decimals: 0,
        chain: [0; 32], payload: message(&chain, 9, &payer, &[Instruction {
            program: [key; 32], accounts: vec![(payer, true, true)], data: vec![7],
        }]),
    }.wire_in(true).to_entry().unwrap();
    let paid = call(0x33, 5007);
    assert!(Draft::new(&mut t.member, &t.state, std::slice::from_ref(&paid)).is_err(), "missing pre-credit wallet");
    t.batch(&[(payer, 1_000_000)], vec![], &[]);
    let before = t.state.clone();
    assert!(checked_at(&t.member, &before, &paid.brings, 5007).is_err());
    assert_eq!(checked_at(&t.member, &before, &paid.brings, 5000).unwrap()["fee"], 5000);
    for bad in [call(0x33, 0), call(0x34, 5007), call(0x35, 5007), call(0x36, 5007)] {
        assert!(Draft::new(&mut t.member, &before, &[bad]).is_err());
    }
    assert!(Draft::new(&mut t.member, &before, &[paid.clone(), paid.clone()]).is_err());
    assert!(Draft::new(&mut t.member, &before, &[call(0x33, 5000), paid.clone()]).is_err());
    let mut elsewhere = m.clone();
    elsewhere.l1_rpc_url = "https://remote.invalid".into();
    let mut outside = Env::new(&elsewhere, None, &dir.path().join("outside")).unwrap();
    assert!(Draft::new(&mut outside, &before, std::slice::from_ref(&paid)).is_err());

    let later = Entry { of: Deposit::value(1, solana_key(&payer)), brings: vec![] };
    let made = t.take(vec![paid, later], vec![], &[]);
    let public = made.settlement_public().unwrap();
    made.provable(&mut t.member, &public).unwrap();
    made.replays(&mut t.member, &before, &public, &[], NonZeroU64::MAX).unwrap();
    let mut expected = Batch::new(t.member.inst, &before.ledger);
    expected.tick();
    let crossing = expected.ledger().root();
    assert!(matches!(made.tape.claims.as_slice(), [Claim::Stuck { root, kind: CALL, lamports: 5007, .. }] if *root == crossing));
    assert_eq!(made.tape.exits, [Crossing::given_back(key_of(&back), 5007, 1)]);
    let mut end = expected.ledger().clone();
    end.inbox += 1;
    let mut tail = Batch::new(t.member.inst, &end);
    tail.deposit(key_of(&payer), 1).unwrap();
    assert_eq!(t.state.ledger.root(), tail.ledger().root());
    assert_eq!(t.state.ledger.inbox, 3);
}
