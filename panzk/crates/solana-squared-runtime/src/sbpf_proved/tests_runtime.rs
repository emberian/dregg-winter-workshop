// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::config::{L1ExecutionKind, ProgramEntry, chain_of};
use dsig_binfield::BinZkProfile;
use ed25519_dalek::{Signer, SigningKey};
use panzk_zkvm::{
    solana_slot::{account_proof::AccountInfoSnapshot as Image, partial_zk::SPL_TOKEN_PROGRAM_ID as SPL},
    solana_squared::{
        evidence::{Aside, Chain, Instruction, message},
        step::claims::solana_transaction,
    },
};

const PROGRAM: [u8; 32] = [0xc0; 32];
const COUNTER: [u8; 32] = [0xc1; 32];
const MINT: [u8; 32] = [0x11; 32];
const SRC: [u8; 32] = [0x55; 32];
const DST: [u8; 32] = [0x66; 32];

fn programs() -> [ProgramEntry; 2] {
    let code = std::fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so"
    ))
    .expect("emit panzk/crossing-counter-sbf");
    let token = include_bytes!("../../../../../solana-lift/programs/spl_token.so");
    [
        ProgramEntry {
            address_hex: hex::encode(PROGRAM),
            elf_hex: hex::encode(code),
        },
        ProgramEntry {
            address_hex: hex::encode(SPL),
            elf_hex: hex::encode(token),
        },
    ]
}

fn chain() -> Chain {
    let programs = programs();
    assert_eq!(load_image(&programs[0].elf().unwrap()).unwrap().1.0, 3);
    assert_eq!(load_image(&programs[1].elf().unwrap()).unwrap().1.0, 0);
    let mode = L1ExecutionKind::single("small", [9; 32]);
    let create = |mode: &_, programs: &[ProgramEntry]| chain_of([0x42; 50], mode, BinZkProfile::Everyday80, programs);
    assert_eq!(
        create(&mode, &programs).unwrap_err(),
        "deployed programs require a pinned execution tree"
    );
    let keys_digest = crate::core::tree_keys().unwrap().digest();
    let pinned_wrong_tree = L1ExecutionKind::L1ZkProof {
        room: "open".into(),
        root: Some(hex::encode([9; 32])),
        tree: Some(hex::encode([1; 32])),
            closing: None,
    };
    assert_eq!(
        create(&pinned_wrong_tree, &programs).unwrap_err(),
        "the proof vault needs its registered sBPF evidence key"
    );
    let mut tree_bytes = [0u8; 32];
    for (dst, w) in tree_bytes.chunks_exact_mut(8).zip(keys_digest) {
        dst.copy_from_slice(&w.to_le_bytes());
    }
    let pinned_without_root = L1ExecutionKind::L1ZkProof {
        room: "open".into(),
        root: None,
        tree: Some(hex::encode(tree_bytes)),
            closing: None,
    };
    assert_eq!(
        create(&pinned_without_root, &programs).unwrap_err(),
        "the proof vault needs its registered sBPF evidence key"
    );
    let pinned_with_slot6 = L1ExecutionKind::L1ZkProof {
        room: "open".into(),
        root: Some(hex::encode([9; 32])),
        tree: Some(hex::encode(tree_bytes)),
            closing: None,
    };
    assert!(create(&pinned_with_slot6, &programs).unwrap().is_some());
    let load_chain = |programs: &[ProgramEntry]| {
        crate::config::deployed_chain([0x42; 50], BinZkProfile::Everyday80, programs)
            .unwrap()
            .unwrap()
    };
    let chain = load_chain(&programs);
    let mut wrong = programs.clone();
    wrong[0].elf_hex = programs[1].elf_hex.clone();
    assert_ne!(chain.digest(), load_chain(&wrong).digest());
    chain
}

fn image(pubkey: [u8; 32], owner: [u8; 32], data: Vec<u8>) -> Image {
    Image {
        pubkey,
        owner,
        lamports: 5_000_000,
        executable: false,
        data,
    }
}

#[test]
fn counter_then_checked_transfer_and_tip_on_the_same_chain() {
    let chain = chain();
    let key = SigningKey::from_bytes(&[0x61; 32]);
    let holder = key.verifying_key().to_bytes();
    // A system wallet that did not cross must have a signer address.
    let recipient = SigningKey::from_bytes(&[0x88; 32]).verifying_key().to_bytes();
    let counted = |n: u64| [&holder[..], &n.to_le_bytes()].concat();
    let count = Instruction {
        program: PROGRAM,
        accounts: vec![(COUNTER, false, true), (holder, true, false)],
        data: vec![7],
    };
    let aside = Aside {
        marks: [(COUNTER, 1)].into(),
        ..Default::default()
    };
    let run = |n, instructions: &[Instruction], before: Vec<Image>| {
        let msg = message(&chain, n, &holder, instructions);
        let sig = key.sign(&msg).to_bytes();
        use panzk_zkvm::solana_squared::{
            SvmStatement,
            evidence::{Proof, step_account_of, tx_digest},
            solana_key,
        };
        let (tx, proof, after) = solana_transaction(&chain, msg, vec![sig], before, &aside, vec![], [n as u8; 32]).unwrap();
        let Proof::Solana(p) = proof else { panic!("missing program proof") };
        assert_eq!(p.runs.len(), instructions.len());
        let st = SvmStatement {
            tx: tx_digest(&p.message),
            slot: 0,
            fee: tx.fee,
            before: after
                .iter()
                .map(|a| {
                    let image = p.before.iter().find(|x| x.pubkey == a.pubkey).unwrap();
                    (solana_key(&a.pubkey), Some(step_account_of(image, &aside.marks).unwrap()))
                })
                .collect(),
            after: after
                .iter()
                .map(|a| (solana_key(&a.pubkey), step_account_of(a, &aside.marks).unwrap()))
                .collect(),
            calls: vec![],
            exits: vec![],
        };
        p.verify_as(&chain, &st, &step_account_of, false).unwrap();
        after
    };
    let mut after = run(
        1,
        &[count],
        vec![image(holder, [0; 32], vec![]), image(COUNTER, PROGRAM, counted(3))],
    );
    let read = |accounts: &[Image], k| accounts.iter().find(|x| x.pubkey == k).unwrap().clone();
    assert_eq!(read(&after, COUNTER).data, counted(10));
    let token = |k, amount: u64| {
        let mut data = vec![0; 165];
        data[..32].copy_from_slice(&MINT);
        data[32..64].copy_from_slice(&holder);
        data[64..72].copy_from_slice(&amount.to_le_bytes());
        data[108] = 1;
        image(k, SPL, data)
    };
    let mut mint = vec![0; 82];
    mint[36..44].copy_from_slice(&1000u64.to_le_bytes());
    mint[44..46].copy_from_slice(&[6, 1]);
    after.extend([
        token(SRC, 1000),
        token(DST, 0),
        image(MINT, SPL, mint),
        image(recipient, [0; 32], vec![]),
    ]);
    let transfer = Instruction {
        program: SPL,
        accounts: vec![(SRC, false, true), (MINT, false, false), (DST, false, true), (holder, true, false)],
        data: [&[12][..], &42u64.to_le_bytes(), &[6]].concat(),
    };
    let tip = Instruction {
        program: PROGRAM,
        accounts: vec![
            (COUNTER, false, true),
            (holder, true, true),
            (recipient, false, true),
            ([0; 32], false, false),
        ],
        data: vec![3, 60],
    };
    let result = run(2, &[transfer, tip], after);
    assert_eq!(read(&result, recipient).lamports, 5_000_060);
    assert_eq!(read(&result, SRC).data, token(SRC, 958).data);
    assert_eq!(read(&result, DST).data, token(DST, 42).data);
    assert_eq!(read(&result, COUNTER).data, counted(10));
}

#[test]
fn ordered_counter_proof_binds_post_image_payer_and_compute() {
    use dsig_solana_wire::{bridge_vault as vault, claim_run::dg, crossing::marked, keccak::HostKeccak256};
    use panzk_zkvm::solana_squared::{
        evidence::{Proof, StepChain, step_account_of},
        step::{
            Batch, Ledger,
            claims::{Claim, EvItem, check_posted, solana_transaction},
        },
    };
    let chain = chain();
    let of = StepChain {
        id: chain.id,
        profile: chain.profile,
        solana: Some(chain.digest()),
        floors: None,
    };
    let mut b = Batch::new(of.instance(), &Ledger::default());
    let key = SigningKey::from_bytes(&[0x61; 32]);
    let payer = key.verifying_key().to_bytes();
    let counter = |n: u64| image(COUNTER, PROGRAM, [&payer[..], &n.to_le_bytes()].concat());
    let original = counter(3);
    b.deposit(dg(&payer), 5_000_000).unwrap();
    b.arrive(dg(&COUNTER), original.lamports, dg(&payer), marked(1, &PROGRAM, &original.data))
        .unwrap();
    let before = vec![image(payer, [0; 32], vec![]), original];
    let aside = Aside {
        marks: [(COUNTER, 1)].into(),
        ..Default::default()
    };
    let ix = Instruction {
        program: PROGRAM,
        accounts: vec![(COUNTER, false, true), (payer, true, false)],
        data: vec![7],
    };
    let msg = message(&chain, 3, &payer, &[ix]);
    let mut record = vault::InboxRecordV3 {
        seq: 2,
        posted_slot: 4,
        mint: [0; 32],
        amount: 0,
        refund_to: payer,
        l2_recipient: payer,
        decimals: 0,
        kind: vault::INBOX_KIND_FORCED_PUBLIC_TX,
        payload_hash: vault::inbox_payload_hash_v3(&HostKeccak256, &msg),
        chain: [0; 32],
    };
    let (mut tx, proof, after) = solana_transaction(&chain, msg, vec![], before, &aside, vec![], [49; 32]).unwrap();
    assert!(after.contains(&counter(10)));
    tx.salt = dg(&record.payload_hash);
    b.call(dg(&payer), 0, dg(&payer), &tx).unwrap();
    let [claim] = b.claims() else {
        panic!("expected exactly one executed claim")
    };
    let Proof::Solana(mut p) = proof else {
        panic!("missing program proof")
    };
    check_posted(&chain, &record, claim, &p).unwrap();
    let mut other = claim.clone();
    let Claim::Evidence { items, .. } = &mut other else {
        panic!("not execution evidence")
    };
    assert!(matches!(items.first(), Some(EvItem::Posted)));
    for item in items {
        if let EvItem::Write { key, new, .. } = item {
            if *key == dg(&COUNTER) {
                *new = step_account_of(&counter(11), &aside.marks).unwrap();
            }
        }
    }
    assert_ne!(&other, claim);
    assert!(check_posted(&chain, &record, &other, &p).is_err());
    record.l2_recipient[0] ^= 1;
    assert!(check_posted(&chain, &record, claim, &p).is_err());
    record.l2_recipient[0] ^= 1;
    let run = &mut p.runs.get_mut(&0).unwrap().proof;
    run.public_io.cu_used ^= 1;
    assert!(check_posted(&chain, &record, claim, &p).is_err());
    p.runs.get_mut(&0).unwrap().proof.public_io.cu_used ^= 1;
    p.runs.get_mut(&0).unwrap().proof.public_io.prog_digest[0] ^= 1;
    assert!(check_posted(&chain, &record, claim, &p).is_err());
}
