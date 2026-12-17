use dreggference_p3::{
    EvmNote, Input, Witness, prove_exit, prove_transfer, verify_exit, verify_transfer,
};
use dreggference_wire::{
    pool5::{pool5_nullifier, pool5_owner_root, pool5_pk_prf},
    pool5_joinsplit_evm::{evm_paths_at, evm_pool_scope},
};
use dsig_field::keccak::keccak256;

fn owner(key: u8) -> [u8; 32] {
    pool5_owner_root(&pool5_pk_prf(&[key; 32]), &[0; 32])
}

fn note(key: u8, amount: u128, salt: u8) -> EvmNote {
    EvmNote::standard([0; 32], amount, owner(key), [salt; 24])
}

fn inputs(
    leaves: &[[u8; 32]],
    key: u8,
    positions: [u32; 2],
    notes: [EvmNote; 2],
) -> ([u8; 32], [Input; 2]) {
    let (root, paths) = evm_paths_at(leaves, &positions).unwrap();
    (
        root,
        std::array::from_fn(|i| Input {
            is_dummy: notes[i].amount == 0,
            sk_spend: [key; 32],
            guardian_policy_root: [0; 32],
            note: notes[i],
            leaf_idx: positions[i].into(),
            path: paths[i].clone(),
        }),
    )
}

#[test]
fn transfer_then_recipient_exit() {
    // Synthetic credentials, independent deterministic test seeds for the two proofs.
    let scope = evm_pool_scope(31337, &[13; 20], &[8; 32]);
    let deposits = [note(1, 603, 1), note(1, 400, 2)];
    let mut leaves = deposits.map(|n| n.commitment()).to_vec();
    let (root, payer) = inputs(&leaves, 1, [0, 1], deposits);
    let received = note(2, 739, 3);
    let mut transfer = Witness {
        depth: 16,
        pool_scope: scope,
        pool_root: root,
        tx_asset: [0; 32],
        inputs: payer,
        outputs: [received, note(1, 264, 4), note(1, 0, 5)],
        pub_out: 0,
        recipient: [0; 20],
        memo_hash: keccak256(b"test delivery"),
    };
    transfer.outputs[1].amount += 1;
    assert!(prove_transfer(&transfer, &[77; 32]).is_err());
    transfer.outputs[1].amount -= 1;
    let (sent, payment) = prove_transfer(&transfer, &[123; 32]).unwrap();
    assert_eq!(&payment[..8], b"DWWP3S03");
    assert_eq!(
        dreggference_p3::transfer_key(),
        [
            169, 73, 204, 81, 252, 28, 14, 118, 204, 240, 104, 154, 255, 251, 55, 142, 41, 35, 92,
            7, 228, 155, 211, 254, 124, 128, 228, 209, 182, 2, 141, 69
        ]
    );
    let ranks = dreggference_p3::transfer_tape_ranks(&sent, &payment).unwrap();
    eprintln!("S03 fixed tape {ranks:?}");
    assert_eq!(ranks.wire_rank, 43 * 192);
    let mut trailing = payment.clone();
    trailing.push(0);
    assert!(verify_transfer(&sent, &trailing).is_err());
    assert!(verify_transfer(&sent, &payment[8..]).is_err());
    verify_transfer(&sent, &payment).unwrap();
    assert_eq!(sent.cm_out[0], received.commitment());
    let mut wrong = sent;
    wrong.cm_out.swap(0, 1);
    assert!(verify_transfer(&wrong, &payment).is_err());
    let mut altered = payment.clone();
    *altered.last_mut().unwrap() ^= 1;
    // The frontier is outside the algebraic rank screen. This packet
    // still passes that screen, but the public WHIR verifier refuses it.
    assert!(dreggference_p3::transfer_tape_ranks(&sent, &altered).is_ok());
    assert!(verify_transfer(&sent, &altered).is_err());

    leaves.extend(sent.cm_out);
    let (root, recipient) = inputs(&leaves, 2, [2, 0], [received, note(2, 0, 6)]);
    let exit = Witness {
        depth: 16,
        pool_scope: scope,
        pool_root: root,
        tx_asset: [0; 32],
        inputs: recipient,
        outputs: [EvmNote::standard([0; 32], 0, [0; 32], [0; 24]); 3],
        pub_out: 739,
        recipient: [77; 20],
        memo_hash: keccak256(&[]),
    };
    let (paid, proof) = prove_exit(&exit, [198; 32]).unwrap();

    verify_exit(&paid, &proof).unwrap();
    assert_eq!(
        paid.nf0,
        pool5_nullifier(&[2; 32], &sent.cm_out[0], 2, &scope)
    );
    assert_eq!(paid.pub_out, 739);
    let mut trailing = proof.clone();
    trailing.push(0);
    assert!(verify_exit(&paid, &trailing).is_err());
    let mut redirected = paid;
    redirected.recipient[0] ^= 1;
    assert!(verify_exit(&redirected, &proof).is_err());
    let mut damaged = proof.clone();
    *damaged.last_mut().unwrap() ^= 1;
    assert!(verify_exit(&paid, &damaged).is_err());
    let body = dreggference_p3::exit_evm_body(&paid, &proof).unwrap();
    assert_eq!(&body[..2600], &proof[..2600]);
    assert!(dreggference_p3::exit_evm_body(&redirected, &proof).is_err());
    eprintln!(
        "S03 {} bytes, ExitP {} native bytes, {} EVM body bytes",
        payment.len(),
        proof.len(),
        body.len()
    );
    // Exercise all eleven encoded fields, including the whole destination.
    for i in 0..352 {
        let mut t: [u8; 352] = sent.fields().concat().try_into().unwrap();
        let mut e: [u8; 352] = paid.fields().concat().try_into().unwrap();
        t[i] ^= 1;
        e[i] ^= 1;
        assert!(
            dreggference_p3::verify_transfer_bytes(&t, &payment).is_err(),
            "transfer offset {i}"
        );
        assert!(
            dreggference_p3::verify_exit_bytes(&e, &proof).is_err(),
            "exit offset {i}"
        );
    }
}
