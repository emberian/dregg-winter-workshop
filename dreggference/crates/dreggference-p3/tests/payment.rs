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
    let transfer = Witness {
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
    let (sent, payment) = prove_transfer(&transfer, &[123; 32]).unwrap();
    assert_eq!(&payment[..8], b"DWWP3S03");
    assert_eq!(
        dreggference_p3::transfer_key(),
        [
            14, 57, 108, 1, 80, 247, 4, 78, 111, 122, 200, 245, 60, 238, 216, 199, 17, 236, 72, 56,
            113, 166, 112, 61, 57, 23, 229, 19, 239, 224, 126, 140
        ]
    );
    let ranks = dreggference_p3::transfer_tape_ranks(&sent, &payment).unwrap();
    eprintln!("S03 fixed tape {ranks:?}");
    assert_eq!(ranks.wire_rank, 43 * 192);
    verify_transfer(&sent, &payment).unwrap();
    assert_eq!(sent.cm_out[0], received.commitment());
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
    // Two independent proofs over one witness. The ABI, payout and both
    // burns must agree even though the two verifiers read different circuits.
    let (ordinary, general) = dreggference_p3::prove_s03(&exit, &[89; 32]).unwrap();
    assert_eq!(ordinary.fields(), paid.fields());
    let public = paid.fields().concat().try_into().unwrap();
    dreggference_p3::verify_s03(&public, &general).unwrap();
    assert_eq!(ordinary.vault_spend_digest(), paid.vault_spend_digest());
    let body = dreggference_p3::exit_evm_body(&paid, &proof).unwrap();
    assert_eq!(&body[..2600], &proof[..2600]);
    // The challenger messages that carry protocol labels, for the EVM
    // transcript kernel: every hash call of the opening up to 1,200 bytes.
    let trace = dreggference_p3::exit_transcript(&paid, &proof).unwrap();
    let mut rest = &trace[..];
    let mut call = 0;
    while !rest.is_empty() {
        let n = u32::from_le_bytes(rest[..4].try_into().unwrap()) as usize;
        let msg = &rest[4..4 + n];
        if n <= 1200 {
            let hex: String = msg.iter().map(|b| format!("{b:02x}")).collect();
            eprintln!("ExitP challenger call {call} ({n} bytes): {hex}");
        }
        rest = &rest[36 + n..];
        call += 1;
    }
    eprintln!(
        "S03 {} bytes, ExitP {} native bytes, {} EVM body bytes",
        payment.len(),
        proof.len(),
        body.len()
    );
}
