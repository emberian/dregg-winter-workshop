// SPDX-License-Identifier: AGPL-3.0-or-later
//! Run the emitted SSQBDEC1 program, including the actual query loop.
use dsig_lastproof::hash::digests;
use dsig_solana_wire::{
    field::Ext3 as E,
    ssqbdec1::{self, Circuit, Error, Frame, PROOF_PREFIX},
};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;

const ID: Address = Address::new_from_array([174; 32]);
const PROOF: Address = Address::new_from_array([175; 32]);
const STATE: Address = Address::new_from_array([176; 32]);
const BUDGET: Address = Address::from_str_const("ComputeBudget111111111111111111111111111111");

fn sha(b: &[u8]) -> [u8; 32] {
    let mut d = [0; 32];
    digests(b, b.len(), std::slice::from_mut(&mut d));
    d
}

// Four independent row constraints. Every public word has a nonzero
// coefficient. Use non-base-field values to exercise the tower operations.
fn sample(frame: &Frame) -> (Circuit, [E; 32]) {
    let mut m = [[E::ZERO; 256]; 4];
    let mut w = [E::ZERO; 32];
    for g in 0..4 {
        let mut a = E::ZERO;
        for i in 0..8 {
            let j = 8 * g + i;
            let c = E([1 + j as u64, 1, 0]);
            m[0][g + 4 * (2 * j + 1)] = c;
            a += c * E([
                u64::from_le_bytes(frame[8 * j..8 * j + 8].try_into().unwrap()),
                0,
                0,
            ]);
        }
        w[g] = E([41 + g as u64, 3, 5]);
        w[g + 4] = a * w[g] + E::ONE;
        m[1][g + 8 * g] = E::ONE;
        m[2][g + 8 * (g + 4)] = E::ONE;
        m[3][g] = E::ONE;
    }
    (Circuit(m), w)
}

fn send(svm: &mut LiteSVM, payer: &Keypair, call: u8) -> Result<u64, String> {
    let mut accounts = vec![
        AccountMeta::new_readonly(PROOF, false),
        AccountMeta::new(STATE, false),
    ];
    if call == 1 {
        accounts.push(AccountMeta::new_readonly(payer.pubkey(), true));
    }
    if call == 2 {
        accounts = vec![
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new(STATE, false),
            AccountMeta::new(payer.pubkey(), true),
        ];
    }
    let ixs = [
        Instruction {
            program_id: BUDGET,
            accounts: vec![],
            data: [&[2u8][..], &1_400_000u32.to_le_bytes()].concat(),
        },
        Instruction {
            program_id: ID,
            accounts,
            data: vec![call],
        },
    ];
    svm.expire_blockhash();
    let tx = Transaction::new_signed_with_payer(
        &ixs,
        Some(&payer.pubkey()),
        &[payer],
        svm.latest_blockhash(),
    );
    svm.send_transaction(tx)
        .map(|m| m.compute_units_consumed)
        .map_err(|e| format!("{:?} {:?}", e.err, e.meta.logs))
}

#[test]
fn ssqbdec1_four_cranks() {
    let frame = std::array::from_fn(|i| (i * 17 + 33) as u8);
    let (c, w) = sample(&frame);
    let key = c.key_id(sha);
    assert_eq!(c.prove(sha, [0; 32], &frame, &w), Err(Error::Key));
    assert_eq!(
        c.prove(sha, key, &frame, &[E::ZERO; 32]),
        Err(Error::Gate(0))
    );
    let started = std::time::Instant::now();
    let payload = c.prove(sha, key, &frame, &w).unwrap();
    eprintln!(
        "SSQBDEC1 proof {} bytes in {:?}",
        payload.len(),
        started.elapsed()
    );
    let openings = ssqbdec1::verify(sha, key, &frame, &payload).unwrap();
    assert_eq!(openings.witness_root, ssqbdec1::witness_root(sha, &w));
    assert_eq!(openings.structure_root, c.registration(sha)[80..]);
    assert_eq!(
        ssqbdec1::verify(sha, [0; 32], &frame, &payload),
        Err(Error::Key)
    );
    // Check the Merkle paths and links at all ten stage offsets. Recompute
    // the enclosing batch digest to isolate the trajectory checks.
    for off in [0, 304, 576, 816, 1024, 1200, 1680, 2096, 2448, 2736] {
        let mut changed = payload.clone();
        changed[ssqbdec1::HEADER + off] ^= 1;
        let digest = sha(&changed[ssqbdec1::HEADER..ssqbdec1::HEADER + 97680]);
        changed[1304..1336].copy_from_slice(&digest);
        assert_eq!(
            ssqbdec1::verify(sha, key, &frame, &changed),
            Err(Error::Opening)
        );
    }
    let mut svm = LiteSVM::new();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    svm.add_program_from_file(
        ID,
        concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/decider.so"),
    )
    .unwrap();
    let acct = |data, owner| Account {
        data,
        owner,
        lamports: 4_000_000_000,
        ..Account::default()
    };
    svm.set_account(STATE, acct(vec![0; 448], ID)).unwrap();
    let upload = |svm: &mut LiteSVM, bytes: &[u8]| {
        svm.set_account(
            PROOF,
            acct([&[0; PROOF_PREFIX][..], bytes].concat(), Address::default()),
        )
        .unwrap()
    };
    let mut changed = payload.clone();
    changed[64] ^= 1;
    upload(&mut svm, &changed);
    assert!(send(&mut svm, &payer, 1).is_err());
    upload(&mut svm, &payload);
    let mut cus = vec![];
    for (i, status) in [3u64, 4, 5, 2].into_iter().enumerate() {
        if i == 3 {
            changed.clone_from(&payload);
            *changed.last_mut().unwrap() ^= 1;
            upload(&mut svm, &changed);
            assert!(send(&mut svm, &payer, 3).is_err());
            upload(&mut svm, &payload);
        }
        let cu = send(&mut svm, &payer, if i == 0 { 1 } else { 3 }).unwrap();
        cus.push(cu);
        let s = svm.get_account(&STATE).unwrap().data;
        assert_eq!(s.len(), 448);
        assert_eq!(s[..8], status.to_le_bytes());
        assert_eq!(s[8..40], key);
        assert_eq!(s[40..72], PROOF.to_bytes());
        assert_eq!(s[72..104], sha(&payload[..ssqbdec1::HEADER]));
        assert_eq!(s[104..136], payer.pubkey().to_bytes());
        assert_eq!(s[136..392], frame);
        assert_eq!(s[392..] == [0; 56], status == 2);
    }
    assert_eq!(cus.len(), ssqbdec1::CRANKS);
    eprintln!(
        "SSQBDEC1 crank CU {cus:?}, total {}",
        cus.iter().sum::<u64>()
    );
    assert!(send(&mut svm, &payer, 3).is_err());
    send(&mut svm, &payer, 2).unwrap();
    assert!(svm.get_account(&STATE).is_none_or(|a| a.lamports == 0));
}
