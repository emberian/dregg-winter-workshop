// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::book::{DeskState, Draft, Env, PoolEnv, PublicPart, assemble};
use crate::cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
use crate::config::load_ed25519_signing_key;
use crate::da::{self, Request, recovery::reconstruct_escape_from_zoda_stripes};
use crate::wire::MempoolAction;
use crate::{note_history, vault_program};
use dsig_realcrypto::mlkem_diversified::Wallet;
use ed25519_dalek::Signer as _;
use panzk_zkvm::solana_squared::{
    Account,
    batch::{publish, stripes},
    evidence::VkDesc,
    note_box::note_box_vk,
    operator::Certificate,
    step::{Ledger, claims::vk_of},
};
use std::io::{Read, Write};

/// A seat after the sequencer, the full archive and other rows have disappeared.
fn seat(replies: Vec<Vec<u8>>) -> String {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    std::thread::spawn(move || {
        for stream in listener.incoming().take(replies.len()) {
            let mut s = stream.unwrap();
            let mut request = [0u8; 1024];
            let n = s.read(&mut request).unwrap();
            let seq: usize = std::str::from_utf8(&request[..n])
                .unwrap()
                .strip_prefix("GET /da/zoda/")
                .unwrap()
                .split('/')
                .next()
                .unwrap()
                .parse()
                .unwrap();
            let b = &replies[seq];
            write!(s, "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", b.len()).unwrap();
            let _ = s.write_all(b);
        }
    });
    url
}

/// As in the account wind-out test, supply only the batch verifier's receipt.
/// The note proof, escape receipt and transfer all execute on the bank.
#[test]
#[ignore = "requires the emitted vault, escape and slab verifier programs"]
fn frozen_note_from_surviving_zoda_stripes() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        pool: true,
        custody: true,
        max_rounds: 1,
        max_seqs: 4,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let mut m = made.manifest;
    // A signed shield is admitted only when the founding key selects
    // L1-verifiable legs. Pin that key in the genesis used by both sides.
    m.genesis_pool.as_mut().unwrap().shown_to_l1 = true;
    let pool = PoolEnv::of(&m).unwrap().unwrap();
    let mut accounts: Vec<_> = m.genesis_ledger().unwrap().accounts().map(|(k, a)| (*k, a.clone())).collect();
    let Account::Vk(notes) = &mut accounts.iter_mut().find(|(k, _)| *k == pool.notes).unwrap().1 else {
        panic!("notes account")
    };
    notes.vk = wide(&vk_of(&VkDesc::Shielded(pool.shielded)));
    m.genesis_ledger_hex = hex::encode(Ledger::genesis(accounts, &[note_box_vk()]).unwrap().to_snapshot_bytes());
    let pins = escape_pins(&m).unwrap();
    let p = m.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit, p.escape_verifier) = ([1; 32], pins.circuit_id(), Some([0x5e; 32]));
    let p = p.clone();
    let l = bootstrap_l1_with_verifier(&m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
    let (sk, view, amount, to) = ([31; 32], [41; 32], pool.pays[0], [51; 32]);
    assert!(amount > 0);
    let wallet = Wallet::from_seed(&view, &dreggference_wire::pool5::pool5_pk_prf(&sk));
    let addr = wallet.address(&wallet.index(&[1; 8]));
    let payment = MempoolAction::ShieldedFaucet {
        payment_address_hex: hex::encode(addr.0),
    };
    let mut replies = vec![vec![]; 4];
    {
        let mut env = Env::new(&m, None, &made.keys_dir).unwrap();
        env.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        let mut state = DeskState::genesis(&env, &m).unwrap();
        let keys: Vec<_> = (0..4)
            .map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap())
            .collect();
        for seq in 0..2 {
            let before = l.observe_vault().unwrap();
            let deposits = before
                .pending_deposits
                .iter()
                .map(|d| hex::encode(d.to_entry().unwrap().to_bytes()))
                .collect();
            let items = if seq == 0 {
                vec![]
            } else {
                let draft = Draft::new(&mut env, &state, &[]).unwrap();
                vec![draft.item(&env, payment.clone(), Some(hex::encode([3; 32]))).unwrap()]
            };
            let public = PublicPart {
                slot: seq + 1,
                inbox: before.inbox,
                deposits,
                prices: [1, 1, 1000],
                tables: env.tables_in(&items),
                items,
                ..Default::default()
            };
            let a = assemble(&mut env, &state, &public, &[], false).unwrap();
            assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
            let h = a.header;
            let coded = publish(&a.data).unwrap().1;
            let (k, n) = (coded.plan().rows(), coded.plan().encoded_rows());
            let mut cert = Certificate {
                members: m.member_pubkeys().unwrap(),
                stakes: m.stakes(),
                signatures: vec![],
            };
            let msg = cert_message(&h.digest(&HostKeccak256));
            let disks: Vec<_> = (0..4).map(|_| tempfile::tempdir().unwrap()).collect();
            for (i, key) in keys.iter().enumerate() {
                da::keep(disks[i].path(), &h, &[], &coded, &[1; 4], i).unwrap();
                assert!(da::kept(disks[i].path(), &h, &[1; 4], i));
                cert.signatures.push((i as u32, key.sign(&msg).to_bytes()));
            }
            let head = crate::core::Headed {
                walk: &[],
                header: &h,
                cert: &cert,
                availability: &a.availability,
            }
            .package()
            .unwrap();
            let cert_bytes = &head[1..head.len() - 51 - a.availability.sample.to_bytes().len()];
            let mut survivors = 0;
            let mut gathered = vec![];
            for (i, d) in disks.iter().enumerate() {
                std::fs::write(d.path().join(format!("{seq}.zcert")), cert_bytes).unwrap();
                let all = da::serve(d.path(), seq, Request::All, &[]).unwrap();
                let start = 5 + cert_bytes.len();
                let (prefix, rows) = stripes::records(&all[start..]).unwrap();
                let mut b = all[..start + prefix.len()].to_vec();
                for row in rows {
                    let index = u32::from_le_bytes(*row.first_chunk().unwrap()) as usize;
                    if index % 3 == 0 {
                        b.extend(row);
                        survivors += 1;
                    }
                }
                if i == 0 {
                    b[start + prefix.len() + 4] ^= 1;
                }
                gathered.push(b[start..].to_vec());
                replies[i].push(b);
            }
            assert_eq!(n - survivors, 2 * n / 3);
            assert!(survivors > k);
            let few = stripes::pack(&coded, 1..k).unwrap();
            assert_eq!(
                stripes::reconstruct_escape_from_zoda_stripes(&h.zoda, [&few[..]]),
                Err(stripes::RecoveryError::InsufficientStripes { have: k - 1, need: k })
            );
            assert_eq!(
                stripes::reconstruct_escape_from_zoda_stripes(&h.zoda, gathered.iter().map(Vec::as_slice)).unwrap(),
                a.data
            );
            let frame = a.root_public_frame(&l, None).unwrap();
            let at = [0x81 + seq as u8; 32];
            let payer = l.payer().unwrap().pubkey().to_bytes();
            l.rpc
                .put(
                    &at,
                    &p.decider,
                    frame.statement.to_verified_receipt(&p.batch_circuit, &[1; 32], &[2; 32], &payer).to_vec(),
                )
                .unwrap();
            l.settle_receipt(at, &frame).unwrap();
            state = a.after;
        }
    }
    let record = l.head().unwrap().total;
    l.enqueue(clean::Kind::Deposit, [0xa1; 32], 900_000, None, &[], None).unwrap();
    l.warp_slots(m.wind_slots + 1).unwrap();
    l.reclaim(record, None).unwrap();
    let vault = l.observe_vault().unwrap();
    assert!(vault.frozen);
    let peers: Vec<_> = replies.into_iter().map(seat).collect();
    let recovered = reconstruct_escape_from_zoda_stripes(&m, &vault, &peers).unwrap();
    let (hist, s) = recovered.shielded(&pool, pins.instance).unwrap();
    let mine = hist.unspent(&note_history::Keys::new(sk, &view), &s, pool.shielded.asset);
    assert_eq!(mine.len(), 1);
    let opening = recovered.ledger.escape(&pool.notes, 0).unwrap();
    let item = s.escape_note(&mine[0], &to, pins.tier, [7; 32]).unwrap();
    let before = (l.head().unwrap().reserve, l.balance(&to).unwrap());
    l.pay_frozen_item(&pins, &s, &opening[1..], item.clone()).unwrap();
    assert!(l.pay_frozen_item(&pins, &s, &opening[1..], item).is_err());
    assert_eq!(
        (l.head().unwrap().reserve, l.balance(&to).unwrap()),
        (before.0 - amount, before.1 + amount)
    );
}
