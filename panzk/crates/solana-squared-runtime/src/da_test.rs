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
    traced_seat(replies).0
}

fn traced_seat(replies: Vec<Vec<u8>>) -> (String, std::thread::JoinHandle<Vec<usize>>) {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let served = std::thread::spawn(move || {
        let mut served = vec![];
        for stream in listener.incoming().take(replies.len()) {
            let mut s = stream.unwrap();
            let mut request = [0u8; 1024];
            let n = s.read(&mut request).unwrap();
            if n == 0 {
                break;
            }
            let seq: usize = std::str::from_utf8(&request[..n])
                .unwrap()
                .strip_prefix("GET /da/zoda/")
                .unwrap()
                .split('/')
                .next()
                .unwrap()
                .parse()
                .unwrap();
            served.push(seq);
            let b = &replies[seq];
            write!(s, "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", b.len()).unwrap();
            let _ = s.write_all(b);
        }
        served
    });
    (url, served)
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
                .map(|d| d.to_entry().unwrap().to_bytes().into())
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

fn span_network(dir: &Path, circuit: Address) -> crate::cli::GeneratedCluster {
    generate_cluster_configs(&KeygenOptions {
        drawn: Some([0x65; 32]),
        pool: false,
        custody: true,
        batch_circuit: Some(circuit),
        max_rounds: 1,
        max_seqs: 128,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        slot_len: 1,
        // Only a custody room names the Solana chain that the span proof opens.
        execution: L1ExecutionKind::in_room(format!("custody:{}", hex::encode(circuit))),
        ..KeygenOptions::new(dir.join("net"))
    }).unwrap()
}

/// A cold client shares only the bank with the fixture. Its only key is
/// a new fee payer, unrelated to the holder, operator or committee.
fn fee_payer(m: &NetworkManifest, l: &InMemoryLiteSvmL1) -> InMemoryLiteSvmL1 {
    let payer = Keypair::new_from_array([12; 32]);
    l.airdrop(&payer.pubkey().to_bytes(), 1_000_000_000).unwrap();
    VaultClient::new(l.rpc.clone(), m, Some(payer.into()), None).unwrap()
}

/// A single surviving seat's real /da/zoda response.
fn certified_reply(m: &NetworkManifest, dir: &Path, h: &Header, coded: &dsig_binfield::zoda::ZodaProverState) -> Vec<u8> {
    reply_signed(m, dir, h, h, coded)
}

/// The same with the signatures of the header `signed` beside `h`.
fn reply_signed(m: &NetworkManifest, dir: &Path, h: &Header, signed: &Header, coded: &dsig_binfield::zoda::ZodaProverState) -> Vec<u8> {
    let msg = cert_message(&signed.digest(&HostKeccak256));
    let cert = Certificate {
        members: m.member_pubkeys().unwrap(),
        stakes: m.stakes(),
        signatures: (0..4).map(|i| {
            let k = load_ed25519_signing_key(dir.join(format!("committee-{i}.ed25519.key"))).unwrap();
            (i, k.sign(&msg).to_bytes())
        }).collect(),
    };
    let mut bytes = h.to_bytes().to_vec();
    crate::core::packed(&mut bytes, &cert);
    let disk = tempfile::tempdir().unwrap();
    da::keep(disk.path(), h, &[], coded, &[1; 4], 0).unwrap();
    std::fs::write(disk.path().join(format!("{}.zcert", h.seq)), bytes).unwrap();
    da::serve(disk.path(), h.seq, Request::All, &[]).unwrap()
}

fn read_prefix(m: &NetworkManifest, v: &L1VaultSnapshot, rows: &[Vec<u8>], requests: usize) -> Result<da::recovery::Recovered, String> {
    let (url, served) = traced_seat(rows.to_vec());
    let result = reconstruct_escape_from_zoda_stripes(m, v, std::slice::from_ref(&url));
    // An empty connection releases the listener if the reader left a suffix.
    drop(std::net::TcpStream::connect(url.strip_prefix("http://").unwrap()));
    assert_eq!(served.join().unwrap(), (0..requests).collect::<Vec<_>>(), "error: {:?}", result.as_ref().err());
    result
}

/// Read-only projections onto the same certified stream. The header at 9
/// repeats the root at 8. Projections exercise the reader independent of
/// the driver's supported proof sizes. No payments use a projected state.
#[test]
fn frozen_span_reader_stops_at_the_certified_state() {
    use panzk_zkvm::solana_squared::step::{Batch, settle::header_of};
    let (m, v, rows, roots, unsigned) = {
        let dir = tempfile::tempdir().unwrap();
        let made = span_network(dir.path(), [1; 32]);
        let m = made.manifest;
        let l = bootstrap_l1_with_verifier(&m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
        let inst = m.step_chain().unwrap().instance();
        let mut ledger = m.genesis_ledger().unwrap();
        let mut roots = vec![ledger.commitment().to_vec()];
        let mut rows = vec![];
        let mut trail = [0; 32];
        let mut unsigned = vec![];
        for seq in 0..65 {
            let mut batch = Batch::new(inst, &ledger);
            if seq != 9 {
                batch.tick();
            }
            let (zoda, coded) = publish(&batch.published()).unwrap();
            let at = Place { instance: l.vault_address, epoch: 0, seq, inbox_chain: [0; 32], tip: Tip::GENESIS, trail };
            let h = header_of(&at, 0, &ledger.commitment(), &batch.ledger().commitment(), &[], &[], zoda).unwrap();
            rows.push(certified_reply(&m, &made.keys_dir, &h, &coded));
            if seq == 4 {
                // Every signature is good, and of another header.
                unsigned = reply_signed(&m, &made.keys_dir, &h, &Header { exits_total: h.exits_total + 1, ..h }, &coded);
            }
            trail = h.leaves(&HostKeccak256);
            ledger = batch.ledger().clone();
            roots.push(h.post_state.to_vec());
        }
        assert_eq!(roots[9], roots[10]);
        assert_ne!(roots[2], roots[9]);
        let mut raw = vault::VaultV3::from_bytes(&l.vault_data().unwrap()).unwrap();
        raw.state_root.copy_from_slice(&roots[9][..32]);
        raw.batch_seq = 2;
        raw.frozen = true;
        l.warp_slots(m.wind_slots + 66).unwrap();
        l.rpc.snapshot_data(l.vault(), raw.to_bytes().to_vec());
        let v = fee_payer(&m, &l).observe_vault().unwrap();
        assert_eq!((v.frozen, v.seq, v.inbox), (true, 2, 0));
        assert_eq!(v.state, roots[9]);
        (m, v, rows, roots, unsigned)
    };
    let target = |seq, n: usize| L1VaultSnapshot { seq, state: roots[n].clone(), ..v.clone() };
    for (settlements, n) in [(2, 9), (1, 1), (1, 65), (0, 0)] {
        let at = target(settlements, n);
        let recovered = read_prefix(&m, &at, &rows, n).unwrap();
        assert_eq!(recovered.ledger.commitment().as_slice(), at.state);
        assert_eq!(recovered.ledger.inbox, at.inbox);
        assert_eq!(recovered.batches, n as u64);
    }

    // Batches 9 and 10 end alike. Three settlements can be of either, and the
    // least that suffices is read. Ten settlements are of ten batches or more.
    for (settlements, n) in [(3, 9), (10, 10)] {
        let recovered = read_prefix(&m, &target(settlements, 10), &rows, n).unwrap();
        assert_eq!((recovered.batches, recovered.ledger.commitment().to_vec()), (n as u64, roots[10].clone()));
    }

    // One settlement is of one epoch, here the first, of four batches or of
    // one. The root after the second batch is then not one settlement's.
    for (first, n) in [(4, 9), (1, 2)] {
        let mut short = m.clone();
        (short.first_epoch_seqs, short.max_seqs_per_epoch) = (Some(first), 8);
        let over = read_prefix(&short, &target(1, n), &rows, first as usize).err().unwrap();
        assert!(over.contains("the most that 1 settlements cover"), "{over}");
    }

    // A raw zero never admits a later state. A prefix shorter than the
    // number of settlements cannot suffice, even with the right root.
    assert!(read_prefix(&m, &target(0, 1), &rows, 0).is_err());
    assert!(read_prefix(&m, &target(10, 9), &rows[..9], 9).is_err());
    assert!(read_prefix(&m, &L1VaultSnapshot { frozen: false, ..v.clone() }, &rows, 0).is_err());
    let mut ordinary = m.clone();
    ordinary.custody = None;
    assert!(read_prefix(&ordinary, &v, &rows, 2).is_err());

    let mut wrong = v.clone();
    wrong.state[0] ^= 1;
    assert!(read_prefix(&m, &wrong, &rows[..9], 9).is_err());
    // An entry that waits in the inbox is no part of the state. One consumed is.
    let waiting = L1VaultSnapshot { deposits_total_count: 1, ..v.clone() };
    assert!(read_prefix(&m, &waiting, &rows, 9).is_ok());
    let mut wrong = waiting;
    wrong.inbox = 1;
    assert!(read_prefix(&m, &wrong, &rows[..9], 9).is_err());
    let truncated = read_prefix(&m, &v, &rows[..8], 8).err().unwrap();
    assert!(truncated.contains("batch 8"), "{truncated}");
    for n in [0, 4, 8] {
        let mut damaged = rows[..9].to_vec();
        damaged[n].clear();
        let missing = read_prefix(&m, &v, &damaged, n + 1).err().unwrap();
        assert!(missing.contains("no stake-certified header"), "{missing}");
        damaged[n] = rows[n].clone();
        damaged[n].pop();
        let short = read_prefix(&m, &v, &damaged, n + 1).err().unwrap();
        assert!(short.contains("NoAuthenticatedRows"), "{short}");
    }
    let mut damaged = rows[..9].to_vec();
    damaged[4] = rows[5].clone();
    assert!(read_prefix(&m, &v, &damaged, 5).is_err());
    damaged[4] = unsigned;
    let unsigned = read_prefix(&m, &v, &damaged, 5).err().unwrap();
    assert!(unsigned.contains("batch 4: no stake-certified header"), "{unsigned}");
}

#[path = "da_bound_set.rs"]
mod bound_set;

#[path = "da_shield_span.rs"]
mod shield_span;

// Independently stage the records from the live ledger while the
// history checker derives its digest by replay. V3 itself still pays
// by its existing proof. These table bytes are local to the test.
fn snapshot(table: &dsig_solana_wire::kept::Kept) -> Vec<u8> {
    use dsig_solana_wire::kept;
    let rows = table.accounts.records();
    assert!(rows.len() <= kept::CELLS as usize);
    let mut bytes = vec![0; kept::HEAD];
    kept::Head { used: rows.len() as u64, loaded: 1, blocks: table.blocks, ..kept::Head::new(0) }.write(&mut bytes);
    bytes.extend(rows.iter().flat_map(kept::record_bytes));
    bytes
}

/// Compare a local retained table and surviving coded rows after two
/// settlements (one header, then eight). Neither reader gets the node
/// or its ledger. Pay the matching opening exactly once.
#[test]
#[ignore = "proves two custody spans and runs the emitted span and escape verifiers"]
fn frozen_custody_span_from_certified_stripes() {
    use crate::book::assemble_coded;
    use crate::l1::CustodySpanProver;
    use crate::quorum_seat::{Part, SeatKeys, joined, joint, settlement};
    use dsig_solana_wire::kept::{self, Accounts, Kept};
    use panzk_zkvm::solana_squared::step::on_solana;
    use dsig_solana_wire::claim_run::dg;
    use panzk_zkvm::solana_squared::step::closed::{
        Opening,
        custody_span::{CustodySpan, fold_children},
    };

    let owner = Keypair::new_from_array([11; 32]);
    let address = owner.pubkey().to_bytes();
    let (m, l, replies, mut table_bytes) = {
        let dir = tempfile::tempdir().unwrap();
        let here = Path::new(env!("CARGO_MANIFEST_DIR"));
        let sem = here.join("../panzk-zkvm/artifacts/sem_vm");
        let last = here.join("../../../dsig-v2/crates/dsig-lastproof/artifacts");
        let name = std::fs::read_to_string(last.join("last_proof_span.name")).unwrap();
        let made = span_network(dir.path(), crate::config::decode_hex_exact("span", name.trim()).unwrap());
        let m = made.manifest;
        let prover = CustodySpanProver::read(&sem, &last, m.custody.as_ref().unwrap().decider).unwrap();
        let verifier = vault_program::last_proof_of(Some(&last.join("last_proof_span.so"))).unwrap().unwrap();
        let l = bootstrap_l1_with_verifier(&m, vault_program::LEAN, &made.keys_dir, Some(&verifier)).unwrap();
        let chain = m.step_chain().unwrap();
        let inst = chain.instance();
        let shares = m.vault_shares();
        let quorum = m.step_quorum().unwrap().unwrap();
        let mut seats: Vec<_> = (0..4).map(|i| {
            SeatKeys::open(&made.keys_dir.join(format!("committee-{i}.step.key")), &inst).unwrap()
        }).collect();
        let mut env = Env::new(&m, None, &made.keys_dir).unwrap();
        let mut state = DeskState::genesis(&env, &m).unwrap();
        let mut replies = Vec::new();
        let mut cut = joint::Cut::default();
        let context = joint::Context {
            vault: l.vault_address, step: inst, headers: m.shares(), custody: shares,
            flow: joint::Flow::Unavailable,
        };
        let genesis = state.ledger.all_entries().unwrap();
        let mut table_bytes = snapshot(&Kept {
            accounts: Accounts::first(genesis.into_iter().map(|e| e.record).collect()).unwrap(),
            blocks: state.ledger.beside(),
        });
        for (batch, range) in [(0, 0..1), (1, 1..9)] {
            let pre = state.ledger.clone();
            let prev = l.head().unwrap().tip;
            let mut history = joint::History::begin(context, cut, &pre);
            let mut parts = vec![];
            let mut children = vec![];
            let mut records = vec![];
            for seq in range {
                l.warp_slots(1).unwrap();
                // The final tick advances the root without consuming an entry.
                if seq == 0 || seq == 7 {
                    l.enqueue(clean::Kind::Deposit, address, 2_000_000 + seq, None, &[], None).unwrap();
                }
                let before = l.observe_vault().unwrap();
                let inbox = state.ledger.inbox;
                let deposits = before.pending_deposits.iter().filter(|d| d.index >= inbox).map(|d| {
                    records.push(d.custody_record().unwrap());
                    d.to_entry().unwrap().to_bytes().into()
                }).collect();
                let public = PublicPart { slot: seq + 1, inbox, deposits, prices: [1, 1, 1000], ..Default::default() };
                let (a, coded) = assemble_coded(&mut env, &state, &public, &[], false).unwrap();
                let h = a.header;
                assert_eq!(h.seq, seq);
                assert!(a.exits.is_empty());
                let s = settlement(&quorum, &shares, &inst, &a, &before).unwrap().unwrap();
                parts.push(Part::of(s, &a).unwrap());
                history.push(&a).unwrap();
                children.push(a.tape.prove_child("open", [seq as u8 + 1; 32]).unwrap());

                replies.push(certified_reply(&m, &made.keys_dir, &h, &coded));
                state = a.after;
            }
            let s = joined(&shares, &inst, &parts).unwrap();
            let prior = vault::VaultV3::from_bytes(&l.vault_data().unwrap()).unwrap();
            let candidate = history.finish(&prior, &s).unwrap();
            assert_eq!(prior.batch_seq, batch);
            assert_eq!(candidate.end(), joint::Cut { next: state.seq, trail: state.trail, link: state.inbox_chain });
            assert_eq!(candidate.end().next, if batch == 0 { 1 } else { 9 });
            let wire = dsig_solana_wire::kept::joint::Opening::read(candidate.input()).unwrap();
            assert_eq!(wire.statement(), &s.statement);
            let mut public = s.statement.to_words().to_vec();
            public.extend(dg(&candidate.digest()));
            assert_eq!(wire.public_words(&HostKeccak256).as_slice(), public.as_slice());
            assert!(wire.matches_run(&HostKeccak256, &public[..4], &public[4..8], &public[8..12], &public[12..]));
            assert!(!wire.matches_run(&HostKeccak256, &public[..4], &public[4..8], &public[8..12], &public[12..32]));
            // Reconstruct the context from the live state and predecessor,
            // not from the history replay's serialized opening.
            let mut words = vec![batch, cut.next, state.seq, pre.inbox];
            for link in [&cut.trail, &state.trail, &cut.link, &state.inbox_chain] {
                words.extend(dg(link));
            }
            words.extend(inst);
            words.push(prior.epoch);
            words.extend(dg(&prior.committee_root));
            words.extend(dg(&prior.epoch_enc_key_hash));
            words.extend([u64::from(prior.seal_window_log2), 0, 0, 0, 0, 0]);
            let expected: [u8; dsig_solana_wire::kept::joint::CONTEXT] = words.into_iter().flat_map(u64::to_le_bytes).collect::<Vec<_>>().try_into().unwrap();
            assert_eq!(wire.context(), &expected);
            let records_hash = wire.records_digest();
            let table = Kept::read(&[&table_bytes], &prior.state_root).unwrap();
            let changes = state.ledger.net_since(&pre).unwrap();
            let user = changes.iter().find(|e| e.key() == &dg(&address)).unwrap();
            assert_eq!(user.new, batch == 0);
            let section = on_solana::kept_bytes(&state.ledger.beside(), &changes);
            assert_eq!(history.record_bytes().unwrap(), section);
            let via_wire = wire.plan_records(&HostKeccak256, &public, &expected, table.clone(), section.clone()).unwrap();
            let plan = table.plan(&HostKeccak256, &prior.state_root, &s.statement.post_root, records_hash, section).unwrap();
            assert_eq!(plan.section, via_wire.section);
            assert_eq!(plan.after, via_wire.after);
            assert_eq!(plan.shards, via_wire.shards);
            assert_eq!(plan.shards.len(), 1);
            let signed = seats.iter_mut().enumerate().map(|(i, k)| (i as u32, k.sign(s.nonce, &s.word).unwrap())).collect();
            let frame = clean::Frame { batch, statement: s.statement, rotation: None };
            let child = fold_children(&inst, &prover.keys, children, 20).unwrap();
            let span = CustodySpan::new(child, l.vault_address, Opening::of(&chain).unwrap(), &pre,
                records, prev, s.statement.l1_ref_slot).unwrap()
                .approved([0; 32], s.data, quorum.approval(&signed, s.nonce).unwrap()).unwrap();
            let proof = l.prove_custody_span(&frame, &span, prover.book, &prover.keys, &prover.last, [31 + batch as u8; 32]).unwrap();
            l.settle_custody_span(&frame, &proof).unwrap();
            let head = l.head().unwrap();
            assert_eq!((head.batch, head.consumed), (batch + 1, state.ledger.inbox));
            assert_eq!(head.state, ledger_run::bytes(&state.ledger.root()));
            // Only advance after the proof actually settles. The next span
            // must reopen its predecessor from the serialized table alone.
            assert_eq!(head.state, ledger_run::bytes(&plan.after.root()));
            table_bytes = snapshot(&plan.after);
            cut = candidate.end();
            assert!(l.outbox(batch).unwrap().is_none());
            eprintln!("verified settlements={}, headers={}, consumed={}", head.batch, state.seq, head.consumed);
        }
        l.enqueue(clean::Kind::Deposit, [0xa1; 32], 900_000, None, &[], None).unwrap();
        l.warp_slots(m.wind_slots + 1).unwrap();
        l.reclaim(2, None).unwrap();
        let cold = fee_payer(&m, &l);
        (m, cold, replies, table_bytes)
    };
    let v = l.observe_vault().unwrap();
    assert!(v.frozen && v.settled.is_empty());
    assert_eq!((v.seq, v.inbox, v.deposits_total_count, replies.len()), (2, 2, 3, 9));
    let stale = L1VaultSnapshot { inbox: 1, ..v.clone() };
    let stale = read_prefix(&m, &stale, &replies, 8).err().unwrap();
    assert!(stale.contains("take more from the inbox"), "{stale}");
    let recovered = read_prefix(&m, &v, &replies, 9).unwrap();
    assert_eq!(recovered.batches, 9);
    let key = dg(&address);
    let root = dg(&l.head().unwrap().state);
    let retained = on_solana::Recovered::read(&[&table_bytes], root).unwrap();
    let stored = Kept::read(&[&table_bytes], &ledger_run::bytes(&root)).unwrap();
    assert_eq!(stored.blocks, recovered.ledger.beside());
    assert_eq!(stored.accounts.records().len(), recovered.ledger.accounts().count());
    for (account_key, account) in recovered.ledger.accounts() {
        assert_eq!(retained.get(account_key).as_ref(), Some(account));
        assert_eq!(retained.open(account_key).unwrap(), recovered.ledger.open(account_key));
        assert_eq!(retained.escape(account_key, SELF), recovered.ledger.escape(account_key, SELF));
    }
    let opening = retained.escape(&key, SELF).unwrap();
    assert_eq!(opening, recovered.ledger.escape(&key, SELF).unwrap());
    table_bytes[kept::HEAD + 32] ^= 1;
    assert!(on_solana::Recovered::read(&[&table_bytes], root).is_none());
    let to = [0xb0; 32];
    let pay = || l.way_out(&m, &WayOut { key, to, opening: &opening[1..], unmade: None, holder: Holder::Itself(&owner) });
    let before = (l.head().unwrap().reserve, l.balance(&to).unwrap());
    pay().unwrap();
    l.warp_slots(1).unwrap();
    assert!(pay().unwrap_err().contains("already paid"));
    assert_eq!((l.head().unwrap().reserve, l.balance(&to).unwrap()), (before.0 - 4_000_007, before.1 + 4_000_007));
}
