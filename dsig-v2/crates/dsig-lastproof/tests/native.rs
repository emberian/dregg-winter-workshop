// SPDX-License-Identifier: AGPL-3.0-or-later
//! A bounded transcript prefix, with an independently pinned squeeze. This
//! exercises the same compiler and verifier, and cannot attest a settlement.
#![cfg(feature = "native")]

use dsig_field::keccak::{RC12, round};
use dsig_lastproof::circuit::{Circuit, Gate, Stream, read_streams};
use dsig_lastproof::hashing::Hashing;
use dsig_solana_wire::field::Ext3 as E;
use dsig_solana_wire::ssqbdec2::{self, Error, Frame, WiredProverKey};

fn prefix(input: &[u64]) -> (Circuit, Vec<Vec<u64>>, Frame) {
    let mut hashing = Hashing { base: 64, calls: vec![(16, false), (16, true)], ..Default::default() };
    hashing.rows = hashing.count() as u32;
    let [taken, drawn, _] = hashing.places();
    let mut state = [0u64; 25];
    for block in input.chunks_exact(16) {
        for (w, x) in state.iter_mut().zip(block) {
            *w ^= *x;
        }
        state[16] ^= 0x8000_0000_0000_0030;
        for rc in RC12 {
            round(&mut state, rc);
        }
    }
    let mut gates = vec![Gate::default(); 32];
    let cp = |at: &[u32]| Gate { addr: [0, at[0], at[1], at[2]], cp: true, sv: true, ..Gate::default() };
    gates.push(cp(&taken));
    gates.push(cp(&drawn));
    // Compute and assert the same product via two differently shaped rows.
    let g = Gate { addr: [32 * 32, 33 * 32, taken[3], 0], kappa: 0xdead_beef, sv: true, ..Gate::default() };
    gates.push(g);
    gates.push(Gate { addr: [g.addr[0], g.addr[1], g.addr[2], 34 * 32], sv: false, ..g });
    gates.extend(drawn.iter().zip(state).map(|(&a, kappa)| Gate { addr: [0, 0, a, 0], kappa, cm: true, ..Gate::default() }));
    let mut streams: [Stream; 6] = Default::default();
    streams[0] = Stream { read: 32, at: taken };
    streams[1] = Stream { read: 17, at: drawn };
    let c = Circuit { k: 7, nch: 6, gates, streams, hashing, statement: (0..32).collect(), lanes: None, alone: vec![] };
    let frame = input.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>().try_into().unwrap();
    (Circuit::read(&c.bytes()).unwrap(), vec![input.to_vec(), state[..17].to_vec()], frame)
}

#[test]
fn native_wiring() {
    let mut next = dsig_lastproof::circuit::random(42);
    let (c, streams, frame) = prefix(&(0..32).map(|_| next()).collect::<Vec<_>>());
    c.fill(&streams).unwrap();
    let size = c.native_audit(&frame, &streams).unwrap();
    assert_eq!(size, c.native_size().unwrap());
    assert_eq!((size.chi, size.copies, size.compares, size.k()), (38400, 2, 17, 17));
    let fixed = c.native_circuit().unwrap();
    let (assigned, mut v) = c.native_instance(&frame, &streams).unwrap();
    assert_eq!(assigned.sigma, fixed.sigma);
    assert_eq!(assigned.s_gate, fixed.s_gate);
    assert_ne!(dsig_solana_wire::semvm::machine::to_tower(v[0].0[0]), v[0].0[0]);
    let n = fixed.cfg.num_rows();
    let mut next_row = 34;
    let mut chi_row = None;
    let mut pack_row = None;
    c.native_trace(&frame, &streams, |row| {
        let i = row.index as usize;
        assert_eq!(i, next_row);
        assert_eq!(v[i], row.value);
        for (j, addr) in row.reads.into_iter().enumerate() {
            assert_eq!(v[(j + 1) * n + i], v[addr as usize]);
        }
        for (j, coefficient) in row.selectors.into_iter().enumerate() {
            assert_eq!(fixed.s_gate[j * n + i], coefficient);
        }
        if row.reads[1] != 32 && row.selectors[1..] == [E::ONE; 3] {
            chi_row.get_or_insert(i);
        }
        if row.selectors[3] == E([2, 0, 0]) {
            pack_row.get_or_insert(i);
        }
        next_row += 1;
    })
    .unwrap();
    assert_eq!(next_row, size.rows);
    fixed.check_witness(&frame, &v).unwrap();
    // Mutate every occurrence in a cycle, so the permutation still holds.
    // The row equations themselves must detect the change.
    for (i, delta) in [(34, E([2, 0, 0])), (chi_row.unwrap(), E::ONE), (pack_row.unwrap(), E::ONE)] {
        let flip = |v: &mut [E]| {
            let mut p = i;
            loop {
                v[p] ^= delta;
                p = fixed.sigma[p] as usize;
                if p == i {
                    break;
                }
            }
        };
        flip(&mut v);
        assert!(matches!(fixed.check_witness(&frame, &v), Err(Error::Gate(_))));
        flip(&mut v);
    }
    let mut wrong = frame;
    wrong[231] ^= 1;
    assert!(c.native_audit(&wrong, &streams).is_err());
    let mut other = c.clone();
    other.gates.last_mut().unwrap().kappa ^= 1;
    assert!(other.native_instance(&frame, &streams).is_err());
    assert!(matches!(other.native_circuit().unwrap().check_witness(&frame, &v), Err(Error::Gate(_))));
    other.statement.push(0);
    assert!(other.native_size().is_err());
}

#[test]
fn native_shared_exports() {
    let (mut c, mut streams, frame) = prefix(&std::array::from_fn::<_, 32, _>(|i| i as u64 + 1));
    let a = 32 * (c.hashing.base + c.hashing.rows);
    c.streams[2] = Stream { read: 6, at: [a, a + 1, a + 2].repeat(2) };
    streams.push(streams[0][..3].repeat(2));
    // Constrain the shared triple to the first absorbed triple, then use it
    // in place of the copy in the existing product assertion.
    c.gates.push(Gate { addr: [0, 0, 32 * 32, a], ..Gate::default() });
    c.gates[35].addr[0] = a;
    let c = Circuit::read(&c.bytes()).unwrap();
    let (_, statement) = c.fill(&streams).unwrap();
    assert_eq!(statement[..32], streams[0]);
    assert_eq!(c.native_audit(&frame, &streams).unwrap(), c.native_size().unwrap());
    let (assigned, v) = c.native_instance(&frame, &streams).unwrap();
    assigned.check_witness(&frame, &v).unwrap();
    for i in 0..6 {
        let mut changed = streams.clone();
        changed[2][i] ^= 1;
        assert!(c.native_audit(&frame, &changed).unwrap_err().contains("shared export"));
    }
    streams[2][0] ^= 1;
    streams[2][3] ^= 1;
    assert!(c.native_audit(&frame, &streams).is_err());
}

#[test]
fn native_above_capacity_is_refused() {
    let (mut c, _, _) = prefix(&[0; 32]);
    c.k = 8;
    c.nch = 7;
    c.hashing.calls.extend([(0, false); 3]);
    c.hashing.rows = c.hashing.count() as u32;
    let size = c.native_size().unwrap();
    assert_eq!(size.k(), 19);
    assert!(c.native_circuit().is_err());
}

#[test]
fn native_sponges_and_aliases() {
    use dsig_lastproof::hashing::Sponge;
    let (mut c, mut streams, frame) = prefix(&[0x5959_9999; 32]);
    c.k = 8;
    c.nch = 7;
    c.hashing.sponges = vec![Sponge { domain: 0x1a, blocks: vec![17, 0] }, Sponge { domain: 0x1b, blocks: vec![16] }];
    c.hashing.rows = c.hashing.count() as u32;
    let [_, _, trees] = c.hashing.places();
    let mut words = vec![0u64; 32 << c.k];
    for (i, &addr) in trees.iter().enumerate() {
        words[addr as usize] = i as u64 * 0x1234;
    }
    c.hashing.run(&mut words);
    streams.push(vec![]);
    streams.push(trees.iter().map(|a| words[*a as usize]).collect());
    c.alone = vec![17, u32::MAX, u32::MAX];
    c.streams[5] = Stream { read: 3, at: vec![trees[17], 0, 0] };
    // Read an output both as part of a triple and alone, then project
    // another limb of that triple. Include a capacity lane of the output.
    let r = (32 * c.gates.len()) as u32;
    let addr = trees[17];
    c.gates.push(Gate { sv: true, addr: [0, 0, addr, 0], ..Gate::default() });
    for (a, b, kappa) in [(r, addr, 0), (r + 1, addr + 1, 0), (addr + 17, 0, words[addr as usize + 17])] {
        c.gates.push(Gate { kappa, addr: [0, 0, a, b], cm: true, ..Gate::default() });
    }
    c.streams[3] = Stream { read: trees.len() as u32, at: trees };
    c.fill(&streams).unwrap();
    let size = c.native_audit(&frame, &streams).unwrap();
    assert_eq!(size.permutations, 5);
    assert_eq!(c.native_boundaries(&streams).unwrap().len(), 5);
    assert!(c.native_circuit().is_err());
    streams[3][17] ^= 1;
    assert!(c.native_audit(&frame, &streams).is_err());
}

struct Sha;

impl ssqbdec2::Hash256 for Sha {
    fn hash(&self, msg: &[u8]) -> [u8; 32] {
        sha(msg)
    }

    fn hash_chunks(&self, msgs: &[u8], len: usize, out: &mut [[u8; 32]]) {
        dsig_lastproof::hash::digests(msgs, len, out)
    }
}

fn sha(msg: &[u8]) -> [u8; 32] {
    use sha2::{Digest, Sha256};
    Sha256::digest(msg).into()
}

/// Use a real opening's first two full transcript blocks. The key pins
/// their squeeze. No vault is involved, and this key must never be used
/// for settlement. The proof account is preloaded, so CU excludes uploads.
#[test]
#[ignore = "requires a custody opening's streams and wired_decider.so"]
fn benchmark_transcript_prefix() {
    use litesvm::LiteSVM;
    use solana_account::Account;
    use solana_address::Address;
    use solana_instruction::{AccountMeta, Instruction};
    use solana_keypair::Keypair;
    use solana_signer::Signer;
    use solana_transaction::Transaction;
    use std::time::Instant;

    let load = |name| std::fs::read(std::env::var_os(name).unwrap()).unwrap();
    let streams = read_streams(&load("SSQ_LAST_STREAMS")).unwrap();
    let (c, streams, frame) = prefix(&streams[0][..32]);
    let start = Instant::now();
    let key = WiredProverKey::new_with(&Sha, c.native_circuit().unwrap()).unwrap();
    let key_time = start.elapsed();
    let cfg = key.circuit.cfg;
    let start = Instant::now();
    let (_, v) = c.native_instance(&frame, &streams).unwrap();
    let witness = start.elapsed();
    let start = Instant::now();
    let payload = key.prove_with(&Sha, &frame, &v).unwrap();
    let prove = start.elapsed();
    ssqbdec2::verify(sha, key.key_id, &frame, &payload).unwrap();
    println!("two-block transcript k={} key {key_time:?}, witness {witness:?}, proving {prove:?}, {} bytes", cfg.k, payload.len());
    if let Ok(proc) = std::fs::read_to_string("/proc/self/status") {
        println!("{:?}", proc.lines().find(|l| l.starts_with("VmHWM:")));
    }

    let [program, proof, state] = [0x71, 0x72, 0x73].map(|b| Address::new_from_array([b; 32]));
    let payer = Keypair::new();
    let mut svm = LiteSVM::new().with_mainnet_features().with_builtins();
    svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
    svm.add_program(program, &load("LEAN_WIRED_DECIDER_SO")).unwrap();
    let account = |owner, data| Account { lamports: 1 << 40, data, owner, ..Default::default() };
    svm.set_account(proof, account(Address::default(), [&[0; ssqbdec2::PROOF_PREFIX][..], &payload].concat())).unwrap();
    svm.set_account(state, account(program, vec![0; ssqbdec2::STATE_ACCOUNT_BYTES])).unwrap();
    let mut cu = vec![];
    for i in 0..=cfg.num_query_cranks {
        let mut accounts = vec![AccountMeta::new_readonly(proof, false), AccountMeta::new(state, false)];
        if i == 0 {
            accounts.push(AccountMeta::new_readonly(payer.pubkey(), true));
        }
        let limit = Instruction {
            program_id: Address::from_str_const("ComputeBudget111111111111111111111111111111"),
            accounts: vec![],
            data: [&[2u8][..], &1_400_000u32.to_le_bytes()].concat(),
        };
        let ix = Instruction { program_id: program, accounts, data: vec![if i == 0 { 1 } else { 3 }] };
        svm.expire_blockhash();
        let tx = Transaction::new_signed_with_payer(&[limit, ix], Some(&payer.pubkey()), &[&payer], svm.latest_blockhash());
        cu.push(svm.send_transaction(tx).unwrap().compute_units_consumed);
    }
    println!("LiteSVM CU {cu:?}");
    let receipt = svm.get_account(&state).unwrap().data;
    assert_eq!(receipt[..8], 2u64.to_le_bytes());
    assert_eq!(receipt[8..40], key.key_id);
    assert_eq!(receipt[136..392], frame);
    assert_eq!(receipt[392..], [0; 56]);
}
