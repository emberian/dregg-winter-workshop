// SPDX-License-Identifier: AGPL-3.0-or-later
//! D12 Machine proof and the ring-switch part of its receiver at Base.
//! The wallet owns the Renew program. Here the test deliberately permutes
//! the state ports so a transcript reading consecutive work words fails.
use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree};
use dsig_binfield::{BinExt, BinTarget};
use dsig_field::duplex::{DUPLEX_RATE, Duplex};
use dsig_sheetpan::StepError;
use dsig_sheetpan::machine_leaf::Registration;
use dsig_sheetpan::transition::prefix::{Ports, Program};
use dsig_slab::slab_circuit::machine;
use dsig_slab::word_ops::{WordLin, WordSystem};
use dsig_slab::zk::ZkSlabOpening;
use panzk_notes::solana_squared::shielded_note::{Owned, Spending, note_asset, owner_of, renew_binding, words};
use panzk_notes::solana_squared::shielded_spend::{Proven, spend_circuit};
use panzk_vm::verifier_machine::Descriptor;

fn program(join: bool) -> Program {
    let n = if join { 82 } else { 41 };
    let mut rows = WordSystem::new(n);
    let mut equal = |i, j| {
        let diff = WordLin::word(i).xor_with(&WordLin::word(j));
        rows.push_lin(&WordLin::zero(), &WordLin::zero(), &diff);
    };
    if join {
        for i in 0..41 {
            equal(i, i + 41);
        }
    } else {
        for i in 0..4 {
            equal(33 + i, 37 + i);
        }
    }
    let ports = Ports {
        state_in: (0..n).collect(),
        state_out: (0..41).rev().collect(),
        ..Ports::default()
    };
    Program::new(rows, ports, &[]).unwrap()
}

// Count actual registers in the emitted Machine, including the loads
// but excluding assertions, as MachineDescriptor::fill does.
fn capacity(rec: &machine::Recording, available: usize) {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../panzk-zkvm/artifacts/sem_vm/verifier/pool5/verifier.desc");
    let d = Descriptor::from_bytes(&std::fs::read(path).unwrap()).unwrap();
    assert!(d.calls().eq(rec.tap.calls.iter().map(|c| (c.blk_len, c.is_squeeze))));
    let w = d.words();
    let mut registers = 0;
    let mut products = 0;
    for s in (w[6] as usize + 4..w[7] as usize).step_by(4) {
        let [a, b, c, e] = std::array::from_fn(|i| 2 * w[2 * s + i] as usize);
        let gates = &w[c..e];
        let checks = gates.iter().filter(|g| *g >> 60 & 1 == 1).count();
        registers += b - a + gates.len() - checks;
        products += gates.iter().filter(|g| *g >> 59 & 1 == 0).count();
        eprintln!("Machine loads={} gates={} checks={checks}", b - a, gates.len());
    }
    assert_eq!((d.block_words(), registers, products), (1_448_696, 278_874, 157_219));
    assert_eq!(available, 131_072);
    assert_eq!(registers - available, 147_802);
}

// Keep the grinding row satisfied after changing the first lane message.
// This isolates the deferred equation from proof decoding and grinding.
fn change_lane(rec: &mut machine::Recording, values: &mut [(usize, BinExt)]) {
    let mut t = Duplex::new();
    let mut pos = 0;
    let tape = &mut rec.tap;
    tape.absorbed[rec.lanes] ^= 1;
    values.iter_mut().find(|x| x.0 == 0).unwrap().1.0[0].0 ^= 1;
    for call in &tape.calls {
        if pos == tape.absorbed.len() - 1 {
            break;
        }
        t.absorb_words(&tape.absorbed[pos..pos + call.blk_len]);
        pos += call.blk_len;
        if call.is_squeeze {
            t.draw_words::<DUPLEX_RATE>();
        } else {
            t.align();
        }
    }
    assert_eq!(pos, 1459);
    let nonce = t.find_pow_nonce(rec.params.pow_bits, Some(4));
    let slot = 640 + pos / 5;
    values.iter_mut().find(|x| x.0 == slot).unwrap().1.0[pos % 5].0 = nonce;
}

#[test]
fn machine_statement_and_ring_switch_at_base() {
    let circuit = spend_circuit();
    let reg = Registration::new(circuit).unwrap();
    let (key, guard, scope) = ([1; 32], [2; 32], [3; 32]);
    let context = renew_binding(&scope);
    let note = |n, salt| DrgPool5Note::standard(note_asset(7), n, owner_of(&key, &guard), [salt; 24]);
    let owned = Owned {
        key,
        guard,
        note: note(900, 4),
    };
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    let (at, _) = tree.insert(owned.note.commitment()).unwrap();
    let spend = Spending::new(
        scope,
        context,
        &owned,
        at,
        &tree,
        [note(650, 5), note(250, 6), note(0, 7)],
        0,
    )
    .unwrap()
    .prove_machine([8; 32])
    .unwrap();
    let public = spend.words(&scope, 0, &context);
    let Proven::Machine(p) = &spend.proof else {
        panic!("expected Machine")
    };
    let record = reg.record(&public, &context, p).unwrap();
    assert_eq!(record.state, [public.as_slice(), &words(&context)].concat());
    let c = &record.capacity;
    eprintln!("D12 Machine {c:?}");
    assert_eq!(
        (
            c.absorbed_words,
            c.squeeze_blocks,
            c.permutations,
            c.leaf_slots,
            c.carry_coordinates
        ),
        (1460, 113, 157, 2048, 111)
    );
    assert!(reg.record(&public, &[0; 32], p).is_err());
    assert!(reg.record(&spend.words(&[0; 32], 0, &context), &context, p).is_err());
    let mut changed = p.clone();
    let ZkSlabOpening::Uniform(o) = &mut changed.opening;
    o.batch.rounds[0][0].0[0].0 ^= 1;
    assert!(reg.record(&public, &context, &changed).is_err());

    let cycle = reg.tree(program(false), program(true)).unwrap();
    let (bits, _, q, _, _) = cycle.dimensions();
    assert_eq!((bits, cycle.opening_params().target), (28, BinTarget::Classical128));
    assert!(q <= 198 - cycle.transcript_powers());
    let segments = cycle.segments();
    let v = segments.iter().find(|s| s.0 == "leafrows").unwrap().1;
    let available = 1usize << ((cycle.free_table_bits() + (1 << v)).ilog2() - 9);
    eprintln!(
        "segments {segments:?}, dimensions {:?}, lift {}, hash rows {:?}",
        cycle.dimensions(),
        cycle.transcript_powers(),
        [0, 1, 2, 3].map(|k| cycle.hash_rows(k).unwrap())
    );
    let mut rec = machine::record(circuit, &public, &context, p).unwrap();
    capacity(&rec, available);

    let leaf = |state: &[u64], values: &[(usize, BinExt)], seed| {
        cycle
            .leaf_verified_held(state, values, [seed; 32])
            .and_then(|held| cycle.close(held))
    };
    let bytes = leaf(&record.state, &record.values, 9).unwrap();
    let got = cycle.verify([0; 5], &bytes).unwrap();
    assert_eq!(got.state, record.state);
    assert_eq!(got.digest, cycle.program().leaf_digest(&record.state).unwrap());
    eprintln!("Base receipt {} bytes", bytes.len());

    // Bypass record() completely. Change a statement word and the separate
    // context, keeping every recorded message. The actual Base must refuse.
    for i in [4, 40] {
        let mut state = record.state.clone();
        state[i] ^= 1;
        let r = leaf(&state, &record.values, 10 + i as u8).and_then(|b| cycle.verify([0; 5], &b));
        assert!(r.is_err(), "unbound state word {i}");
    }
    let mut bad = record.values;
    change_lane(&mut rec, &mut bad);
    let receipt = leaf(&record.state, &bad, 11).expect("the modified transcript satisfies grinding");
    assert!(matches!(cycle.verify([0;5], &receipt),
        Err(StepError::Verifier(e)) if e == "cycle terminal scalar"));
}
