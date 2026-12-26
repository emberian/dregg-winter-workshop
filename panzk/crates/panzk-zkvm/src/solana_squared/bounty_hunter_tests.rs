// SPDX-License-Identifier: AGPL-3.0-or-later
use dsig_slab::slab_circuit::LoadedSlabCircuit;

use super::super::slot_encrypt::{GgmTicketMaster, Release, open_single_use_ticket, verify_all_ticket_columns};
use super::*;

const SIPHASH: [&[u8]; 2] =
    [include_bytes!("../../../../../dsig-v2/crates/dsig-slab/descriptors/structured_siphash24.slbc"), include_bytes!("../../../../../dsig-v2/crates/dsig-slab/descriptors/structured_siphash24.slrn")];
const BATCH: [&[u8]; 2] =
    [include_bytes!("../../../../../dsig-v2/crates/dsig-slab/descriptors/structured_batch8.slbc"), include_bytes!("../../../../../dsig-v2/crates/dsig-slab/descriptors/structured_batch8.slrn")];

fn w(i: u32) -> Form {
    Form::word(i)
}

fn con(k: u64) -> Form {
    Form { k, terms: vec![] }
}

/// `x = l`.
fn is(x: u32, l: &Form) -> Row {
    Row([con(0), con(0), w(x).xor(l)])
}

fn circuit(words: u32, public: &[u32], rows: Vec<Row>, muls: Vec<Mul>) -> Circuit {
    Circuit { words, public: public.to_vec(), rows, muls, tables: vec![], reads: vec![] }
}

/// The circuit and an order for it, as bytes.
fn bytes(c: &Circuit, inputs: &[u32]) -> [Vec<u8>; 2] {
    let ins: Vec<(u32, u32)> = inputs.iter().zip(0..).map(|(w, v)| (*w, v)).collect();
    let o = schedule(c, &ins, &[]).expect("the circuit of a test has an order");
    [c.encode(), o.encode(c)]
}

fn adder(x: &Form, y: &Form, z: u32) -> Row {
    Ops::default().adder(x, y, false, z).unwrap()
}

/// Search, then check in every way there is: the certificate, the interpreter's own reader and run of both circuits, and Lean's compiled check of the witness.
fn hunt(name: &str, old: [&[u8]; 2], values: usize) -> Option<Upgrade> {
    let weights = Weights::default();
    let up = supercompile_slbc_slrn(old[0], old[1], &weights).unwrap()?;
    let finder = [7; 32];
    let cert = up.certificate(old[0], old[1], &finder);
    // One whose inputs are all public is held to what a bounty asks; private-input circuits are refused by `check`.
    let (c, o) = (Circuit::decode(old[0]).unwrap(), Order::decode(old[1]).unwrap());
    let open = o.inputs.iter().all(|(w, at)| c.public.get(*at as usize) == Some(w));
    if open {
        check((old[0], old[1]), (&up.slbc, &up.slrn), &cert, &finder, &weights, values).unwrap();
    } else {
        assert_eq!(check((old[0], old[1]), (&up.slbc, &up.slrn), &cert, &finder, &weights, values), Err(HuntError::Refused("an input that is not of the prompt")));
    }
    assert!(run_ok(&Circuit::decode(&up.slbc).unwrap(), &Order::decode(&up.slrn).unwrap()));
    let (a, b) = (LoadedSlabCircuit::from_slbc_bytes(old[0]).unwrap(), LoadedSlabCircuit::from_slbc_bytes(&up.slbc).unwrap());
    let mut z = 0x9e37_79b9_7f4a_7c15u64;
    let (mut fine, mut tried) = (0, 0);
    for round in 0..64 {
        let v: Vec<u64> = (0..values)
            .map(|_| {
                z = z.wrapping_mul(0xd134_2543_de82_ef95).wrapping_add(1);
                let x = z ^ z >> 29;
                match round % 4 {
                    0 => x,
                    1 => x & 7,
                    2 => 0u64.wrapping_sub(x & 3),
                    _ => x >> 32,
                }
            })
            .collect();
        let (p, q) = (a.run(old[1], &v).unwrap(), b.run(&up.slrn, &v).unwrap());
        let public = |c: &LoadedSlabCircuit, w: &[u64]| c.pub_io_words().iter().map(|i| w[*i]).collect::<Vec<_>>();
        let (pa, pb) = (public(&a, &p), public(&b, &q));
        let (sa, sb) = (a.check_witness(&pa, &p).is_ok(), b.check_witness(&pb, &q).is_ok());
        assert_eq!(sa, sb, "{name}: one of the circuits accepts {v:x?}");
        tried += 1;
        if sa {
            fine += 1;
            assert_eq!(pa, pb, "{name}: {v:x?}");
        }
    }
    eprintln!("{name}: {:?} -> {:?}, words {:?}, weight {} -> {}, {} passes, {fine} of {tried} inputs accepted", up.before, up.after, up.words, up.before.weigh(&weights), up.after.weigh(&weights), up.passes.len());
    if let Ok(dir) = std::env::var("BOUNTY_HUNTER_OUT") {
        let put = |what: &str, b: &[u8]| std::fs::write(format!("{dir}/{name}.{what}"), b).unwrap();
        put("old", old[0]);
        put("new", &up.slbc);
        put("order", &up.slrn);
        put("passes", &encode_passes(&up.passes));
    }
    assert_eq!(supercompile_slbc_slrn(&up.slbc, &up.slrn, &weights).unwrap(), None, "{name}: the search stops where it can go no further");
    Some(up)
}

/// `x = c * a + c * b`.
fn two_products() -> Circuit {
    let muls = vec![Mul([w(0), w(1), w(3), w(4)]), Mul([w(2), w(0), w(5), w(6)])];
    circuit(8, &[0, 1, 2, 7], vec![adder(&w(3), &w(5), 7)], muls)
}

#[test]
fn bounty_hunter_factors_two_products_into_one() {
    let old = bytes(&two_products(), &[0, 1, 2]);
    let up = hunt("factor", [&old[0], &old[1]], 3).unwrap();
    assert_eq!((up.before.mul_rows, up.after.mul_rows), (2, 1));
    assert!(up.passes.iter().any(|p| matches!(p, Pass::Factor { .. })));
}

#[test]
fn bounty_hunter_leaves_products_whose_high_half_is_read() {
    let mut c = two_products();
    c.public.push(4);
    let old = bytes(&c, &[0, 1, 2]);
    assert_eq!(hunt("high-half", [&old[0], &old[1]], 3), None);
}

#[test]
fn bounty_hunter_folds_masks_copies_powers_and_what_nothing_reads() {
    // 0, 1 in; 2 = 0 & ff; 3 = 2 & f; 4 = 1 & f; 5 = 3 & 4; 6 = 4 & 3 again; 7 = 5 ^ 6 is zero; 8 = 16; 9, 10 = 8 * 5; 11, 12 = 0 * 1 and nobody asks; 13 = 9 + 7
    let and = |a: Form, b: Form, x: u32| Row([a, b, w(x)]);
    let rows = vec![
        and(w(0), con(0xff), 2),
        and(w(2), con(0xf), 3),
        and(w(1), con(0xf), 4),
        and(w(3), w(4), 5),
        and(w(3), w(4), 6),
        is(7, &w(5).xor(&w(6))),
        is(8, &con(16)),
        is(13, &w(9).xor(&w(7))),
    ];
    let muls = vec![Mul([w(8), w(5), w(9), w(10)]), Mul([w(0), w(1), w(11), w(12)])];
    let old = bytes(&circuit(14, &[0, 1, 13], rows, muls), &[0, 1]);
    let up = hunt("folds", [&old[0], &old[1]], 2).unwrap();
    assert_eq!((up.after.mul_rows, up.after.and_rows, up.words[1]), (0, 2, 4), "one AND and the public word's row");
}

#[test]
fn bounty_hunter_shift_batch_matches_sequential_replay() {
    let muls: Vec<_> = (0..128).map(|i| {
        let mut m = Mul([con([0, 1, 2, 16, 1 << 63][i as usize % 5]), w(0), w(2 * i + 1), w(2 * i + 2)]);
        if i % 2 == 1 {
            m.0.swap(0, 1);
        }
        m
    }).collect();
    let passes: Vec<_> = muls.iter().enumerate().map(|(i, m)| Pass::Shift { m: m.clone(), swap: i % 2 == 1 }).collect();
    let mut c = circuit(265, &[0, 257], vec![is(257, &w(0))], muls);
    // Both copies disappear. Unrelated products and the original row keep their order.
    c.muls.insert(0, c.muls[7].clone());
    c.muls.insert(4, Mul([w(0), w(0), w(258), w(259)]));
    c.muls.push(Mul([w(0), w(257), w(260), w(261)]));
    c.muls.push(Mul([con(3), w(0), w(262), w(263)]));

    let check = |ps: &[Pass]| {
        let mut ops = Ops::default();
        let expected = ps.iter().try_fold(c.clone(), |d, p| ops.run(&d, p).map(|step| step.0));
        let actual = replay(&c, ps);
        assert_eq!(actual, expected);
        actual
    };
    let all = check(&passes).unwrap();
    assert_eq!((all.rows.len(), all.muls.len()), (257, 3));
    assert_eq!(all.rows.last(), c.rows.first());
    assert_eq!(apply_passes(&mut Ops::default(), c.clone(), &passes, |_| panic!("shift remapped words")), Some(all));
    // A substitution ends one run and starts another. It removes the trailing unused word.
    let mut separated = passes.clone();
    separated.insert(5, Pass::Subst(vec![]));
    assert_eq!(check(&separated).unwrap().words, 264);

    let pair = |p| assert!(check(&[passes[7].clone(), p]).is_none());
    pair(passes[7].clone());
    pair(Pass::Shift { m: Mul([con(1), w(0), w(258), w(259)]), swap: false });
    pair(Pass::Shift { m: c.muls.last().unwrap().clone(), swap: false });
    pair(Pass::Shift { m: c.muls[1].clone(), swap: true });
}

#[test]
fn bounty_hunter_compaction_shares_public_tables_and_moves_witness_slices() {
    let mut c = circuit(10, &[1, 3], vec![Row([w(1), w(3), w(4)])], vec![Mul([w(1), w(3), w(5), w(6)])]);
    c.tables = vec![
        Table { addr_bits: 12, tuple: 1, source: Ok(Arc::new((0..4096).collect())) },
        Table { addr_bits: 1, tuple: 1, source: Err(8) },
    ];
    c.reads = vec![Read { table: 0, addr: w(1), vals: vec![w(3)] }, Read { table: 1, addr: w(4), vals: vec![w(5)] }];
    let bytes = c.encode();
    let original = Circuit::decode(&bytes).unwrap();
    let d = replay(&original, &[Pass::Subst(vec![])]).unwrap();
    assert!(Arc::ptr_eq(original.tables[0].source.as_ref().unwrap(), d.tables[0].source.as_ref().unwrap()));
    assert_eq!(original.encode(), bytes);

    let mut expected = circuit(7, &[0, 1], vec![Row([w(0), w(1), w(2)])], vec![Mul([w(0), w(1), w(3), w(4)])]);
    expected.tables = c.tables;
    expected.tables[1].source = Err(5);
    expected.reads = vec![Read { table: 0, addr: w(0), vals: vec![w(1)] }, Read { table: 1, addr: w(2), vals: vec![w(3)] }];
    assert_eq!(d.encode(), expected.encode());
    let unchanged = apply_passes(&mut Ops::default(), d.clone(), &[Pass::Subst(vec![])], |_| panic!("identity renaming"));
    assert_eq!(unchanged, Some(d));
}

#[test]
fn bounty_hunter_makes_a_carry_and_its_sum_one_row() {
    let sum = w(0).xor(&w(1)).xor(&Form::doubled(2));
    let old = bytes(&circuit(4, &[0, 1, 3], vec![carry_row(&w(0), &w(1), &con(0), 2), is(3, &sum)], vec![]), &[0, 1]);
    let up = hunt("fuse", [&old[0], &old[1]], 2).unwrap();
    assert_eq!((up.after.and_rows, up.words), (1, [4, 3]));
}

#[test]
fn bounty_hunter_on_the_compilers_own_circuits() {
    for (name, c, n) in [("siphash24", SIPHASH, 4), ("batch8", BATCH, 18)] {
        let (d, o) = (Circuit::decode(c[0]).unwrap(), Order::decode(c[1]).unwrap());
        assert_eq!((d.encode(), o.encode(&d)), (c[0].to_vec(), c[1].to_vec()), "{name}: read and written again");
        if hunt(name, c, n).is_none() {
            eprintln!("{name}: nothing lighter found, cost {:?}, {} words", d.cost(), d.words);
        }
    }
}

/// The network that reads an agent's letters.
#[test]
fn bounty_hunter_on_the_agents_brain() {
    let brain = super::super::agent::brain::Brain::letters();
    let (c, o) = brain.parts();
    let began = std::time::Instant::now();
    let order = Order::decode(o).unwrap();
    if hunt("letters", [c, o], order.inputs.iter().map(|p| p.1 as usize + 1).max().unwrap_or(0)).is_none() {
        let c = Circuit::decode(c).unwrap();
        eprintln!("letters: nothing lighter found, cost {:?}, {} words", c.cost(), c.words);
    }
    eprintln!("letters: {:.1?} with its checks", began.elapsed());
}

#[test]
fn bounty_hunter_refuses_what_a_receiver_must() {
    let old = bytes(&two_products(), &[0, 1, 2]);
    let old = (&old[0][..], &old[1][..]);
    let weights = Weights::default();
    let up = supercompile_slbc_slrn(old.0, old.1, &weights).unwrap().unwrap();
    let new = (&up.slbc[..], &up.slrn[..]);
    let cert = up.certificate(old.0, old.1, &[1; 32]);
    assert!(check(old, new, &cert, &[1; 32], &weights, 3).is_ok());
    assert_eq!(check(old, new, &cert, &[2; 32], &weights, 3), Err(HuntError::Refused("it names another finder")));
    let mut other = cert.clone();
    other[8..40].copy_from_slice(&[2; 32]);
    assert!(check(old, new, &other, &[2; 32], &weights, 3).is_ok(), "whoever reads the circuit can name themselves: the envelope is what hides it");
    assert_eq!(check(new, old, &cert, &[1; 32], &weights, 3), Err(HuntError::Refused("it is of other circuits")));
    let none = Upgrade { slbc: old.0.to_vec(), slrn: old.1.to_vec(), passes: vec![], ..up.clone() };
    assert_eq!(check(old, old, &none.certificate(old.0, old.1, &[1; 32]), &[1; 32], &weights, 3), Err(HuntError::Refused("it is no cheaper")));
    // An order that marks all wires (including output wires) as fake inputs with `defs: []` is always refused because `given` is mandatory.
    let c = Circuit::decode(new.0).unwrap();
    let fake_order = Order { inputs: (0..c.words).map(|w| (w, w.min(2))).collect(), defs: vec![] };
    let fake = Upgrade { slrn: fake_order.encode(&c), ..up.clone() };
    assert_eq!(
        check(old, (&fake.slbc, &fake.slrn), &fake.certificate(old.0, old.1, &[1; 32]), &[1; 32], &weights, 3),
        Err(HuntError::Refused("an input that is not of the prompt")),
    );
    // An order that takes the answer as given reaches every word too, and nobody with the prompt alone could run it.
    let mut o = Order::decode(new.1).unwrap();
    o.inputs.push((*c.public.last().unwrap(), 0));
    let told = Upgrade { slrn: o.encode(&c), ..up.clone() };
    let r = check(old, (&told.slbc, &told.slrn), &told.certificate(old.0, old.1, &[1; 32]), &[1; 32], &weights, 3);
    assert_eq!(r, Err(HuntError::Refused("an input that is not of the prompt")));
    // So does one with two inputs exchanged, and it gives the words of another prompt.
    let mut o = Order::decode(new.1).unwrap();
    (o.inputs[0].1, o.inputs[1].1) = (o.inputs[1].1, o.inputs[0].1);
    let turned = Upgrade { slrn: o.encode(&c), ..up.clone() };
    let r = check(old, (&turned.slbc, &turned.slrn), &turned.certificate(old.0, old.1, &[1; 32]), &[1; 32], &weights, 3);
    assert_eq!(r, Err(HuntError::Refused("an input that is not of the prompt")));
    // And one that leaves a word out is none.
    let mut o = Order::decode(new.1).unwrap();
    o.defs.pop();
    assert!(!run_ok(&c, &o));
    assert_eq!(decode_passes(&encode_passes(&up.passes)), Ok(up.passes));
}

#[test]
fn bounty_hunter_offer_opens_from_its_envelope_with_the_committees_releases() {
    let old = bytes(&two_products(), &[0, 1, 2]);
    let old = (&old[0][..], &old[1][..]);
    let weights = Weights::default();
    let up = supercompile_slbc_slrn(old.0, old.1, &weights).unwrap().unwrap();
    let (n, t, epoch, slab, index) = (4, 3, 7, 3, 2);
    let setup = Setup::new_single_use([0x51; 32], n).unwrap();
    let mut masters: Vec<GgmTicketMaster> = (0..n).map(|i| GgmTicketMaster::from_seed(i, epoch, [i as u8 + 1; 32])).collect();
    let trees: Vec<_> = masters.iter().map(|m| m.build_slab_tree(&setup, slab, 8).unwrap()).collect();
    let roots: Vec<_> = trees.iter().map(|t| t.root()).collect();
    let columns: Vec<_> = trees.iter().map(|t| t.open_column(index).unwrap()).collect();
    let keys = verify_all_ticket_columns(&setup, epoch, slab, index, 8, &roots, &columns).unwrap();
    let ticket = Ticket { setup: &setup, epoch, slab, index, threshold: t, keys: &keys, token: None };
    let sealed = seal(&up, old, [9; 32], [1; 32], &weights, ticket, &[0x77; 32]).unwrap();
    assert!(!sealed.to_bytes().windows(16).any(|w| up.slbc.windows(16).any(|v| v == w)), "nothing of the circuit is in the envelope");
    let releases: Vec<Release> = masters.iter_mut().take(t).map(|m| m.release_and_puncture(&setup, slab, index).unwrap().into_release()).collect();
    let (_, open) = open_single_use_ticket(&setup, t, &keys, &sealed, &releases).unwrap();
    let SealedPayload::ZoleanSupercompilerBounty { submitter_owner, slbc_bytes, slrn_bytes, ratchet_cert_bytes, .. } = SealedPayload::from_bytes(&open).unwrap() else { panic!("another payload") };
    assert!(check(old, (&slbc_bytes, &slrn_bytes), &ratchet_cert_bytes, &submitter_owner, &weights, 3).is_ok());
    eprintln!("an offer of {} bytes is {} in its envelope", open.len(), sealed.to_bytes().len());
}

/// The same lookup supplies two multipliers and two ANDs. The sum uses
/// the higher-numbered product first, with an explicit carry. At these
/// prices fusing alone is a loss, but fusing and factoring is a win.
#[test]
fn bounty_hunter_multiport_lookup_cse_and_factoring() {
    let mut c = circuit(15, &[0, 1, 2, 3, 12, 13, 14], vec![
        Row([w(0), con(3), w(4)]),
        carry_row(&w(9), &w(7), &con(0), 11),
        is(12, &w(9).xor(&w(7)).xor(&Form::doubled(11))),
        Row([w(3), w(5), w(13)]),
        Row([w(3), w(6), w(14)]),
    ], vec![Mul([w(5), w(1), w(7), w(8)]), Mul([w(2), w(6), w(9), w(10)])]);
    let table = vec![0, 13, 1 << 63, u64::MAX];
    c.tables.push(Table { addr_bits: 2, tuple: 1, source: Ok(Arc::new(table.clone())) });
    c.reads = [5, 6].map(|x| Read { table: 0, addr: w(4), vals: vec![w(x)] }).to_vec();
    let [old, was] = bytes(&c, &[0, 1, 2, 3]);
    let weights = Weights { and: 0, ..Weights::default() };
    let order = Order::decode(&was).unwrap();
    let steps = order.defs.len() as u64;
    let nodes = c.nodes(&order);
    let up = supercompile_for_bounty(&old, &was, &weights, 4, steps, nodes).unwrap().unwrap();
    let new = Circuit::decode(&up.slbc).unwrap();
    let ord = Order::decode(&up.slrn).unwrap();
    assert!(ord.defs.len() < order.defs.len() && new.nodes(&ord) <= nodes && run_ok(&new, &ord));
    assert_eq!((new.muls.len(), new.reads.len(), new.public.len()), (1, 1, 7));
    assert_eq!(new.public[5], new.public[6]);
    assert!(up.passes.iter().any(|p| matches!(p, Pass::Subst(fs) if fs.iter().any(|(_, s)| matches!(s, Src::Read(..))))));
    assert!(up.passes.iter().any(|p| matches!(p, Pass::Subst(fs) if fs.iter().any(|(_, s)| matches!(s, Src::Copy { .. })))));
    assert!(up.passes.iter().any(|p| matches!(p, Pass::Fuse { .. })));
    assert!(up.passes.iter().any(|p| matches!(p, Pass::Factor { .. })));
    let finder = [42; 32];
    let cert = up.certificate(&old, &was, &finder);
    let checked = check((&old, &was), (&up.slbc, &up.slrn), &cert, &finder, &weights, 4).unwrap();
    assert_eq!(checked, [52, 31]);
    assert!(check((&old, &was), (&up.slbc, &up.slrn), &cert, &[43; 32], &weights, 4).is_err());
    let a = LoadedSlabCircuit::from_slbc_bytes(&old).unwrap();
    let b = LoadedSlabCircuit::from_slbc_bytes(&up.slbc).unwrap();
    for i in 0..16u64 {
        let (x, y, mask) = (u64::MAX - i, i * 3, 0xaaaa_aaaa_aaaa_aaaa);
        let p = table[(i & 3) as usize];
        let public = [i, x, y, mask, x.wrapping_add(y).wrapping_mul(p), mask & p, mask & p];
        for (kernel, schedule) in [(&a, &was), (&b, &up.slrn)] {
            let witness = kernel.run(schedule, &public[..4]).unwrap();
            kernel.check_witness(&public, &witness).unwrap();
        }
    }
}

#[test]
fn bounty_hunter_respects_definition_and_node_limits() {
    // Replacing two products with the same constant by shifts costs one
    // extra definition when all four halves are public.
    let c = circuit(7, &[0, 1, 2, 3, 4, 5], vec![is(6, &con(2))],
        vec![Mul([w(6), w(0), w(2), w(3)]), Mul([w(1), w(6), w(4), w(5)])]);
    let [slbc, slrn] = bytes(&c, &[0, 1]);
    let weights = Weights::default();
    let unrestricted = supercompile_slbc_slrn(&slbc, &slrn, &weights).unwrap().unwrap();
    assert_eq!(Order::decode(&unrestricted.slrn).unwrap().defs.len(), 4);
    assert_eq!(supercompile_for_bounty(&slbc, &slrn, &weights, 2, 100, 100).unwrap(), None);

    // A shared XOR saves a row when inlined, at the cost of more nodes.
    let mut rows = vec![is(5, &w(0).xor(&w(1)).xor(&w(2)).xor(&w(3)).xor(&w(4)))];
    rows.extend((0..4).map(|i| Row([w(5), w(i), w(i + 6)])));
    let c = circuit(10, &[0, 1, 2, 3, 4, 6, 7, 8, 9], rows, vec![]);
    let [slbc, slrn] = bytes(&c, &[0, 1, 2, 3, 4]);
    let nodes = c.nodes(&Order::decode(&slrn).unwrap());
    assert_eq!(supercompile_for_bounty(&slbc, &slrn, &weights, 5, 5, nodes).unwrap(), None);
    let up = supercompile_for_bounty(&slbc, &slrn, &weights, 5, 5, nodes + 6).unwrap().unwrap();
    assert_eq!(up.after.and_rows, 4);
    assert!(supercompile_for_bounty(&slbc, &slrn, &weights, 4, 5, nodes + 6).is_err());
}

#[test]
fn bounty_hunter_flat_upgrade_orders() {
    let (c, bytes) = division_rows::example();
    let o = Order::decode(&bytes).unwrap();
    assert!(o.defs.iter().any(|d| matches!(d, Def::WideDiv { .. })));
    assert!(o.defs.iter().any(|d| matches!(d, Def::MaskedCarry { .. })));
    assert!(o.defs.iter().any(|d| matches!(d, Def::LaneAdd { .. })));
    assert_eq!(o.encode(&c), bytes);
    assert!(run_ok(&c, &o));
    let encoded = c.encode();
    assert_eq!(Circuit::decode(&encoded).unwrap(), c);
    assert_eq!(replay(&c, &[]).unwrap(), c);
    let input = [6, 5, 7];
    let slab = LoadedSlabCircuit::from_slbc_bytes(&encoded).unwrap();
    let words = slab.run(&bytes, &input).unwrap();
    let dividend = (6u128 << 64) | 5;
    assert_eq!([words[4], words[5]], [(dividend / 7) as u64, (dividend % 7) as u64]);
    let public: Vec<_> = slab.pub_io_words().iter().map(|i| words[*i]).collect();
    slab.check_witness(&public, &words).unwrap();

    // A pass may move the mask behind its carry. The new order has to
    // discover both new positions and compute the carry before the mask.
    let mut moved = c.clone();
    moved.rows.swap(8, 9);
    let again = schedule(&moved, &o.inputs, &divisions(&o).collect::<Vec<_>>()).unwrap();
    assert!(again.defs.iter().any(|d| matches!(d, Def::WideDiv { .. })));
    assert!(again.defs.contains(&Def::MaskedCarry { x: 11, mask: 12, row: 8, mask_row: 9 }));
    assert!(again.defs.iter().any(|d| matches!(d, Def::LaneAdd { .. })));
    assert!(run_ok(&moved, &again));
    let reordered = LoadedSlabCircuit::from_slbc_bytes(&moved.encode()).unwrap();
    assert_eq!(words, reordered.run(&again.encode(&moved), &input).unwrap());
    supercompile_slbc_slrn(&encoded, &bytes, &Weights::default()).unwrap();
}
