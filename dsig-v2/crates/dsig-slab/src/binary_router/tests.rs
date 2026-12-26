use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinExt192, BinTarget, BinZkProfile, Destination};
use dsig_field::poly::mle_eval;

use super::*;
use crate::hidden::{KEEP_FALSE, harness};
use crate::intmul::MulField;
use crate::layout::Axis;
use crate::slab::{SlabProver, SlabVerifier};
use crate::zk::{PlanChoice, ZkSlabError, ZkSlabProver, ZkSlabVerifier};

const KINDS: [ShiftKind; 4] = [ShiftKind::Left, ShiftKind::Right, ShiftKind::ArithmeticRight, ShiftKind::RotateLeft];

fn shifted(x: u64, kind: ShiftKind, amount: usize) -> u64 {
    match kind {
        ShiftKind::Left => x << amount,
        ShiftKind::Right => x >> amount,
        ShiftKind::ArithmeticRight => ((x as i64) >> amount) as u64,
        ShiftKind::RotateLeft => x.rotate_left(amount as u32),
    }
}

fn stored(old: u64, new: u64, log_bytes: usize, offset: usize) -> u64 {
    let (mut bytes, new) = (old.to_le_bytes(), new.to_le_bytes());
    bytes[offset..offset + (1 << log_bytes)].copy_from_slice(&new[..1 << log_bytes]);
    u64::from_le_bytes(bytes)
}

#[test]
fn the_routings_are_the_shifts_and_the_stores() {
    let mut rng = XofRng::from_seed([5; 32]);
    for x in [0, u64::MAX, 1 << 63, rng.next_u64(), rng.next_u64() | 1 << 63, rng.next_u64() >> 1] {
        for kind in KINDS {
            for s in 0..64 {
                assert_eq!(Routing::Shift64.apply(&[x], Routing::shift(kind, s)), shifted(x, kind, s), "{kind:?} {s}");
            }
        }
        let new = rng.next_u64();
        for log in 0..4 {
            for a in 0..=8 - (1 << log) {
                assert_eq!(Routing::Store64.apply(&[x, new], Routing::store(log, a)), x ^ stored(x, new, log, a), "{log} {a}");
            }
        }
    }
}

/// The verifier's evaluation of `R~` is the extension of the table, at a random point.
fn closed_forms<E: ChallengeField>() {
    let mut t = BinTranscript::new(b"R");
    for routing in [Routing::Shift64, Routing::Shift32, Routing::Store64] {
        let o: Vec<E> = t.challenge_fields(6);
        let p = 6 + routing.source_vars();
        let x: Vec<E> = t.challenge_fields(p + routing.index_vars());
        assert_eq!(routing.eval(&o, &x[..p], &x[p..]), mle_eval(&routing.table(&o), &x), "{routing:?}");
    }
}

#[test]
fn closed_forms_are_the_tables_extensions() {
    closed_forms::<BinExt192>();
    closed_forms::<BinExt>();
}

#[test]
fn emitted_programs_reject_bad_framing_and_forward_references() {
    assert!(read_programs(ROUTER_BYTES).is_some());
    assert!(read_programs(&ROUTER_BYTES[..ROUTER_BYTES.len() - 1]).is_none());
    let mut extra = ROUTER_BYTES.to_vec();
    extra.push(0);
    assert!(read_programs(&extra).is_none());
    // The first shift instruction is slot 22 after 0, 1 and the 6 + 6 + 8 inputs.
    let cases: &[(usize, &[u8])] = &[(0, b"BR02"), (4, &[0; 4]), (4, &[0xff; 4]), (8, &[2]), (9, &[22, 0]), (11, &[22, 0])];
    for &(start, replacement) in cases {
        let mut bad = ROUTER_BYTES.to_vec();
        bad[start..start + replacement.len()].copy_from_slice(replacement);
        assert!(read_programs(&bad).is_none(), "offset {start}");
    }
}

/// Run the same interpreter over 64 parallel copies of F₂, one for each output bit. This
/// compares every Boolean point of all three programs to the prover's public routing table.
#[test]
fn emitted_programs_match_every_boolean_route() {
    let outputs: [u64; WORD] = std::array::from_fn(|i| (0u64..64).fold(0, |v, o| v | ((o >> i) & 1) << o));
    let bits = |n: usize, width: usize| (0..width).map(|i| if n >> i & 1 == 1 { u64::MAX } else { 0 }).collect::<Vec<_>>();
    for routing in [Routing::Shift64, Routing::Shift32, Routing::Store64] {
        for h in 0..1 << routing.index_vars() {
            let index = bits(h, routing.index_vars());
            for u in 0..64 * routing.sources() {
                let source = bits(u, WORD + routing.source_vars());
                let got = routing.eval_with(&outputs, &source, &index, [0, u64::MAX], |a, b| a ^ b, |a, b| a & b);
                let mut words = [0u64; 2];
                words[u / 64] = 1 << (u % 64);
                assert_eq!(got, routing.apply(&words, h), "{routing:?} source {u}, index {h}");
            }
        }
    }
}

/// Lanes of eight words: output 0, sources 1 and 2, amount 3, one-hot fields in word 4.
const LANE_VARS: usize = 6;
const ONE_HOT_SHIFT: [Selector; 3] = [Selector::OneHot { at: 256, vars: 3 }, Selector::OneHot { at: 264, vars: 3 }, Selector::OneHot { at: 272, vars: 2 }];
const ONE_HOT_STORE: [Selector; 4] = [Selector::OneHot { at: 256, vars: 2 }, Selector::Bit { at: 192 }, Selector::Bit { at: 193 }, Selector::Bit { at: 194 }];

fn bit_shift() -> Vec<Selector> {
    (192..198).map(|at| Selector::Bit { at }).chain([Selector::OneHot { at: 272, vars: 2 }]).collect()
}

fn instances() -> Vec<(Routing, Vec<Selector>)> {
    vec![
        (Routing::Shift64, ONE_HOT_SHIFT.to_vec()),
        (Routing::Shift64, bit_shift()),
        (Routing::Shift32, vec![Selector::OneHot { at: 256, vars: 4 }, Selector::OneHot { at: 272, vars: 3 }]),
        (Routing::Store64, ONE_HOT_STORE.to_vec()),
    ]
}

fn fixture(routing: Routing, selectors: Vec<Selector>, seed: u8) -> (Layout, BinaryRouterCo, Vec<u64>) {
    fixture_in(Layout::new(&[("other", 9), ("host", 6 + 3 + LANE_VARS)]).unwrap(), routing, selectors, seed)
}

/// Lanes past `LIVE` repeat lane `LIVE`, and of a lane only words `0 .. 5` and word 7 are committed.
const LIVE: usize = 40;

fn tiled_fixture(routing: Routing, selectors: Vec<Selector>, seed: u8) -> (Layout, BinaryRouterCo, Vec<u64>) {
    let lanes = Axis::repeat(LANE_VARS, LIVE);
    let layout = Layout::tiled_parts(&[("other", &[&[Axis::whole(3)]]), ("host", &[&[Axis::zero(3, 5), lanes], &[Axis::only(3, 7), lanes]])]).unwrap();
    assert!(layout.committed_words() < layout.words());
    let (layout, co, mut words) = fixture_in(layout, routing, selectors, seed);
    let host = &mut words[layout.word_range(co.host.seg)];
    host.chunks_exact_mut(8).for_each(|lane| lane[5..7].fill(0));
    let last: Vec<u64> = host[8 * LIVE..8 * (LIVE + 1)].to_vec();
    host[8 * LIVE..].chunks_exact_mut(8).for_each(|lane| lane.copy_from_slice(&last));
    (layout, co, words)
}

fn fixture_in(layout: Layout, routing: Routing, selectors: Vec<Selector>, seed: u8) -> (Layout, BinaryRouterCo, Vec<u64>) {
    let host = LaneHost { seg: layout.id("host").unwrap(), word_vars: 3, lane_vars: LANE_VARS };
    let co = BinaryRouterCo::new(&layout, host, routing, 0, (1..=routing.sources()).collect(), selectors).unwrap();
    let mut rng = XofRng::from_seed([seed; 32]);
    let mut words = vec![0u64; layout.words()];
    words[layout.word_range(host.seg)].fill_with(|| rng.next_u64());
    for (j, lane) in words[layout.word_range(host.seg)].chunks_exact_mut(8).enumerate() {
        let r = rng.next_u64() as usize;
        let h = match routing {
            Routing::Shift64 => r % 256,
            Routing::Shift32 => r % 128,
            Routing::Store64 => {
                let log = r % 4;
                Routing::store(log, (r >> 8) % (9 - (1 << log)))
            }
        };
        co.select(lane, h);
        if j % 7 == 3 {
            // An idle lane: a clear one-hot field, output zero.
            let Some(Selector::OneHot { at, vars }) = co.selectors.iter().find(|s| matches!(s, Selector::OneHot { .. })) else { unreachable!() };
            lane[at / 64] &= !(((1u64 << (1 << vars)) - 1) << (at % 64));
        }
        co.solve(lane);
    }
    (layout, co, words)
}

fn run<E: MulField>(layout: &Layout, words: &[u64], co: &BinaryRouterCo<E>) -> Result<(), String> {
    let (target, dest) = (BinTarget::Everyday80, Destination::Offchain);
    let mut t = BinTranscript::new(b"router");
    let mut sp = SlabProver::commit(layout.clone(), words.to_vec(), target, dest, b"", &mut t).unwrap().over::<E>();
    let proof = sp.run(co, &mut XofRng::from_seed([1; 32]), &mut t).map_err(|e| format!("prove: {e:?}"))?;
    let opening = sp.open(&mut t).unwrap();
    assert_eq!(BinaryRouterProof::<E>::decode(&proof.to_bytes()).as_ref(), Some(&proof));
    let mut t = BinTranscript::new(b"router");
    let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, target, dest, b"", &mut t).unwrap().over::<E>();
    sv.run(co, &proof, &mut t).map_err(|e| format!("run: {e:?}"))?;
    sv.finish(&opening, &mut t).map_err(|e| format!("finish: {e:?}"))
}

fn accepts_and_claims<E: MulField>() {
    for (routing, selectors) in instances() {
        let (layout, co, words) = fixture(routing, selectors, 3);
        let co = co.over::<E>();
        run(&layout, &words, &co).unwrap();
        let (_, claims) = co.prove(&Bits { layout: &layout, words: &words }, &mut XofRng::from_seed([1; 32]), &mut BinTranscript::new(b"c")).unwrap();
        assert_eq!(claims.len(), 1 + co.values());
        for (z, v) in &claims {
            assert_eq!(mle_eval_bits(&words, z), *v);
        }
    }
}

#[test]
fn shifts_and_stores_at_192() {
    accepts_and_claims::<BinExt192>();
}

#[test]
fn shifts_and_stores_at_320() {
    accepts_and_claims::<BinExt>();
}

/// A true table's proof with any one bit changed does not decode or is refused before the opening.
fn refuses_changed_proofs<E: MulField>() {
    let (target, dest) = (BinTarget::Everyday80, Destination::Offchain);
    for (routing, selectors) in instances() {
        let (layout, co, words) = fixture(routing, selectors, 3);
        let co = co.over::<E>();
        let mut t = BinTranscript::new(b"router");
        let mut sp = SlabProver::commit(layout.clone(), words, target, dest, b"", &mut t).unwrap().over::<E>();
        let proof = sp.run(&co, &mut XofRng::from_seed([1; 32]), &mut t).unwrap();
        let commitment = sp.open(&mut t).unwrap().commitment;
        let verify = |proof: &BinaryRouterProof<E>| {
            let mut t = BinTranscript::new(b"router");
            let mut sv = SlabVerifier::new(layout.clone(), &commitment, target, dest, b"", &mut t).unwrap().over::<E>();
            sv.run(&co, proof, &mut t).is_ok()
        };
        assert!(verify(&proof));
        let bytes = proof.to_bytes();
        for at in (0..bytes.len()).step_by(5) {
            let mut bad = bytes.clone();
            bad[at] ^= 1 << (at % 8);
            assert!(!BinaryRouterProof::<E>::decode(&bad).is_some_and(|p| verify(&p)), "{routing:?} byte {at}");
        }
    }
}

#[test]
fn changed_proofs_are_refused() {
    refuses_changed_proofs::<BinExt192>();
    refuses_changed_proofs::<BinExt>();
}

/// A lane whose output is not its routing is refused where the routing rounds end.
fn refuses_wrong_outputs<E: MulField>() {
    let start = 8 * 9;
    // An arithmetic shift of a negative word filled with zeros, and one bit of the fill clear.
    for selectors in [ONE_HOT_SHIFT.to_vec(), bit_shift()] {
        let (layout, co, words) = fixture(Routing::Shift64, selectors, 3);
        let co = co.over::<E>();
        let base = layout.word_range(co.host.seg).start + start;
        let mut lane = words[base..base + 8].to_vec();
        lane[1] |= 1 << 63;
        co.select(&mut lane, Routing::shift(ShiftKind::ArithmeticRight, 9));
        co.solve(&mut lane);
        assert_eq!(lane[0], ((lane[1] as i64) >> 9) as u64);
        for output in [lane[0], lane[1] >> 9, lane[0] ^ 1 << 55, lane[0] ^ 1] {
            let mut table = words.clone();
            table[base..base + 8].copy_from_slice(&lane);
            table[base] = output;
            let got = run(&layout, &table, &co);
            if output == lane[0] { got.unwrap() } else { assert_eq!(got.unwrap_err(), "run: Coprocessor(Route)") }
        }
    }
    // A rotation whose wrapped bits are missing.
    let (layout, co, words) = fixture(Routing::Shift64, bit_shift(), 3);
    let co = co.over::<E>();
    let base = layout.word_range(co.host.seg).start + start;
    let mut lane = words[base..base + 8].to_vec();
    lane[1] = 0xF000_0000_0000_0001;
    co.select(&mut lane, Routing::shift(ShiftKind::RotateLeft, 4));
    co.solve(&mut lane);
    assert_eq!(lane[0], 0x1F);
    let mut table = words.clone();
    table[base..base + 8].copy_from_slice(&lane);
    run(&layout, &table, &co).unwrap();
    table[base] = 0x10;
    assert_eq!(run(&layout, &table, &co).unwrap_err(), "run: Coprocessor(Route)");
    // A halfword store that also changes a byte outside its lane, and one that skips a byte inside.
    let (layout, co, words) = fixture(Routing::Store64, ONE_HOT_STORE.to_vec(), 3);
    let co = co.over::<E>();
    let base = layout.word_range(co.host.seg).start + start;
    let mut lane = words[base..base + 8].to_vec();
    (lane[1], lane[2]) = (0x1111_2222_3333_4444, 0xAAAA_BBBB_CCCC_DDDD);
    co.select(&mut lane, Routing::store(1, 4));
    co.solve(&mut lane);
    assert_eq!(lane[1] ^ lane[0], 0x1111_DDDD_3333_4444);
    for output in [lane[0], lane[0] ^ 0xFF << 48, lane[0] ^ 0xFF << 24, lane[0] & !(0xFF << 32)] {
        let mut table = words.clone();
        table[base..base + 8].copy_from_slice(&lane);
        table[base] = output;
        let got = run(&layout, &table, &co);
        if output == lane[0] { got.unwrap() } else { assert_eq!(got.unwrap_err(), "run: Coprocessor(Route)") }
    }
}

#[test]
fn wrong_fill_and_clobbered_bytes_are_refused_at_192() {
    refuses_wrong_outputs::<BinExt192>();
}

#[test]
fn wrong_fill_and_clobbered_bytes_are_refused_at_320() {
    refuses_wrong_outputs::<BinExt>();
}

/// Two or three amounts at once, with the output their routings sum to: the routing identity holds in
/// every lane, and the collision terms refuse the selector.
fn refuses_two_amounts<E: MulField>() {
    let (layout, co, words) = fixture(Routing::Shift64, ONE_HOT_SHIFT.to_vec(), 3);
    let co = co.over::<E>();
    let base = layout.word_range(co.host.seg).start + 8 * 9;
    for extra in [0b10u64, 0b110] {
        let mut table = words.clone();
        let lane = &mut table[base..base + 8];
        co.select(lane, Routing::shift(ShiftKind::Left, 0));
        lane[4] |= extra;
        co.solve(lane);
        let x = lane[1];
        assert_eq!(lane[0], (0..3).filter(|s| (1 | extra) >> s & 1 == 1).fold(0, |y, s| y ^ x << s));
        assert_eq!(run(&layout, &table, &co).unwrap_err(), "run: Coprocessor(Lane)");
    }
}

#[test]
fn two_amounts_at_once_are_refused() {
    refuses_two_amounts::<BinExt192>();
    refuses_two_amounts::<BinExt>();
}

/// One hiding run over `E`, from commitment to verdict. With `keeps_false` the prover goes on when a
/// check fails of its pads.
fn run_hiding<E: MulField>(layout: &Layout, table: &[u64], co: &BinaryRouterCo<E>, keeps_false: bool) -> Result<(), String> {
    let shapes = vec![co.hidden_shape(layout).mask_shape()];
    let (profile, plan) = (BinZkProfile::Everyday80, PlanChoice::Table(Destination::Offchain));
    let mut rng = XofRng::from_seed([0x51; 32]);
    for _ in 0..16 {
        let mut t = BinTranscript::new(b"hiding-router");
        let mut sp = ZkSlabProver::<E>::commit_uniform_at(layout.clone(), table, &shapes, b"stmt", profile, &plan, &mut rng, &mut t).map_err(|e| format!("prove: {e:?}"))?;
        KEEP_FALSE.set(keeps_false);
        let proof = sp.run_hidden(co, &mut rng, &mut t);
        KEEP_FALSE.set(false);
        let proof = proof.map_err(|e| format!("prove: {e:?}"))?;
        let opening = match sp.open_slab(&mut t) {
            Err(ZkSlabError::GeneralPosition) => continue,
            opening => opening.map_err(|e| format!("prove: {e:?}"))?,
        };
        let mut t = BinTranscript::new(b"hiding-router");
        let mut sv = ZkSlabVerifier::<E>::new_for_opening(layout.clone(), &shapes, &opening, b"stmt", profile, &plan, &mut t).map_err(|e| format!("run: {e:?}"))?;
        sv.run_hidden(co, &proof, &mut t).map_err(|e| format!("run: {e:?}"))?;
        return sv.finish_slab(&opening, &mut t).map_err(|e| format!("finish: {e:?}"));
    }
    Err("prove: GeneralPosition".into())
}

/// Whole and tiled hosts, transparent and hiding: the true table is accepted, and one with an output
/// bit of the last distinct lane changed is refused.
fn every_mode_and_layout<E: MulField>() {
    for (routing, selectors) in instances() {
        for make in [fixture, tiled_fixture] {
            let (layout, co, table) = make(routing, selectors.clone(), 5);
            let co = co.over::<E>();
            run(&layout, &table, &co).unwrap();
            run_hiding(&layout, &table, &co, false).unwrap();
            let mut bad = table;
            // The repeated lanes change with the lane they repeat, so that the table stays one of the layout's.
            bad[layout.word_range(co.host.seg)].chunks_exact_mut(8).skip(LIVE).for_each(|lane| lane[0] ^= 1 << 17);
            assert_eq!(run(&layout, &bad, &co).unwrap_err(), "run: Coprocessor(Route)");
            assert_eq!(run_hiding(&layout, &bad, &co, false).unwrap_err(), "prove: Masks");
            let refused = run_hiding(&layout, &bad, &co, true).unwrap_err();
            assert!(refused.starts_with("finish: "), "{refused}");
        }
    }
}

#[test]
fn every_mode_and_layout_at_192() {
    every_mode_and_layout::<BinExt192>();
}

#[test]
fn every_mode_and_layout_at_320() {
    every_mode_and_layout::<BinExt>();
}

#[test]
fn routers_run_hiding() {
    for (routing, selectors) in instances() {
        let (layout, co, a) = fixture(routing, selectors.clone(), 3);
        let (_, _, b) = fixture(routing, selectors, 4);
        let proof = harness::run(&layout, &a, &co, harness::Variant::default()).unwrap();
        assert_eq!(proof.inner().elements().len(), co.hidden_shape(&layout).sends);
        assert_eq!(proof.products().len(), co.hidden_shape(&layout).products);
        harness::one_view_two_witnesses(&layout, &co, &a, &b, &|p| p.elements());
        let mut bad = a;
        bad[layout.word_range(co.host.seg).start] ^= 1 << 17;
        harness::false_table_outcomes(&layout, &bad, &co, 0);
    }
}

#[test]
fn shapes_outside_the_lane_are_refused() {
    let (layout, co, _) = fixture(Routing::Shift64, bit_shift(), 3);
    let new = |routing, output, sources: &[usize], selectors: &[Selector]| BinaryRouterCo::new(&layout, co.host, routing, output, sources.to_vec(), selectors.to_vec());
    assert!(new(Routing::Shift64, 0, &[1], &ONE_HOT_SHIFT).is_ok());
    assert_eq!(new(Routing::Shift64, 8, &[1], &ONE_HOT_SHIFT).unwrap_err(), RouterError::Shape);
    assert_eq!(new(Routing::Shift64, 0, &[1, 2], &ONE_HOT_SHIFT).unwrap_err(), RouterError::Shape);
    assert_eq!(new(Routing::Shift64, 0, &[1], &ONE_HOT_SHIFT[..2]).unwrap_err(), RouterError::Shape);
    assert_eq!(new(Routing::Store64, 0, &[1, 2], &ONE_HOT_SHIFT).unwrap_err(), RouterError::Shape);
    let misaligned = [Selector::OneHot { at: 257, vars: 3 }, ONE_HOT_SHIFT[1], ONE_HOT_SHIFT[2]];
    assert_eq!(new(Routing::Shift64, 0, &[1], &misaligned).unwrap_err(), RouterError::Shape);
}

#[test]
fn low_word_and_increment_known_answers() {
    let x = 0x12345678_80000003;
    for (kind, s, want) in [(ShiftKind::ArithmeticRight, 31, 0xffff_ffff), (ShiftKind::Right, 31, 1), (ShiftKind::Left, 1, 6)] {
        assert_eq!(Routing::Shift32.apply(&[x], Routing::shift32(kind, s)), want);
    }
    assert_eq!(Routing::Store64.apply(&[x, 0xaabb], Routing::store(1, 4)), 0xfcc3_00000000);
    for s in 0..32 {
        for (k, y) in KINDS.into_iter().zip([(x as u32) << s, (x as u32) >> s, ((x as i32) >> s) as u32, (x as u32).rotate_left(s)]) {
            assert_eq!(Routing::Shift32.apply(&[x], Routing::shift32(k, s as usize)), u64::from(y));
        }
    }
}

#[test]
fn virtual_output_reduces_to_inputs_only() {
    for (routing, selectors) in instances() {
        let (layout, co, mut words) = fixture(routing, selectors, 91);
        let co = co.over::<BinExt192>();
        let p = BinTranscript::new(b"outer").challenge_fields::<BinExt192>(6 + LANE_VARS);
        let y = mle_eval_bits(&words, &co.host.lift(&layout, 0, &p[..6], &p[6..]));
        for lane in words[layout.word_range(co.host.seg)].chunks_exact_mut(8) {
            lane[0] = 0;
        }
        let claim = (p.clone(), y);
        let tx = || BinTranscript::new(b"external");
        let table = Bits { layout: &layout, words: &words };
        let (proof, claims) = co.prove_at(&table, &claim, &mut tx()).unwrap();
        assert_eq!(claims.len(), co.values());
        assert_eq!(co.verify_at(&layout, &claim, &proof, &mut tx()).unwrap(), claims);
        for (z, value) in claims {
            assert_eq!(mle_eval_bits(&words, &z), value);
        }
        let wrong = (p, y + BinExt192::ONE);
        assert!(co.verify_at(&layout, &wrong, &proof, &mut tx()).is_err());
        let (bad, _) = co.prove_at(&table, &wrong, &mut tx()).unwrap();
        assert!(co.verify_at(&layout, &wrong, &bad, &mut tx()).is_err());
    }
}
