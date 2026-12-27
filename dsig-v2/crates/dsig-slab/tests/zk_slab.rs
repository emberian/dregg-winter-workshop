//! The zero-knowledge hiding spine end to end (`ZKU1`, `run_hidden`) on a
//! word system with its wiring: honest proofs verify under both `Everyday80` and
//! `Standard128` (`QROM-128`), and a wrong wire, wrong public input, tampered batch value, swapped
//! commitment, swapped PCS opening, bad PoW nonce, flipped Merkle fiber/sibling, and profile
//! downgrade are each rejected.

use dsig_binfield::{BinExt, BinTranscript, BinZkProfile, GF2_64};
use dsig_field::rng::XofRng;
use dsig_slab::Layout;
use dsig_slab::hidden::Coprocessor;
use dsig_slab::wiring::Wiring;
use dsig_slab::word_ops::{ShiftOp, WordAndCo, WordLin, WordSystem};
use dsig_slab::zk::{ZkSlabError, ZkSlabOpening, ZkSlabProver, ZkSlabVerifier, ZkUniformOpening};

struct Setup {
    sys: WordSystem,
    layout: Layout,
    inputs: Vec<u64>,
    witness: Vec<u64>,
}

fn setup() -> Setup {
    let mut sys = WordSystem::new(32);
    let mut rng = XofRng::from_seed([4; 32]);
    let inputs: Vec<u64> = (0..8).map(|_| rng.next_u64()).collect();
    let mut witness = vec![0u64; 32];
    witness[..8].copy_from_slice(&inputs);
    for r in 8..31usize {
        let a = (r - 8) % 8;
        let b = (r - 5) % r;
        let rot = ((r * 5) % 63 + 1) as u8;
        sys.push_lin(
            &WordLin::word(a),
            &WordLin::word(b),
            &WordLin::word(r).xor_with(&WordLin::shifted(a, ShiftOp::Rotr64(rot))),
        );
        witness[r] = (witness[a] & witness[b]) ^ witness[a].rotate_right(u32::from(rot));
    }
    witness[31] = witness[8];
    assert!(sys.eval_check(&witness));
    let layout = Layout::new(&[("prog", WordAndCo::segment_vars(&sys))]).unwrap();
    Setup { sys, layout, inputs, witness }
}

fn wiring(s: &Setup, co: &WordAndCo<'_>, public: &[u64]) -> Wiring {
    let mut w = Wiring::default();
    w.equal_run(co.bit_position(&s.layout, 8, 0), co.bit_position(&s.layout, 31, 0), 64);
    for (r, &val) in public.iter().enumerate() {
        w.fix_word(co.bit_position(&s.layout, r, 0), val, 64);
    }
    w
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Tamper {
    None,
    BatchValue,
    Commitments,
    PcsOpening,
    BadPow,
    FlippedFiber,
    FlippedSibling,
    TwiceOnOneSegment,
}

fn prove_once(s: &Setup, data: &[u64], public: &[u64], profile: BinZkProfile, seed: u8) -> ZkUniformOpening {
    let co = WordAndCo::new(&s.layout, "prog", &s.sys).unwrap();
    let w = wiring(s, &co, public);
    let shapes = vec![co.hidden_shape(&s.layout).mask_shape(), w.hidden_shape(&s.layout).mask_shape()];
    let mut rng = XofRng::from_seed([seed; 32]);
    for _ in 0..16 {
        let mut t = BinTranscript::new(b"zk-spine-test");
        let mut p = ZkSlabProver::commit_uniform(s.layout.clone(), data, &shapes, b"stmt", profile, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut rng, &mut t).unwrap();
        p.run_hidden(&co, &mut rng, &mut t).unwrap();
        p.run_hidden(&w, &mut rng, &mut t).unwrap();
        match p.open_uniform(&mut t) {
            Ok(o) => return o,
            Err(ZkSlabError::GeneralPosition) => continue,
            Err(e) => panic!("unexpected open error: {e:?}"),
        }
    }
    panic!("GeneralPosition retries exhausted");
}

fn run_t(
    s: &Setup,
    data: Vec<u64>,
    public: &[u64],
    profile: BinZkProfile,
    tamper: Tamper,
) -> Result<(usize, usize), String> {
    let co = WordAndCo::new(&s.layout, "prog", &s.sys).unwrap();
    let w = wiring(s, &co, public);
    let twice = tamper == Tamper::TwiceOnOneSegment;
    let mut shapes = vec![co.hidden_shape(&s.layout).mask_shape()];
    if twice {
        shapes.push(co.hidden_shape(&s.layout).mask_shape());
    }
    shapes.push(w.hidden_shape(&s.layout).mask_shape());
    let mut rng = XofRng::from_seed([9; 32]);
    let (cp, cp2, wp, mut opening) = {
        let mut out = None;
        for _ in 0..16 {
            let mut t = BinTranscript::new(b"zk-spine-test");
            let mut p = ZkSlabProver::commit_uniform(s.layout.clone(), &data, &shapes, b"stmt", profile, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut rng, &mut t)
                .map_err(|e| format!("commit: {e:?}"))?;
            let cp = p.run_hidden(&co, &mut rng, &mut t).map_err(|e| format!("prove circuit: {e:?}"))?;
            let cp2 = if twice {
                Some(p.run_hidden(&co, &mut rng, &mut t).map_err(|e| format!("prove circuit again: {e:?}"))?)
            } else {
                None
            };
            let wp = p.run_hidden(&w, &mut rng, &mut t).map_err(|e| format!("prove wiring: {e:?}"))?;
            match p.open_uniform(&mut t) {
                Ok(o) => {
                    out = Some((cp, cp2, wp, o));
                    break;
                }
                Err(ZkSlabError::GeneralPosition) => continue,
                Err(e) => return Err(format!("open: {e:?}")),
            }
        }
        out.ok_or_else(|| "open: GeneralPosition".to_string())?
    };

    let opening_bytes = opening.to_bytes();
    assert_eq!(opening_bytes.len(), opening.byte_len());
    assert_eq!(ZkUniformOpening::from_bytes(&opening_bytes), Some(opening.clone()));
    assert_eq!(ZkSlabOpening::from_bytes(&opening_bytes), Some(ZkSlabOpening::Uniform(opening.clone())));
    assert_eq!(opening.profile(), profile);

    let opening_size = opening.byte_len();
    let total_size = cp.inner().byte_len() + cp.added_bytes() + wp.inner().byte_len() + wp.added_bytes() + opening_size;
    let setup_opening = opening.clone();
    match tamper {
        Tamper::None | Tamper::TwiceOnOneSegment => {}
        Tamper::BatchValue => opening.batch.value ^= BinExt::ONE,
        Tamper::Commitments => opening.commitment = prove_once(s, &data, public, profile, 21).commitment,
        Tamper::PcsOpening => opening.pcs = prove_once(s, &data, public, profile, 22).pcs,
        Tamper::BadPow => opening.pcs.pow_nonce ^= 1,
        Tamper::FlippedFiber => opening.pcs.openings[0].base_fibers[0] ^= GF2_64::ONE,
        Tamper::FlippedSibling => opening.pcs.openings[0].siblings[0][0] ^= 1,
    }
    let mut t = BinTranscript::new(b"zk-spine-test");
    let mut v = ZkSlabVerifier::new_uniform(s.layout.clone(), &shapes, &setup_opening, b"stmt", profile, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut t)
        .map_err(|e| format!("init: {e:?}"))?;
    v.run_hidden(&co, &cp, &mut t).map_err(|e| format!("circuit: {e:?}"))?;
    if let Some(cp2) = &cp2 {
        v.run_hidden(&co, cp2, &mut t).map_err(|e| format!("circuit again: {e:?}"))?;
    }
    v.run_hidden(&w, &wp, &mut t).map_err(|e| format!("wiring: {e:?}"))?;
    v.finish_uniform(&opening, &mut t).map_err(|e| format!("finish: {e:?}"))?;
    Ok((total_size, opening_size))
}

fn honest(s: &Setup) -> Vec<u64> {
    let co = WordAndCo::new(&s.layout, "prog", &s.sys).unwrap();
    let mut data = vec![0u64; s.layout.words()];
    co.fill(&s.layout, &s.witness, &mut data);
    data
}

#[test]
fn honest_proofs_verify_and_tampering_is_rejected() {
    let s = setup();
    let data = honest(&s);

    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        let start = std::time::Instant::now();
        let (total, opening) = run_t(&s, data.clone(), &s.inputs, profile, Tamper::None).unwrap();
        println!(
            "zk uniform spine ({profile:?}), 23 word rows: total={total} B (opening={opening} B), prove+verify {:?}",
            start.elapsed()
        );
    }

    // A wrong output word that nothing reads: every copy holds, its row equation does not.
    let co = WordAndCo::new(&s.layout, "prog", &s.sys).unwrap();
    let mut bad = data.clone();
    let p = co.bit_position(&s.layout, 30, 17);
    bad[p / 64] ^= 1 << (p % 64);
    let err = run_t(&s, bad, &s.inputs, BinZkProfile::Everyday80, Tamper::None).unwrap_err();
    assert!(err.starts_with("prove circuit: Masks"), "{err}");

    // The verifier's public inputs differ in one bit.
    let mut public = s.inputs.clone();
    public[7] ^= 1;
    let err = run_t(&s, data.clone(), &public, BinZkProfile::Everyday80, Tamper::None).unwrap_err();
    assert!(err.starts_with("prove wiring: Masks"), "{err}");

    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        assert!(run_t(&s, data.clone(), &s.inputs, profile, Tamper::BatchValue).unwrap_err().starts_with("finish: Pcs("));
        assert!(run_t(&s, data.clone(), &s.inputs, profile, Tamper::BadPow).unwrap_err().starts_with("finish: Pcs("));
        assert!(run_t(&s, data.clone(), &s.inputs, profile, Tamper::FlippedFiber).unwrap_err().starts_with("finish: Pcs("));
        assert!(run_t(&s, data.clone(), &s.inputs, profile, Tamper::FlippedSibling).unwrap_err().starts_with("finish: Pcs("));
    }
}

#[test]
fn regression_commitments_swapped_after_the_challenges() {
    let s = setup();
    let err = run_t(&s, honest(&s), &s.inputs, BinZkProfile::Everyday80, Tamper::Commitments).unwrap_err();
    assert_eq!(err, "finish: Commitment");
}

#[test]
fn regression_pcs_opening_of_another_proof() {
    let s = setup();
    let err = run_t(&s, honest(&s), &s.inputs, BinZkProfile::Everyday80, Tamper::PcsOpening).unwrap_err();
    assert!(err.starts_with("finish: Pcs("), "{err}");
}

#[test]
fn profile_downgrade_is_rejected_by_verifier() {
    let s = setup();
    let data = honest(&s);
    let co = WordAndCo::new(&s.layout, "prog", &s.sys).unwrap();
    let w = wiring(&s, &co, &s.inputs);
    let shapes = vec![co.hidden_shape(&s.layout).mask_shape(), w.hidden_shape(&s.layout).mask_shape()];

    let opening_80 = prove_once(&s, &data, &s.inputs, BinZkProfile::Everyday80, 13);
    let err_down = ZkSlabVerifier::new_uniform(
        s.layout.clone(),
        &shapes,
        &opening_80,
        b"stmt",
        BinZkProfile::Standard128,
        &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain),
        &mut BinTranscript::new(b"zk-spine-test"),
    )
    .err();
    assert_eq!(err_down, Some(ZkSlabError::ProfileMismatch));

    let opening_128 = prove_once(&s, &data, &s.inputs, BinZkProfile::Standard128, 14);
    let err_up = ZkSlabVerifier::new_uniform(
        s.layout.clone(),
        &shapes,
        &opening_128,
        b"stmt",
        BinZkProfile::Everyday80,
        &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain),
        &mut BinTranscript::new(b"zk-spine-test"),
    )
    .err();
    assert_eq!(err_up, Some(ZkSlabError::ProfileMismatch));
}

#[test]
fn a_second_run_on_one_segment_verifies_in_uniform_mode() {
    let s = setup();
    run_t(&s, honest(&s), &s.inputs, BinZkProfile::Everyday80, Tamper::TwiceOnOneSegment).unwrap();
}

/// `WordSystem::tile_lanes` writes the copies as one `UniformWordBlock`. Its rows are the base
/// system's rows on every slot (`unrolled`), a satisfying slot-by-slot witness proves in
/// `WordAndCo` (`run_hidden` + `Uniform`) and verifies, and a broken row in one slot is rejected.
#[test]
fn tiled_lanes_are_one_block_with_the_rows_of_every_slot() {
    let mut base = WordSystem::new(5);
    base.push_lin(&WordLin::word(0), &WordLin::word(1), &WordLin::word(2));
    base.push_lin(
        &WordLin::shifted(0, ShiftOp::Rotr64(9)).xor_with(&WordLin::shifted(1, ShiftOp::Srl(3))),
        &WordLin::from_const(u64::MAX),
        &WordLin::word(3),
    );
    base.push_lin(&WordLin::word(4), &WordLin::from_const(!1u64), &WordLin::zero());
    let lane_vars = 4;
    let tiled = base.tile_lanes(lane_vars);
    assert!(tiled.terms.is_empty() && tiled.consts.is_empty() && tiled.blocks.len() == 1);
    let stride = 1usize << base.transparent_word_vars();
    assert_eq!(tiled.word_count, stride << lane_vars);
    assert_eq!(WordAndCo::segment_vars(&tiled), base.transparent_word_vars() + lane_vars + 6);

    let mut rng = XofRng::from_seed([0x5a; 32]);
    let mut wit = vec![0u64; tiled.word_count];
    for slot in 0..1usize << lane_vars {
        let (x, y) = (rng.next_u64(), rng.next_u64());
        let w = &mut wit[slot * stride..];
        w[..5].copy_from_slice(&[x, y, x & y, x.rotate_right(9) ^ (y >> 3), (slot & 1) as u64]);
        w[5] = rng.next_u64();
    }
    assert!(tiled.eval_check(&wit) && tiled.unrolled().eval_check(&wit));
    let unrolled = tiled.unrolled();
    assert_eq!(unrolled.num_rows(), base.num_rows() << lane_vars);
    for slot in 0..1usize << lane_vars {
        for row in 0..base.num_rows() {
            let got = unrolled.eval_flat_row(slot * base.num_rows() + row, &wit);
            let want = base.eval_flat_row(row, &wit[slot * stride..slot * stride + base.word_count]);
            assert_eq!(got, want, "slot {slot} row {row}");
        }
    }

    let layout = Layout::new(&[("tiled", WordAndCo::segment_vars(&tiled)), ("other", 9)]).unwrap();
    let co = WordAndCo::new(&layout, "tiled", &tiled).unwrap();
    let shapes = vec![co.hidden_shape(&layout).mask_shape()];
    let prove_verify = |wit: &[u64]| -> Result<(), String> {
        let mut data = vec![0u64; layout.words()];
        co.fill(&layout, wit, &mut data);
        let mut rng = XofRng::from_seed([0x42; 32]);
        let mut tp = BinTranscript::new(b"zk-tiled");
        let mut p = ZkSlabProver::commit_uniform(layout.clone(), &data, &shapes, b"stmt", dsig_binfield::BinZkProfile::Everyday80, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut rng, &mut tp).unwrap();
        let proof = p.run_hidden(&co, &mut rng, &mut tp).map_err(|e| format!("{e:?}"))?;
        let opening = p.open_uniform(&mut tp).map_err(|e| format!("{e:?}"))?;
        let mut tv = BinTranscript::new(b"zk-tiled");
        let mut v = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &opening, b"stmt", dsig_binfield::BinZkProfile::Everyday80, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut tv).map_err(|e| format!("{e:?}"))?;
        v.run_hidden(&co, &proof, &mut tv).map_err(|e| format!("{e:?}"))?;
        v.finish_uniform(&opening, &mut tv).map_err(|e| format!("{e:?}"))
    };
    prove_verify(&wit).unwrap();
    for (slot, word, bit) in [(11usize, 2usize, 17u32), (6, 1, 5), (9, 4, 1)] {
        let mut bad = wit.clone();
        bad[slot * stride + word] ^= 1u64 << bit;
        assert!(!tiled.eval_check(&bad));
        assert!(prove_verify(&bad).is_err(), "slot {slot} word {word} bit {bit}");
    }
    let mut pad = wit.clone();
    pad[3 * stride + 6] ^= 1;
    prove_verify(&pad).unwrap();
}

#[test]
fn direct_prefix_slab_binds_the_real_coprocessors_and_bank() {
    use dsig_slab::zk::{PlanChoice, direct::DirectOpening};
    use dsig_binfield::{BinPcsParams, BinTarget};
    let s = setup();
    let data = honest(&s);
    let co = WordAndCo::new(&s.layout, "prog", &s.sys).unwrap();
    let w = wiring(&s, &co, &s.inputs);
    let shapes = vec![co.hidden_shape(&s.layout).mask_shape(), w.hidden_shape(&s.layout).mask_shape()];
    let profile = BinZkProfile::Standard128;
    let choice = PlanChoice::Pinned(BinPcsParams::for_target(20, BinTarget::Qrom128).unwrap());
    let mut rng = XofRng::from_seed([38; 32]);
    let tx = || BinTranscript::new(b"direct-slab-test");
    let mut tp = tx();
    let mut p = ZkSlabProver::commit_direct(s.layout.clone(), &data, &shapes, b"stmt", profile, &choice, &mut rng, &mut tp).unwrap();
    let cp = p.run_hidden(&co, &mut rng, &mut tp).unwrap();
    let wp = p.run_hidden(&w, &mut rng, &mut tp).unwrap();
    let opening = p.open_direct(&mut tp).unwrap();
    let bytes = opening.direct_bytes().unwrap();
    assert!(ZkUniformOpening::from_bytes(&bytes).is_none());
    assert!(DirectOpening::from_direct_bytes(&bytes[..bytes.len()-1]).is_none());
    assert!(DirectOpening::from_direct_bytes(&[&bytes[..], &[0]].concat()).is_none());
    let row_count = 8 + 8 + 48 + 8 + opening.batch.byte_len();
    let trace_count = row_count + 8 + 48;
    let unification_count = trace_count + 8 + 320 * 8 + 3 * 40;
    for at in [row_count, trace_count, unification_count, bytes.len() - 8] {
        let mut malformed = bytes.clone();
        malformed[at..at + 8].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(DirectOpening::from_direct_bytes(&malformed).is_none(), "count at {at}");
    }
    assert_eq!(DirectOpening::from_direct_bytes(&bytes).as_ref(), Some(&opening));
    let opening = DirectOpening::from_direct_bytes(&bytes).unwrap();
    let check = |o: &DirectOpening, tv: &mut BinTranscript| {
        let mut v = ZkSlabVerifier::new_direct(s.layout.clone(), &shapes, o, b"stmt", profile, &choice, tv).unwrap();
        v.run_hidden(&co, &cp, tv).unwrap();
        v.run_hidden(&w, &wp, tv).unwrap();
        v.finish_direct(o, tv)
    };
    let mut tv = tx();
    check(&opening, &mut tv).unwrap();
    assert_eq!(tp.challenge_ext(), tv.challenge_ext());
    let mut changed = opening.clone();
    changed.batch.value ^= BinExt::ONE;
    assert!(check(&changed, &mut tx()).is_err());
    let mut changed = opening;
    changed.pcs.zk_blind.as_mut().unwrap().blind_opening.base_fibers[0] ^= GF2_64::ONE;
    assert!(check(&changed, &mut tx()).is_err());
}
