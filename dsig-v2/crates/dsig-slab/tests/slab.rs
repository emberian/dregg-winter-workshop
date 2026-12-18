//! The spine end to end: several coprocessors, one opening, and what each tampering breaks.

use dsig_binfield::{BinExt, BinTarget, BinTranscript};
use dsig_field::Ext5;
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::{State, Variant, stacked_boundary_words};
use dsig_realcrypto::sha256::{H0, compress};
use dsig_realcrypto::sha256_circuit::{FIN_ROW, Sha256Circuit, TABLE};
use dsig_slab::ext5::Ext5Claim;
use dsig_slab::keccak::KeccakCo;
use dsig_slab::piop::{PiopMap, PiopProver, PiopSlabError, PiopVerifier};
use dsig_slab::wiring::{Wiring, WiringError};
use dsig_slab::{Layout, SegId, SlabError, SlabProver, SlabVerifier, Bits};

const TARGET: BinTarget = BinTarget::Qrom128;

fn keccak_table(layout: &Layout, seg: SegId, inputs: &[State]) -> Vec<u64> {
    let outputs: Vec<State> = inputs
        .iter()
        .map(|s| {
            let mut o = *s;
            dsig_field::keccak::keccak_f(&mut o);
            o
        })
        .collect();
    let mut words = vec![0u64; layout.words()];
    words[layout.word_range(seg)].copy_from_slice(&stacked_boundary_words(inputs, &outputs));
    words
}

/// `seam::prove_keccak_bitz` as two coprocessors of the spine, with a second, unrelated segment
/// in the same table.
#[test]
fn keccak_and_an_ext5_claim_share_one_opening() {
    let mut rng = XofRng::from_seed([3; 32]);
    let inputs: Vec<State> = (0..4).map(|_| core::array::from_fn(|_| rng.next_u64())).collect();
    let layout = Layout::new(&[("other", 9), ("keccak", KeccakCo::vars(4))]).unwrap();
    let seg = layout.id("keccak").unwrap();
    let mut words = keccak_table(&layout, seg, &inputs);
    let other = layout.word_range(layout.id("other").unwrap());
    words[other].iter_mut().for_each(|w| *w = rng.next_u64());
    let keccak = KeccakCo { variant: Variant::Keccak24, seg, instances: 4 };
    let r_p: Vec<Ext5> = (0..KeccakCo::vars(4)).map(|_| rng.ext5()).collect();
    let claim = Ext5Claim::of(&Bits { layout: &layout, words: &words }, seg, r_p).unwrap();

    let prove = |words: Vec<u64>, rng: &mut XofRng| {
        let mut t = BinTranscript::new(b"spine-test");
        let mut p = SlabProver::commit(layout.clone(), words, TARGET, dsig_binfield::Destination::Offchain, b"stmt", &mut t).unwrap();
        let gkr = p.run(&keccak, rng, &mut t).unwrap();
        let bitz = p.run(&claim, rng, &mut t).unwrap();
        assert_eq!(p.claims(), 3);
        (gkr, bitz, p.open(&mut t).unwrap())
    };
    let (gkr, bitz, opening) = prove(words.clone(), &mut rng);

    let verify = |statement: &[u8], claim: &Ext5Claim, gkr, bitz, opening: &dsig_slab::SlabOpening| -> Result<(), String> {
        let mut t = BinTranscript::new(b"spine-test");
        let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, statement, &mut t).unwrap();
        v.run(&keccak, gkr, &mut t).map_err(|e| format!("{e:?}"))?;
        v.run(claim, bitz, &mut t).map_err(|e| format!("{e:?}"))?;
        v.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))
    };
    verify(b"stmt", &claim, &gkr, &bitz, &opening).unwrap();
    // A different statement, a different Ext5 value, and a tampered opening are each rejected.
    assert!(verify(b"other", &claim, &gkr, &bitz, &opening).is_err());
    let wrong = Ext5Claim { v_p: claim.v_p + Ext5::ONE, ..claim.clone() };
    assert!(verify(b"stmt", &wrong, &gkr, &bitz, &opening).is_err());
    let mut bad = opening.clone();
    bad.pcs.final_coeffs[0] ^= BinExt::ONE;
    assert!(verify(b"stmt", &claim, &gkr, &bitz, &bad).is_err());

    // A table whose Output half is not Keccak of its Input half: the GKR's claims are then false
    // of the table, and only the opening can notice.
    let mut forged = words;
    let out_bit = layout.position(seg, (1 << (KeccakCo::vars(4) - 1)) + 5);
    forged[out_bit / 64] ^= 1 << (out_bit % 64);
    let claim2 = Ext5Claim::of(&Bits { layout: &layout, words: &forged }, seg, claim.r_p.clone()).unwrap();
    let mut t = BinTranscript::new(b"spine-test");
    let mut p = SlabProver::commit(layout.clone(), forged, TARGET, dsig_binfield::Destination::Offchain, b"stmt", &mut t).unwrap();
    let gkr = p.run(&keccak, &mut rng, &mut t).unwrap();
    let bitz = p.run(&claim2, &mut rng, &mut t).unwrap();
    let opening = p.open(&mut t).unwrap();
    let mut t = BinTranscript::new(b"spine-test");
    let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"stmt", &mut t).unwrap();
    v.run(&keccak, &gkr, &mut t).unwrap();
    v.run(&claim2, &bitz, &mut t).unwrap();
    assert!(v.finish(&opening, &mut t).is_err(), "the batched opening is what binds the coprocessors to the table");
}

/// A tiled layout: a sponge of 5 live instances in 8 slots (the padding instances `Keccak-f(0)`,
/// one committed for all three) and a segment of 20 live words in 32. The coprocessors run on the
/// logical table, the opening proves their claims on the dense table, which is half the logical
/// one; padding that is not the padding instance, a forged output, a tampered opening, a stripped
/// batch and a verifier that does not tile are each refused.
#[test]
fn a_tiled_layout_commits_its_pieces_and_opens_the_logical_claims() {
    use dsig_slab::{Axis, PaddingError};
    let mut rng = XofRng::from_seed([5; 32]);
    let mut inputs: Vec<State> = (0..5).map(|_| core::array::from_fn(|_| rng.next_u64())).collect();
    inputs.resize(8, [0u64; 25]);
    let axes_keccak = [Axis::zero(5, 25), Axis::repeat(3, 5), Axis::whole(1)];
    let axes_other = [Axis::zero(5, 20)];
    let layout = Layout::tiled(&[("other", &axes_other), ("keccak", &axes_keccak)]).unwrap();
    assert_eq!((layout.bit_vars(), layout.committed_vars()), (16, 15));
    let seg = layout.id("keccak").unwrap();
    assert_eq!(layout.segment(seg).vars, KeccakCo::vars(8));
    let mut words = keccak_table(&layout, seg, &inputs);
    let other = layout.word_range(layout.id("other").unwrap());
    words[other.start..other.start + 20].iter_mut().for_each(|w| *w = rng.next_u64());
    let keccak = KeccakCo { variant: Variant::Keccak24, seg, instances: 8 };
    let r_p: Vec<Ext5> = (0..KeccakCo::vars(8)).map(|_| rng.ext5()).collect();
    let claim = Ext5Claim::of(&Bits { layout: &layout, words: &words }, seg, r_p).unwrap();

    let prove = |layout: &Layout, words: Vec<u64>, rng: &mut XofRng| {
        let mut t = BinTranscript::new(b"spine-test");
        let mut p = SlabProver::commit(layout.clone(), words, TARGET, dsig_binfield::Destination::Offchain, b"stmt", &mut t)?;
        let gkr = p.run(&keccak, rng, &mut t).unwrap();
        let bitz = p.run(&claim, rng, &mut t).unwrap();
        Ok::<_, SlabError<core::convert::Infallible>>((gkr, bitz, p.open(&mut t).unwrap()))
    };
    let verify = |layout: &Layout, claim: &Ext5Claim, gkr, bitz, opening: &dsig_slab::SlabOpening| -> Result<(), String> {
        let mut t = BinTranscript::new(b"spine-test");
        let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"stmt", &mut t).map_err(|e| format!("{e:?}"))?;
        v.run(&keccak, gkr, &mut t).map_err(|e| format!("{e:?}"))?;
        v.run(claim, bitz, &mut t).map_err(|e| format!("{e:?}"))?;
        v.finish(opening, &mut t).map_err(|e| format!("{e:?}"))
    };
    let (gkr, bitz, opening) = prove(&layout, words.clone(), &mut rng).unwrap();
    verify(&layout, &claim, &gkr, &bitz, &opening).unwrap();
    assert!(opening.batch.is_some(), "claims on a tiled layout are linear: always batched");
    assert_eq!(opening.batch.as_ref().unwrap().rounds.len(), layout.committed_vars());
    assert_eq!(dsig_slab::SlabOpening::from_bytes(&opening.to_bytes()).as_ref(), Some(&opening));

    // The same segments untiled: a table twice the size, and the tiled proof is not its proof.
    let whole = Layout::new(&[("other", 11), ("keccak", KeccakCo::vars(8))]).unwrap();
    assert_eq!(whole.committed_vars(), 16);
    assert!(verify(&whole, &claim, &gkr, &bitz, &opening).is_err());
    let (wg, wb, wo) = prove(&whole, words.clone(), &mut rng).unwrap();
    verify(&whole, &claim, &wg, &wb, &wo).unwrap();
    assert!(wo.byte_len() > opening.byte_len(), "{} vs {}", wo.byte_len(), opening.byte_len());

    // A padding instance that is not a copy of the first, and set zero padding, are not committed.
    let mut bad = words.clone();
    bad[layout.word_range(seg).start + 32 * 7 + 3] = 1;
    assert_eq!(prove(&layout, bad, &mut rng).err(), Some(SlabError::Padding(PaddingError::Segment(seg))));
    let mut bad = words.clone();
    bad[other.start + 25] = 1;
    assert_eq!(prove(&layout, bad, &mut rng).err(), Some(SlabError::Padding(PaddingError::Segment(layout.id("other").unwrap()))));

    // Tampered opening, stripped batch, a wrong Ext5 value.
    let mut tampered = opening.clone();
    tampered.pcs.final_coeffs[0] ^= BinExt::ONE;
    assert!(verify(&layout, &claim, &gkr, &bitz, &tampered).is_err());
    let mut stripped = opening.clone();
    stripped.batch = None;
    assert!(verify(&layout, &claim, &gkr, &bitz, &stripped).is_err());
    let wrong = Ext5Claim { v_p: claim.v_p + Ext5::ONE, ..claim.clone() };
    assert!(verify(&layout, &wrong, &gkr, &bitz, &opening).is_err());

    // An Output half that is not Keccak of its Input half, in a live instance: the GKR's claims
    // are false of the logical table, and the opening of the dense table refuses them.
    let mut forged = words;
    let out_bit = layout.position(seg, (1 << (KeccakCo::vars(8) - 1)) + 64 * 33 + 5);
    forged[out_bit / 64] ^= 1 << (out_bit % 64);
    let claim2 = Ext5Claim::of(&Bits { layout: &layout, words: &forged }, seg, claim.r_p.clone()).unwrap();
    let mut t = BinTranscript::new(b"spine-test");
    let mut p = SlabProver::commit(layout.clone(), forged, TARGET, dsig_binfield::Destination::Offchain, b"stmt", &mut t).unwrap();
    let gkr = p.run(&keccak, &mut rng, &mut t).unwrap();
    let bitz = p.run(&claim2, &mut rng, &mut t).unwrap();
    let opening = p.open(&mut t).unwrap();
    assert!(verify(&layout, &claim2, &gkr, &bitz, &opening).is_err());
}

/// The opening batches two claims or more into one before `BinPcs`: the batch travels in the
/// opening, is demanded exactly when there are two claims or more, and a false claim, a claim
/// moved, dropped or added, or a stripped batch is rejected.
#[test]
fn the_opening_batches_its_claims_and_rejects_what_does_not_hold() {
    use dsig_binfield::poly::mle_eval_bits;
    use dsig_slab::claim_batch::ClaimBatchError;
    use dsig_slab::{OpeningError, SlabOpening};
    let mut rng = XofRng::from_seed([9; 32]);
    let layout = Layout::new(&[("a", 12), ("b", 10), ("c", 7)]).unwrap();
    let words: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();
    let claims: Vec<(Vec<BinExt>, BinExt)> = ["a", "b", "c", "a"]
        .iter()
        .map(|name| {
            let id = layout.id(name).unwrap();
            let z: Vec<BinExt> = (0..layout.segment(id).vars).map(|_| BinExt::from_gf64(dsig_binfield::GF2_64(rng.next_u64()))).collect();
            let z = layout.lift(id, &z);
            let v = mle_eval_bits(&words, &z);
            (z, v)
        })
        .collect();
    let prove = |claims: &[(Vec<BinExt>, BinExt)]| {
        let mut t = BinTranscript::new(b"spine-batch");
        let mut p = SlabProver::commit(layout.clone(), words.clone(), TARGET, dsig_binfield::Destination::Offchain, b"stmt", &mut t).unwrap();
        p.push_claims(claims.iter().cloned(), &mut t).unwrap();
        p.open(&mut t).unwrap()
    };
    let verify = |claims: &[(Vec<BinExt>, BinExt)], opening: &SlabOpening| {
        let mut t = BinTranscript::new(b"spine-batch");
        let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"stmt", &mut t).unwrap();
        v.push_claims(claims.iter().cloned(), &mut t).unwrap();
        v.finish(opening, &mut t)
    };

    let opening = prove(&claims);
    let batch = opening.batch.as_ref().expect("four claims are batched");
    assert_eq!(batch.rounds.len(), layout.bit_vars());
    assert_eq!(opening.pcs.lane_evals.len(), 1, "BinPcs opens the one reduced claim");
    verify(&claims, &opening).unwrap();
    let bytes = opening.to_bytes();
    assert_eq!(bytes.len(), opening.byte_len());
    assert_eq!(SlabOpening::from_bytes(&bytes).as_ref(), Some(&opening));
    assert!(SlabOpening::from_bytes(&bytes[..bytes.len() - 1]).is_none());

    // One claim: no batch, and a batch is refused.
    let single = prove(&claims[..1]);
    assert!(single.batch.is_none());
    verify(&claims[..1], &single).unwrap();
    assert_eq!(SlabOpening::from_bytes(&single.to_bytes()).as_ref(), Some(&single));
    let padded = SlabOpening { batch: opening.batch.clone(), ..single.clone() };
    assert_eq!(verify(&claims[..1], &padded), Err(OpeningError::Batch(ClaimBatchError::Shape)));
    // Two claims or more: a stripped batch is refused.
    let stripped = SlabOpening { batch: None, ..opening.clone() };
    assert_eq!(verify(&claims, &stripped), Err(OpeningError::Batch(ClaimBatchError::Shape)));
    // An opening that names another commitment than the one the verifier bound.
    let mut other = opening.clone();
    other.commitment.root[0] ^= 1;
    let mut t = BinTranscript::new(b"spine-batch");
    let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"stmt", &mut t).unwrap();
    v.push_claims(claims.iter().cloned(), &mut t).unwrap();
    assert_eq!(v.finish(&other, &mut t), Err(OpeningError::Commitment));

    // A false claim, proved as if true, on the honest table.
    let mut lie = claims.clone();
    lie[2].1 ^= BinExt::ONE;
    assert!(verify(&lie, &prove(&lie)).is_err());
    assert!(verify(&lie, &opening).is_err());
    // A delta moved between two claims.
    let mut moved = claims.clone();
    moved[0].1 ^= BinExt::ONE;
    moved[3].1 ^= BinExt::ONE;
    assert!(verify(&moved, &prove(&moved)).is_err());
    // A dropped claim and an added one.
    assert!(verify(&claims[..3], &opening).is_err());
    let mut more = claims.clone();
    more.push(claims[1].clone());
    assert!(verify(&more, &opening).is_err());
    verify(&more, &prove(&more)).unwrap();
}

/// External claim points pushed through `push_claims` are absorbed where they enter, so neither
/// the single-claim unbatched inside-proof opening nor the batched inside-proof opening accepts an
/// opening proved for one external point `z_a` when verified against another external point `z_b`
/// of the same length (even when both points evaluate to the same true value `0` on the all-zero
/// table, where values alone would be identical!).
#[test]
fn external_claim_points_are_bound_before_an_inside_opening() {
    use dsig_slab::SlabOpening;
    let mut rng = XofRng::from_seed([0x41; 32]);
    let layout = Layout::new(&[("a", 13)]).unwrap();
    // On the all-zero table, every point has true value `0`, so value-only absorption cannot
    // distinguish `z0` from `z1`: only point binding in `push_claims` refuses the point swap.
    let words = vec![0u64; layout.words()];
    let rand_pt = |rng: &mut XofRng| -> Vec<BinExt> {
        (0..layout.bit_vars()).map(|_| BinExt::from_gf64(dsig_binfield::GF2_64(rng.next_u64()))).collect()
    };
    let (z0, z1) = (rand_pt(&mut rng), rand_pt(&mut rng));
    assert_ne!(z0, z1);

    let prove = |claims: &[(Vec<BinExt>, BinExt)]| -> SlabOpening {
        let mut t = BinTranscript::new(b"spine-ext-points");
        let mut p = SlabProver::commit(layout.clone(), words.clone(), TARGET, dsig_binfield::Destination::Offchain, b"stmt", &mut t).unwrap();
        p.push_claims(claims.iter().cloned(), &mut t).unwrap();
        p.open(&mut t).unwrap()
    };
    let verify = |claims: &[(Vec<BinExt>, BinExt)], opening: &SlabOpening| {
        let mut t = BinTranscript::new(b"spine-ext-points");
        let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"stmt", &mut t).unwrap();
        v.push_claims(claims.iter().cloned(), &mut t).unwrap();
        v.finish(opening, &mut t)
    };

    // 1. Single external claim on an untiled layout (no claim batch runs; `pcs::open_bound` binds nothing).
    let single = [(z0.clone(), BinExt::ZERO)];
    let single_swapped = [(z1.clone(), BinExt::ZERO)];
    let single_opening = prove(&single);
    assert!(single_opening.batch.is_none());
    verify(&single, &single_opening).unwrap();
    assert!(verify(&single_swapped, &single_opening).is_err(), "single external claim point swap must be refused");

    // 2. Multiple external claims (inside-proof `BoundClaims` batch absorbs count + values only;
    //    `push_claims` absorbed the points on entry): adaptive false-claim forgery on `m(x) = eq(x, 0)`
    //    (`words[0] = 1`, rest `0`). Without point absorption before `gamma`, a prover probing `gamma`
    //    from `(count = 2, v0 = 1, v1 = 1)` chooses `z1 = (1, 0..0)` (`m~(z1) = 0 != 1`, false) and
    //    `z0 = (gamma, 0..0)` (`m~(z0) = 1 ^ gamma != 1`, false) so `m~(z0) ^ gamma * m~(z1) == 1 ^ gamma`
    //    matches `v0 ^ gamma * v1` identically over `{0,1}^n`!
    let mut indicator = vec![0u64; layout.words()];
    indicator[0] = 1;
    let n = layout.bit_vars();
    let gamma_probe = {
        let mut tp = BinTranscript::new(b"spine-ext-adaptive");
        let _ = SlabProver::commit(layout.clone(), indicator.clone(), TARGET, dsig_binfield::Destination::Offchain, b"stmt", &mut tp).unwrap();
        tp.absorb_count(b"head", 2);
        tp.absorb_ext(b"val", &[BinExt::ONE]);
        tp.absorb_ext(b"val", &[BinExt::ONE]);
        tp.challenge_ext()
    };
    let mut z0_false = vec![BinExt::ZERO; n];
    z0_false[0] = gamma_probe;
    let mut z1_false = vec![BinExt::ZERO; n];
    z1_false[0] = BinExt::ONE;
    assert_ne!(dsig_binfield::poly::mle_eval_bits(&indicator, &z0_false), BinExt::ONE);
    assert_ne!(dsig_binfield::poly::mle_eval_bits(&indicator, &z1_false), BinExt::ONE);
    let adaptive_false = [(z0_false, BinExt::ONE), (z1_false, BinExt::ONE)];
    let forged_opening = {
        let mut t = BinTranscript::new(b"spine-ext-adaptive");
        let mut p = SlabProver::commit(layout.clone(), indicator, TARGET, dsig_binfield::Destination::Offchain, b"stmt", &mut t).unwrap();
        p.push_claims(adaptive_false.iter().cloned(), &mut t).unwrap();
        p.open(&mut t).unwrap()
    };
    let mut tv = BinTranscript::new(b"spine-ext-adaptive");
    let mut v = SlabVerifier::new(layout.clone(), &forged_opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"stmt", &mut tv).unwrap();
    v.push_claims(adaptive_false, &mut tv).unwrap();
    assert!(v.finish(&forged_opening, &mut tv).is_err(), "adaptive false-claim point forgery must be refused");
}

#[test]
fn wiring_accepts_what_holds_and_rejects_one_flipped_bit() {
    let mut rng = XofRng::from_seed([5; 32]);
    let layout = Layout::new(&[("a", 10), ("b", 12)]).unwrap();
    let (a, b) = (layout.id("a").unwrap(), layout.id("b").unwrap());
    let mut words: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();
    let get = |words: &[u64], p: usize| (words[p / 64] >> (p % 64)) & 1 == 1;
    let set = |words: &mut [u64], p: usize, v: bool| words[p / 64] = (words[p / 64] & !(1 << (p % 64))) | ((v as u64) << (p % 64));
    // 300 bits of `a` are copies of bits of `b` (scattered), and 100 other bits of `b` are public.
    let mut wiring = Wiring::default();
    for i in 0..300 {
        let (p, q) = (layout.position(a, 3 * i + 1), layout.position(b, (977 * i + 13) % 4096));
        let v = get(&words, q);
        set(&mut words, p, v);
        wiring.equal(p, q);
    }
    for i in 0..100 {
        let p = layout.position(b, (977 * (i + 1000) + 13) % 4096);
        wiring.fix(p, get(&words, p));
    }
    assert!(wiring.holds(&Bits { layout: &layout, words: &words }));

    let run = |words: Vec<u64>, wiring: &Wiring, rng: &mut XofRng| -> Result<(), String> {
        let mut t = BinTranscript::new(b"wiring-test");
        let mut p = SlabProver::commit(layout.clone(), words, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        let proof = p.run(wiring, rng, &mut t).unwrap();
        let opening = p.open(&mut t).unwrap();
        let mut t = BinTranscript::new(b"wiring-test");
        let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        v.run(wiring, &proof, &mut t).map_err(|e| format!("{e:?}"))?;
        v.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))
    };
    run(words.clone(), &wiring, &mut rng).unwrap();

    // Falsifier 1: one copied bit differs.
    let mut bad = words.clone();
    let p = wiring.equal[17].0;
    let flipped = !get(&bad, p);
    set(&mut bad, p, flipped);
    assert!(!wiring.holds(&Bits { layout: &layout, words: &bad }));
    assert_eq!(run(bad.clone(), &wiring, &mut rng), Err(format!("{:?}", SlabError::Coprocessor(WiringError::Final))));
    // A checker without that one constraint accepts the same table.
    let mut weak = wiring.clone();
    weak.equal.remove(17);
    assert!(weak.holds(&Bits { layout: &layout, words: &bad }));
    run(bad, &weak, &mut rng).unwrap();

    // Falsifier 2: one public bit differs.
    let mut bad = words.clone();
    let p = wiring.fixed[42].0;
    let flipped = !get(&bad, p);
    set(&mut bad, p, flipped);
    assert!(run(bad.clone(), &wiring, &mut rng).is_err());
    let mut weak = wiring.clone();
    weak.fixed.remove(42);
    assert!(weak.holds(&Bits { layout: &layout, words: &bad }));
    run(bad, &weak, &mut rng).unwrap();
}

fn sha_width(_: &str, column: &str) -> usize {
    match column {
        "d" | "h" | "wm7" | "wm16" | "anew" | "enew" => 32,
        c if c.starts_with("hout") => 32,
        _ => 1,
    }
}

/// One SHA-256 compression whose witness, including `H_out`, is bits of the table; wiring pins
/// `H_out` to the public digest.
#[test]
fn sha256_compression_on_the_spine() {
    let mut rng = XofRng::from_seed([9; 32]);
    let circuit = Sha256Circuit::get();
    let desc = circuit.descriptor();
    let mut block = [0u8; 64];
    rng.fill(&mut block);
    let mut h_out = H0;
    compress(&mut h_out, &block);

    let deferred: Vec<(String, String)> = (0..8).map(|i| (TABLE.to_string(), format!("hout{i}"))).collect();
    let deferred: Vec<(&str, &str)> = deferred.iter().map(|(t, c)| (t.as_str(), c.as_str())).collect();
    let map = PiopMap::new(desc, "sha", &deferred, sha_width).unwrap();
    let layout = Layout::new(&map.segments()).unwrap();
    let digest_wiring = |h: &[u32; 8]| {
        let mut w = Wiring::default();
        for (i, word) in h.iter().enumerate() {
            for row in 0..circuit.rows() {
                let value = if row == FIN_ROW { *word as u64 } else { 0 };
                for b in 0..32 {
                    w.fix(map.position(&layout, TABLE, &format!("hout{i}"), b, row).unwrap(), (value >> b) & 1 == 1);
                }
            }
        }
        w
    };

    let trace = circuit.trace(&H0, &block);
    let witness = circuit.witness(&trace);
    let mut words = vec![0u64; layout.words()];
    map.fill(&layout, &witness, &mut words).unwrap();

    let prove = |words: Vec<u64>, witness: &dsig_piop::Witness, wiring: &Wiring, rng: &mut XofRng| {
        let mut t = BinTranscript::new(b"sha-spine");
        let mut p = SlabProver::commit(layout.clone(), words, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        let sha = p.run(&PiopProver { map: &map, witness }, rng, &mut t).unwrap();
        let wire = p.run(wiring, rng, &mut t).unwrap();
        (sha, wire, p.open(&mut t).unwrap())
    };
    let verify = |h: &[u32; 8], sha, wire, opening: &dsig_slab::SlabOpening| -> Result<(), String> {
        let public = circuit.public_inputs(&H0, h);
        let mut t = BinTranscript::new(b"sha-spine");
        let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        v.run(&PiopVerifier { map: &map, public: &public }, sha, &mut t).map_err(|e| format!("{e:?}"))?;
        v.run(&digest_wiring(h), wire, &mut t).map_err(|e| format!("{e:?}"))?;
        v.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))
    };

    let start = std::time::Instant::now();
    let (sha, wire, opening) = prove(words.clone(), &witness, &digest_wiring(&h_out), &mut rng);
    let proved = start.elapsed();
    let start = std::time::Instant::now();
    verify(&h_out, &sha, &wire, &opening).unwrap();
    println!(
        "sha256 on the spine: table 2^{} bits, prove {proved:?}, verify {:?}, proof {} bytes (piop+bridges {}, wiring {}, opening {})",
        layout.bit_vars(),
        start.elapsed(),
        sha.byte_len() + wire.byte_len() + opening.byte_len(),
        sha.byte_len(),
        wire.byte_len(),
        opening.byte_len()
    );

    // Falsifier 1: the verifier's digest differs in one bit. The wiring constants then disagree
    // with the committed `hout` bits.
    let mut wrong = h_out;
    wrong[3] ^= 1 << 7;
    assert!(verify(&wrong, &sha, &wire, &opening).is_err());
    // Without the wiring nothing ties `hout` to the statement: a proof of the descriptor alone,
    // opened and verified to the end, is accepted under any digest.
    {
        let mut t = BinTranscript::new(b"sha-spine");
        let mut p = SlabProver::commit(layout.clone(), words.clone(), TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        let sha_only = p.run(&PiopProver { map: &map, witness: &witness }, &mut rng, &mut t).unwrap();
        let opening_only = p.open(&mut t).unwrap();
        let public = circuit.public_inputs(&H0, &wrong);
        let mut t = BinTranscript::new(b"sha-spine");
        let mut v = SlabVerifier::new(layout.clone(), &opening_only.commitment, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        v.run(&PiopVerifier { map: &map, public: &public }, &sha_only, &mut t).unwrap();
        v.finish(&opening_only, &mut t).unwrap();
    }

    // Falsifier 2: the prover commits a wrong digest and proves against it. The descriptor's
    // feed-forward gate fails, so the PIOP rejects.
    let mut lying = trace.clone();
    lying.h_out = wrong;
    let lying_witness = circuit.witness(&lying);
    let mut lying_words = vec![0u64; layout.words()];
    map.fill(&layout, &lying_witness, &mut lying_words).unwrap();
    let (sha2, wire2, opening2) = prove(lying_words, &lying_witness, &digest_wiring(&wrong), &mut rng);
    let err = verify(&wrong, &sha2, &wire2, &opening2).unwrap_err();
    assert!(err.contains("Zerocheck"), "{err}");

    // Falsifier 3: the table holds one different witness bit from the one the PIOP is run on. The
    // honest check notices; a prover that skips it gets a proof whose bridge the verifier
    // rejects, because the bridge speaks about the committed bits and not about the witness.
    let mut split = words.clone();
    let p = map.position(&layout, TABLE, "a3", 0, 10).unwrap();
    split[p / 64] ^= 1 << (p % 64);
    assert!(matches!(
        map.matches(&dsig_slab::Bits { layout: &layout, words: &split }, &witness),
        Err(PiopSlabError::TableMismatch { .. })
    ));
    map.matches(&dsig_slab::Bits { layout: &layout, words: &words }, &witness).unwrap();
    let (sha3, wire3, opening3) = prove(split, &witness, &digest_wiring(&h_out), &mut rng);
    let err = verify(&h_out, &sha3, &wire3, &opening3).unwrap_err();
    assert!(err.contains("Bitz"), "{err}");

    // Falsifier 4: a width-32 column entry that is not a 32-bit integer cannot be written at all.
    let mut wide = trace;
    wide.rows[5].d = dsig_field::Fp::new(1 << 40);
    let mut scratch = vec![0u64; layout.words()];
    assert!(matches!(map.fill(&layout, &circuit.witness(&wide), &mut scratch), Err(PiopSlabError::Width { .. })));
}

mod twist {
    use super::*;
    use dsig_slab::twist::{TwistCo, params, segments};
    use dsig_twist::{ColumnId, Init, Op, TwistWitness};

    fn system() -> (Layout, TwistCo) {
        let p = params(4, 5).unwrap();
        let names: Vec<(String, usize)> = segments(&p).iter().map(|(s, v)| (format!("ram/{s}"), *v)).collect();
        let specs: Vec<(&str, usize)> = names.iter().map(|(n, v)| (n.as_str(), *v)).collect();
        let layout = Layout::new(&specs).unwrap();
        let co = TwistCo::new(&layout, "ram", p, Init::Zero).unwrap();
        (layout, co)
    }

    /// 32 cycles on 16 cells: write, read back, overwrite, read back.
    fn ops() -> Vec<Op> {
        let mut ops = Vec::new();
        for k in 0..8u32 {
            ops.push(Op::Write(k, 0x0101_0101_0101_0101 * (k as u64 + 1)));
        }
        for k in 0..8u32 {
            ops.push(Op::Read(k));
        }
        for k in 0..8u32 {
            ops.push(Op::Write(k, !(k as u64)));
        }
        for k in 0..8u32 {
            ops.push(Op::Read(7 - k));
        }
        ops
    }

    fn run(layout: &Layout, co: &TwistCo, words: Vec<u64>) -> Result<(), String> {
        let mut rng = XofRng::from_seed([1; 32]);
        let mut t = BinTranscript::new(b"twist-spine");
        let mut p = SlabProver::commit(layout.clone(), words, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        let proof = p.run(co, &mut rng, &mut t).map_err(|e| format!("prover: {e:?}"))?;
        let opening = p.open(&mut t).unwrap();
        let mut t = BinTranscript::new(b"twist-spine");
        let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        v.run(co, &proof, &mut t).map_err(|e| format!("{e:?}"))?;
        v.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))
    }

    /// The Twist verifier's own rejection, before the opening is looked at.
    fn rejected() -> Result<(), String> {
        Err(format!("{:?}", SlabError::Coprocessor(dsig_twist::TwistError::MainSumcheck)))
    }

    fn table(layout: &Layout, co: &TwistCo, w: &TwistWitness) -> Vec<u64> {
        let mut words = vec![0u64; layout.words()];
        co.fill(layout, w, &mut words).unwrap();
        words
    }

    #[test]
    fn a_consistent_trace_on_the_spine_verifies_and_forgeries_do_not() {
        let (layout, co) = system();
        let (w, _) = TwistWitness::execute_ops(&co.params, &co.init, &ops()).unwrap();
        run(&layout, &co, table(&layout, &co, &w)).unwrap();

        // A wrong read value: cycle 9 reads cell 1 and claims one flipped bit (the cycle still
        // writes its read value back, so the forged value is also what later cycles would see).
        let mut bad = w.clone();
        bad.rv[9] ^= 1 << 17;
        bad.wv[9] = bad.rv[9];
        assert_eq!(run(&layout, &co, table(&layout, &co, &bad)), rejected());

        // A stale read: cycle 24 reads cell 7 after its second write and returns the first value.
        let mut bad = w.clone();
        assert_eq!((bad.ra[24], bad.rv[24]), (7, !7u64));
        bad.rv[24] = 0x0101_0101_0101_0101 * 8;
        assert_eq!(run(&layout, &co, table(&layout, &co, &bad)), rejected());

        // A forged initial memory: cycle 8 would read cell 0 as its first value even if cell 0
        // had never been written; make the trace skip that write and keep the read.
        let mut forged = ops();
        forged[0] = Op::Read(15);
        let (mut bad, _) = TwistWitness::execute_ops(&co.params, &co.init, &forged).unwrap();
        assert_eq!((bad.ra[8], bad.rv[8]), (0, 0));
        bad.rv[8] = 0x0101_0101_0101_0101;
        bad.wv[8] = bad.rv[8];
        bad.inc[8] = bad.wv[8];
        assert_eq!(run(&layout, &co, table(&layout, &co, &bad)), rejected());
        // The same trace is accepted by a verifier told that cell 0 starts with that value.
        let mut image = vec![0u64; 16];
        image[0] = 0x0101_0101_0101_0101;
        let told = TwistCo { init: Init::Image(image), ..co.clone() };
        let (w2, _) = TwistWitness::execute_ops(&told.params, &told.init, &forged).unwrap();
        assert_eq!(w2.rv[8], 0x0101_0101_0101_0101);
        run(&layout, &told, table(&layout, &told, &w2)).unwrap();

        // One flipped address bit of the table: the read is then of another cell.
        let mut words = table(&layout, &co, &w);
        let p = co.position(&layout, ColumnId::Ra(2), 10, 0);
        words[p / 64] ^= 1 << (p % 64);
        assert_eq!(run(&layout, &co, words), rejected());
    }
}

mod circuit {
    use super::*;
    use dsig_slab::circuit::{CircuitCo, CircuitError, CircuitTable, Wire};

    /// A random well-formed table as text: `inputs` input rows, then live rows choosing one of
    /// the selector patterns that appear in compiled circuits (and, xor, or, not, constants),
    /// each reading two random earlier wires.
    fn random_table(inputs: usize, n: usize, seed: u8) -> String {
        let mut rng = XofRng::from_seed([seed; 32]);
        let patterns = ["0 0 0 1", "0 1 1 0", "0 1 1 1", "1 1 0 0", "0 0 0 0", "1 0 0 0"];
        let mut s = format!("gates {n} inputs {inputs} outputs 8\n");
        for r in 0..n {
            if r < inputs {
                s.push_str("0 0 0 0 0 0 0\n");
            } else {
                let p = patterns[(rng.next_u64() % patterns.len() as u64) as usize];
                let (a, b) = (rng.next_u64() as usize % r, rng.next_u64() as usize % r);
                s.push_str(&format!("1 {p} {a} {b}\n"));
            }
        }
        s
    }

    fn system(table: &CircuitTable) -> (Layout, SegId) {
        let layout = Layout::new(&[("gates", table.segment_vars())]).unwrap();
        let seg = layout.id("gates").unwrap();
        (layout, seg)
    }

    fn run(layout: &Layout, co: &CircuitCo<'_>, wiring: &Wiring, words: Vec<u64>) -> Result<(), String> {
        let mut rng = XofRng::from_seed([2; 32]);
        let mut t = BinTranscript::new(b"gates-test");
        let mut p = SlabProver::commit(layout.clone(), words, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        let gp = p.run(co, &mut rng, &mut t).unwrap();
        let wp = p.run(wiring, &mut rng, &mut t).unwrap();
        let opening = p.open(&mut t).unwrap();
        let mut t = BinTranscript::new(b"gates-test");
        let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        v.run(co, &gp, &mut t).map_err(|e| format!("gates: {e:?}"))?;
        v.run(wiring, &wp, &mut t).map_err(|e| format!("wiring: {e:?}"))?;
        v.finish(&opening, &mut t).map_err(|e| format!("opening: {e:?}"))
    }

    fn flip(words: &mut [u64], p: usize) {
        words[p / 64] ^= 1 << (p % 64);
    }

    #[test]
    fn honest_wires_verify_and_a_broken_row_or_copy_does_not() {
        let table = CircuitTable::parse(&random_table(64, 3000, 4)).unwrap();
        let (layout, _) = system(&table);
        let co = CircuitCo::new(&layout, "gates", &table).unwrap();
        let mut rng = XofRng::from_seed([5; 32]);
        let inputs: Vec<bool> = (0..64).map(|_| rng.next_u64() & 1 == 1).collect();
        let o = table.eval(&inputs);
        let mut words = vec![0u64; layout.words()];
        co.fill(&layout, &o, &mut words);
        let mut copies = Wiring::default();
        co.copies(&layout, &mut copies);
        run(&layout, &co, &copies, words.clone()).unwrap();

        // A live row whose output nobody reads, so flipping it disturbs no copy.
        let read: std::collections::HashSet<u32> = table.rows().iter().flat_map(|g| [g.opx, g.opy]).collect();
        let lonely = (64..table.rows().len()).rev().find(|&r| !read.contains(&(r as u32))).unwrap();

        // Falsifier 1: one wrong output bit. Every copy holds, the row equation does not.
        let mut bad = words.clone();
        flip(&mut bad, co.position(&layout, Wire::O, lonely));
        assert!(copies.holds(&Bits { layout: &layout, words: &bad }));
        assert_eq!(run(&layout, &co, &copies, bad), Err(format!("gates: {:?}", SlabError::Coprocessor(CircuitError::Final))));

        // Falsifier 2: a row that reads a wrong operand but still satisfies its own equation (an xor
        // row with its x and o both flipped). Only the copy sees it.
        let xor_row = (64..table.rows().len())
            .rev()
            .find(|&r| !read.contains(&(r as u32)) && {
                let g = table.rows()[r];
                g.c1x && g.c1y && !g.c2 && !g.c0 && g.opx != g.opy
            })
            .unwrap();
        let mut bad = words.clone();
        flip(&mut bad, co.position(&layout, Wire::O, xor_row));
        flip(&mut bad, co.position(&layout, Wire::X, xor_row));
        assert!(table.rows().iter().enumerate().all(|(r, g)| {
            let b = Bits { layout: &layout, words: &bad };
            let (o, x, y) = (b.bit(co.position(&layout, Wire::O, r)), b.bit(co.position(&layout, Wire::X, r)), b.bit(co.position(&layout, Wire::Y, r)));
            !g.live || o == (g.c0 ^ (g.c1x & x) ^ (g.c1y & y) ^ (g.c2 & x & y))
        }));
        assert_eq!(
            run(&layout, &co, &copies, bad.clone()),
            Err(format!("wiring: {:?}", SlabError::Coprocessor(dsig_slab::wiring::WiringError::Final)))
        );
        // The checker without that one copy accepts.
        let mut weak = copies.clone();
        let x_pos = co.position(&layout, Wire::X, xor_row);
        weak.equal.retain(|&(p, _)| p != x_pos);
        assert_eq!(weak.equal.len(), copies.equal.len() - 1);
        run(&layout, &co, &weak, bad).unwrap();
    }

    #[test]
    fn malformed_tables_are_refused() {
        let ok = random_table(4, 20, 6);
        CircuitTable::parse(&ok).unwrap();
        // A live row reading itself.
        let mut lines: Vec<String> = ok.lines().map(str::to_string).collect();
        lines[10] = "1 0 0 0 1 9 3".into();
        assert_eq!(CircuitTable::parse(&(lines.join("\n") + "\n")), Err(CircuitError::Shape { row: 9 }));
        // An input row that is live.
        let mut lines: Vec<String> = ok.lines().map(str::to_string).collect();
        lines[2] = "1 0 0 0 0 0 0".into();
        assert_eq!(CircuitTable::parse(&(lines.join("\n") + "\n")), Err(CircuitError::Shape { row: 1 }));
        // A header whose counts overflow, and an operand past the table on a row that reads none.
        assert!(matches!(CircuitTable::parse(&format!("gates 1 inputs {} outputs 1\n0 0 0 0 0 0 0\n", usize::MAX)), Err(CircuitError::Parse { .. })));
        let mut lines: Vec<String> = ok.lines().map(str::to_string).collect();
        lines[11] = "1 1 0 0 0 999 0".into();
        assert_eq!(CircuitTable::parse(&(lines.join("\n") + "\n")), Err(CircuitError::Shape { row: 10 }));
        // A bit that is not a bit.
        let mut lines: Vec<String> = ok.lines().map(str::to_string).collect();
        lines[12] = "1 2 0 0 0 0 0".into();
        assert!(matches!(CircuitTable::parse(&(lines.join("\n") + "\n")), Err(CircuitError::Parse { .. })));
    }
}
