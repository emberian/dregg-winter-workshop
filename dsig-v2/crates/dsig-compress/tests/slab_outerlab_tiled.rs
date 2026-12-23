//! The OuterLab71 slab on a tiled layout: the coprocessors run on the logical table, the OuterLab71 opening
//! commits and opens the dense table of the pieces, and the claims reach it as linear claims
//! through the claim batch. The same table untiled verifies too; the two proofs are not
//! interchangeable, and padding that is not the padding instance is not committed. A receiver at
//! one `Ring71` tier refuses a proof made at the other.

use dsig_binfield::{BinExt, BinTarget, BinTranscript};
use dsig_compress::{
    SecurityTier, SlabOuterLabParams, SlabOuterLabProof, SlabOuterLabProver, SlabOuterLabVerifier, WrapError,
    tier_for_target,
};
use dsig_field::Ext5;
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::{State, Variant, stacked_boundary_words};
use dsig_slab::ext5::Ext5Claim;
use dsig_slab::keccak::KeccakCo;
use dsig_slab::{Axis, Bits, Layout, PaddingError, SegId};

/// A sponge of 5 live instances in 8 slots (padding instances `Keccak-f(0)`) and a segment of 20
/// live words in 32.
fn table(layout: &Layout, seg: SegId, rng: &mut XofRng) -> Vec<u64> {
    let mut inputs: Vec<State> = (0..5).map(|_| core::array::from_fn(|_| rng.next_u64())).collect();
    inputs.resize(8, [0u64; 25]);
    let outputs: Vec<State> = inputs
        .iter()
        .map(|s| {
            let mut o = *s;
            dsig_field::keccak::keccak_f(&mut o);
            o
        })
        .collect();
    let mut words = vec![0u64; layout.words()];
    words[layout.word_range(seg)].copy_from_slice(&stacked_boundary_words(&inputs, &outputs));
    let other = layout.word_range(layout.id("other").unwrap());
    words[other.start..other.start + 20].iter_mut().for_each(|w| *w = rng.next_u64());
    words
}

type Run = (dsig_keccak_gkr::GkrProof, <Ext5Claim as dsig_slab::CoProver>::Proof, SlabOuterLabProof);

fn prove(layout: &Layout, keccak: &KeccakCo, claim: &Ext5Claim, words: Vec<u64>) -> Result<Run, WrapError> {
    prove_at(SecurityTier::Everyday80, layout, keccak, claim, words)
}

fn verify(layout: &Layout, keccak: &KeccakCo, claim: &Ext5Claim, run: &Run) -> Result<(), String> {
    verify_at(SecurityTier::Everyday80, layout, keccak, claim, run)
}

fn prove_at(tier: SecurityTier, layout: &Layout, keccak: &KeccakCo, claim: &Ext5Claim, words: Vec<u64>) -> Result<Run, WrapError> {
    let params = SlabOuterLabParams::for_layout_with_tier(layout, tier).unwrap();
    let mut rng = XofRng::from_seed([0x7A; 32]);
    let mut t = BinTranscript::new(b"slab-outerlab-tiled");
    let mut p = SlabOuterLabProver::commit(params, layout.clone(), words, b"stmt", &mut rng, &mut t)?;
    let gkr = p.run(keccak, &mut rng, &mut t).unwrap();
    let bitz = p.run(claim, &mut rng, &mut t).unwrap();
    Ok((gkr, bitz, p.open(&mut t)?))
}

fn verify_at(tier: SecurityTier, layout: &Layout, keccak: &KeccakCo, claim: &Ext5Claim, run: &Run) -> Result<(), String> {
    let params = SlabOuterLabParams::for_layout_with_tier(layout, tier).ok_or("params")?;
    let mut t = BinTranscript::new(b"slab-outerlab-tiled");
    let mut v = SlabOuterLabVerifier::new(params, layout.clone(), &run.2.root, b"stmt", &mut t).map_err(|e| format!("{e:?}"))?;
    v.run(keccak, &run.0, &mut t).map_err(|e| format!("{e:?}"))?;
    v.run(claim, &run.1, &mut t).map_err(|e| format!("{e:?}"))?;
    v.finish(&run.2, &mut t).map_err(|e| format!("{e:?}"))
}

#[test]
fn a_tiled_layout_opens_its_logical_claims_under_outerlab() {
    let axes_keccak = [Axis::zero(5, 25), Axis::repeat(3, 5), Axis::whole(1)];
    let layout = Layout::tiled(&[("other", &[Axis::zero(5, 20)]), ("keccak", &axes_keccak)]).unwrap();
    let whole = Layout::new(&[("other", 11), ("keccak", KeccakCo::vars(8))]).unwrap();
    assert_eq!((layout.bit_vars(), layout.committed_vars(), whole.committed_vars()), (16, 15, 16));
    let seg = layout.id("keccak").unwrap();
    let mut rng = XofRng::from_seed([9; 32]);
    let words = table(&layout, seg, &mut rng);
    let keccak = KeccakCo { variant: Variant::Keccak24, seg, instances: 8 };
    let r_p: Vec<Ext5> = (0..KeccakCo::vars(8)).map(|_| rng.ext5()).collect();
    let claim = Ext5Claim::of(&Bits { layout: &layout, words: &words }, seg, r_p).unwrap();

    let tiled = prove(&layout, &keccak, &claim, words.clone()).unwrap();
    verify(&layout, &keccak, &claim, &tiled).unwrap();
    let params = SlabOuterLabParams::for_layout_with_tier(&layout, SecurityTier::Everyday80).unwrap();
    assert_eq!(params.bit_vars, 15);
    assert_eq!(tiled.2.batch.rounds.len(), 15);
    assert_eq!(SlabOuterLabProof::from_bytes(&params, &tiled.2.to_bytes(&params)).as_ref(), Some(&tiled.2));

    // The same table untiled: its own proof verifies, and neither proof is the other's.
    let untiled = prove(&whole, &keccak, &claim, words.clone()).unwrap();
    verify(&whole, &keccak, &claim, &untiled).unwrap();
    assert!(verify(&whole, &keccak, &claim, &tiled).is_err());
    assert!(verify(&layout, &keccak, &claim, &untiled).is_err());

    // A wrong Ext5 value, and a tampered batch round, are refused.
    let wrong = Ext5Claim { v_p: claim.v_p + Ext5::ONE, ..claim.clone() };
    assert!(verify(&layout, &keccak, &wrong, &tiled).is_err());
    let mut tampered = tiled.clone();
    tampered.2.batch.rounds[3][0] ^= BinExt::ONE;
    assert!(verify(&layout, &keccak, &claim, &tampered).is_err());

    // A padding instance that is not the padding instance is not committed.
    let mut bad = words;
    bad[layout.word_range(seg).start + 32 * 6 + 1] = 7;
    assert!(matches!(prove(&layout, &keccak, &claim, bad), Err(WrapError::Padding(PaddingError::Segment(s))) if s == seg));
}

#[test]
fn a_receiver_at_one_tier_refuses_a_proof_made_at_the_other() {
    use SecurityTier::{Everyday80, Standard128};
    let layout = Layout::new(&[("other", 11), ("keccak", KeccakCo::vars(8))]).unwrap();
    let seg = layout.id("keccak").unwrap();
    let mut rng = XofRng::from_seed([11; 32]);
    let words = table(&layout, seg, &mut rng);
    let keccak = KeccakCo { variant: Variant::Keccak24, seg, instances: 8 };
    let r_p: Vec<Ext5> = (0..KeccakCo::vars(8)).map(|_| rng.ext5()).collect();
    let claim = Ext5Claim::of(&Bits { layout: &layout, words: &words }, seg, r_p).unwrap();

    for (made, other) in [(Everyday80, Standard128), (Standard128, Everyday80)] {
        let run = prove_at(made, &layout, &keccak, &claim, words.clone()).unwrap();
        verify_at(made, &layout, &keccak, &claim, &run).unwrap();
        assert!(verify_at(other, &layout, &keccak, &claim, &run).is_err(), "made at {made:?}, received at {other:?}");
        // Its bytes are not a proof under the other tier's parameters either.
        let (mine, theirs) = (
            SlabOuterLabParams::for_layout_with_tier(&layout, made).unwrap(),
            SlabOuterLabParams::for_layout_with_tier(&layout, other).unwrap(),
        );
        assert_eq!((mine.tier(), theirs.tier()), (made, other));
        assert_ne!(mine.descriptor(), theirs.descriptor());
        assert!(SlabOuterLabProof::from_bytes(&theirs, &run.2.to_bytes(&mine)).is_none());
    }

    // A proof whose target is a 128-bit one is wrapped at `Standard128`; only `Everyday80` is not.
    for target in [BinTarget::Classical128, BinTarget::Qrom128, BinTarget::Qrom148, BinTarget::Common128] {
        assert_eq!(tier_for_target(target), Some(Standard128), "{target:?}");
        assert_eq!(SlabOuterLabParams::for_layout_for_target(&layout, target).unwrap().tier(), Standard128);
    }
    assert_eq!(tier_for_target(BinTarget::Everyday80), Some(Everyday80));
    assert_eq!(SlabOuterLabParams::for_layout_for_target(&layout, BinTarget::Everyday80).unwrap().tier(), Everyday80);
}
