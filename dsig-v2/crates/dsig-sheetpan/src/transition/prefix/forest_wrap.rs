//! SFJ1 replaces the SFF1 arithmetic proof by one Slab proof. The
//! verifier reconstructs the circuit from the registered keys alone.
//! The carried query coordinates, all 25 duplex words and the opened
//! point/value are public pins in that circuit. Both PCS proofs remain.
use super::forest_hash::{Endpoints, Input};
use super::*;
use dsig_slab::KeccakCo;

pub(super) const DOMAIN: &[u8] = b"dsig-sheetpan/forest-prefix-wrap/v1";
const TAG: &[u8] = b"SFJ1";

pub(super) fn registered(forest: &Forest<'_>) -> Result<Reduction, String> {
    let n = INSTANCES << forest.bits;
    let z = BinExt::ZERO;
    let mut hash = vec![0; GkrProof::encoded_len(Variant::TurboShake12, n)];
    hash[0] = Variant::TurboShake12.tag();
    hash[8] = n.ilog2() as u8;
    let read = SelfShoutProof {
        read: z,
        k_rounds: vec![vec![z; 2]; 13],
        t_val: z,
        e_val: z,
        prod_rounds: vec![vec![z; 14]; 7],
        prod_finals: vec![z; 13],
        one_hot: None,
        lin_rounds: vec![vec![z; 2]; 16],
        value: z,
    };
    let mut proofs = Vec::with_capacity(forest.views.len());
    for (i, (key, _)) in forest.views.iter().enumerate() {
        let mut p = super::super::standard_unified::dummy(&key.spec);
        p.inner
            .resize(if i == 0 { WIDTH + forest.bits } else { 0 }, [z; 2]);
        proofs.push(p);
    }
    Ok(Reduction {
        hash: GkrProof::from_bytes(&hash).ok_or(BAD)?,
        reads: vec![read; forest.views.len()],
        proofs,
    })
}

pub(super) fn binding(input: &Input) -> (KeccakCo, [u8; 50], Vec<u8>) {
    let seg = input.tape.seg;
    let kg = KeccakCo {
        seg,
        variant: Variant::TurboShake12,
        instances: 1 << (input.layout.segment(seg).vars - 12),
    };
    let digest = input.spec.spec_digest();
    let mut w = Writer::new();
    w.tag(TAG);
    w.part(&digest);
    w.count(input.public.len());
    for &x in &input.public {
        w.word(x);
    }
    (kg, digest, w.finish())
}

pub(in crate::transition::join::prefix) fn issue(
    views: &[View<'_>],
    statement: &[u8],
    packet: &[u8],
    seed: [u8; 32],
) -> Result<Vec<u8>, String> {
    let (forest, layout, header) = Forest::register(views, statement)?;
    let (reduction, inner) = Reduction::decode(views.len(), packet)?;
    let input = forest_hash::compile(
        &forest,
        &layout,
        &header,
        &inner.commitment.root,
        &reduction,
        None,
    )?;
    let (kg, digest, public) = binding(&input);
    let mut t = BinTranscript::new(DOMAIN);
    let mut rng = XofRng::from_seed(seed);
    let mut sp = SlabProver::commit(
        input.layout,
        input.words,
        BinTarget::Classical128,
        &public,
        &mut t,
    )
    .map_err(reason)?;
    let hash = sp.run(&kg, &mut rng, &mut t).map_err(reason)?;
    let prior = sp.take_claims();
    let uni = UnifiedStepCo {
        spec: &input.spec,
        vk_digest: digest,
        dynamic_values: &input.public,
        prior_claims: &prior,
    };
    let proof = sp.run(&uni, &mut rng, &mut t).map_err(reason)?;
    let outer = sp.open(&mut t).map_err(reason)?;
    let mut w = Writer::new();
    w.tag(TAG);
    w.exts(&input.ports.point);
    w.ext(input.ports.value);
    for x in input.tape.state {
        w.word(x);
    }
    for q in input.queries {
        w.count(q.len());
        w.exts(&q);
    }
    for bytes in [
        inner.to_bytes(),
        hash.to_bytes(),
        proof.to_bytes(),
        outer.to_bytes(),
    ] {
        w.count(bytes.len());
        w.part(&bytes);
    }
    Ok(w.finish())
}

pub(in crate::transition::join::prefix) fn verify(
    views: &[View<'_>],
    statement: &[u8],
    packet: &[u8],
) -> Result<(), String> {
    let (forest, layout, header) = Forest::register(views, statement)?;
    let mut r = Reader::new(packet);
    r.tag(TAG).ok_or(BAD)?;
    let claim = (r.exts(layout.bit_vars()).ok_or(BAD)?, r.ext().ok_or(BAD)?);
    let mut state = [0; 25];
    for x in &mut state {
        *x = r.word().ok_or(BAD)?;
    }
    let mut queries = Vec::with_capacity(views.len());
    for _ in views {
        let n = r.count_within(4096, 40).ok_or(BAD)?;
        queries.push(r.exts(n).ok_or(BAD)?);
    }
    let reply = Endpoints {
        queries,
        state,
        claim,
    };
    let mut next = || part(&mut r).map_err(|_| BAD);
    let inner = SlabOpening::from_bytes(next()?).ok_or(BAD)?;
    let hash = GkrProof::from_bytes(next()?).ok_or(BAD)?;
    let proof = UnifiedStepProof::from_bytes(next()?).ok_or(BAD)?;
    let outer = SlabOpening::from_bytes(next()?).ok_or(BAD)?;
    r.finish().ok_or(BAD)?;

    let dummy = registered(&forest)?;
    let input = forest_hash::compile(
        &forest,
        &layout,
        &header,
        &inner.commitment.root,
        &dummy,
        Some(&reply),
    )?;
    let (kg, digest, public) = binding(&input);
    let mut t = BinTranscript::new(DOMAIN);
    let mut sv = SlabVerifier::new(
        input.layout,
        &outer.commitment,
        BinTarget::Classical128,
        &public,
        &mut t,
    )
    .map_err(reason)?;
    sv.run(&kg, &hash, &mut t).map_err(reason)?;
    let prior = sv.take_claims();
    let uni = UnifiedStepCo {
        spec: &input.spec,
        vk_digest: digest,
        dynamic_values: &input.public,
        prior_claims: &prior,
    };
    sv.run(&uni, &proof, &mut t).map_err(reason)?;
    sv.finish(&outer, &mut t).map_err(reason)?;

    // Resume precisely at the original Slab opening. The outer argument
    // has bound both the state and the sole claim, including view bits.
    let mut t = BinTranscript::new(LABEL);
    let mut sv = SlabVerifier::new(
        layout,
        &inner.commitment,
        BinTarget::Classical128,
        &header,
        &mut t,
    )
    .map_err(reason)?;
    sv.run_custom(&mut t, |_, tx| {
        *tx = BinTranscript::from_aligned_state(reply.state);
        Ok::<_, String>(vec![reply.claim])
    })
    .map_err(reason)?;
    sv.finish(&inner, &mut t).map_err(reason)
}
