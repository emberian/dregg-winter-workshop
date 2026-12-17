//! Authenticated 26-bit outer PCS component for an SFJ1 tree.
//! Native GKR/unified replay and the retained inner PCS remain explicit.
use super::*;
use super::{forest_hash::Endpoints, forest_wrap};
use crate::transition::join::wrap::authenticated::AuthenticatedOpening;
use dsig_binfield::BinPcsParams;

const TAG: &[u8] = b"SFO1";

struct Replay {
    state: [u64; 25],
    claim: Claim,
    root: [u8; 48],
    outer: Option<SlabOpening>,
    cut: usize,
    inner: SlabOpening,
    reply: Endpoints,
    inner_layout: Layout,
    inner_header: Vec<u8>,
}

// The native prefix supplies the exact opening boundary. It does not
// decide the outer PCS. A subsequent circuit must replace this replay.
fn replay(
    views: &[View<'_>],
    statement: &[u8],
    packet: &[u8],
    elided: bool,
) -> Result<Replay, String> {
    let (forest, layout, header) = Forest::register(views, statement)?;
    let mut r = Reader::new(packet);
    r.tag(if elided { b"SFX1" } else { b"SFJ1" }).ok_or(BAD)?;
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
    drop(next);
    let cut = packet.len() - r.clone().rest().len();
    let tail = part(&mut r).map_err(|_| BAD)?;
    let outer = if elided {
        None
    } else {
        Some(SlabOpening::from_bytes(tail).ok_or(BAD)?)
    };
    let root: [u8; 48] = if let Some(op) = &outer {
        op.commitment.root
    } else {
        tail.try_into().map_err(|_| BAD)?
    };
    r.finish().ok_or(BAD)?;

    let dummy = forest_wrap::registered(&forest)?;
    let input = forest_hash::compile(
        &forest,
        &layout,
        &header,
        &inner.commitment.root,
        &dummy,
        Some(&reply),
    )?;
    let (kg, digest, public) = forest_wrap::binding(&input);
    let mut tx = BinTranscript::new(forest_wrap::DOMAIN);
    let mut sv = SlabVerifier::new(
        input.layout,
        &dsig_binfield::BinCommitment { root },
        BinTarget::Classical128,
        &public,
        &mut tx,
    )
    .map_err(reason)?;
    sv.run(&kg, &hash, &mut tx).map_err(reason)?;
    let prior = sv.take_claims();
    let uni = UnifiedStepCo {
        spec: &input.spec,
        vk_digest: digest,
        dynamic_values: &input.public,
        prior_claims: &prior,
    };
    sv.run(&uni, &proof, &mut tx).map_err(reason)?;
    let [claim]: [Claim; 1] = sv.take_claims().try_into().map_err(|_| BAD)?;
    // SlabVerifier::finish binds an in-proof opening with align() before
    // the first PCS challenge. Carry that exact state into the circuit.
    tx.align();
    Ok(Replay {
        state: *tx.state(),
        claim,
        root,
        outer,
        cut,
        inner,
        reply,
        inner_layout: layout,
        inner_header: header,
    })
}

fn authenticated() -> Result<AuthenticatedOpening, String> {
    let params = BinPcsParams::for_target(26, BinTarget::Classical128).map_err(reason)?;
    AuthenticatedOpening::register_params(params)
}

/// The entire SFJ1 source remains so the next compiler can consume its
/// GKR/unified verifier and retained inner opening.
pub(in crate::transition::join::prefix) fn issue(
    views: &[View<'_>],
    statement: &[u8],
    source: &[u8],
    seed: [u8; 32],
) -> Result<Vec<u8>, String> {
    let x = replay(views, statement, source, false)?;
    let proof = authenticated()?.prove(x.state, &x.claim, x.outer.as_ref().ok_or(BAD)?, seed)?;
    let mut short = source[..x.cut].to_vec();
    short[..8].copy_from_slice(b"SFX1\0\0\0\0");
    let mut tail = Writer::new();
    tail.count(x.root.len());
    tail.part(&x.root);
    short.extend(tail.finish());
    let mut w = Writer::new();
    w.tag(TAG);
    w.count(short.len());
    w.part(&short);
    w.count(proof.len());
    w.part(&proof);
    Ok(w.finish())
}

/// Replace native outer PCS verification with a complete authenticated
/// proof. The original inner PCS remains native at its bound claim.
pub(in crate::transition::join::prefix) fn verify(
    views: &[View<'_>],
    statement: &[u8],
    packet: &[u8],
) -> Result<(), String> {
    let mut r = Reader::new(packet);
    r.tag(TAG).ok_or(BAD)?;
    let source = part(&mut r).map_err(|_| BAD)?;
    let proof = part(&mut r).map_err(|_| BAD)?;
    r.finish().ok_or(BAD)?;
    let x = replay(views, statement, source, true)?;
    authenticated()?.verify(x.state, &x.root, &x.claim, proof)?;
    let mut t = BinTranscript::new(LABEL);
    let mut sv = SlabVerifier::new(
        x.inner_layout,
        &x.inner.commitment,
        BinTarget::Classical128,
        &x.inner_header,
        &mut t,
    )
    .map_err(reason)?;
    sv.run_custom(&mut t, |_, tx| {
        *tx = BinTranscript::from_aligned_state(x.reply.state);
        Ok::<_, String>(vec![x.reply.claim])
    })
    .map_err(reason)?;
    sv.finish(&x.inner, &mut t).map_err(reason)
}
