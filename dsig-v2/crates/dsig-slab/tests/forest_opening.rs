//! Two slab proofs handed over unopened and opened together: each child is a real proof of
//! 8,192 `Keccak-p[1600, 12]` permutations in a 27-variable table at the opening shape of the
//! sheetpan recursion keys (rate 1/16, folds `[6, 3, 3]`, final `2^9`, 87 queries), the size of
//! a recursion step's own Keccak segment. A receiver that holds neither table replays both
//! children and checks one opening of the two roots.
//!
//! Run by the integrator on hbox:
//! `DSIG_THREADS=4 cargo test --locked -p dsig-slab --test forest_opening -- --nocapture`.
//! The printed figures are the measurement; the hash-call counts are exact for a verifier of
//! fixed shape (one call per 128-byte leaf block and per path node, nothing shared), which is
//! what a recursion circuit pays.

use std::time::Instant;

use dsig_binfield::pcs::{BinCommitment, BinPcsParams, forest};
use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::{GkrProof, State, Variant, stacked_boundary_words};
use dsig_slab::keccak::KeccakCo;
use dsig_slab::{Claim, Deferred, Layout, SlabOpening, SlabProver, SlabVerifier};

const INSTANCES: usize = 8192;

fn params() -> BinPcsParams {
    BinPcsParams::new_with_schedule(27, 4, vec![6, 3, 3], 9, BinTarget::Classical128, 22).unwrap()
}

fn layout() -> Layout {
    Layout::new(&[("free", 26), ("keccak", KeccakCo::vars(INSTANCES))]).unwrap()
}

fn co(layout: &Layout) -> KeccakCo {
    KeccakCo { variant: Variant::TurboShake12, seg: layout.id("keccak").unwrap(), instances: INSTANCES }
}

/// A table of `INSTANCES` permutations of random states; `wrong` flips one output bit.
fn table(layout: &Layout, rng: &mut XofRng, wrong: bool) -> Vec<u64> {
    let inputs: Vec<State> = (0..INSTANCES).map(|_| core::array::from_fn(|_| rng.next_u64())).collect();
    let outputs: Vec<State> = inputs
        .iter()
        .map(|s| {
            let mut o = *s;
            dsig_field::keccak::keccak_p12(&mut o);
            o
        })
        .collect();
    let seg = layout.id("keccak").unwrap();
    let mut words = vec![0u64; layout.words()];
    words[layout.word_range(seg)].copy_from_slice(&stacked_boundary_words(&inputs, &outputs));
    if wrong {
        let bit = layout.position(seg, (1 << (KeccakCo::vars(INSTANCES) - 1)) + 5);
        words[bit / 64] ^= 1 << (bit % 64);
    }
    words
}

struct Child {
    statement: Vec<u8>,
    root: BinCommitment,
    gkr: GkrProof,
    deferred: Deferred,
    /// The child's transcript where its opening would start.
    end: [u64; 25],
}

fn prove_child(layout: &Layout, words: Vec<u64>, statement: &[u8], rng: &mut XofRng) -> Child {
    let mut t = BinTranscript::new(b"forest-child");
    let mut p = SlabProver::commit_with_params(layout.clone(), words, params(), statement, &mut t).unwrap();
    let root = p.commitment().clone();
    let gkr = p.run(&co(layout), rng, &mut t).unwrap();
    let deferred = p.defer(&mut t).unwrap();
    Child { statement: statement.to_vec(), root, gkr, deferred, end: *t.state() }
}

/// What a receiver computes from a child without its opening: the claims left for an opening
/// and the transcript where it would start.
fn replay_child(
    layout: &Layout,
    statement: &[u8],
    root: &BinCommitment,
    gkr: &GkrProof,
    batch: Option<&dsig_slab::claim_batch::ClaimBatchProof>,
) -> Result<(Vec<Claim>, [u64; 25]), String> {
    let mut t = BinTranscript::new(b"forest-child");
    let mut v = SlabVerifier::new_with_params(layout.clone(), root, params(), statement, &mut t).map_err(|e| format!("{e:?}"))?;
    v.run(&co(layout), gkr, &mut t).map_err(|e| format!("{e:?}"))?;
    let claims = v.deferred_claims(batch, &mut t).map_err(|e| format!("{e:?}"))?;
    Ok((claims, *t.state()))
}

/// The transcript of the shared opening: it starts from every child's last state, so its
/// challenges come after every child's root, proof and claims.
fn joined(ends: &[[u64; 25]]) -> BinTranscript {
    let mut t = BinTranscript::new(b"forest-join");
    for end in ends {
        t.absorb_words(b"child", end);
    }
    t
}

fn receive(layout: &Layout, children: &[(&[u8], &BinCommitment, &GkrProof, &Deferred)], proof: &forest::ForestProof) -> Result<(), String> {
    let mut claims = Vec::new();
    let mut ends = Vec::new();
    for (statement, root, gkr, deferred) in children {
        let (c, end) = replay_child(layout, statement, root, gkr, deferred.batch.as_ref())?;
        claims.push(c);
        ends.push(end);
    }
    let roots: Vec<BinCommitment> = children.iter().map(|c| c.1.clone()).collect();
    let claims: Vec<&forest::Claims> = claims.iter().map(|c| &c[..]).collect();
    forest::verify(&params(), &roots, &claims, proof, false, &mut joined(&ends)).map_err(|e| format!("{e:?}"))
}

#[test]
fn two_children_share_one_opening() {
    let layout = layout();
    let p = params();
    assert_eq!(p.queries, 87);
    let mut rng = XofRng::from_seed([7; 32]);

    // Each child as it is proved today: its own opening.
    let mut alone_bytes = 0;
    let mut alone_open = std::time::Duration::ZERO;
    let mut alone_verify = std::time::Duration::ZERO;
    let tables: Vec<Vec<u64>> = (0..2).map(|_| table(&layout, &mut rng, false)).collect();
    for (i, words) in tables.iter().enumerate() {
        let statement = [b'c', i as u8];
        let mut t = BinTranscript::new(b"forest-child");
        let mut prover = SlabProver::commit_with_params(layout.clone(), words.clone(), params(), &statement, &mut t).unwrap();
        let gkr = prover.run(&co(&layout), &mut rng, &mut t).unwrap();
        let start = Instant::now();
        let opening: SlabOpening = prover.open(&mut t).unwrap();
        alone_open += start.elapsed();
        alone_bytes += opening.to_bytes().len();
        let mut t = BinTranscript::new(b"forest-child");
        let mut v = SlabVerifier::new_with_params(layout.clone(), &opening.commitment, params(), &statement, &mut t).unwrap();
        v.run(&co(&layout), &gkr, &mut t).unwrap();
        let start = Instant::now();
        v.finish(&opening, &mut t).unwrap();
        alone_verify += start.elapsed();
    }

    // The same children handed over unopened and opened together.
    let children: Vec<Child> =
        tables.iter().enumerate().map(|(i, words)| prove_child(&layout, words.clone(), &[b'c', i as u8], &mut rng)).collect();
    let open = |children: &[&Child]| {
        let states: Vec<_> = children.iter().map(|c| &c.deferred.state).collect();
        let claims: Vec<&forest::Claims> = children.iter().map(|c| &c.deferred.claims[..]).collect();
        let ends: Vec<[u64; 25]> = children.iter().map(|c| c.end).collect();
        forest::open(&params(), &states, &claims, false, &mut joined(&ends)).unwrap()
    };
    let start = Instant::now();
    let proof = open(&[&children[0], &children[1]]);
    let forest_open = start.elapsed();
    let view = |c: &'_ Child| -> (Vec<u8>, BinCommitment) { (c.statement.clone(), c.root.clone()) };
    let (s0, r0) = view(&children[0]);
    let (s1, r1) = view(&children[1]);
    let both = [(&s0[..], &r0, &children[0].gkr, &children[0].deferred), (&s1[..], &r1, &children[1].gkr, &children[1].deferred)];
    let start = Instant::now();
    receive(&layout, &both, &proof).unwrap();
    let forest_verify = start.elapsed();
    let wire = proof.to_bytes();
    assert_eq!(forest::ForestProof::from_bytes(&wire).as_ref(), Some(&proof));
    let batch_bytes: usize = children.iter().map(|c| c.deferred.batch.as_ref().map_or(0, |b| b.to_bytes().len())).sum();
    let (stage0, later) = forest::unshared_hash_calls(&p, 128);
    assert_eq!((stage0, later), (2001, 3045));
    eprintln!(
        "two openings: {alone_bytes} B, open {alone_open:?}, check {alone_verify:?}, {} hash calls in a fixed-shape verifier",
        2 * (stage0 + later)
    );
    eprintln!(
        "one opening of both: {} B (+ {batch_bytes} B of claim batches, also inside the two openings), open {forest_open:?}, \
         replay of both children and check {forest_verify:?}, {} hash calls",
        wire.len(),
        2 * stage0 + later
    );
    eprintln!("four children: {} against {}; eight: {} against {}", 4 * stage0 + later, 4 * (stage0 + later), 8 * stage0 + later, 8 * (stage0 + later));

    // What the receiver relies on, one assertion each.
    // The roots in the other order.
    let crossed = [(&s0[..], &r1, &children[0].gkr, &children[0].deferred), (&s1[..], &r0, &children[1].gkr, &children[1].deferred)];
    assert!(receive(&layout, &crossed, &proof).is_err());
    // A child under another statement.
    let restated = [(&b"other"[..], &r0, &children[0].gkr, &children[0].deferred), both[1]];
    assert!(receive(&layout, &restated, &proof).is_err());
    // The children in the other order: the opening's transcript starts from another state.
    let reordered = [both[1], both[0]];
    assert!(receive(&layout, &reordered, &proof).is_err());
    // An opening made for one child twice does not serve the pair.
    let twice = open(&[&children[0], &children[0]]);
    assert!(receive(&layout, &both, &twice).is_err());

    // A child whose table is not what its Keccak proof says: its coprocessor replay passes (its
    // claims are false of the table) and only the opening can notice. Deferring the opening
    // must not lose that.
    let wrong = prove_child(&layout, table(&layout, &mut rng, true), b"w", &mut rng);
    let proof = open(&[&children[0], &wrong]);
    let (sw, rw) = view(&wrong);
    let pair = [both[0], (&sw[..], &rw, &wrong.gkr, &wrong.deferred)];
    assert!(replay_child(&layout, &sw, &rw, &wrong.gkr, wrong.deferred.batch.as_ref()).is_ok());
    assert!(receive(&layout, &pair, &proof).is_err(), "the shared opening binds each child's claims to its own table");
}
