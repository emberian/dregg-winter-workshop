//! Twist in zero knowledge on the zero-knowledge spine: a consistent trace of 1024 cycles
//! verifies, and a wrong read value and a forged initial memory are rejected. Proving test: run
//! on a build box.

use dsig_binfield::BinTranscript;
use dsig_field::rng::XofRng;
use dsig_slab::Layout;
use dsig_slab::twist::{TwistZkCo, params, zk_segments};
use dsig_slab::zk::{ZkCoProver, ZkSlabProver, ZkSlabVerifier};
use dsig_twist::{ColumnId, Init, Op, TwistWitness};

const LOG_K: usize = 4;
const LOG_T: usize = 10;

fn system(init: Init) -> (Layout, TwistZkCo) {
    let p = params(LOG_K, LOG_T).unwrap();
    let names: Vec<(String, usize)> = zk_segments(&p).iter().map(|(s, v)| (format!("ram/{s}"), *v)).collect();
    let specs: Vec<(&str, usize)> = names.iter().map(|(n, v)| (n.as_str(), *v)).collect();
    let layout = Layout::new(&specs).unwrap();
    let co = TwistZkCo::new(&layout, "ram", p, init).unwrap();
    (layout, co)
}

/// Writes to all 16 cells, reads them back, overwrites, reads again; the rest reads cell 0.
fn ops() -> Vec<Op> {
    let mut ops = Vec::new();
    for k in 0..16u32 {
        ops.push(Op::Write(k, 0x0101_0101_0101_0101 * (k as u64 + 1)));
    }
    for k in 0..16u32 {
        ops.push(Op::Read(k));
    }
    for k in 0..16u32 {
        ops.push(Op::Write(k, !(k as u64)));
    }
    while ops.len() < 1 << LOG_T {
        ops.push(Op::Read((ops.len() % 16) as u32));
    }
    ops
}

fn run(layout: &Layout, prover: &TwistZkCo, verifier: &TwistZkCo, words: &[u64]) -> Result<(), String> {
    let shapes = vec![prover.mask_degrees(layout)];
    let mut rng = XofRng::from_seed([1; 32]);
    let mut t = BinTranscript::new(b"twist-zk-spine");
    let mut p = ZkSlabProver::commit(layout.clone(), words, &shapes, b"ram", &mut rng, &mut t).map_err(|e| format!("{e:?}"))?;
    let proof = p.run(prover, &mut rng, &mut t).map_err(|e| format!("prover: {e:?}"))?;
    let opening = p.open(&mut t).map_err(|e| format!("open: {e:?}"))?;
    let mut t = BinTranscript::new(b"twist-zk-spine");
    let mut v = ZkSlabVerifier::new(layout.clone(), &shapes, &opening, b"ram", &mut t).map_err(|e| format!("{e:?}"))?;
    v.run(verifier, &proof, &mut t).map_err(|e| format!("twist: {e:?}"))?;
    v.finish(&opening, &mut t).map_err(|e| format!("finish: {e:?}"))
}

fn table(layout: &Layout, co: &TwistZkCo, w: &TwistWitness) -> Vec<u64> {
    let mut words = vec![0u64; layout.words()];
    co.fill(layout, w, &mut words, &mut XofRng::from_seed([2; 32])).unwrap();
    words
}

#[test]
fn a_consistent_trace_verifies_in_zero_knowledge_and_forgeries_do_not() {
    let (layout, co) = system(Init::Zero);
    let (w, _) = TwistWitness::execute_ops(&co.params, &co.init, &ops()).unwrap();
    let words = table(&layout, &co, &w);
    run(&layout, &co, &co, &words).unwrap();

    // Cycle 20 reads cell 4, written with 0x0505...; one bit of the read value flipped.
    let mut bad = words.clone();
    let p = co.position(&layout, ColumnId::Rv, 20, 3, false);
    bad[p / 64] ^= 1 << (p % 64);
    let e = run(&layout, &co, &co, &bad).unwrap_err();
    assert!(e.starts_with("twist") || e.starts_with("finish"), "the verifier rejects: {e}");

    // The verifier's statement says memory starts at a different image than the prover's.
    let (_, forged) = system(Init::Image((0..16).map(|k| k as u64 + 1).collect()));
    let e = run(&layout, &co, &forged, &words).unwrap_err();
    assert!(e.starts_with("twist") || e.starts_with("finish"), "{e}");
}

#[test]
fn umem_twist_zk_chains_two_turns_and_rejects_one_bit_suspend_resume_tamper() {
    use dsig_binfield::zk_ligero::BinZkProfile;
    use dsig_slab::twist::{UmemChainError, prove_umem_chain, verify_umem_chain};
    use dsig_slab::zk::ZkPcsMode;

    // `log_k = 5` (`K = 32` cells -> 2048 blinding bits >= 1280 for 2-turn shared boundary root).
    let p = params(5, LOG_T).unwrap();
    let names: Vec<(String, usize)> = zk_segments(&p).iter().map(|(s, v)| (format!("ram/{s}"), *v)).collect();
    let specs: Vec<(&str, usize)> = names.iter().map(|(n, v)| (n.as_str(), *v)).collect();
    let layout = Layout::new(&specs).unwrap();

    let mem0: Vec<u64> = (0..32u64).map(|k| 0xABCD_0000 + k).collect();
    let ops1: Vec<Op> = (0..(1 << LOG_T))
        .map(|j| {
            if j < 32 {
                Op::Write(j as u32, 0x1111_0000_0000_0000 | (j as u64))
            } else {
                Op::Read((j % 32) as u32)
            }
        })
        .collect();
    let ops2: Vec<Op> = (0..(1 << LOG_T))
        .map(|j| {
            if j < 32 {
                Op::Read(j as u32)
            } else if j < 64 {
                Op::Write((j - 32) as u32, 0x2222_0000_0000_0000 | (j as u64))
            } else {
                Op::Read((j % 32) as u32)
            }
        })
        .collect();

    let (w1, mem1) = TwistWitness::execute_ops(&p, &Init::Image(mem0.clone()), &ops1).unwrap();
    let (w2, mem2) = TwistWitness::execute_ops(&p, &Init::Image(mem1.clone()), &ops2).unwrap();

    let mut rng = XofRng::from_seed([0x55; 32]);
    let chain = prove_umem_chain(
        &layout,
        "ram",
        &p,
        mem0.clone(),
        &[w1.clone(), w2.clone()],
        vec![mem1.clone(), mem2.clone()],
        BinZkProfile::Everyday80,
        ZkPcsMode::Ligero,
        &mut rng,
    )
    .unwrap();
    assert_eq!(chain.turns[0].boundary.final_root, chain.turns[1].boundary.init_root);
    verify_umem_chain(&layout, "ram", &p, &chain, BinZkProfile::Everyday80, ZkPcsMode::Ligero).unwrap();

    // Negative refuter 1: tamper 1 bit of memory between Turn 1 suspend and Turn 2 resume ->
    // Turn 1's committed final memory disagrees with Turn 1's trace and MUST be rejected.
    let mut mem1_tampered = mem1;
    mem1_tampered[13] ^= 1 << 5;
    let (w2_tampered, mem2_tampered) = TwistWitness::execute_ops(&p, &Init::Image(mem1_tampered.clone()), &ops2).unwrap();
    let forged_chain = prove_umem_chain(
        &layout,
        "ram",
        &p,
        mem0,
        &[w1, w2_tampered],
        vec![mem1_tampered, mem2_tampered],
        BinZkProfile::Everyday80,
        ZkPcsMode::Ligero,
        &mut rng,
    )
    .unwrap();
    assert!(
        verify_umem_chain(&layout, "ram", &p, &forged_chain, BinZkProfile::Everyday80, ZkPcsMode::Ligero).is_err(),
        "tampering 1 bit between Turn 1 suspend and Turn 2 resume must be rejected"
    );

    // Negative refuter 2: swapping Turn 2's `init_root` away from Turn 1's `final_root` rejects at boundary link check.
    let mut broken_link = chain;
    broken_link.turns[1].boundary.init_root = broken_link.roots[0];
    assert_eq!(
        verify_umem_chain(&layout, "ram", &p, &broken_link, BinZkProfile::Everyday80, ZkPcsMode::Ligero),
        Err(UmemChainError::BoundaryLinkMismatch { turn: 1 })
    );
}
