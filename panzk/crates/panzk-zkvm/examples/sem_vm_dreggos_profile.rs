//! Local Standard128 profiles of two Lean-emitted semantic VM books.
//! DSIG_THREADS=2 cargo run --profile test -p panzk-zkvm --example sem_vm_dreggos_profile
//!
//! Use test inputs only. No external facts are established, no payment is made,
//! and the proof components are not a chain transaction. Prove includes execution
//! and fresh entropy. Serialization and prefix installation follow both timers.

use std::time::Instant;

use dsig_binfield::{BinZkProfile, wire::Writer};
use panzk_zkvm::pancake_weld::{
    CapRingState, prove_pancake_cap_ring_weld, verify_pancake_cap_ring_weld,
};
use panzk_zkvm::zolean::ZoleanProof;

const PROFILE: BinZkProfile = BinZkProfile::Standard128;

#[cfg(feature = "full")]
fn policy() {
    use panzk_zkvm::defeasible_intent::{
        ATOM_KYC_TIER2, ATOM_MERKLE_ANCHOR_OK, ATOM_QUOTE_FRESH, PolicyFactInput,
        PolicyWindowInput, bit_of, prove_defeasible_policy, verify_defeasible_policy,
    };
    let facts = PolicyFactInput {
        base_facts: (bit_of(ATOM_KYC_TIER2)
            | bit_of(ATOM_QUOTE_FRESH)
            | bit_of(ATOM_MERKLE_ANCHOR_OK)) as u8,
        observed_slippage_bps: 30,
        max_slippage_bps: 50,
        now_slot_low: 100,
    };
    let window = PolicyWindowInput {
        expiry_slot_low: 200,
        fill_amount: 100,
        max_fill_amount: 500,
    };
    let start = Instant::now();
    let cert = prove_defeasible_policy(facts, window, [1, 2, 3, 4], PROFILE, [0x77; 32]).unwrap();
    let prove = start.elapsed();
    let start = Instant::now();
    verify_defeasible_policy(&cert).unwrap();
    let verify = start.elapsed();
    println!(
        "fill policy: prove {prove:.2?}, verify {verify:.2?}, SVZ7 {} B (opening {} B)",
        cert.proof.to_bytes().len(),
        cert.proof.opening.to_bytes().len()
    );
}

fn cap_ring() {
    let state = CapRingState::new(1, 2, 5, [0x11, 0x22, 0, 0, 0, 0, 0, 0], 0xff);
    let start = Instant::now();
    let (cert, trace, env) =
        prove_pancake_cap_ring_weld(&state, 0xcafe, 0x0f, 16, PROFILE, [0x42; 32]).unwrap();
    let prove = start.elapsed();
    // This local fixture uses the environment and goal for the generated trace.
    // An external verifier would have to authenticate its expected inputs.
    let start = Instant::now();
    verify_pancake_cap_ring_weld(&cert, &env.env.env_root, &env.safety_goal_hash, PROFILE).unwrap();
    let verify = start.elapsed();
    assert!(trace.accepted);
    let post = CapRingState::from_vec(&trace.final_mem).unwrap();
    assert!(post.is_safe());
    assert_eq!((post.count(), post.epoch(), post.cells[7]), (3, 6, 0xcafe));

    let [turn] = &cert.umem_chain.turns[..] else {
        panic!("expected one memory turn")
    };
    let mut twist = Writer::new();
    turn.twist
        .twist
        .write_with(&mut twist, &turn.twist.twist.inner().to_bytes());
    let ram = twist.finish().len();
    let slab = turn.opening.to_bytes().len();
    let boundaries: usize = cert
        .umem_chain
        .boundary_openings
        .iter()
        .map(|b| b.to_bytes().len())
        .sum();
    let vm = cert.sem_proof.to_bytes().len();
    let theorem = cert.zolean_cert.to_bytes().len();
    let ZoleanProof::Zk(kernel) = &cert.zolean_cert.proof else {
        panic!("expected hiding theorem proof")
    };
    let summed = vm + ram + slab + boundaries + theorem;
    println!("capability ring push: prove {prove:.2?}, verify {verify:.2?}");
    println!(
        "  SVZ7 {vm} B (opening {} B), .zolean {theorem} B (opening {} B)",
        cert.sem_proof.opening.to_bytes().len(),
        kernel.opening.to_bytes().len()
    );
    println!("  Twist {ram} B, RAM slab opening {slab} B, boundary openings {boundaries} B");
    println!(
        "  proof parts {summed} B, excluding outer framing, public statement, roots and boundary claims"
    );

    #[cfg(feature = "full")]
    {
        use panzk_zkvm::pancake_weld::{CAP_RING_LOG_K, apply_pancake_weld_to_prefix_umem};
        use panzk_zkvm::prefix_umem::{BitPrefix, PrefixRadixUmem, UmemRegionSlot};
        let active = BitPrefix::from_bits(vec![false]);
        let other = BitPrefix::from_bits(vec![true]);
        let tree = PrefixRadixUmem::branch(
            PrefixRadixUmem::Leaf(UmemRegionSlot::from_twist_root(
                CAP_RING_LOG_K as u8,
                cert.pre_umem_root,
            )),
            PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin {
                carrier_digest: [0xab; 50],
            }),
        );
        let (next, old_root, new_root) =
            apply_pancake_weld_to_prefix_umem(&tree, &active, &other, &cert).unwrap();
        assert_ne!(old_root, new_root);
        assert_eq!(tree.get_at(&other), next.get_at(&other));
    }
}

fn main() {
    for run in 1..=4 {
        println!("run {run}, {PROFILE:?}");
        #[cfg(feature = "full")]
        policy();
        cap_ring();
    }
}
