//! Profile the standalone fill policy. The combined spend size is a capacity screen.
#[cfg(feature = "full")]
fn main() {
    use panzk_zkvm::defeasible_intent::*;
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
    let program = pinned_defeasible_policy_program().unwrap();
    let exec =
        execute_raw_defeasible_policy(facts.pack(), window.pack(), [1, 2, 3, 4], [0; 4]).unwrap();
    let layout = program.zk_layout(&exec).unwrap();
    let mut live = 0;
    for seg in layout.segments() {
        let bits = layout.segment_data_bits(layout.id(&seg.name).unwrap());
        assert_eq!(bits % 64, 0);
        println!("{} {} words", seg.name, bits / 64);
        live += bits / 64;
    }
    let proof = program.prove_zk_compact20(&exec, [0x77; 32]).unwrap();
    program
        .verify_zk_compact20(&exec.statement, &proof)
        .unwrap();
    println!(
        "{} live words, {} bytes, {} outside opening",
        live,
        proof.byte_len(),
        proof.byte_len() - proof.opening.byte_len()
    );

    use dsig_binfield::{
        BinPcsParams, BinZkProfile,
        pcs::{
            WORD_CLAIM_INDEX_BITS,
            uniform::{MIN_UNIFORM_ROWS_128, UniformPlan},
        },
    };
    use dsig_slab::{Axis, Layout, zk::uniform_target};
    let words = [Axis::zero(13, 6176)];
    let mut parts = vec![("words", vec![words.as_slice()])];
    for seg in layout.segments() {
        let id = layout.id(&seg.name).unwrap();
        parts.push((
            seg.name.as_str(),
            layout.parts(id).iter().map(Vec::as_slice).collect(),
        ));
    }
    let specs: Vec<_> = parts
        .iter()
        .map(|(name, axes)| (*name, axes.as_slice()))
        .collect();
    let combined = Layout::tiled_parts(&specs).unwrap();
    // Standalone slots before batch masks. Reprice after lowering a joint circuit.
    let slots = 538 + (59 + 87 + 85 + 147 + 122 + 103 + 24);
    for bits in [20, 21] {
        let params = BinPcsParams::new_with_schedule(
            bits,
            9,
            vec![6],
            bits - 12,
            uniform_target(BinZkProfile::Standard128),
            18,
        )
        .unwrap();
        let plan = UniformPlan::from_params(params, MIN_UNIFORM_ROWS_128).unwrap();
        let placed = combined.place_with_reserved(
            bits,
            &plan.reserved_blocks(),
            5 * (slots + 2 * bits),
            1 << plan.pad_bits,
        );
        let fits = placed.is_ok_and(|r| r.bank_index_mask().count_ones() <= WORD_CLAIM_INDEX_BITS);
        assert_eq!(fits, bits == 21);
        // Full-fiber estimator less five recovered words per distinct leaf.
        // Add ZKU1 header, batch vector length, two fields per round and final value.
        let p = &plan.params;
        let bytes = p.expected_proof_bytes(1);
        let opening =
            bytes.total() - bytes.fibers[0] * 5.0 / 64.0 + (64 + 8 + 80 * bits + 40) as f64;
        println!(
            "bits={bits} fits={fits} queries={} expected opening={opening:.1} B",
            p.queries
        );
    }
}
#[cfg(not(feature = "full"))]
fn main() {
    panic!("enable the full feature");
}
