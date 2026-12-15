//! Compare independent SLP1 proofs with one SLB1 proof for the same public conservation turns.
//! Run from the workshop root with
//! `DSIG_THREADS=2 cargo run --offline --locked -j2 -p panzk-zkvm --profile test --example conservation_batch`.
//!
//! This uses the eight legs from `pure_hash_block_batch_verifies_three_turns_under_one_opening`
//! with a synthetic anchor, era zero and a fee of ten. All 27 statement words are public.
//! The batch prover derives all witnesses together. It does not aggregate client proofs.
//! Sizes count serialized proofs only, excluding statements, envelopes, nullifier proofs,
//! consensus and settlement. Randomness changes the multipath lengths on each run.

#[cfg(not(feature = "full"))]
fn main() {
    eprintln!("Enable panzk-zkvm's full feature to measure spine conservation.");
}

#[cfg(feature = "full")]
fn main() {
    use std::{hint::black_box, time::Instant};
    use dsig_binfield::BinZkProfile;
    use dsig_slab::{
        slab_circuit::{
            SlabBatchItem, SlabBatchProof, SlabCircuitProof, verify_slab_circuit_batch,
        },
        zk::ZkPcsMode,
    };
    use panzk_zkvm::layerless_spine::{
        EnvelopeBucket, NullifierClass, PermutedBatchMember, PermutedConservationK4Proof,
        PermutedRawLeg, build_permuted_conservation_witness, output_nf, pinned_permuted_conservation_k4_circuit,
        prove_permuted_conservation_k4_batch, prove_permuted_conservation_k4_proof,
        verify_permuted_conservation_k4_proof,
    };

    let fresh = |tag: u8| {
        let mut key = [0; 50];
        let mut seed = [0; 50];
        key[0] = tag;
        seed[1] = tag;
        output_nf(&key, &seed, tag)
    };
    let legs = [
        (1, 50),
        (1, 40),
        (5, 20),
        (5, 20),
        (7, 0),
        (7, 0),
        (8, 0),
        (8, 0),
    ];
    let legs = std::array::from_fn(|i| PermutedRawLeg {
        asset: legs[i].0,
        amount: legs[i].1,
        is_output: i % 2 == 1,
    });
    let target = [1, 0, 10];
    let pairs: Vec<_> = (100..164)
        .step_by(4)
        .map(|j| ([fresh(j), fresh(j + 1)], [fresh(j + 2), fresh(j + 3)]))
        .collect();
    let members: Vec<_> = pairs
        .iter()
        .map(|(nfs, cms)| PermutedBatchMember {
            anchor_tct_root: [3; 50],
            era_idx: 0,
            bucket: EnvelopeBucket::Small,
            nfs,
            cms,
            expiry_era: None,
            target,
            unsorted_legs: legs,
        })
        .collect();

    // Reconstruct the pinned small-envelope format independently for the public verifier.
    let contexts: Vec<_> = members
        .iter()
        .map(|m| {
            let mut bytes = b"panzk-zkvm/layerless-permuted-conservation-k4/v1".to_vec();
            bytes.extend(m.anchor_tct_root);
            bytes.extend([m.era_idx, 0]); // Small
            NullifierClass::Eternal.encode_into(&mut bytes);
            for digests in [m.nfs, m.cms] {
                bytes.extend((digests.len() as u32).to_le_bytes());
                for d in digests {
                    bytes.extend(d);
                }
            }
            bytes
        })
        .collect();
    let circuit = pinned_permuted_conservation_k4_circuit().unwrap();
    let pub_io = PermutedConservationK4Proof::pub_io(target, &legs);
    let items: Vec<_> = contexts
        .iter()
        .map(|context| SlabBatchItem {
            circuit,
            pub_io: &pub_io,
            context,
        })
        .collect();

    // A native participant who already has these public legs can reconstruct
    // the entire witness. The builder runs the pinned circuit's check_witness.
    // This checks arithmetic only. No evidence of authorization, context
    // binding, ownership or membership is implied by successful reconstruction.
    let mut changed = legs;
    changed[0].amount += 1;
    assert!(build_permuted_conservation_witness(target, &changed).is_err());
    assert!(build_permuted_conservation_witness([1, 0, 11], &legs).is_err());
    const SAMPLES: u128 = 2048;
    let start = Instant::now();
    for _ in 0..SAMPLES {
        black_box(build_permuted_conservation_witness(black_box(target), black_box(&legs)).unwrap());
    }
    let direct_ns = start.elapsed().as_nanos() / SAMPLES;
    eprintln!("public arithmetic only: {} statement bytes, 0 proof bytes, {direct_ns} ns/turn", pub_io.len() * 8);
    let mode = ZkPcsMode::Uniform;
    println!(
        "profile,turns,separate_bytes,separate_openings_bytes,joint_bytes,joint_opening_bytes,separate_prove_us,separate_verify_us,joint_prove_us,joint_verify_us"
    );
    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        let mut separate = 0;
        let mut openings = 0;
        let mut proving = 0;
        let mut verifying = 0;
        for (i, m) in members.iter().enumerate() {
            let t = Instant::now();
            let mut single = prove_permuted_conservation_k4_proof(
                m.anchor_tct_root,
                m.era_idx,
                m.bucket,
                m.nfs,
                m.cms,
                m.expiry_era,
                target,
                legs,
                profile,
                mode,
                [1; 32],
            )
            .unwrap();
            let wire = single.slab_proof.to_bytes();
            proving += t.elapsed().as_micros();
            let t = Instant::now();
            single.slab_proof = SlabCircuitProof::from_bytes(&wire).unwrap();
            verify_permuted_conservation_k4_proof(
                &single,
                m.era_idx,
                m.bucket,
                m.nfs,
                m.cms,
                m.expiry_era,
                profile,
                mode,
            )
            .unwrap();
            verifying += t.elapsed().as_micros();
            separate += wire.len();
            openings += single.slab_proof.opening.to_bytes().len();
            let n = i + 1;
            if !matches!(n, 1 | 2 | 3 | 4 | 8 | 16) {
                continue;
            }
            let t = Instant::now();
            let batch = prove_permuted_conservation_k4_batch(&members[..n], profile, mode, [2; 32])
                .unwrap();
            let wire = batch.to_wire_bytes();
            let joint_proving = t.elapsed().as_micros();
            let t = Instant::now();
            let decoded = SlabBatchProof::from_wire_bytes(&wire).unwrap();
            verify_slab_circuit_batch(&items[..n], profile, mode, &decoded).unwrap();
            let joint_verifying = t.elapsed().as_micros();
            println!(
                "{profile:?},{n},{separate},{openings},{},{},{proving},{verifying},{joint_proving},{joint_verifying}",
                wire.len(),
                decoded.opening.to_bytes().len()
            );
        }
    }
}
