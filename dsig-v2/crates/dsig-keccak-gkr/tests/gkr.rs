use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::merkle::bin_hash_node;
use dsig_binfield::{BIN_DIGEST_BYTES, BIN_EXT_BYTES, BinDigest, BinExt, BinTarget, BinTranscript};
use dsig_field::keccak::{DOMAIN_NODE, RATE, RC, keccak_f, keccak_p, round};
use dsig_field::rng::SplitMix64;
use dsig_keccak_gkr::{
    BatchCommitProof, Boundary, BoundaryClaim, GkrError, GkrProof, State, Variant, boundary_words, instance_blocks,
    prove, prove_committed, table_instances, verify, verify_committed, verify_committed_with_target,
};

fn random_states(count: usize, seed: u64) -> Vec<State> {
    let mut rng = SplitMix64::new(seed);
    (0..count).map(|_| [(); 25].map(|_| rng.next_u64())).collect()
}

fn transcript() -> BinTranscript {
    BinTranscript::new(b"keccak-bin-gkr test")
}

struct Tables {
    input: Vec<u64>,
    midpoint: Vec<u64>,
    output: Vec<u64>,
}

impl Tables {
    fn get(&self, b: Boundary) -> &[u64] {
        match b {
            Boundary::Input => &self.input,
            Boundary::Midpoint => &self.midpoint,
            Boundary::Output => &self.output,
        }
    }

    fn get_mut(&mut self, b: Boundary) -> &mut Vec<u64> {
        match b {
            Boundary::Input => &mut self.input,
            Boundary::Midpoint => &mut self.midpoint,
            Boundary::Output => &mut self.output,
        }
    }

    fn failing(&self, claims: &[BoundaryClaim]) -> Vec<usize> {
        claims
            .iter()
            .enumerate()
            .filter(|(_, c)| mle_eval_bits(self.get(c.table), &c.point) != c.value)
            .map(|(i, _)| i)
            .collect()
    }
}

struct Run {
    proof: GkrProof,
    claims: Vec<BoundaryClaim>,
    tables: Tables,
}

fn run(variant: Variant, count: usize, seed: u64) -> Run {
    let inputs = random_states(count, seed);
    let (states, proof) = prove(variant, b"gkr-test-boundary", &inputs, &mut transcript());
    for (b, input) in inputs.iter().enumerate() {
        let mut s = *input;
        match variant {
            Variant::TurboShake12 => keccak_p(&mut s, 12),
            Variant::Keccak24 => keccak_f(&mut s),
            Variant::Keccak24Checkpointed => {
                let mut half = *input;
                for &rc in &RC[..12] {
                    round(&mut half, rc);
                }
                assert_eq!(states.midpoints[b], half, "midpoint {b}");
                keccak_f(&mut s);
            }
        }
        assert_eq!(states.outputs[b], s, "output {b}");
    }
    let bytes = proof.to_bytes();
    assert_eq!(bytes.len(), proof.proof_size_bytes());
    assert_eq!(GkrProof::from_bytes(&bytes).as_ref(), Some(&proof));
    let claims = verify(variant, count, b"gkr-test-boundary", &proof, &mut transcript()).expect("honest proof verifies");
    let expected: Vec<Boundary> = match variant {
        Variant::TurboShake12 | Variant::Keccak24 => vec![Boundary::Output, Boundary::Input],
        Variant::Keccak24Checkpointed => vec![Boundary::Output, Boundary::Midpoint, Boundary::Midpoint, Boundary::Input],
    };
    assert_eq!(claims.iter().map(|c| c.table).collect::<Vec<_>>(), expected);
    let tables = Tables {
        input: boundary_words(&inputs),
        midpoint: if states.midpoints.is_empty() { Vec::new() } else { boundary_words(&states.midpoints) },
        output: boundary_words(&states.outputs),
    };
    assert_eq!(tables.failing(&claims), Vec::<usize>::new(), "honest claims discharge");
    Run { proof, claims, tables }
}

fn bit_flips(r: &mut Run, variant: Variant, count: usize) {
    let mut rng = SplitMix64::new(count as u64);
    let mut tables = vec![Boundary::Input, Boundary::Output];
    if variant == Variant::Keccak24Checkpointed {
        tables.push(Boundary::Midpoint);
    }
    for t in tables {
        let inst = rng.next_u64() as usize % count;
        let bit_in_state = rng.next_u64() as usize % 1600;
        let word_idx = inst * 32 + bit_in_state / 64;
        let bit_mask = 1u64 << (bit_in_state % 64);
        r.tables.get_mut(t)[word_idx] ^= bit_mask;
        let failing = r.tables.failing(&r.claims);
        let on_table: Vec<usize> = r.claims.iter().enumerate().filter(|(_, c)| c.table == t).map(|(i, _)| i).collect();
        assert_eq!(failing, on_table, "{t:?} inst {inst} bit {bit_in_state}");
        r.tables.get_mut(t)[word_idx] ^= bit_mask;
    }
}

fn tamper_element(proof: &GkrProof, e: usize) -> GkrProof {
    let mut bytes = proof.to_bytes();
    let off = 2 * dsig_binfield::wire::COUNT_BYTES + BIN_EXT_BYTES * e;
    let x = BinExt::from_bytes(bytes[off..off + BIN_EXT_BYTES].try_into().unwrap()) ^ BinExt::ONE;
    bytes[off..off + BIN_EXT_BYTES].copy_from_slice(&x.to_bytes());
    GkrProof::from_bytes(&bytes).unwrap()
}

fn tampering(r: &Run, variant: Variant, count: usize) {
    let elements = (r.proof.proof_size_bytes() - 2 * dsig_binfield::wire::COUNT_BYTES) / BIN_EXT_BYTES;
    let mut rng = SplitMix64::new(7);
    let mut picks = vec![0, 1, elements - 1];
    picks.extend((0..12).map(|_| rng.next_u64() as usize % elements));
    for e in picks {
        let bad = tamper_element(&r.proof, e);
        match verify(variant, count, b"gkr-test-boundary", &bad, &mut transcript()) {
            Err(_) => {}
            Ok(claims) => assert!(!r.tables.failing(&claims).is_empty(), "element {e} tamper accepted"),
        }
    }
}

fn full_check(variant: Variant, count: usize, seed: u64) {
    let mut r = run(variant, count, seed);
    bit_flips(&mut r, variant, count);
    tampering(&r, variant, count);
}

#[test]
fn turboshake_64_and_512() {
    full_check(Variant::TurboShake12, 64, 1);
    full_check(Variant::TurboShake12, 512, 2);
}

#[test]
fn keccak24_64_and_512() {
    full_check(Variant::Keccak24, 64, 4);
    full_check(Variant::Keccak24, 512, 5);
    full_check(Variant::Keccak24Checkpointed, 64, 6);
}

#[test]
fn small_batches() {
    for count in [1, 2, 4, 8, 16, 32] {
        run(Variant::TurboShake12, count, 10 + count as u64);
        run(Variant::Keccak24, count, 20 + count as u64);
        run(Variant::Keccak24Checkpointed, count, 30 + count as u64);
    }
}

#[test]
fn tampered_messages_are_caught_where_they_are_checked() {
    let r = run(Variant::TurboShake12, 64, 30);
    let verdict = |e: usize| verify(Variant::TurboShake12, 64, b"gkr-test-boundary", &tamper_element(&r.proof, e), &mut transcript());
    // Layout at 64 instances: the top value, then layer 12's 47 product coefficients, 2 x 2
    // pack-round coefficients, 3 x 11 position-round coefficients and 3 values.
    let (product, packs, positions) = (1, 1 + 47, 1 + 47 + 4);
    let values = positions + 33;
    assert_eq!(verdict(product), Err(GkrError::Product { layer: 12 }));
    assert_eq!(verdict(product + 46), Err(GkrError::Product { layer: 12 }));
    assert_eq!(verdict(packs), Err(GkrError::Layer { layer: 12 }));
    assert_eq!(verdict(positions + 1), Err(GkrError::Layer { layer: 12 }));
    assert_eq!(verdict(values + 2), Err(GkrError::Layer { layer: 12 }));
    let elements = (r.proof.proof_size_bytes() - 2 * dsig_binfield::wire::COUNT_BYTES) / BIN_EXT_BYTES;
    assert_eq!(verdict(elements - 2), Err(GkrError::Input), "an input-round coefficient");
    // The value below is checked against the input reduction too.
    assert_eq!(verdict(elements - 1), Err(GkrError::Input), "the input value");

    let mut rc = run(Variant::Keccak24Checkpointed, 64, 31);
    rc.tables.midpoint[17 * 32 + 3] ^= 1u64 << 40;
    assert_eq!(rc.tables.failing(&rc.claims), vec![1, 2]);
}

#[test]
fn committed_gkr_plus_binpcs_end_to_end() {
    let inputs = random_states(64, 99);
    for target in [BinTarget::Classical128, BinTarget::Qrom128] {
        let (outs, proof) = prove_committed(Variant::Keccak24, &inputs, target, dsig_binfield::Destination::Offchain, &mut transcript()).unwrap();
        assert_eq!(outs.len(), 64);
        let bytes = proof.to_bytes();
        let decoded = BatchCommitProof::from_bytes(&bytes, proof.pcs.digest_width).expect("round-trip decode");
        verify_committed_with_target(Variant::Keccak24, 64, target, dsig_binfield::Destination::Offchain, &decoded.commitment, &decoded, &mut transcript()).unwrap();
        if target == BinTarget::Classical128 {
            // A Classical128 proof MUST be rejected by mandatory Qrom128 `verify_committed`!
            assert!(verify_committed(Variant::Keccak24, 64, &decoded.commitment, &decoded, &mut transcript()).is_err());
        } else {
            verify_committed(Variant::Keccak24, 64, &decoded.commitment, &decoded, &mut transcript()).unwrap();
        }

        let mut bad = bytes.clone();
        bad[120] ^= 1;
        if let Some(p) = BatchCommitProof::from_bytes(&bad, proof.pcs.digest_width) {
            assert!(verify_committed_with_target(Variant::Keccak24, 64, target, dsig_binfield::Destination::Offchain, &decoded.commitment, &p, &mut transcript()).is_err());
        }
    }
}

#[test]
fn instance_blocks_are_aligned_binary_digits() {
    assert_eq!(instance_blocks(293_020), vec![(0, 18), (1 << 18, 15)]);
    assert_eq!(table_instances(293_020), 1 << 19);
    assert_eq!(instance_blocks(142_324), vec![(0, 17), (1 << 17, 14)]);
    assert_eq!(instance_blocks(196_560), vec![(0, 17), (1 << 17, 16)]);
    for log in 0..21 {
        assert_eq!(instance_blocks(1 << log), vec![(0, log)]);
    }
    assert_eq!(instance_blocks(300), vec![(0, 9)]);
    assert_eq!(instance_blocks(8_200), vec![(0, 13), (1 << 13, 12)]);
    for count in [3usize, 100, 1000, 4097, 8_193, 80_000, 142_324, 196_560, 293_020, 1_000_001] {
        let blocks = instance_blocks(count);
        let &(last, v) = blocks.last().unwrap();
        let covered = last + (1 << v);
        assert!(covered >= count && covered <= count.next_power_of_two() && blocks.len() <= 2, "{count}: {blocks:?}");
        assert!(blocks.iter().all(|&(o, v)| o % (1 << v) == 0), "{count}: {blocks:?}");
    }
}

/// A batch of 8,200 permutations is two GKR blocks (8,192 and 4,096) over one table of 16,384
/// instances: the outputs are Keccak-f of the inputs, the proof decodes and verifies at 8,200,
/// and not at a count whose blocks differ, nor with a byte of the second block's GKR changed.
#[test]
fn committed_batch_of_any_count() {
    let inputs = random_states(8_200, 7);
    let target = BinTarget::Classical128;
    let dest = dsig_binfield::Destination::Offchain;
    let (outs, proof) = prove_committed(Variant::Keccak24, &inputs, target, dest, &mut transcript()).unwrap();
    assert_eq!(proof.gkr.len(), 2);
    assert_eq!(outs.len(), 8_200);
    for (i, o) in inputs.iter().zip(&outs) {
        let mut s = *i;
        keccak_f(&mut s);
        assert_eq!(&s, o);
    }
    let bytes = proof.to_bytes();
    let decoded = BatchCommitProof::from_bytes(&bytes, proof.pcs.digest_width).expect("round-trip decode");
    assert_eq!(decoded, proof);
    verify_committed_with_target(Variant::Keccak24, 8_200, target, dest, &decoded.commitment, &decoded, &mut transcript()).unwrap();
    assert!(verify_committed_with_target(Variant::Keccak24, 12_289, target, dest, &decoded.commitment, &decoded, &mut transcript()).is_err());
    let second = 56 + 8 + decoded.gkr[0].to_bytes().len() + 8 + 40;
    let mut bad = bytes.clone();
    bad[second] ^= 1;
    if let Some(p) = BatchCommitProof::from_bytes(&bad, proof.pcs.digest_width) {
        assert!(verify_committed_with_target(Variant::Keccak24, 8_200, target, dest, &decoded.commitment, &p, &mut transcript()).is_err());
    }
}

#[test]
fn turboshake_matches_hash_node() {
    let mut rng = SplitMix64::new(40);
    let mut pairs = Vec::new();
    let mut inputs = Vec::new();
    for i in 0..16u64 {
        let mut l: BinDigest = [0; BIN_DIGEST_BYTES];
        let mut r: BinDigest = [0; BIN_DIGEST_BYTES];
        rng.fill(&mut l);
        rng.fill(&mut r);
        let (tree, level, index) = (i % 5, (i as u32 % 7) + 1, i * 13);
        let mut block = [0u8; RATE];
        block[..BIN_DIGEST_BYTES].copy_from_slice(&l);
        block[BIN_DIGEST_BYTES..2 * BIN_DIGEST_BYTES].copy_from_slice(&r);
        block[96..104].copy_from_slice(&tree.to_le_bytes());
        block[104..112].copy_from_slice(&(level as u64).to_le_bytes());
        block[112..120].copy_from_slice(&index.to_le_bytes());
        block[120] = DOMAIN_NODE;
        block[RATE - 1] |= 0x80;
        let mut s = [0u64; 25];
        for (word, chunk) in s.iter_mut().zip(block.chunks_exact(8)) {
            *word = u64::from_le_bytes(chunk.try_into().unwrap());
        }
        inputs.push(s);
        pairs.push((tree, level, index, l, r));
    }
    let (states, proof) = prove(Variant::TurboShake12, b"hash-node-boundary", &inputs, &mut transcript());
    let claims = verify(Variant::TurboShake12, 16, b"hash-node-boundary", &proof, &mut transcript()).unwrap();
    let tables = Tables { input: boundary_words(&inputs), midpoint: Vec::new(), output: boundary_words(&states.outputs) };
    assert!(tables.failing(&claims).is_empty());
    for ((tree, level, index, l, r), out) in pairs.iter().zip(&states.outputs) {
        let bytes: Vec<u8> = out.iter().flat_map(|w| w.to_le_bytes()).collect();
        assert_eq!(&bytes[..BIN_DIGEST_BYTES], &bin_hash_node(dsig_binfield::merkle::DigestWidth::W48, *tree, *level, *index, l, r)[..]);
    }
}

/// The proof of fixed inputs is these bytes on every machine and every carryless tier
/// (`DSIG_CLMUL`): the layer kernels (`mixed::add_row` on `PCLMULQDQ` or portable, the field's
/// backends) are different code for one function of the witness and the transcript.
#[test]
fn proof_bytes_of_fixed_inputs_are_pinned() {
    let cases = [(Variant::TurboShake12, 64), (Variant::Keccak24, 64), (Variant::Keccak24Checkpointed, 8)];
    let digests: Vec<String> = cases
        .into_iter()
        .enumerate()
        .map(|(i, (variant, count))| {
            let inputs = random_states(count, 0x6b67_0000 + i as u64);
            let (_, proof) = prove(variant, b"gkr-test-boundary", &inputs, &mut transcript());
            dsig_field::keccak::keccak256(&proof.to_bytes()).iter().map(|b| format!("{b:02x}")).collect()
        })
        .collect();
    assert_eq!(
        digests,
        [
            "e02b6cae7cececf2e94ac78ea1ce2eba9ef20489c1ecd3eee06a90414ef60ff1",
            "9d445df670faa7482ec7d4732a27c574ffbd6f142e965958eeb80b912ee6a980",
            "feac4b7710bf812a16a80127c62e5fb401b9ec8ee1902ccbfc0116f342cb5d17",
        ]
    );
}
