//! GPU vs CPU differential tests at small sizes. Without a Vulkan GPU every test prints
//! "skipped: no Vulkan device" and returns; with `DSIG_VULKAN_REQUIRE_GPU=1` it fails instead.

use dsig_binfield::BinTranscript;
use dsig_field::fp::{Fp, P};
use dsig_field::keccak::State;
use dsig_field::merkle::root_from_opening;
use dsig_field::rng::SplitMix64;
use dsig_keccak_gkr::Variant;
use dsig_lattice_pcs::params::AkitaParams;
use dsig_vulkan::keccak::TraceOutputs;
use dsig_vulkan::{Device, Error, cpu, gkr};

fn gpu(test: &str) -> Option<Device> {
    match Device::open() {
        Ok(d) => {
            eprintln!("{test}: running on {} (Vulkan {:?})", d.info().name, d.info().api_version);
            Some(d)
        }
        Err(e) => {
            assert!(std::env::var_os("DSIG_VULKAN_REQUIRE_GPU").is_none(), "{test}: GPU required but unavailable: {e}");
            eprintln!("{test}: skipped: no Vulkan device ({e})");
            None
        }
    }
}

fn states(n: usize, seed: u64) -> Vec<State> {
    let mut rng = SplitMix64::new(seed);
    (0..n).map(|_| core::array::from_fn(|_| rng.next_u64())).collect()
}

#[test]
fn keccak_trace_matches_cpu_and_prover() {
    let Some(dev) = gpu("keccak_trace") else { return };
    for variant in [Variant::TurboShake12, Variant::Keccak24] {
        for n in [1usize, 2, 64, 128, 256] {
            let inp = states(n, 100 + n as u64);
            let g = dev.keccak_trace(variant, &inp, TraceOutputs { states: true, bitsliced: true }).unwrap();
            assert_eq!(g.states, cpu::keccak_states(variant, &inp).unwrap(), "{variant:?} n={n} states");
            assert_eq!(g.bitsliced, cpu::keccak_trace_bitsliced(variant, &inp).unwrap(), "{variant:?} n={n} bitsliced");
            let mut t = BinTranscript::new(b"dsig-vulkan/diff");
            let (b, _) = dsig_keccak_gkr::prove(variant, b"stmt", &inp, &mut t);
            for i in 0..n {
                assert_eq!(b.outputs[i], g.states[i * (g.rounds + 1) + g.rounds]);
            }
        }
    }
    assert!(matches!(dev.keccak_trace(Variant::Keccak24, &states(3, 1), TraceOutputs { states: true, bitsliced: false }), Err(Error::Shape(_))));
    assert!(matches!(dev.keccak_trace(Variant::Keccak24Checkpointed, &states(4, 1), TraceOutputs { states: true, bitsliced: false }), Err(Error::Unsupported(_))));
}

#[test]
fn gkr_chi_round_matches_cpu_and_the_prover_message() {
    let Some(dev) = gpu("gkr_chi_round") else { return };
    for (variant, log) in [(Variant::Keccak24, 7usize), (Variant::TurboShake12, 8), (Variant::Keccak24, 6)] {
        let n = 1usize << log;
        let rounds = variant.gkr_rounds();
        let inp = states(n, 7 + log as u64);
        let t0 = BinTranscript::new(b"dsig-vulkan/gkr-diff");
        let mut tp = t0.clone();
        let (_, proof) = dsig_keccak_gkr::prove(variant, b"boundary", &inp, &mut tp);
        let mut tv = t0.clone();
        let point = gkr::initial_point(variant, log, b"boundary", &mut tv);
        let (rx, rb) = point.split_at(11);

        let resident = dev.keccak_trace_resident(variant, &inp).unwrap();
        let gpu_sums = dev.gkr_chi_round(&resident, rounds - 1, rx, rb).unwrap();
        let cpu_trace = cpu::keccak_trace_bitsliced(variant, &inp).unwrap();
        assert_eq!(dev.download_trace(&resident).unwrap(), cpu_trace);
        let cpu_sums = cpu::gkr_chi_round(&cpu_trace, n, rounds + 1, rounds - 1, rx, rb).unwrap();
        assert_eq!(gpu_sums, cpu_sums, "{variant:?} log={log}");
        assert!(gkr::check_first_round(&proof, &gpu_sums), "{variant:?} log={log}: GPU round disagrees with the prover");
        // Every other layer agrees with the CPU too.
        for layer in [0, rounds / 2] {
            assert_eq!(dev.gkr_chi_round(&resident, layer, rx, rb).unwrap(), cpu::gkr_chi_round(&cpu_trace, n, rounds + 1, layer, rx, rb).unwrap());
        }

        // A single flipped input bit changes the trace; its round no longer matches the proof.
        let mut bad = inp.clone();
        bad[n / 3][4] ^= 1 << 17;
        let bad_trace = dev.keccak_trace_resident(variant, &bad).unwrap();
        let bad_sums = dev.gkr_chi_round(&bad_trace, rounds - 1, rx, rb).unwrap();
        assert!(!gkr::check_first_round(&proof, &bad_sums), "{variant:?} log={log}: tampered trace accepted");
    }
    let small = dev.keccak_trace_resident(Variant::Keccak24, &states(32, 1)).unwrap();
    let pt = vec![dsig_binfield::BinExt::ONE; 16];
    assert!(matches!(dev.gkr_chi_round(&small, 0, &pt[..11], &pt[11..]), Err(Error::Shape(_))));
}

#[test]
fn merkle_tree_matches_cpu_and_openings_verify() {
    let Some(dev) = gpu("merkle") else { return };
    let mut rng = SplitMix64::new(11);
    for leaf_words in [1usize, 6, 16, 17, 20, 34, 40] {
        for leaves in [1usize, 2, 64, 1024] {
            let rows: Vec<Fp> = (0..leaves * leaf_words).map(|_| rng.fp()).collect();
            let g = dev.merkle_tree_fp(&rows, leaf_words).unwrap();
            let words: Vec<u64> = rows.iter().map(|f| f.value()).collect();
            let c = cpu::merkle_tree_words(&words, leaf_words).unwrap();
            assert_eq!(g.root(), c.root(), "leaf_words={leaf_words} leaves={leaves}");
            for j in 0..leaves {
                assert_eq!(g.nodes[leaves + j], dsig_field::merkle::hash_field_leaf(&rows[j * leaf_words..(j + 1) * leaf_words]));
            }
            let height = leaves.trailing_zeros() as usize;
            let set: Vec<usize> = (0..leaves).filter(|i| i % 7 == 3 || *i == 0).collect();
            let sib = g.open(&set);
            assert_eq!(sib, c.open(&set));
            let opened: Vec<_> = set.iter().map(|&i| (i, g.nodes[leaves + i])).collect();
            assert_eq!(root_from_opening(height, &opened, &sib), Some(c.root()));
            if !sib.is_empty() {
                let mut bad = sib.clone();
                bad[0][13] ^= 0x40;
                assert_ne!(root_from_opening(height, &opened, &bad), Some(c.root()));
            }
        }
    }
    // Raw u64 leaves (e.g. packed bit words) use every 64-bit pattern.
    let words: Vec<u64> = (0..256 * 5).map(|_| rng.next_u64()).collect();
    assert_eq!(dev.merkle_tree_words(&words, 5).unwrap().root(), cpu::merkle_tree_words(&words, 5).unwrap().root());
    let mut tampered = words.clone();
    tampered[999] ^= 1;
    assert_ne!(dev.merkle_tree_words(&tampered, 5).unwrap().root(), cpu::merkle_tree_words(&words, 5).unwrap().root());
    assert!(matches!(dev.merkle_tree_words(&words[..15], 5), Err(Error::Shape(_))));
}

#[test]
fn ring_ntt_matches_cpu_and_rejects_non_canonical() {
    let Some(dev) = gpu("ring_ntt") else { return };
    let mut rng = SplitMix64::new(21);
    for rings in [1usize, 2, 3, 64, 1000] {
        let mut words: Vec<u64> = (0..rings * 64).map(|_| rng.next_u64() % P).collect();
        words[0] = P - 1;
        if words.len() > 5 {
            words[5] = 0;
        }
        for inverse in [false, true] {
            assert_eq!(dev.ring_ntt_words(&words, inverse).unwrap(), cpu::ring_ntt_words(&words, inverse).unwrap(), "rings={rings} inverse={inverse}");
        }
    }
    let words: Vec<u64> = (0..8 * 64).map(|_| rng.next_u64() % P).collect();
    let mut bad = words.clone();
    bad[130] = P;
    bad[400] = u64::MAX;
    let expect = Err(Error::NonCanonical { index: 130, count: 2 });
    assert_eq!(dev.ring_ntt_words(&bad, false), expect);
    assert_eq!(cpu::ring_ntt_words(&bad, false), expect);
}

#[test]
fn akita_tier1_matches_commit_fp_and_rejects_bad_witness() {
    let Some(dev) = gpu("akita_tier1") else { return };
    let mut rng = SplitMix64::new(31);
    for num_vars in [12usize, 13] {
        let params = AkitaParams::setup(num_vars, [num_vars as u8; 32]).unwrap();
        let mut evals: Vec<Fp> = (0..1usize << num_vars).map(|_| rng.fp()).collect();
        for (i, v) in [P - 1, (P - 1) / 2, P.div_ceil(2), 0, 1, 1023, 1024, 1025, P - 1024].into_iter().enumerate() {
            evals[i] = Fp::from_canonical(v).unwrap();
        }
        let state = dsig_lattice_pcs::commit::commit_fp(&params, &evals, [9; 32]);
        let g = dev.akita_tier1(&params, &evals).unwrap();
        assert_eq!(g, state.tier1, "num_vars={num_vars}");
        assert_eq!(g, cpu::akita_tier1(&params, &evals).unwrap());

        let mut tampered = evals.clone();
        tampered[77] += Fp::ONE;
        assert_ne!(dev.akita_tier1(&params, &tampered).unwrap(), state.tier1);

        let mut raw: Vec<u64> = evals.iter().map(|f| f.value()).collect();
        raw[300] = P + 5;
        assert_eq!(dev.akita_tier1_words(&params, &raw), Err(Error::NonCanonical { index: 300, count: 1 }));
        assert!(matches!(dev.akita_tier1(&params, &evals[..64]), Err(Error::Shape(_))));
    }
}
