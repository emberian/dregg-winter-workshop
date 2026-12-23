// SPDX-License-Identifier: AGPL-3.0-or-later
//! A Dovetail bit column on the GPU and on the CPU: tier-1 commitment milliseconds (CPU
//! `commit_bits_packed` against `commit_bits_packed_gpu`, the same root; with `--features vulkan`),
//! and the opening of the Dovetail form through its factored weights against the dense `N`-entry
//! table (the same bytes).
//!
//! `cargo run --profile measure -p dsig-lattice-pcs [--features vulkan] --example bench_dovetail_gpu [log_n ...]`

fn main() {
    use std::time::Instant;

    use dsig_field::ext5::Ext5;
    use dsig_field::rng::SplitMix64;
    use dsig_field::transcript::{Transcript, WordChannel};
    use dsig_lattice_pcs::commit::commit_bits_packed;
    use dsig_lattice_pcs::dovetail_lift::{
        DovetailForm, DovetailLayout, DovetailStatement, Gf128, hash_claim, place_words, prove, verify, word_balance,
    };
    #[cfg(feature = "vulkan")]
    use dsig_lattice_pcs::gpu::{commit_bits_packed_gpu, upload_crs};
    use dsig_lattice_pcs::params::OuterLab71Params;
    use dsig_lattice_pcs::ring71::SecurityTier;
    use dsig_lattice_pcs::prover::{LinearForm, prove_open_linear};

    /// The Dovetail form without its factored table: the opening expands all `N` weights.
    struct DenseOnly<'a>(&'a DovetailForm);
    impl LinearForm for DenseOnly<'_> {
        fn num_weights(&self) -> usize {
            self.0.num_weights()
        }
        fn absorb<T: WordChannel>(&self, tr: &mut T) {
            self.0.absorb(tr)
        }
        fn weights(&self) -> Vec<Ext5> {
            self.0.weights()
        }
        fn weight_at(&self, z: &[Ext5]) -> Ext5 {
            self.0.weight_at(z)
        }
    }

    fn layout_for(log_n: usize) -> DovetailLayout {
        // As bench_dovetail: hash chunks low to high, ML-DSA-44 response words of 32 cells.
        let h = log_n - 1;
        let w3 = 7.min(h - 6);
        let w2 = (h - w3) / 2;
        let w1 = h - w3 - w2;
        let word_max = 2 * ((1u64 << 17) - 78 - 1);
        DovetailLayout { chunks: [w1, w2, w3], word_max, num_words: (1usize << h) >> 5 }
    }

    let ms = |t: Instant| t.elapsed().as_secs_f64() * 1e3;
    let args: Vec<usize> = std::env::args().skip(1).filter_map(|a| a.parse().ok()).collect();
    let scales = if args.is_empty() { vec![14, 16, 18, 20, 22, 24] } else { args };
    #[cfg(feature = "vulkan")]
    let dev = dsig_vulkan::Device::open().expect("a Vulkan device");
    #[cfg(feature = "vulkan")]
    println!("device: {:?}", dev.info().name);
    println!("threads: {}", dsig_field::par::threads());
    println!(
        "{:>6} {:>10} {:>11} {:>11} {:>12} {:>13} {:>12} {:>10} {:>10}",
        "log N", "crs ms", "commit CPU", "commit GPU", "GPU kernel", "open factored", "open dense", "prove ms", "verify ms"
    );
    for log_n in scales {
        let layout = layout_for(log_n);
        assert!(layout.is_valid::<Gf128>(), "{layout:?}");
        let params = OuterLab71Params::setup_norm1_for_tier(log_n, SecurityTier::Everyday80, [0x44; 32]).unwrap();
        let mut rng = SplitMix64::new(log_n as u64);
        let mut bits = vec![0u64; params.shape.num_rings()];
        for w in bits[..(1usize << layout.hash_vars()) / 64].iter_mut() {
            *w = rng.next_u64();
        }
        let values: Vec<u64> = (0..layout.num_words).map(|_| rng.next_u64() % (layout.word_max + 1)).collect();
        place_words(&layout, &mut bits, &values);
        let r_h: Vec<Gf128> =
            (0..layout.hash_vars()).map(|_| Gf128(((rng.next_u64() as u128) << 64) | rng.next_u64() as u128)).collect();
        let st = DovetailStatement { layout, v_h: hash_claim(&layout, &r_h, &bits), r_h, balance: word_balance(&layout, &bits) };

        let t = Instant::now();
        let cpu = commit_bits_packed(&params, &bits, [0x45; 32]);
        let commit_cpu = ms(t);
        #[cfg(feature = "vulkan")]
        let (crs_ms, commit_gpu, kernel_ms, state) = {
            let t = Instant::now();
            let crs = upload_crs(&dev, &params).unwrap();
            let crs_ms = ms(t);
            // One warm-up, then the timed commitment.
            commit_bits_packed_gpu(&dev, &crs, &params, &bits, [0x45; 32]).unwrap();
            let t = Instant::now();
            let gpu = commit_bits_packed_gpu(&dev, &crs, &params, &bits, [0x45; 32]).unwrap();
            let commit_gpu = ms(t);
            let kernel_ms = dev.last_kernel_ms().unwrap_or(f64::NAN);
            assert_eq!(gpu.tier1, cpu.tier1, "tier-1 at 2^{log_n}");
            assert_eq!(gpu.root, cpu.root, "root at 2^{log_n}");
            (crs_ms, commit_gpu, kernel_ms, gpu)
        };
        #[cfg(not(feature = "vulkan"))]
        let (crs_ms, commit_gpu, kernel_ms, state) = (f64::NAN, f64::NAN, f64::NAN, cpu);
        let gpu = state;

        let form = DovetailForm::new(layout, &st.r_h, rng.ext5(), rng.ext5());
        let t = Instant::now();
        let (v, factored) = prove_open_linear(&params, &gpu, &form, &mut Transcript::new(b"bench-form")).unwrap();
        let open_factored = ms(t);
        let t = Instant::now();
        let (v_dense, dense) = prove_open_linear(&params, &gpu, &DenseOnly(&form), &mut Transcript::new(b"bench-form")).unwrap();
        let open_dense = ms(t);
        assert_eq!(v, v_dense);
        assert_eq!(factored.to_bytes(), dense.to_bytes(), "opening bytes at 2^{log_n}");

        let t = Instant::now();
        let proof = prove(&params, &gpu, &bits, &st, &mut Transcript::new(b"bench-dovetail")).unwrap();
        let prove_ms = ms(t);
        let t = Instant::now();
        verify(&params, &gpu.root, &st, &proof, &mut Transcript::new(b"bench-dovetail")).unwrap();
        let verify_ms = ms(t);
        println!(
            "{:>6} {:>10.1} {:>11.1} {:>11.1} {:>12.2} {:>13.1} {:>12.1} {:>10.1} {:>10.2}",
            log_n, crs_ms, commit_cpu, commit_gpu, kernel_ms, open_factored, open_dense, prove_ms, verify_ms
        );
    }
}
