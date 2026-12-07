//! End-to-end integration, benchmark, and adversarial falsifier suite for the 2-tier
//! `LaBinius (R_243)` -> `Ring71 OuterLab` hybrid spine compressor (`SpineLaBinius71`).

use std::time::Instant;

use dsig_binfield::{BinExt, BinTranscript, GF2_64};
use dsig_compress::{
    LaBinius71Error, R243_DEG, R243_PRIMES, SPINE_LABINIUS71_MAGIC, SpineAkitaParams,
    SpineAkitaProver, SpineAkitaVerifier, SpineLaBinius71CommitState, SpineLaBinius71Params,
    SpineLaBinius71Proof, SpineLaBinius71Prover, SpineLaBinius71Verifier, bind_spine_labinius71,
    commit_raw_r243_leaves, commit_spine_labinius71, prove_spine_labinius71,
    prove_spine_labinius71_raw_leaves, verify_spine_labinius71,
};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::Variant;
use dsig_lattice_pcs::outer_lab::{pack_l2_witness, unpack_l2_witness};
use dsig_lattice_pcs::params::BRIDGE_MASK_MAX;
use dsig_lattice_pcs::ring71::{DEG71, Ring71Coeff, SecurityTier};
use dsig_spine::binext_mul::{BinExtLin, BinExtMulCo, BinExtSystem, apply_frob};
use dsig_spine::keccak::{KeccakCo, KeccakSponge1BlockCo};
use dsig_spine::layout::Layout;
use dsig_spine::spine::{Bits, CoProver, CoVerifier};
use dsig_spine::word_ops::{ShiftOp, WordAndCo, WordLin, WordSystem};

struct MultiCoInstance {
    layout: Layout,
    words: Vec<u64>,
    word_sys: WordSystem,
    binext_sys: BinExtSystem,
    sponge_instances: usize,
    sponge_msg_bytes: usize,
    sponge_domain: u8,
}

impl MultiCoInstance {
    /// Build an exact `bit_vars in {16, 20}` multi-coprocessor spine instance exercising:
    /// - `WordAndCo` (1/4 of table),
    /// - `BinExtMulCo` (1/4 of table),
    /// - `KeccakSponge1BlockCo(TurboShake12)` (1/2 of table).
    fn build(bit_vars: usize) -> Self {
        assert!(bit_vars == 16 || bit_vars == 20, "supported test bit_vars: 16 or 20");
        let (word_count, slot_vars, sponge_instances) = if bit_vars == 16 {
            (256usize, 5usize, 8usize)
        } else {
            (4096usize, 9usize, 128usize)
        };

        // 1. WordAndCo: groups of 4 words `(a, b, c = a & rotr64(b, 7), d = (c ^ (a >> 3)) & (b ^ C))`.
        let mut word_sys = WordSystem::new(word_count);
        let word_groups = (word_count / 4).min(64);
        let mut word_wit = vec![0u64; word_count];
        for g in 0..word_groups {
            let base = g * 4;
            let a = 0x1020_3040_5060_7080u64.wrapping_mul(g as u64 + 1) ^ 0x9e37_79b9_7f4a_7c15;
            let b = 0xfedc_ba98_7654_3210u64.wrapping_mul(g as u64 + 3) ^ ((g as u64) << 19);
            let c = a & b.rotate_right(7);
            let d = (c ^ (a >> 3)) & (b ^ 0x5555_5555_5555_5555);
            word_wit[base] = a;
            word_wit[base + 1] = b;
            word_wit[base + 2] = c;
            word_wit[base + 3] = d;
            word_sys.push_lin(
                &WordLin::word(base),
                &WordLin::shifted(base + 1, ShiftOp::Rotr64(7)),
                &WordLin::word(base + 2),
            );
            word_sys.push_lin(
                &WordLin::word(base + 2).xor_with(&WordLin::shifted(base, ShiftOp::Srl(3))),
                &WordLin::word(base + 1).xor_with(&WordLin::from_const(0x5555_5555_5555_5555)),
                &WordLin::word(base + 3),
            );
        }
        // Populate remaining words deterministically so table has realistic bit density.
        for (idx, w) in word_wit.iter_mut().enumerate().skip(word_groups * 4) {
            *w = 0x243f_6a88_85a3_08d3u64.wrapping_mul(idx as u64 + 17) ^ 0x1319_8a2e_0370_7344;
        }

        // 2. BinExtMulCo: `A(X) * B(X) ^ C(X) == 0` with nontrivial Frobenius exponents.
        let mut binext_sys = BinExtSystem::new(slot_vars);
        let num_slots = binext_sys.num_slots();
        let mut slot_vals = vec![BinExt::ZERO; num_slots];
        let mut rng = XofRng::from_seed([bit_vars as u8; 32]);
        let mul_groups = (num_slots / 4).min(32);
        for g in 0..mul_groups {
            let s0 = (g * 4) as u32;
            let s1 = s0 + 1;
            let s2 = s0 + 2;
            let s3 = s0 + 3;
            let x0 = BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));
            let x1 = BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));
            let f_exp = ((g * 13 + 7) % 320) as u16;
            let c_const = BinExt([GF2_64(0xdead_beef_cafe_0000 ^ g as u64), GF2_64::ONE, GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO]);
            let x2 = (x0 ^ apply_frob(x1, f_exp)) * (x1 ^ c_const);
            let x3 = x2 * x0;
            slot_vals[s0 as usize] = x0;
            slot_vals[s1 as usize] = x1;
            slot_vals[s2 as usize] = x2;
            slot_vals[s3 as usize] = x3;
            binext_sys.push_mul_eq(
                BinExtLin::slot(s0).with_term(s1, f_exp),
                BinExtLin::slot(s1).with_const(c_const),
                BinExtLin::slot(s2),
            );
            binext_sys.push_mul_eq(BinExtLin::slot(s2), BinExtLin::slot(s0), BinExtLin::slot(s3));
        }
        for s in (mul_groups * 4)..num_slots {
            slot_vals[s] = BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));
        }

        // 3. KeccakSponge1BlockCo(TurboShake12).
        let sponge_msg_bytes = 64usize;
        let sponge_domain = 0x1Fu8;
        let sponge_vars = KeccakCo::vars(sponge_instances);

        let layout = Layout::new(&[
            ("sponge", sponge_vars),
            ("word_and", WordAndCo::segment_vars(&word_sys)),
            ("binext_mul", BinExtMulCo::segment_vars(&binext_sys)),
        ])
        .unwrap();
        assert_eq!(layout.bit_vars(), bit_vars);

        let word_co = WordAndCo::new(&layout, "word_and", &word_sys).unwrap();
        let binext_co = BinExtMulCo::new(&layout, "binext_mul", &binext_sys).unwrap();
        let sponge_co = KeccakSponge1BlockCo::new(
            Variant::TurboShake12,
            layout.id("sponge").unwrap(),
            sponge_instances,
            sponge_msg_bytes,
            sponge_domain,
        )
        .unwrap();

        let mut words = vec![0u64; layout.words()];
        word_co.fill(&layout, &word_wit, &mut words);
        let be_range = layout.word_range(binext_co.seg);
        for (slot, &val) in slot_vals.iter().enumerate() {
            BinExtSystem::write_slot(&mut words[be_range.clone()], slot, val);
        }
        let msgs: Vec<Vec<u8>> = (0..sponge_instances)
            .map(|i| (0..sponge_msg_bytes).map(|b| ((i * 37 + b * 13 + 5) & 0xff) as u8).collect())
            .collect();
        sponge_co.fill(&layout, &msgs, &mut words);

        Self { layout, words, word_sys, binext_sys, sponge_instances, sponge_msg_bytes, sponge_domain }
    }

    fn coprocessors(&self) -> (WordAndCo<'_>, BinExtMulCo<'_>, KeccakSponge1BlockCo) {
        let word_co = WordAndCo::new(&self.layout, "word_and", &self.word_sys).unwrap();
        let binext_co = BinExtMulCo::new(&self.layout, "binext_mul", &self.binext_sys).unwrap();
        let sponge_co = KeccakSponge1BlockCo::new(
            Variant::TurboShake12,
            self.layout.id("sponge").unwrap(),
            self.sponge_instances,
            self.sponge_msg_bytes,
            self.sponge_domain,
        )
        .unwrap();
        (word_co, binext_co, sponge_co)
    }
}

fn run_and_compare_at_scale(bit_vars: usize) {
    let inst = MultiCoInstance::build(bit_vars);
    let (word_co, binext_co, sponge_co) = inst.coprocessors();

    // Warm up CRS caches for both schemes before timing prove & verify.
    let lab_params = SpineLaBinius71Params::for_layout(&inst.layout).unwrap();
    let lab_params2 = SpineLaBinius71Params::for_layout(&inst.layout).unwrap();
    assert!(lab_params.shares_crs_with(&lab_params2), "LaBinius71 CRS must be cached in OnceLock");
    assert!(lab_params.tier0_delta0() <= 1.0045);
    assert!(lab_params.root_delta0() <= 1.0045);

    let akita_params = SpineAkitaParams::for_layout(&inst.layout).unwrap();

    // --- 1. Prove & Verify with SpineLaBinius71Prover / Verifier ---
    let mut rng_lab = XofRng::from_seed([0xA1; 32]);
    let mut tp_lab = BinTranscript::new(b"labinius71-bench");
    let t_lab_commit_start = Instant::now();
    let mut sp_lab = SpineLaBinius71Prover::commit(
        lab_params.clone(),
        inst.layout.clone(),
        inst.words.clone(),
        b"multi-co-bench",
        &mut rng_lab,
        &mut tp_lab,
    )
    .unwrap();
    let lab_commit_ms = t_lab_commit_start.elapsed().as_secs_f64() * 1e3;

    let p_word_lab = sp_lab.run(&word_co, &mut rng_lab, &mut tp_lab).unwrap();
    let p_be_lab = sp_lab.run(&binext_co, &mut rng_lab, &mut tp_lab).unwrap();
    let p_sp_lab = sp_lab.run(&sponge_co, &mut rng_lab, &mut tp_lab).unwrap();

    let t_lab_open_start = Instant::now();
    let lab_proof = sp_lab.open(&mut tp_lab).unwrap();
    let lab_open_ms = t_lab_open_start.elapsed().as_secs_f64() * 1e3;

    // Canonical SLB1 wire codec roundtrip.
    let lab_wire = lab_proof.to_bytes(&lab_params);
    let lab_sizes = lab_proof.bytes(&lab_params);
    assert_eq!(&lab_wire[..4], &SPINE_LABINIUS71_MAGIC);
    assert_eq!(lab_wire.len(), lab_sizes.total());
    let lab_decoded = SpineLaBinius71Proof::from_bytes(&lab_params, &lab_wire).unwrap();
    assert_eq!(lab_decoded, lab_proof);

    // Measure verifier time (average of 3 runs for stable measurement).
    let verify_reps = 3usize;
    let mut lab_verify_total_ms = 0.0f64;
    let mut lab_open_verify_total_ms = 0.0f64;
    for _ in 0..verify_reps {
        let t0 = Instant::now();
        let mut tv = BinTranscript::new(b"labinius71-bench");
        let mut sv = SpineLaBinius71Verifier::new(
            lab_params.clone(),
            inst.layout.clone(),
            &lab_decoded.root,
            b"multi-co-bench",
            &mut tv,
        )
        .unwrap();
        sv.run(&word_co, &p_word_lab, &mut tv).unwrap();
        sv.run(&binext_co, &p_be_lab, &mut tv).unwrap();
        sv.run(&sponge_co, &p_sp_lab, &mut tv).unwrap();
        let t_open = Instant::now();
        sv.finish(&lab_decoded, &mut tv).unwrap();
        lab_open_verify_total_ms += t_open.elapsed().as_secs_f64() * 1e3;
        lab_verify_total_ms += t0.elapsed().as_secs_f64() * 1e3;
    }
    let lab_verify_ms = lab_verify_total_ms / verify_reps as f64;
    let lab_open_verify_ms = lab_open_verify_total_ms / verify_reps as f64;

    // --- 2. Prove & Verify with SpineAkitaProver / Verifier on the identical instance ---
    let mut rng_ak = XofRng::from_seed([0xA1; 32]);
    let mut tp_ak = BinTranscript::new(b"akita-bench");
    let t_ak_commit_start = Instant::now();
    let mut sp_ak = SpineAkitaProver::commit(
        akita_params.clone(),
        inst.layout.clone(),
        inst.words.clone(),
        b"multi-co-bench",
        &mut rng_ak,
        &mut tp_ak,
    )
    .unwrap();
    let ak_commit_ms = t_ak_commit_start.elapsed().as_secs_f64() * 1e3;

    let p_word_ak = sp_ak.run(&word_co, &mut rng_ak, &mut tp_ak).unwrap();
    let p_be_ak = sp_ak.run(&binext_co, &mut rng_ak, &mut tp_ak).unwrap();
    let p_sp_ak = sp_ak.run(&sponge_co, &mut rng_ak, &mut tp_ak).unwrap();

    let t_ak_open_start = Instant::now();
    let ak_proof = sp_ak.open(&mut tp_ak).unwrap();
    let ak_open_ms = t_ak_open_start.elapsed().as_secs_f64() * 1e3;
    let ak_wire = ak_proof.to_bytes(&akita_params);
    let ak_sizes = ak_proof.bytes(&akita_params);

    let mut ak_verify_total_ms = 0.0f64;
    let mut ak_open_verify_total_ms = 0.0f64;
    for _ in 0..verify_reps {
        let t0 = Instant::now();
        let mut tv = BinTranscript::new(b"akita-bench");
        let mut sv = SpineAkitaVerifier::new(
            akita_params.clone(),
            inst.layout.clone(),
            &ak_proof.root,
            b"multi-co-bench",
            &mut tv,
        )
        .unwrap();
        sv.run(&word_co, &p_word_ak, &mut tv).unwrap();
        sv.run(&binext_co, &p_be_ak, &mut tv).unwrap();
        sv.run(&sponge_co, &p_sp_ak, &mut tv).unwrap();
        let t_open = Instant::now();
        sv.finish(&ak_proof, &mut tv).unwrap();
        ak_open_verify_total_ms += t_open.elapsed().as_secs_f64() * 1e3;
        ak_verify_total_ms += t0.elapsed().as_secs_f64() * 1e3;
    }
    let ak_verify_ms = ak_verify_total_ms / verify_reps as f64;
    let ak_open_verify_ms = ak_open_verify_total_ms / verify_reps as f64;

    eprintln!(
        "\n=== [bit_vars={bit_vars}] SpineLaBinius71 (R_243 -> Ring71) vs SpineAkita (Ring71 + Bridge) ===\n\
         LaBinius71 shape: {}x{} k0={} (d0={:.4}) k_root={} (d0={:.4}) w1_len={}\n\
         LaBinius71 proof: {:.2} KiB ({} B) | {:?}\n\
         Akita      proof: {:.2} KiB ({} B) | {:?}\n\
         LaBinius71 prover: commit={:.2} ms, open={:.2} ms, total(commit+open)={:.2} ms\n\
         Akita      prover: commit={:.2} ms, open={:.2} ms, total(commit+open)={:.2} ms\n\
         LaBinius71 verify: total={:.2} ms, opening_only={:.2} ms\n\
         Akita      verify: total={:.2} ms, opening_only={:.2} ms\n\
         Verifier opening speedup: {:.2}x",
        lab_params.shape.m_rows,
        lab_params.shape.n_col,
        lab_params.shape.kappa_0,
        lab_params.tier0_delta0(),
        lab_params.shape.kappa_root,
        lab_params.root_delta0(),
        lab_params.shape.w1_len(),
        lab_wire.len() as f64 / 1024.0,
        lab_wire.len(),
        lab_sizes,
        ak_wire.len() as f64 / 1024.0,
        ak_wire.len(),
        ak_sizes,
        lab_commit_ms,
        lab_open_ms,
        lab_commit_ms + lab_open_ms,
        ak_commit_ms,
        ak_open_ms,
        ak_commit_ms + ak_open_ms,
        lab_verify_ms,
        lab_open_verify_ms,
        ak_verify_ms,
        ak_open_verify_ms,
        ak_open_verify_ms / lab_open_verify_ms.max(1e-6),
    );
}

#[test]
fn labinius71_multi_coprocessor_bit_vars_16_and_compare_akita() {
    run_and_compare_at_scale(16);
}

#[test]
fn labinius71_multi_coprocessor_bit_vars_20_and_compare_akita() {
    run_and_compare_at_scale(20);
}

#[test]
fn labinius71_standard128_tier_verifies_end_to_end() {
    let inst = MultiCoInstance::build(16);
    let (word_co, binext_co, sponge_co) = inst.coprocessors();
    let params = SpineLaBinius71Params::with_tier(16, SecurityTier::Standard128).unwrap();
    assert!(params.tier0_delta0() <= SecurityTier::Standard128.max_delta0_f64());
    assert!(params.root_delta0() <= SecurityTier::Standard128.max_delta0_f64());

    let mut rng = XofRng::from_seed([0x55; 32]);
    let mut tp = BinTranscript::new(b"labinius71-s128");
    let mut sp =
        SpineLaBinius71Prover::commit(params.clone(), inst.layout.clone(), inst.words.clone(), b"s128", &mut rng, &mut tp)
            .unwrap();
    let p_w = sp.run(&word_co, &mut rng, &mut tp).unwrap();
    let p_b = sp.run(&binext_co, &mut rng, &mut tp).unwrap();
    let p_s = sp.run(&sponge_co, &mut rng, &mut tp).unwrap();
    let proof = sp.open(&mut tp).unwrap();

    let wire = proof.to_bytes(&params);
    let decoded = SpineLaBinius71Proof::from_bytes(&params, &wire).unwrap();
    assert_eq!(decoded, proof);

    let mut tv = BinTranscript::new(b"labinius71-s128");
    let mut sv = SpineLaBinius71Verifier::new(params, inst.layout.clone(), &decoded.root, b"s128", &mut tv).unwrap();
    sv.run(&word_co, &p_w, &mut tv).unwrap();
    sv.run(&binext_co, &p_b, &mut tv).unwrap();
    sv.run(&sponge_co, &p_s, &mut tv).unwrap();
    sv.finish(&decoded, &mut tv).unwrap();
}

#[test]
fn labinius71_adversarial_falsifiers_all_rejected() {
    let inst = MultiCoInstance::build(16);
    let (word_co, binext_co, sponge_co) = inst.coprocessors();
    let params = SpineLaBinius71Params::for_layout(&inst.layout).unwrap();

    // Honest baseline proof + claims.
    let mut rng = XofRng::from_seed([0xB2; 32]);
    let mut tp = BinTranscript::new(b"labinius71-adv");
    let mut sp = SpineLaBinius71Prover::commit(
        params.clone(),
        inst.layout.clone(),
        inst.words.clone(),
        b"adv-stmt",
        &mut rng,
        &mut tp,
    )
    .unwrap();
    let p_word = sp.run(&word_co, &mut rng, &mut tp).unwrap();
    let p_be = sp.run(&binext_co, &mut rng, &mut tp).unwrap();
    let p_sp = sp.run(&sponge_co, &mut rng, &mut tp).unwrap();
    let honest = sp.open(&mut tp).unwrap();

    // Fresh RNG randomizes both `root` and `blinded_parity`.
    let mut rng2 = XofRng::from_seed([0xC3; 32]);
    let mut tp2 = BinTranscript::new(b"labinius71-adv");
    let mut sp2 = SpineLaBinius71Prover::commit(
        params.clone(),
        inst.layout.clone(),
        inst.words.clone(),
        b"adv-stmt",
        &mut rng2,
        &mut tp2,
    )
    .unwrap();
    let _ = sp2.run(&word_co, &mut rng2, &mut tp2).unwrap();
    let _ = sp2.run(&binext_co, &mut rng2, &mut tp2).unwrap();
    let _ = sp2.run(&sponge_co, &mut rng2, &mut tp2).unwrap();
    let honest2 = sp2.open(&mut tp2).unwrap();
    assert_ne!(honest.root, honest2.root, "blinders must randomize root");
    assert_ne!(honest.blinded_parity, honest2.blinded_parity, "masks must randomize blinded parity");

    let verify_with = |proof: &SpineLaBinius71Proof| -> Result<(), LaBinius71Error> {
        let mut tv = BinTranscript::new(b"labinius71-adv");
        let mut sv = SpineLaBinius71Verifier::new(
            params.clone(),
            inst.layout.clone(),
            &proof.root,
            b"adv-stmt",
            &mut tv,
        )?;
        sv.run(&word_co, &p_word, &mut tv).map_err(|_| LaBinius71Error::Shape)?;
        sv.run(&binext_co, &p_be, &mut tv).map_err(|_| LaBinius71Error::Shape)?;
        sv.run(&sponge_co, &p_sp, &mut tv).map_err(|_| LaBinius71Error::Shape)?;
        sv.finish(proof, &mut tv)
    };
    verify_with(&honest).unwrap();

    // --------------------------------------------------------------------------------------------
    // Falsifier 1: Flip 1 table bit in each coprocessor's segment -> ALL rejected!
    // --------------------------------------------------------------------------------------------
    for seg_name in ["word_and", "binext_mul", "sponge"] {
        let mut bad_words = inst.words.clone();
        let seg = inst.layout.id(seg_name).unwrap();
        let start = inst.layout.word_range(seg).start;
        bad_words[start + 2] ^= 1u64 << 7;

        let mut tr_p = BinTranscript::new(b"labinius71-bitflip");
        let mut sp_bad = SpineLaBinius71Prover::commit(
            params.clone(),
            inst.layout.clone(),
            bad_words,
            b"adv-stmt",
            &mut rng,
            &mut tr_p,
        )
        .unwrap();
        let pw = sp_bad.run(&word_co, &mut rng, &mut tr_p).unwrap();
        let pb = sp_bad.run(&binext_co, &mut rng, &mut tr_p).unwrap();
        let ps = sp_bad.run(&sponge_co, &mut rng, &mut tr_p).unwrap();
        let op_bad = sp_bad.open(&mut tr_p).unwrap();

        let mut tr_v = BinTranscript::new(b"labinius71-bitflip");
        let mut sv_bad = SpineLaBinius71Verifier::new(
            params.clone(),
            inst.layout.clone(),
            &op_bad.root,
            b"adv-stmt",
            &mut tr_v,
        )
        .unwrap();
        let ok = sv_bad.run(&word_co, &pw, &mut tr_v).is_ok()
            && sv_bad.run(&binext_co, &pb, &mut tr_v).is_ok()
            && sv_bad.run(&sponge_co, &ps, &mut tr_v).is_ok()
            && sv_bad.finish(&op_bad, &mut tr_v).is_ok();
        assert!(!ok, "1-bit flip in segment {seg_name} must be rejected");
    }

    // --------------------------------------------------------------------------------------------
    // Falsifier 2: Tamper Tier-0 commitment `t_i` (both root tamper AND recomputed-root `t_i` tamper)
    // --------------------------------------------------------------------------------------------
    let mut bad_root = honest.clone();
    bad_root.root.0[0] = bad_root.root.0[0].add(&Ring71Coeff::one());
    assert!(verify_with(&bad_root).is_err(), "tampered root must be rejected");

    // Recompute root with a 1-unit tamper in `t_0^{(0)}[0][5]` (while `z` comes from real words):
    // Even though `root` matches `B * (g_t' || blinders || g_m)`, `F z != sum c_i t_i'` mod `p_0`!
    {
        let bits = Bits { layout: &inst.layout, words: &inst.words };
        let mut tr_t = BinTranscript::new(b"labinius71-t0-tamper");
        let mut cstate = commit_spine_labinius71(&params, &bits, &mut rng, &mut tr_t).unwrap();
        let p0 = R243_PRIMES[0] as i16;
        let orig = cstate.tier0[0][0][0][5];
        cstate.tier0[0][0][0][5] = if orig + 1 <= p0 / 2 { orig + 1 } else { orig - 1 };
        // Rebuild `g_t` and `root` consistently with the tampered `tier0`, keeping `z` from `words`.
        // Re-commit via a fresh state with tampered `g_t`? Even sharper: flip one digit in `cstate.g_t`!
        let mut tampered_cstate = SpineLaBinius71CommitState {
            tier0: cstate.tier0.clone(),
            g_t: cstate.g_t.clone(),
            blinders: cstate.blinders.clone(),
            mask_raw: cstate.mask_raw,
            g_m: cstate.g_m.clone(),
            root: cstate.root.clone(),
            tier0_adds: cstate.tier0_adds,
        };
        // Mutating `g_t` breaks `root = B * (g_t || blinders || g_m)` AND `F z == sum c_i t_i`!
        tampered_cstate.g_t[0].0[0] += dsig_field::fp::Fp::ONE;
        let (_, claims) = word_co.prove(&bits, &mut rng, &mut tr_t).unwrap();
        // `prove_spine_labinius71` fails either at `debug_assert_eq!(d % pr, 0)` or produces a proof
        // rejected by `verify_spine_labinius71`. To test cleanly in both debug and release builds,
        // keep `tier0` consistent with `words` for `h` computation and only tamper `g_t` (so `g_t`
        // no longer matches `root` or `F z`).
        tampered_cstate.tier0[0][0][0][5] = orig;
        let mut tr_p = BinTranscript::new(b"labinius71-gt-tamper");
        bind_spine_labinius71(&params, &tampered_cstate.root, &mut tr_p).unwrap();
        let (pw_t, claims_t) = word_co.prove(&bits, &mut rng, &mut tr_p).unwrap();
        let forged = prove_spine_labinius71(&params, &bits, tampered_cstate, &claims_t, &mut tr_p).unwrap();
        let mut tr_v = BinTranscript::new(b"labinius71-gt-tamper");
        bind_spine_labinius71(&params, &forged.root, &mut tr_v).unwrap();
        let vclaims = word_co.verify(&inst.layout, &pw_t, &mut tr_v).unwrap();
        assert!(
            matches!(
                verify_spine_labinius71(&params, &forged.root, &vclaims, &forged, &mut tr_v),
                Err(LaBinius71Error::Tail(_))
            ),
            "tampered Tier-0 g_t commitment must fail OuterLab verification"
        );
        let _ = claims;
    }

    // --------------------------------------------------------------------------------------------
    // Falsifier 3: Tamper blinded parity mask (odd, even, out-of-range) -> ALL rejected!
    // --------------------------------------------------------------------------------------------
    let mut bad_par_odd = honest.clone();
    bad_par_odd.blinded_parity[0] += 1;
    assert_eq!(verify_with(&bad_par_odd), Err(LaBinius71Error::ParityMismatch));

    let max_abs_p = params.shape.p_max_honest + 2 * BRIDGE_MASK_MAX;
    let slot = honest.blinded_parity.iter().position(|&v| v + 2 <= max_abs_p).unwrap();
    let mut bad_par_even = honest.clone();
    bad_par_even.blinded_parity[slot] += 2;
    assert!(matches!(verify_with(&bad_par_even), Err(LaBinius71Error::Tail(_))));

    let mut bad_par_range = honest.clone();
    bad_par_range.blinded_parity[0] = max_abs_p + 1;
    assert_eq!(verify_with(&bad_par_range), Err(LaBinius71Error::ParityRange));

    // --------------------------------------------------------------------------------------------
    // Falsifier 4: Put non-zero value in `coeffs 128..161` of W_{i, j} (BOTH attack strategies!)
    // --------------------------------------------------------------------------------------------
    {
        let s = &params.shape;
        let mut raw_leaves: Vec<Vec<[i16; R243_DEG]>> = (0..s.m_rows)
            .map(|row| {
                (0..s.n_col)
                    .map(|col| {
                        let idx = (row * s.n_col + col) * 2;
                        let w_lo = inst.words[idx];
                        let w_hi = inst.words[idx + 1];
                        let mut poly = [0i16; R243_DEG];
                        for k in 0..64 {
                            poly[k] = ((w_lo >> k) & 1) as i16;
                            poly[64 + k] = ((w_hi >> k) & 1) as i16;
                        }
                        poly
                    })
                    .collect()
            })
            .collect();
        // Inject a nonzero bit into padding coefficient `140 in 128..162` of leaf `(0, 0)`.
        raw_leaves[0][0][140] = 1;

        let bits = Bits { layout: &inst.layout, words: &inst.words };

        // Strategy A: prover commits `raw_leaves` (valid Tier-0 commitment!) and runs ring-switch
        // over `raw_leaves mod 2` -> verifier rejects because `T_t` enforces `coeffs 128..162 == 0`!
        let mut tr_a = BinTranscript::new(b"labinius71-pad128-A");
        let cs_a = commit_raw_r243_leaves(&params, &raw_leaves, &mut rng, &mut tr_a).unwrap();
        let (pw_a, claims_a) = word_co.prove(&bits, &mut rng, &mut tr_a).unwrap();
        let proof_a =
            prove_spine_labinius71_raw_leaves(&params, &inst.words, &raw_leaves, true, cs_a, &claims_a, &mut tr_a)
                .unwrap();
        let mut tv_a = BinTranscript::new(b"labinius71-pad128-A");
        bind_spine_labinius71(&params, &proof_a.root, &mut tv_a).unwrap();
        let vc_a = word_co.verify(&inst.layout, &pw_a, &mut tv_a).unwrap();
        assert_eq!(
            verify_spine_labinius71(&params, &proof_a.root, &vc_a, &proof_a, &mut tv_a),
            Err(LaBinius71Error::RingSwitchFinalCheck),
            "Strategy A: nonzero coeff in 128..161 must fail RingSwitchFinalCheck"
        );

        // Strategy B: prover commits `raw_leaves`, cheats in ring-switch/row_evals using `0..127`
        // only, and folds `raw_leaves` into `z` -> verifier rejects at `ParityMismatch`!
        let mut tr_b = BinTranscript::new(b"labinius71-pad128-B");
        let cs_b = commit_raw_r243_leaves(&params, &raw_leaves, &mut rng, &mut tr_b).unwrap();
        let (pw_b, claims_b) = word_co.prove(&bits, &mut rng, &mut tr_b).unwrap();
        let proof_b =
            prove_spine_labinius71_raw_leaves(&params, &inst.words, &raw_leaves, false, cs_b, &claims_b, &mut tr_b)
                .unwrap();
        let mut tv_b = BinTranscript::new(b"labinius71-pad128-B");
        bind_spine_labinius71(&params, &proof_b.root, &mut tv_b).unwrap();
        let vc_b = word_co.verify(&inst.layout, &pw_b, &mut tv_b).unwrap();
        assert_eq!(
            verify_spine_labinius71(&params, &proof_b.root, &vc_b, &proof_b, &mut tv_b),
            Err(LaBinius71Error::ParityMismatch),
            "Strategy B: nonzero coeff in 128..161 must fail ParityMismatch"
        );
    }

    // --------------------------------------------------------------------------------------------
    // Falsifier 5: Mutate ring-switch, row_evals, outer_lab final witness, and wire bytes!
    // --------------------------------------------------------------------------------------------
    let mut bad_rs_s = honest.clone();
    bad_rs_s.ring_switch.s_evals[3] ^= BinExt::ONE;
    assert_eq!(verify_with(&bad_rs_s), Err(LaBinius71Error::RingSwitchLowCheck));

    let mut bad_rs_r = honest.clone();
    bad_rs_r.ring_switch.rounds[0][0].0[0] ^= 1;
    assert_eq!(verify_with(&bad_rs_r), Err(LaBinius71Error::RingSwitchFinalCheck));

    let mut bad_row = honest.clone();
    bad_row.row_evals[0].0[0] ^= 1;
    assert_eq!(verify_with(&bad_row), Err(LaBinius71Error::RowEvalMismatch));

    let last = params.lab_plan().rounds.last().unwrap();
    let count = last.bw * DEG71;
    let mut z_fin = unpack_l2_witness(&honest.outer_lab.final_witness, count).unwrap();
    z_fin[count / 2] += if z_fin[count / 2] < 0 { 1 } else { -1 };
    let mut bad_olab = honest.clone();
    bad_olab.outer_lab.final_witness = pack_l2_witness(&z_fin).unwrap();
    assert!(matches!(verify_with(&bad_olab), Err(LaBinius71Error::Tail(_))));

    // Wire truncation, trailing padding, bad magic, bad nonce.
    let wire = honest.to_bytes(&params);
    assert!(SpineLaBinius71Proof::from_bytes(&params, &wire[..wire.len() - 1]).is_none());
    let mut padded = wire.clone();
    padded.push(0);
    assert!(SpineLaBinius71Proof::from_bytes(&params, &padded).is_none());
    let mut bad_magic = wire.clone();
    bad_magic[0] ^= 1;
    assert!(SpineLaBinius71Proof::from_bytes(&params, &bad_magic).is_none());
    let mut bad_nonce = honest.clone();
    bad_nonce.row_fold_nonce = 64;
    let bn_wire = bad_nonce.to_bytes(&params);
    assert!(SpineLaBinius71Proof::from_bytes(&params, &bn_wire).is_none());

    // --------------------------------------------------------------------------------------------
    // Falsifier 6 (Root-Swap Regression): verifier binds `trusted_root` (table A), while attacker
    // commits a different valid witness `other_words` (table B) to `other_root != trusted_root`,
    // runs all coprocessor provers on table B under the verifier's `trusted_root` transcript,
    // and opens table B against `other_root`. Both `SpineLaBinius71Verifier::finish` and
    // `verify_spine_labinius71` MUST reject with `LaBinius71Error::RootMismatch`.
    // --------------------------------------------------------------------------------------------
    let mut other_words = inst.words.clone();
    let other_msgs: Vec<Vec<u8>> = (0..inst.sponge_instances)
        .map(|i| (0..inst.sponge_msg_bytes).map(|b| (((i * 53 + b * 17 + 19) ^ 0xA5) & 0xff) as u8).collect())
        .collect();
    sponge_co.fill(&inst.layout, &other_msgs, &mut other_words);
    assert_ne!(other_words, inst.words);

    let mut rng_trust = XofRng::from_seed([0xD1; 32]);
    let mut tp_atk = BinTranscript::new(b"labinius71-root-swap");
    let sp_trust = SpineLaBinius71Prover::commit(
        params.clone(),
        inst.layout.clone(),
        inst.words.clone(),
        b"root-swap-stmt",
        &mut rng_trust,
        &mut tp_atk,
    )
    .unwrap();
    let trusted_root = sp_trust.root().clone();

    let mut rng_other = XofRng::from_seed([0xD2; 32]);
    let mut tp_dummy = BinTranscript::new(b"labinius71-root-swap-dummy");
    let mut sp_other = SpineLaBinius71Prover::commit(
        params.clone(),
        inst.layout.clone(),
        other_words.clone(),
        b"root-swap-stmt",
        &mut rng_other,
        &mut tp_dummy,
    )
    .unwrap();
    assert_ne!(sp_other.root(), &trusted_root);

    let p_word_atk = sp_other.run(&word_co, &mut rng_other, &mut tp_atk).unwrap();
    let p_be_atk = sp_other.run(&binext_co, &mut rng_other, &mut tp_atk).unwrap();
    let p_sp_atk = sp_other.run(&sponge_co, &mut rng_other, &mut tp_atk).unwrap();
    let swapped = sp_other.open(&mut tp_atk).unwrap();
    assert_ne!(swapped.root, trusted_root);

    let mut tv_swap = BinTranscript::new(b"labinius71-root-swap");
    let mut sv_swap = SpineLaBinius71Verifier::new(
        params.clone(),
        inst.layout.clone(),
        &trusted_root,
        b"root-swap-stmt",
        &mut tv_swap,
    )
    .unwrap();
    sv_swap.run(&word_co, &p_word_atk, &mut tv_swap).unwrap();
    sv_swap.run(&binext_co, &p_be_atk, &mut tv_swap).unwrap();
    sv_swap.run(&sponge_co, &p_sp_atk, &mut tv_swap).unwrap();
    assert_eq!(sv_swap.finish(&swapped, &mut tv_swap), Err(LaBinius71Error::RootMismatch));

    // Low-level `verify_spine_labinius71` defense-in-depth check: exact same forged opening passes
    // cryptographically against `swapped_low.root`, but fails with `RootMismatch` against `trusted_root`.
    let other_bits = Bits { layout: &inst.layout, words: &other_words };
    let mut tp_low_dummy = BinTranscript::new(b"labinius71-low-dummy");
    let other_cs = commit_spine_labinius71(&params, &other_bits, &mut rng_other, &mut tp_low_dummy).unwrap();
    assert_ne!(other_cs.root(), &trusted_root);
    let mut tp_low_atk = BinTranscript::new(b"labinius71-low-swap");
    bind_spine_labinius71(&params, &trusted_root, &mut tp_low_atk).unwrap();
    let (pw_atk, mut claims_atk) = word_co.prove(&other_bits, &mut rng_other, &mut tp_low_atk).unwrap();
    let (pb_atk, cb_atk) = binext_co.prove(&other_bits, &mut rng_other, &mut tp_low_atk).unwrap();
    let (ps_atk, cs_atk) = sponge_co.prove(&other_bits, &mut rng_other, &mut tp_low_atk).unwrap();
    claims_atk.extend(cb_atk);
    claims_atk.extend(cs_atk);
    let swapped_low = prove_spine_labinius71(&params, &other_bits, other_cs, &claims_atk, &mut tp_low_atk).unwrap();

    let mut tv_low_swap = BinTranscript::new(b"labinius71-low-swap");
    bind_spine_labinius71(&params, &trusted_root, &mut tv_low_swap).unwrap();
    let mut vclaims_atk = word_co.verify(&inst.layout, &pw_atk, &mut tv_low_swap).unwrap();
    vclaims_atk.extend(binext_co.verify(&inst.layout, &pb_atk, &mut tv_low_swap).unwrap());
    vclaims_atk.extend(sponge_co.verify(&inst.layout, &ps_atk, &mut tv_low_swap).unwrap());
    assert_eq!(
        verify_spine_labinius71(&params, &trusted_root, &vclaims_atk, &swapped_low, &mut tv_low_swap.clone()),
        Err(LaBinius71Error::RootMismatch)
    );
    verify_spine_labinius71(&params, &swapped_low.root, &vclaims_atk, &swapped_low, &mut tv_low_swap).unwrap();
}
