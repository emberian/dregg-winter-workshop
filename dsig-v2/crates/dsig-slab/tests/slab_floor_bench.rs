//! Hardware-floor prover microbenchmarks & proof-digest parity harness for `dsig-slab` / `dsig-binfield`.
//!
//! Run with:
//! `cargo test --release -p dsig-slab --test slab_floor_bench -- --ignored --nocapture`

use std::time::Instant;

use dsig_binfield::{BinExt, BinTarget, BinTranscript};
use dsig_field::keccak::keccak256;
use dsig_field::rng::XofRng;
use dsig_slab::binext_mul::{BinExtLin, BinExtMulCo, BinExtSystem, SLOT_WORD_STRIDE, SimdBinExtMulCo, apply_frob};
use dsig_slab::channel::{ChannelCo, ChannelPort};
use dsig_slab::twist::{self, TwistCo};
use dsig_slab::word_ops::{ShiftOp, SimdWordAndCo, WordAndCo, WordLin, WordSystem};
use dsig_slab::{Bits, CoProver, CoVerifier, Layout, SlabProver, SlabVerifier};
use dsig_twist::{Init, TwistWitness};

fn hex(b: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for &x in b {
        use std::fmt::Write;
        let _ = write!(&mut s, "{x:02x}");
    }
    s
}

fn rand_ext(rng: &mut XofRng) -> BinExt {
    let mut bytes = [0u8; 40];
    for chunk in bytes.chunks_exact_mut(8) {
        chunk.copy_from_slice(&rng.next_u64().to_le_bytes());
    }
    BinExt::from_bytes(&bytes)
}

fn bench_binext(reps: usize) {
    let slot_vars = 8;
    let num_slots = 1usize << slot_vars;
    let num_rows = 1usize << 14;
    let mut rng = XofRng::from_seed([0xB1; 32]);
    let slots: Vec<BinExt> = (0..num_slots).map(|_| rand_ext(&mut rng)).collect();
    let mut sys = BinExtSystem::new(slot_vars);
    for r in 0..num_rows {
        let a_idx = (r * 3) & (num_slots - 1);
        let b_idx = (r * 5 + 1) & (num_slots - 1);
        let c_idx = (r * 7 + 2) & (num_slots - 1);
        let frob = ((r & 3) * 16) as u16;
        let a_lin = BinExtLin::slot(a_idx as u32);
        let b_lin = BinExtLin::slot_frob(b_idx as u32, frob);
        let a_val = slots[a_idx];
        let b_val = apply_frob(slots[b_idx], frob);
        let prod = a_val * b_val;
        let c_const = prod ^ slots[c_idx];
        let c_lin = BinExtLin::slot(c_idx as u32).with_const(c_const);
        sys.push_mul_eq(a_lin, b_lin, c_lin);
    }
    let layout = Layout::new(&[("bx", sys.segment_vars())]).unwrap();
    let co = BinExtMulCo::new(&layout, "bx", &sys).unwrap();
    let mut words = vec![0u64; layout.words()];
    {
        let seg_words = &mut words[layout.word_range(layout.id("bx").unwrap())];
        for (i, &val) in slots.iter().enumerate() {
            BinExtSystem::write_slot(seg_words, i, val);
        }
    }
    let table = Bits { layout: &layout, words: &words };

    let mut best_ms = f64::INFINITY;
    let mut verify_ms = 0.0;
    let mut proof_bytes = Vec::new();
    for rep in 0..reps {
        let mut t = BinTranscript::new(b"bench-binext-single");
        let mut prng = XofRng::from_seed([0x11; 32]);
        let t0 = Instant::now();
        let (proof, _) = co.prove(&table, &mut prng, &mut t).unwrap();
        let dt = t0.elapsed().as_secs_f64() * 1e3;
        if dt < best_ms {
            best_ms = dt;
        }
        if rep == 0 {
            let mut tv = BinTranscript::new(b"bench-binext-single");
            let tv0 = Instant::now();
            let _ = co.verify(&layout, &proof, &mut tv).unwrap();
            verify_ms = tv0.elapsed().as_secs_f64() * 1e3;
            proof_bytes = proof.to_bytes();
        }
    }
    println!(
        "BENCH binext_single_2p14   prove={best_ms:.2} ms  verify={verify_ms:.2} ms  bytes={}  digest={}",
        proof_bytes.len(),
        hex(&keccak256(&proof_bytes))
    );

    let simd_slot_vars = 9;
    let simd_slots = 1usize << simd_slot_vars;
    let simd_rows = 1usize << 8;
    let lane_vars = 8;
    let num_lanes = 1usize << lane_vars;
    let mut lanes: Vec<Vec<BinExt>> = (0..num_lanes)
        .map(|_| (0..simd_slots).map(|_| rand_ext(&mut rng)).collect())
        .collect();
    let mut simd_sys = BinExtSystem::new(simd_slot_vars);
    for r in 0..simd_rows {
        let a_idx = (r * 3) & 255;
        let b_idx = (r * 5 + 1) & 255;
        let c_idx = 256 + r;
        let frob = ((r & 3) * 8) as u16;
        for lane in &mut lanes {
            lane[c_idx] = lane[a_idx] * apply_frob(lane[b_idx], frob);
        }
        simd_sys.push_mul_eq(
            BinExtLin::slot(a_idx as u32),
            BinExtLin::slot_frob(b_idx as u32, frob),
            BinExtLin::slot(c_idx as u32),
        );
    }
    let simd_layout = Layout::new(&[("sbx", simd_sys.simd_segment_vars(lane_vars))]).unwrap();
    let simd_co = SimdBinExtMulCo::new(&simd_layout, "sbx", &simd_sys, lane_vars).unwrap();
    let mut simd_words = vec![0u64; simd_layout.words()];
    {
        let seg_words = &mut simd_words[simd_layout.word_range(simd_layout.id("sbx").unwrap())];
        let lane_stride = simd_slots * SLOT_WORD_STRIDE;
        for (l, lane) in lanes.iter().enumerate() {
            let dst = &mut seg_words[l * lane_stride..(l + 1) * lane_stride];
            for (s, &val) in lane.iter().enumerate() {
                BinExtSystem::write_slot(dst, s, val);
            }
        }
    }
    let simd_table = Bits { layout: &simd_layout, words: &simd_words };

    let mut best_ms = f64::INFINITY;
    let mut verify_ms = 0.0;
    let mut proof_bytes = Vec::new();
    for rep in 0..reps {
        let mut t = BinTranscript::new(b"bench-binext-simd");
        let mut prng = XofRng::from_seed([0x22; 32]);
        let t0 = Instant::now();
        let (proof, _) = simd_co.prove(&simd_table, &mut prng, &mut t).unwrap();
        let dt = t0.elapsed().as_secs_f64() * 1e3;
        if dt < best_ms {
            best_ms = dt;
        }
        if rep == 0 {
            let mut tv = BinTranscript::new(b"bench-binext-simd");
            let tv0 = Instant::now();
            let _ = simd_co.verify(&simd_layout, &proof, &mut tv).unwrap();
            verify_ms = tv0.elapsed().as_secs_f64() * 1e3;
            proof_bytes = proof.to_bytes();
        }
    }
    println!(
        "BENCH binext_simd_256x256  prove={best_ms:.2} ms  verify={verify_ms:.2} ms  bytes={}  digest={}",
        proof_bytes.len(),
        hex(&keccak256(&proof_bytes))
    );
}

fn bench_word(reps: usize) {
    let mut rng = XofRng::from_seed([0xA7; 32]);
    let wc = 1024usize;
    let num_rows = 1usize << 14;
    let wit: Vec<u64> = (0..wc).map(|_| rng.next_u64()).collect();
    let ops = [ShiftOp::Id, ShiftOp::Sll(1), ShiftOp::Srl(3), ShiftOp::Rotr32(7), ShiftOp::Rotr64(13)];
    let mut sys = WordSystem::with_capacity(wc, num_rows, num_rows * 4);
    for r in 0..num_rows {
        let ia = (r * 3) & (wc - 1);
        let ib = (r * 5 + 1) & (wc - 1);
        let ic = (r * 7 + 2) & (wc - 1);
        let op_a = ops[r % ops.len()];
        let op_b = ops[(r + 2) % ops.len()];
        let a = WordLin::shifted(ia, op_a);
        let b = WordLin::shifted(ib, op_b);
        let lhs = op_a.apply(wit[ia]) & op_b.apply(wit[ib]);
        let c = WordLin::word(ic).xor_with(&WordLin::from_const(lhs ^ wit[ic]));
        sys.push_lin(&a, &b, &c);
    }
    let layout = Layout::new(&[("w", WordAndCo::segment_vars(&sys))]).unwrap();
    let co = WordAndCo::new(&layout, "w", &sys).unwrap();
    let mut words = vec![0u64; layout.words()];
    co.fill(&layout, &wit, &mut words);
    let table = Bits { layout: &layout, words: &words };

    let mut best_ms = f64::INFINITY;
    let mut verify_ms = 0.0;
    let mut proof_bytes = Vec::new();
    for rep in 0..reps {
        let mut t = BinTranscript::new(b"bench-word-single");
        let mut prng = XofRng::from_seed([0x33; 32]);
        let t0 = Instant::now();
        let (proof, _) = co.prove(&table, &mut prng, &mut t).unwrap();
        let dt = t0.elapsed().as_secs_f64() * 1e3;
        if dt < best_ms {
            best_ms = dt;
        }
        if rep == 0 {
            let mut tv = BinTranscript::new(b"bench-word-single");
            let tv0 = Instant::now();
            let _ = co.verify(&layout, &proof, &mut tv).unwrap();
            verify_ms = tv0.elapsed().as_secs_f64() * 1e3;
            proof_bytes = proof.to_bytes();
        }
    }
    println!(
        "BENCH word_single_2p14     prove={best_ms:.2} ms  verify={verify_ms:.2} ms  bytes={}  digest={}",
        proof_bytes.len(),
        hex(&keccak256(&proof_bytes))
    );

    let swc = 256usize;
    let srows = 512usize;
    let lane_vars = 9usize;
    let num_lanes = 1usize << lane_vars;
    let mut lanes: Vec<Vec<u64>> = (0..num_lanes)
        .map(|_| (0..swc).map(|_| rng.next_u64()).collect())
        .collect();
    let mut ssys = WordSystem::with_capacity(swc, srows, srows * 4);
    for r in 0..srows {
        let ic = 128 + (r & 127);
        let rr = r & 127;
        let ia = (rr * 3) & 127;
        let ib = (rr * 5 + 1) & 127;
        let op_a = ops[rr % ops.len()];
        let op_b = ops[(rr + 1) % ops.len()];
        if r < 128 {
            for lane in &mut lanes {
                lane[ic] = op_a.apply(lane[ia]) & op_b.apply(lane[ib]);
            }
        }
        ssys.push_lin(&WordLin::shifted(ia, op_a), &WordLin::shifted(ib, op_b), &WordLin::word(ic));
    }
    let slayout = Layout::new(&[("sw", SimdWordAndCo::segment_vars(&ssys, lane_vars))]).unwrap();
    let sco = SimdWordAndCo::new(&slayout, "sw", &ssys, lane_vars).unwrap();
    let mut swords = vec![0u64; slayout.words()];
    sco.fill(&slayout, &lanes, &mut swords);
    let stable = Bits { layout: &slayout, words: &swords };

    let mut best_ms = f64::INFINITY;
    let mut verify_ms = 0.0;
    let mut proof_bytes = Vec::new();
    for rep in 0..reps {
        let mut t = BinTranscript::new(b"bench-word-simd");
        let mut prng = XofRng::from_seed([0x44; 32]);
        let t0 = Instant::now();
        let (proof, _) = sco.prove(&stable, &mut prng, &mut t).unwrap();
        let dt = t0.elapsed().as_secs_f64() * 1e3;
        if dt < best_ms {
            best_ms = dt;
        }
        if rep == 0 {
            let mut tv = BinTranscript::new(b"bench-word-simd");
            let tv0 = Instant::now();
            let _ = sco.verify(&slayout, &proof, &mut tv).unwrap();
            verify_ms = tv0.elapsed().as_secs_f64() * 1e3;
            proof_bytes = proof.to_bytes();
        }
    }
    println!(
        "BENCH word_simd_512x512    prove={best_ms:.2} ms  verify={verify_ms:.2} ms  bytes={}  digest={}",
        proof_bytes.len(),
        hex(&keccak256(&proof_bytes))
    );
}

fn bench_pcs(reps: usize) {
    let bit_vars = 24usize;
    let layout = Layout::new(&[("data", bit_vars)]).unwrap();
    let mut rng = XofRng::from_seed([0x55; 32]);
    let mut w2: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();
    let seg = layout.id("data").unwrap();
    w2[0] = 1;
    w2[1] = 0xCAFE;
    w2[2] = 0xBEEF;
    let p = ChannelPort::from_word_layout(seg, 1, 2, 0, 0, &[1, 2]).unwrap();
    let co = ChannelCo::new(vec![p.clone()], vec![p]).unwrap();

    let mut best_commit = f64::INFINITY;
    let mut best_open = f64::INFINITY;
    let mut verify_ms = 0.0;
    let mut digest = [0u8; 32];
    let mut opening_bytes = 0usize;
    for rep in 0..reps {
        let mut t = BinTranscript::new(b"bench-pcs-2p24");
        let tc0 = Instant::now();
        let mut sp = SlabProver::commit(layout.clone(), w2.clone(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"pcs", &mut t).unwrap();
        let tc = tc0.elapsed().as_secs_f64() * 1e3;
        let proof = sp.run(&co, &mut XofRng::from_seed([0x56; 32]), &mut t).unwrap();
        let to0 = Instant::now();
        let opening = sp.open(&mut t).unwrap();
        let to = to0.elapsed().as_secs_f64() * 1e3;
        if tc < best_commit {
            best_commit = tc;
        }
        if to < best_open {
            best_open = to;
        }
        if rep == 0 {
            let mut tv = BinTranscript::new(b"bench-pcs-2p24");
            let tv0 = Instant::now();
            let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"pcs", &mut tv).unwrap();
            sv.run(&co, &proof, &mut tv).unwrap();
            sv.finish(&opening, &mut tv).unwrap();
            verify_ms = tv0.elapsed().as_secs_f64() * 1e3;
            let bytes = opening.to_bytes();
            opening_bytes = bytes.len();
            digest = keccak256(&bytes);
        }
    }
    println!(
        "BENCH pcs_2p24_open        commit={best_commit:.2} ms  open={best_open:.2} ms  verify={verify_ms:.2} ms  bytes={opening_bytes}  digest={}",
        hex(&digest)
    );
}

fn bench_caps(reps: usize) {
    let log_n = 14usize;
    let n = 1usize << log_n;
    let ch_layout = Layout::new(&[("mint", log_n + 8), ("consume", log_n + 8)]).unwrap();
    let seg_m = ch_layout.id("mint").unwrap();
    let seg_c = ch_layout.id("consume").unwrap();
    let mut ch_tbl = vec![0u64; ch_layout.words()];
    let m_base = ch_layout.word_range(seg_m).start;
    let c_base = ch_layout.word_range(seg_c).start;
    for i in 0..n {
        let cap_id = i as u64;
        let payload = cap_id.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xA5A5_5A5A_1234_5678;
        let dst = (i.wrapping_mul(6553) + 17) & (n - 1);
        ch_tbl[m_base + (i << 2)] = 1;
        ch_tbl[m_base + (i << 2) + 1] = cap_id;
        ch_tbl[m_base + (i << 2) + 2] = payload;
        ch_tbl[c_base + (dst << 2)] = 1;
        ch_tbl[c_base + (dst << 2) + 1] = cap_id;
        ch_tbl[c_base + (dst << 2) + 2] = payload;
    }
    let p_m = ChannelPort::from_word_layout(seg_m, n, 2, 0, 0, &[1, 2]).unwrap();
    let p_c = ChannelPort::from_word_layout(seg_c, n, 2, 0, 0, &[1, 2]).unwrap();
    let ch_co = ChannelCo::new(vec![p_m], vec![p_c]).unwrap();
    let ch_bits = Bits { layout: &ch_layout, words: &ch_tbl };

    let mut ch_best = f64::INFINITY;
    let mut ch_ver = 0.0;
    let mut ch_bytes = 0usize;
    let mut ch_claims = 0usize;
    for rep in 0..reps {
        let mut t = BinTranscript::new(b"bench-cap-channel");
        let mut rng = XofRng::from_seed([0x71; 32]);
        let t0 = Instant::now();
        let (p, claims) = ch_co.prove(&ch_bits, &mut rng, &mut t).unwrap();
        let dt = t0.elapsed().as_secs_f64() * 1e3;
        if dt < ch_best {
            ch_best = dt;
        }
        if rep == 0 {
            let mut tv = BinTranscript::new(b"bench-cap-channel");
            let tv0 = Instant::now();
            let v_claims = ch_co.verify(&ch_layout, &p, &mut tv).unwrap();
            ch_ver = tv0.elapsed().as_secs_f64() * 1e3;
            assert_eq!(claims, v_claims);
            ch_bytes = p.to_bytes().len();
            ch_claims = claims.len();
        }
    }

    let tw_params = twist::params(log_n, log_n + 1).unwrap();
    let tw_segs: Vec<(String, usize)> = twist::segments(&tw_params)
        .into_iter()
        .map(|(s, v)| (format!("cap_mem/{s}"), v))
        .collect();
    let tw_refs: Vec<(&str, usize)> = tw_segs.iter().map(|(s, v)| (s.as_str(), *v)).collect();
    let tw_layout = Layout::new(&tw_refs).unwrap();
    let tw_co = TwistCo::new(&tw_layout, "cap_mem", tw_params, Init::Zero).unwrap();
    let mut tw_tbl = vec![0u64; tw_layout.words()];
    let mut ra = Vec::with_capacity(2 * n);
    let mut rv = Vec::with_capacity(2 * n);
    let mut wa = Vec::with_capacity(2 * n);
    let mut wv = Vec::with_capacity(2 * n);
    let mut inc = Vec::with_capacity(2 * n);
    for i in 0..n {
        let cap_id = i as u64;
        let payload = cap_id.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xA5A5_5A5A_1234_5678;
        ra.push(i as u32);
        rv.push(0);
        wa.push(i as u32);
        wv.push(payload);
        inc.push(payload);
    }
    for i in 0..n {
        let dst = (i.wrapping_mul(6553) + 17) & (n - 1);
        let cap_id = dst as u64;
        let payload = cap_id.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xA5A5_5A5A_1234_5678;
        ra.push(dst as u32);
        rv.push(payload);
        wa.push(dst as u32);
        wv.push(0);
        inc.push(payload);
    }
    let tw_wit = TwistWitness { ra, rv, wa, wv, inc };
    tw_co.fill(&tw_layout, &tw_wit, &mut tw_tbl).unwrap();
    let tw_bits = Bits { layout: &tw_layout, words: &tw_tbl };
    let tw_extra_bits: usize = tw_segs.iter().map(|(_, v)| 1usize << v).sum();

    let mut tw_best = f64::INFINITY;
    let mut tw_ver = 0.0;
    let mut tw_bytes = 0usize;
    let mut tw_claims = 0usize;
    for rep in 0..reps {
        let mut t = BinTranscript::new(b"bench-cap-twist");
        let mut rng = XofRng::from_seed([0x72; 32]);
        let t0 = Instant::now();
        let (p, claims) = tw_co.prove(&tw_bits, &mut rng, &mut t).unwrap();
        let dt = t0.elapsed().as_secs_f64() * 1e3;
        if dt < tw_best {
            tw_best = dt;
        }
        if rep == 0 {
            let mut tv = BinTranscript::new(b"bench-cap-twist");
            let tv0 = Instant::now();
            let v_claims = tw_co.verify(&tw_layout, &p, &mut tv).unwrap();
            tw_ver = tv0.elapsed().as_secs_f64() * 1e3;
            assert_eq!(claims, v_claims);
            tw_bytes = p.to_bytes().len();
            tw_claims = claims.len();
        }
    }

    println!(
        "BENCH caps_channel_2p14    extra_bits=0  prove={ch_best:.2} ms  verify={ch_ver:.2} ms  bytes={ch_bytes}  claims={ch_claims}"
    );
    println!(
        "BENCH caps_twist_2p14      extra_bits={tw_extra_bits} ({:.1} b/pair)  prove={tw_best:.2} ms  verify={tw_ver:.2} ms  bytes={tw_bytes}  claims={tw_claims}  channel_speedup={:.2}x",
        tw_extra_bits as f64 / n as f64,
        tw_best / ch_best
    );
}

#[test]
#[ignore = "hardware-floor benchmark; run with --ignored --nocapture"]
fn bench_slab_hardware_floor_and_linear_caps() {
    let reps: usize = std::env::var("SLAB_BENCH_REPS").ok().and_then(|s| s.parse().ok()).unwrap_or(3);
    println!(
        "slab_floor_bench profile={} threads={} reps={reps}",
        if cfg!(debug_assertions) { "debug" } else { "release" },
        dsig_field::par::threads()
    );
    bench_binext(reps);
    bench_word(reps);
    bench_pcs(reps);
    bench_caps(reps);
}

/// [`WordAndCo`] alone on a flat system of `2^WORD_AND_ROWS` rows over `2^WORD_AND_WORDS` witness
/// words (defaults 20 and 16), best of `SLAB_BENCH_REPS`: for its scaling with `DSIG_THREADS`
/// (`DSIG_SLAB_TRACE=1` prints its phases). Prints the proof digest, which no thread count moves.
#[test]
#[ignore = "word-AND scaling benchmark; run with --ignored --nocapture"]
fn bench_word_and_scaling() {
    let env = |k: &str, d: usize| std::env::var(k).ok().and_then(|s| s.parse().ok()).unwrap_or(d);
    let (row_vars, word_vars, reps) = (env("WORD_AND_ROWS", 20), env("WORD_AND_WORDS", 16), env("SLAB_BENCH_REPS", 3));
    let (num_rows, wc) = (1usize << row_vars, 1usize << word_vars);
    let mut rng = XofRng::from_seed([0xA8; 32]);
    let wit: Vec<u64> = (0..wc).map(|_| rng.next_u64()).collect();
    let ops = [ShiftOp::Id, ShiftOp::Sll(1), ShiftOp::Srl(3), ShiftOp::Rotr32(7), ShiftOp::Rotr64(13)];
    let mut sys = WordSystem::with_capacity(wc, num_rows, num_rows * 4);
    for r in 0..num_rows {
        let (ia, ib, ic) = ((r * 3) & (wc - 1), (r * 5 + 1) & (wc - 1), (r * 7 + 2) & (wc - 1));
        let (op_a, op_b) = (ops[r % ops.len()], ops[(r + 2) % ops.len()]);
        let lhs = op_a.apply(wit[ia]) & op_b.apply(wit[ib]);
        let c = WordLin::word(ic).xor_with(&WordLin::from_const(lhs ^ wit[ic]));
        sys.push_lin(&WordLin::shifted(ia, op_a), &WordLin::shifted(ib, op_b), &c);
    }
    let layout = Layout::new(&[("w", WordAndCo::segment_vars(&sys))]).unwrap();
    let co = WordAndCo::new(&layout, "w", &sys).unwrap();
    let mut words = vec![0u64; layout.words()];
    co.fill(&layout, &wit, &mut words);
    let table = Bits { layout: &layout, words: &words };
    let mut best_ms = f64::INFINITY;
    let mut proof_bytes = Vec::new();
    for _ in 0..reps {
        let mut t = BinTranscript::new(b"bench-word-and-scaling");
        let mut prng = XofRng::from_seed([0x34; 32]);
        let t0 = Instant::now();
        let (proof, _) = co.prove(&table, &mut prng, &mut t).unwrap();
        best_ms = best_ms.min(t0.elapsed().as_secs_f64() * 1e3);
        proof_bytes = proof.to_bytes();
    }
    let mut tv = BinTranscript::new(b"bench-word-and-scaling");
    co.verify(&layout, &CoProver::prove(&co, &table, &mut XofRng::from_seed([0x34; 32]), &mut BinTranscript::new(b"bench-word-and-scaling")).unwrap().0, &mut tv).unwrap();
    println!(
        "BENCH word_and rows=2^{row_vars} words=2^{word_vars} threads={} prove={best_ms:.2} ms bytes={} digest={}",
        dsig_field::par::threads(),
        proof_bytes.len(),
        hex(&keccak256(&proof_bytes))
    );
}
