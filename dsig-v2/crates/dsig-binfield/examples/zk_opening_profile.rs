//! The two hiding openings of the slab's zero-knowledge mode on one packed bit table, standalone:
//! ZK-Ligero (`ZkTraceParams`) and coset ZK-BaseFold (`ZkBaseFoldTraceParams`).
//!
//! `cargo run --release -p dsig-binfield --example zk_opening_profile -- <ligero|basefold> <e80|s128>
//! <bit_vars> [blind_words] [num_masks] [runs]` commits a seeded random table of `2^bit_vars` bits
//! (with `blind_words` prefix words and `num_masks` mask slots, as the slab commits them), opens one
//! evaluation claim and two mask queries, verifies, and prints the parameters, the time of each
//! step (least of `runs`), the proof size and Keccak-256 digests of the commitment and the proof.
//! The inputs and every coin come from fixed seeds, so the digests are the same on every machine
//! and at every thread count. `DSIG_PCS_TRACE=1` adds the commit's and the opening's phases.
//!
//! `-- plain <c128|q128> <bit_vars> ..` runs the transparent opening ([`dsig_binfield::pcs`]) on the
//! same table at a security target, one evaluation claim and no mask queries: the cost a hiding
//! opening built on it would start from (`dsig-v2/notes/hiding.md`, section 5).
//!
//! `-- uniform <c128|q128> <bit_vars> [uniform_rows] [num_masks] [runs]` runs that opening on a
//! table with uniform words ([`UniformPlan`], section 5.5 of the note): the same data where the
//! plan leaves room, one evaluation claim and a word claim on `5 num_masks` words after the pad
//! block of row 0 (a mask bank's limbs). It prints the proof's bytes part by part, and the
//! prover's check of the coins on its own. `plain` prints the same parts.
//!
//! `-- check <c128|q128> <bit_vars> [uniform_rows] [claims] [trials]` draws `trials` openings'
//! coins at random and counts how many fail the prover's check
//! ([`UniformPlan::general_position`]): no table is committed.
//!
//! With `--features opcount` every step also prints the field products and permutations it
//! counted ([`dsig_field::opcount`]); the counts do not depend on the machine or its load, the
//! times of such a build mean nothing.

use std::time::Instant;

use dsig_binfield::pcs::uniform::UniformPlan;
use dsig_binfield::pcs::{OpenedCounts, OpeningCoins, ProofBytes, WordClaim, commit, open, open_with_coins, verify};
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::zk_basefold::{ZkBaseFoldTraceParams, commit_zk_basefold_trace, open_zk_basefold_trace, verify_zk_basefold_trace};
use dsig_binfield::zk_ligero::{TraceLinearQuery, ZkTraceParams, commit_trace, open_trace, verify_trace};
use dsig_binfield::{BinExt, BinPcsParams, BinTarget, BinTranscript, BinZkProfile, GF2_64};
use dsig_field::opcount::{self, OPS};
use dsig_field::rng::XofRng;

fn ext(rng: &mut XofRng) -> BinExt {
    BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
}

fn hex8(b: &[u8]) -> String {
    dsig_field::keccak::keccak256(b)[..8].iter().map(|x| format!("{x:02x}")).collect()
}

struct Input {
    data: Vec<u64>,
    blind: Vec<u64>,
    masks: Vec<BinExt>,
    z: Vec<BinExt>,
    mu: BinExt,
    coeffs: [BinExt; 3],
}

impl Input {
    fn new(bit_vars: usize, blind_words: usize, num_masks: usize) -> Self {
        let mut rng = XofRng::from_seed([0x5a; 32]);
        let data: Vec<u64> = (0..1usize << (bit_vars - 6)).map(|_| rng.next_u64()).collect();
        let blind: Vec<u64> = (0..blind_words).map(|_| rng.next_u64()).collect();
        let masks: Vec<BinExt> = (0..num_masks).map(|_| ext(&mut rng)).collect();
        let z: Vec<BinExt> = (0..bit_vars + 1).map(|_| ext(&mut rng)).collect();
        let mut full_blind = vec![0u64; data.len()];
        full_blind[..blind_words].copy_from_slice(&blind);
        let top = z[bit_vars];
        let mu = ((BinExt::ONE ^ top) * mle_eval_bits(&data, &z[..bit_vars])) ^ (top * mle_eval_bits(&full_blind, &z[..bit_vars]));
        let coeffs = [ext(&mut rng), ext(&mut rng), ext(&mut rng)];
        Self { data, blind, masks, z, mu, coeffs }
    }

    fn queries(&self, p_otp: BinExt) -> Vec<TraceLinearQuery> {
        let [c_p, c0, c1] = self.coeffs;
        let last = self.masks.len() - 1;
        vec![
            TraceLinearQuery { p_otp_coeff: c_p, mask_terms: vec![(0, c0)], value: (c_p * p_otp) ^ (c0 * self.masks[0]) },
            TraceLinearQuery { p_otp_coeff: BinExt::ZERO, mask_terms: vec![(last, c1)], value: c1 * self.masks[last] },
        ]
    }
}

type Ops = [u64; OPS.len()];

#[derive(Default)]
struct Times {
    params: f64,
    commit: f64,
    open: f64,
    verify: f64,
    /// The prover's check of the coins on its own (`uniform` only; it is inside `open` too).
    check: f64,
    /// What the commit, the opening, the verifier and the check counted.
    ops: [Ops; 4],
    /// The proof's bytes part by part, where the opening itemizes them.
    parts: Option<ProofBytes>,
    /// More lines to print.
    notes: Vec<String>,
}

impl Times {
    fn least(&mut self, o: Times) {
        for (a, b) in [(&mut self.params, o.params), (&mut self.commit, o.commit), (&mut self.open, o.open), (&mut self.verify, o.verify), (&mut self.check, o.check)] {
            if *a == 0.0 || b < *a {
                *a = b;
            }
        }
        (self.ops, self.parts, self.notes) = (o.ops, o.parts, o.notes);
    }
}

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

/// What was counted since the snapshot `before`.
fn since(before: Ops) -> Ops {
    let after = opcount::snapshot();
    core::array::from_fn(|i| after[i] - before[i])
}

/// `f`'s result, its milliseconds and what it counted.
fn measured<T>(f: impl FnOnce() -> T) -> (T, f64, Ops) {
    let (t0, c0) = (Instant::now(), opcount::snapshot());
    let out = f();
    (out, ms(t0), since(c0))
}

fn ops_line(what: &str, ops: &Ops) -> String {
    let items: Vec<String> = OPS.iter().zip(ops).filter(|(_, n)| **n != 0).map(|(op, n)| format!("{op:?} {n}")).collect();
    format!("  ops {what}: {}", items.join(", "))
}

fn parts_line(p: &ProofBytes) -> String {
    format!(
        "  parts: framing {} lanes {} sumcheck {} inner roots {} final {} fibers {:?} siblings {:?} trailer {}",
        p.framing, p.lane_evals, p.sumcheck, p.inner_roots, p.final_coeffs, p.fibers, p.siblings, p.pow_trailer
    )
}

fn basefold(inp: &Input, bit_vars: usize, profile: BinZkProfile) -> (Times, String, usize, String) {
    let mut tm = Times::default();
    let t0 = Instant::now();
    let params = ZkBaseFoldTraceParams::new(bit_vars, inp.blind.len(), inp.masks.len(), profile).expect("params");
    tm.params = ms(t0);
    let desc = format!(
        "m {} pad_vars {} d0 {} folds {:?} final {} queries {} pow {}",
        params.code_word_vars,
        params.pad_vars,
        params.d0(),
        params.fold_schedule,
        params.final_vars,
        params.queries,
        params.pow_bits
    );
    let mut rng = XofRng::from_seed([0xc0; 32]);
    let (t0, c0) = (Instant::now(), opcount::snapshot());
    let (com, state) = commit_zk_basefold_trace(&params, &inp.data, &inp.blind, &inp.masks, &mut rng).expect("commit");
    (tm.commit, tm.ops[0]) = (ms(t0), since(c0));
    let p_otp = state.p_otp();
    let extra = inp.queries(p_otp);
    let (t0, c0) = (Instant::now(), opcount::snapshot());
    let proof = open_zk_basefold_trace(state, &inp.z, inp.mu ^ p_otp, &extra, &mut BinTranscript::new(b"zk-opening-profile")).expect("open");
    (tm.open, tm.ops[1]) = (ms(t0), since(c0));
    let wire = proof.to_bytes();
    let (t0, c0) = (Instant::now(), opcount::snapshot());
    let vparams = ZkBaseFoldTraceParams::new(bit_vars, inp.blind.len(), inp.masks.len(), profile).expect("params");
    verify_zk_basefold_trace(&vparams, &com, &inp.z, inp.mu ^ p_otp, &extra, &proof, &mut BinTranscript::new(b"zk-opening-profile")).expect("verify");
    (tm.verify, tm.ops[2]) = (ms(t0), since(c0));
    let mut bad = extra.clone();
    bad[1].value ^= BinExt::ONE;
    assert!(verify_zk_basefold_trace(&vparams, &com, &inp.z, inp.mu ^ p_otp, &bad, &proof, &mut BinTranscript::new(b"zk-opening-profile")).is_err());
    let digests = format!("commitment {} proof {}", hex8(com.root.as_bytes()), hex8(&wire));
    (tm, desc, wire.len(), digests)
}

fn ligero(inp: &Input, bit_vars: usize, profile: BinZkProfile) -> (Times, String, usize, String) {
    let mut tm = Times::default();
    let t0 = Instant::now();
    let params = ZkTraceParams::new(bit_vars, inp.blind.len(), inp.masks.len(), profile).expect("params");
    tm.params = ms(t0);
    let l = &params.ligero;
    let desc = format!("rows 2^{} cols 2^{} queries {} grind {}", l.log_r, l.log_c, l.queries, l.grind_bits);
    let mut rng = XofRng::from_seed([0xc0; 32]);
    let (t0, c0) = (Instant::now(), opcount::snapshot());
    let (com, state) = commit_trace(&params, &inp.data, &inp.blind, &inp.masks, &mut rng).expect("commit");
    (tm.commit, tm.ops[0]) = (ms(t0), since(c0));
    let p_otp = state.p_otp();
    let extra = inp.queries(p_otp);
    let (t0, c0) = (Instant::now(), opcount::snapshot());
    let proof = open_trace(state, &inp.z, inp.mu ^ p_otp, &extra, &mut BinTranscript::new(b"zk-opening-profile")).expect("open");
    (tm.open, tm.ops[1]) = (ms(t0), since(c0));
    let wire = proof.to_bytes();
    let (t0, c0) = (Instant::now(), opcount::snapshot());
    let vparams = ZkTraceParams::new(bit_vars, inp.blind.len(), inp.masks.len(), profile).expect("params");
    verify_trace(&vparams, &com, &inp.z, inp.mu ^ p_otp, &extra, &proof, &mut BinTranscript::new(b"zk-opening-profile")).expect("verify");
    (tm.verify, tm.ops[2]) = (ms(t0), since(c0));
    let mut bad = extra.clone();
    bad[1].value ^= BinExt::ONE;
    assert!(verify_trace(&vparams, &com, &inp.z, inp.mu ^ p_otp, &bad, &proof, &mut BinTranscript::new(b"zk-opening-profile")).is_err());
    let digests = format!("commitment {} proof {}", hex8(com.root_bytes()), hex8(&wire));
    (tm, desc, wire.len(), digests)
}

/// The transparent opening of the data table at `target`, one claim.
fn plain(inp: &Input, bit_vars: usize, target: BinTarget) -> (Times, String, usize, String) {
    let mut tm = Times::default();
    let t0 = Instant::now();
    let params = BinPcsParams::for_target(bit_vars, target).expect("params");
    tm.params = ms(t0);
    let desc = format!(
        "rate 1/{} folds {:?} final 2^{} queries {} grind {}",
        1 << params.log_inv_rate,
        params.fold_schedule,
        params.final_vars,
        params.queries,
        params.pow_bits
    );
    let z = &inp.z[..bit_vars];
    let claims = vec![(z.to_vec(), mle_eval_bits(&inp.data, z))];
    let ((com, state), time, ops) = measured(|| commit(&params, &inp.data));
    (tm.commit, tm.ops[0]) = (time, ops);
    let (proof, time, ops) = measured(|| open(&params, &state, &claims, &mut BinTranscript::new(b"zk-opening-profile")).expect("open"));
    (tm.open, tm.ops[1]) = (time, ops);
    let wire = proof.to_bytes();
    let (vparams, time, ops) = measured(|| {
        let vparams = BinPcsParams::for_target(bit_vars, target).expect("params");
        verify(&vparams, &com, &claims, &proof, &mut BinTranscript::new(b"zk-opening-profile")).expect("verify");
        vparams
    });
    (tm.verify, tm.ops[2]) = (time, ops);
    let mut bad = claims.clone();
    bad[0].1 ^= BinExt::ONE;
    assert!(verify(&vparams, &com, &bad, &proof, &mut BinTranscript::new(b"zk-opening-profile")).is_err());
    let parts = params.proof_bytes(1, &OpenedCounts::of(&params, &proof), proof.pow_nonce != 0);
    assert_eq!(parts.total(), wire.len() as f64);
    tm.parts = Some(parts);
    let digests = format!("commitment {} proof {}", hex8(&com.root), hex8(&wire));
    (tm, desc, wire.len(), digests)
}

/// The transparent opening on a table with uniform words ([`UniformPlan`]) at `target`: the data
/// of `inp` where the plan leaves room, one evaluation claim, and a word claim on `5 num_masks`
/// words after the pad block of row 0.
fn uniform(inp: &Input, bit_vars: usize, target: BinTarget, uniform_rows: usize) -> (Times, String, usize, String) {
    let mut tm = Times::default();
    let t0 = Instant::now();
    let plan = UniformPlan::new(bit_vars, target, uniform_rows).expect("plan");
    tm.params = ms(t0);
    let (params, words_total) = (&plan.params, inp.data.len());
    let bank = 5 * inp.masks.len();
    assert!((1 << plan.pad_bits) + bank <= 1 << plan.row_bits(), "the bank fits in row 0 after its pad block");
    let desc = format!(
        "rate 1/{} folds {:?} final 2^{} queries {} grind {} offset 2^{}, {} uniform rows of {}, pad blocks of 2^{} words, data {} of {} words ({:.1}%), word claim on {} words",
        1 << params.log_inv_rate,
        params.fold_schedule,
        params.final_vars,
        params.queries,
        params.pow_bits,
        params.domain_offset.trailing_zeros(),
        plan.uniform_rows,
        plan.rows(),
        plan.pad_bits,
        plan.data_words(),
        words_total,
        100.0 * plan.data_words() as f64 / words_total as f64,
        bank
    );
    let mut rng = XofRng::from_seed([0xc0; 32]);
    let ((com, state), time, ops) = measured(|| plan.commit(&inp.data, || rng.next_u64()));
    (tm.commit, tm.ops[0]) = (time, ops);
    // The committed table: the plan's words are the draws of the same seed, in table order.
    let mut rng = XofRng::from_seed([0xc0; 32]);
    let full: Vec<u64> = (0..words_total).map(|i| if plan.is_uniform(i) { rng.next_u64() } else { inp.data[i] }).collect();
    let z = &inp.z[..bit_vars];
    let claims = vec![(z.to_vec(), mle_eval_bits(&full, z))];
    let mut rng = XofRng::from_seed([0x77; 32]);
    let terms: Vec<(usize, BinExt)> = (0..bank).map(|i| ((1 << plan.pad_bits) + i, ext(&mut rng))).collect();
    let value_on = |table: &[u64]| terms.iter().fold(BinExt::ZERO, |acc, &(i, w)| acc ^ w.mul_gf64(GF2_64(table[i])));
    let words = WordClaim { value: value_on(&full), terms: terms.clone() };

    let (proof, time, ops) = measured(|| plan.open(&state, &claims, Some(&words), &mut BinTranscript::new(b"zk-opening-profile")).expect("open"));
    (tm.open, tm.ops[1]) = (time, ops);
    let wire = proof.to_bytes();
    // The check on its own, at the coins that opening drew.
    let code_claims = vec![(plan.code_point(z), claims[0].1)];
    let code_words = WordClaim { value: words.value, terms: terms.iter().map(|&(i, w)| (plan.code_index(i), w)).collect() };
    let (again, coins) = open_with_coins(params, &state, &code_claims, Some(&code_words), &mut BinTranscript::new(b"zk-opening-profile")).expect("open");
    assert_eq!(again, proof);
    let (ok, time, ops) = measured(|| plan.general_position(&code_claims, Some(&code_words), &coins));
    assert!(ok);
    (tm.check, tm.ops[3]) = (time, ops);
    tm.notes.push(format!("  opened {} distinct fibers of {} queries", coins.queries.len(), params.queries));

    let (vplan, time, ops) = measured(|| {
        let vplan = UniformPlan::new(bit_vars, target, uniform_rows).expect("plan");
        vplan.verify(&com, &claims, Some(&words), &proof, &mut BinTranscript::new(b"zk-opening-profile")).expect("verify");
        vplan
    });
    (tm.verify, tm.ops[2]) = (time, ops);
    let refused = |claims: &[(Vec<BinExt>, BinExt)], words: &WordClaim, proof: &dsig_binfield::BinPcsProof| {
        vplan.verify(&com, claims, Some(words), proof, &mut BinTranscript::new(b"zk-opening-profile")).expect_err("refused")
    };
    let mut bad = claims.clone();
    bad[0].1 ^= BinExt::ONE;
    refused(&bad, &words, &proof);
    let mut bad = words.clone();
    bad.value ^= BinExt::ONE;
    refused(&claims, &bad, &proof);
    // A table that does not satisfy its word claim: the claim is true of the table with one bank
    // word changed, and the prover opens the committed table under it. (A debug build's prover
    // stops at its own assertion first.)
    if !cfg!(debug_assertions) {
        let mut other = full.clone();
        other[terms[0].0] ^= 1;
        let false_words = WordClaim { value: value_on(&other), terms: terms.clone() };
        let forged = plan.open(&state, &claims, Some(&false_words), &mut BinTranscript::new(b"zk-opening-profile")).expect("open");
        tm.notes.push(format!("  a word claim the committed table does not satisfy: refused with {:?}", refused(&claims, &false_words, &forged)));
    }
    let parts = params.proof_bytes(1, &OpenedCounts::of(params, &proof), proof.pow_nonce != 0);
    assert_eq!(parts.total(), wire.len() as f64);
    tm.parts = Some(parts);
    let digests = format!("commitment {} proof {}", hex8(&com.root), hex8(&wire));
    (tm, desc, wire.len(), digests)
}

/// How many of `trials` random draws of an opening's coins fail the prover's check for a
/// `2^bit_vars`-bit table with `uniform_rows` uniform rows: `claims` claim points, a word claim on
/// 320 words after the pad block of row 0, and the fibers `queries` samples open.
fn check(bit_vars: usize, target: BinTarget, uniform_rows: usize, claims: usize, trials: usize) {
    let plan = UniformPlan::new(bit_vars, target, uniform_rows).expect("plan");
    let params = &plan.params;
    let fiber_bits = params.word_vars + params.log_inv_rate - plan.f0();
    let mut rng = XofRng::from_seed([0x1d; 32]);
    let (mut failures, mut total, mut least, mut ops) = (0usize, 0.0f64, f64::INFINITY, [0u64; OPS.len()]);
    for _ in 0..trials {
        let points: Vec<(Vec<BinExt>, BinExt)> = (0..claims).map(|_| ((0..bit_vars).map(|_| ext(&mut rng)).collect(), BinExt::ZERO)).collect();
        let terms = (0..320).map(|i| (plan.code_index((1 << plan.pad_bits) + i), ext(&mut rng))).collect();
        let words = WordClaim { terms, value: BinExt::ZERO };
        let mut queries: Vec<usize> = (0..params.queries).map(|_| (rng.next_u64() as usize) & ((1 << fiber_bits) - 1)).collect();
        queries.sort_unstable();
        queries.dedup();
        let coins = OpeningCoins {
            eta: ext(&mut rng),
            ring_alpha: ext(&mut rng),
            folds: (0..params.total_folds()).map(|_| (ext(&mut rng), ext(&mut rng))).collect(),
            queries,
        };
        let (ok, time, counted) = measured(|| plan.general_position(&points, Some(&words), &coins));
        failures += !ok as usize;
        total += time;
        least = least.min(time);
        ops = counted;
    }
    println!(
        "check {target:?} bits 2^{bit_vars}, {uniform_rows} uniform rows of {}, {claims} claims, {} queries: {failures} failures in {trials} draws; one check {:.2} ms mean, {least:.2} ms least",
        plan.rows(),
        params.queries,
        total / trials as f64
    );
    if opcount::ENABLED {
        println!("{}", ops_line("of the last check", &ops));
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let usage = "usage: zk_opening_profile <ligero|basefold> <e80|s128> <bit_vars> [blind_words] [num_masks] [runs]\n       zk_opening_profile plain <c128|q128> <bit_vars> [blind_words] [num_masks] [runs]\n       zk_opening_profile uniform <c128|q128> <bit_vars> [uniform_rows] [num_masks] [runs]\n       zk_opening_profile check <c128|q128> <bit_vars> [uniform_rows] [claims] [trials]";
    let backend = args.first().expect(usage).as_str();
    let level = args.get(1).expect(usage).as_str();
    let profile = || match level {
        "e80" => BinZkProfile::Everyday80,
        "s128" => BinZkProfile::Standard128,
        _ => panic!("{usage}"),
    };
    let target = || match level {
        "c128" => BinTarget::Classical128,
        "q128" => BinTarget::Qrom128,
        _ => panic!("{usage}"),
    };
    let num = |i: usize, default: usize| args.get(i).map_or(default, |s| s.parse().expect(usage));
    if backend == "check" {
        return check(num(2, 0), target(), num(3, 16), num(4, 1), num(5, 100));
    }
    let (bit_vars, blind_words, num_masks, runs) = (num(2, 0), num(3, if backend == "uniform" { 16 } else { 32 }), num(4, 1090), num(5, 1).max(1));
    let inp = Input::new(bit_vars, if backend == "uniform" { 0 } else { blind_words }, num_masks);
    let mut best = Times::default();
    let mut seen: Option<(String, usize, String)> = None;
    for _ in 0..runs {
        let (tm, desc, bytes, digests) = match backend {
            "ligero" => ligero(&inp, bit_vars, profile()),
            "basefold" => basefold(&inp, bit_vars, profile()),
            "plain" => plain(&inp, bit_vars, target()),
            "uniform" => uniform(&inp, bit_vars, target(), blind_words),
            _ => panic!("{usage}"),
        };
        if let Some(prev) = &seen {
            assert_eq!(prev, &(desc.clone(), bytes, digests.clone()), "runs differ");
        }
        seen = Some((desc, bytes, digests));
        best.least(tm);
    }
    let (desc, bytes, digests) = seen.expect("one run");
    let transparent = matches!(backend, "plain" | "uniform");
    let level = if transparent { format!("{:?}", target()) } else { format!("{:?}", profile()) };
    let blind = if backend == "uniform" { String::new() } else { format!(" blind {blind_words}") };
    println!("{backend} {level} bits 2^{bit_vars}{blind} masks {num_masks}: {desc}");
    println!("  proof {bytes} bytes, {digests}");
    if let Some(parts) = &best.parts {
        println!("{}", parts_line(parts));
    }
    best.notes.iter().for_each(|line| println!("{line}"));
    println!(
        "  least of {runs}: params {:.1} ms, commit {:.1} ms, open {:.1} ms, verify {:.1} ms (params included)",
        best.params, best.commit, best.open, best.verify
    );
    if backend == "uniform" {
        println!("  the prover's check of the coins, inside the opening: {:.1} ms", best.check);
    }
    if opcount::ENABLED {
        for (what, ops) in ["commit", "open", "verify", "check"].iter().zip(&best.ops) {
            if ops.iter().any(|&n| n != 0) {
                println!("{}", ops_line(what, ops));
            }
        }
    }
}
