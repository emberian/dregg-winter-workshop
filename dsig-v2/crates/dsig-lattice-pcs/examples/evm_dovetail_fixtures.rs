// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dovetail openings on the EVM transcript (`dsig_whir::evm::KeccakChannel`, FastBool cores expanded
//! with `KECCAK256`) for `Dreggference.Evm.OuterLabDovetailVerifier`: the calldata of an honest proof
//! and of altered ones at the `bench_dovetail` layouts, each with the Rust verifier's verdict, the
//! shapes the Lean verifier is built for, and the work counts of the `OuterLab71` tail.
//!
//! `cargo run --profile test -p dsig-lattice-pcs --example evm_dovetail_fixtures -- <out dir> [--lean <kat.lean>] [--debug] [log_n ...]`
//!
//! Writes, per `log_n`, `<out>/dovetail_n<log_n>_<case>.bin` (the `verifyDovetail(bytes)` argument:
//! `root || r_h || v_h || balance || DovetailProof::to_bytes()`), and `<out>/dovetail_cases.tsv`
//! (`log_n case verdict front bytes zero_bytes`: `front = 1` when the checks the EVM verifier runs
//! decide the case). `--lean` writes the Lean known-answer module; `--debug` writes the verifier's
//! intermediate values on each honest proof (`dovetail_n<log_n>_debug.txt`).

use std::fmt::Write as _;
use std::path::PathBuf;

use dsig_field::Ext5;
use dsig_field::fp::{Fp, P};
use dsig_field::rng::SplitMix64;
use dsig_field::transcript::WordChannel;
use dsig_lattice_pcs::commit::commit_bits_packed;
use dsig_lattice_pcs::commit::OuterLab71Commitment;
use dsig_lattice_pcs::dovetail_lift::{
    DovetailForm, DovetailLayout, DovetailProof, Gf128, lift_eval, hash_claim, place_words, prove, verify, word_balance,
};
use dsig_lattice_pcs::fastbool::{FastBoolParams, keccak_column, verifier_absorb_and_sample};
use dsig_lattice_pcs::prover::LinearForm;
use dsig_lattice_pcs::sumcheck::verify_opening_sumcheck;
use dsig_lattice_pcs::params::{ColumnKind, OuterLab71Params};
use dsig_lattice_pcs::ring71::SecurityTier;
use dsig_lattice_pcs::sumcheck::OpeningSumcheckMsgs;
use dsig_whir::evm::KeccakChannel;

/// The statement over `GF(2^128)` (`DovetailStatement` is generic over the claim's field).
type DovetailStatement = dsig_lattice_pcs::dovetail_lift::DovetailStatement<Gf128>;

/// The channel's protocol label for Dovetail openings an EVM verifies.
const PROTOCOL: &[u8] = b"dsig-lattice-pcs/dovetail";

fn layout_for(log_n: usize) -> DovetailLayout {
    // The `bench_dovetail` layouts: hash region `2^(log_n - 1)`, ML-DSA-44 response words.
    let h = log_n - 1;
    let w3 = 7.min(h - 6);
    let w2 = (h - w3) / 2;
    let w1 = h - w3 - w2;
    let word_max = 2 * ((1u64 << 17) - 78 - 1);
    DovetailLayout { chunks: [w1, w2, w3], word_max, num_words: (1usize << h) >> 5 }
}

fn statement_bytes(root: &[u8], r_h: &[Gf128], v_h: Gf128, balance: u64) -> Vec<u8> {
    let mut out = root.to_vec();
    for r in r_h {
        out.extend_from_slice(&r.to_le_bytes());
    }
    out.extend_from_slice(&v_h.to_le_bytes());
    out.extend_from_slice(&balance.to_le_bytes());
    out
}

/// The verifier's intermediate values on the honest proof, replayed on the public API (one line per
/// value, the `Ext5` limbs in hex), to compare against the EVM verifier's registers.
fn debug_values(params: &OuterLab71Params, root: &OuterLab71Commitment, st: &DovetailStatement, proof: &DovetailProof) -> String {
    let ext = |name: &str, x: Ext5| format!("{name} {}\n", x.0.iter().map(|l| format!("{:x}", l.value())).collect::<Vec<_>>().join(" "));
    let mut out = String::new();
    let mut tr = KeccakChannel::new(PROTOCOL);
    tr.absorb_bytes(b"dovetail/root", &root.to_wire_bytes());
    tr.absorb_bytes(b"dovetail/v_h", &st.v_h.to_le_bytes());
    tr.absorb_bytes(b"dovetail/balance", &st.balance.to_le_bytes());
    let cf: Vec<Fp> = proof.c_prime.iter().map(|&v| Fp::new(v)).collect();
    tr.absorb_field(b"dovetail/lift", &cf);
    let xi: Ext5 = tr.challenge();
    let rho: Ext5 = tr.challenge();
    let v = lift_eval(&proof.c_prime, xi) + rho * Ext5::from(Fp::new(st.balance));
    out += &ext("xi", xi);
    out += &ext("rho", rho);
    out += &ext("v", v);
    let form = DovetailForm::new(st.layout, &st.r_h, xi, rho);
    tr.absorb_bytes(b"outerlab71/params", &params.transcript_descriptor());
    tr.absorb_bytes(b"outerlab71/kind", &[ColumnKind::Bit.tag()]);
    tr.absorb_bytes(b"outerlab71/root", &root.to_wire_bytes());
    tr.absorb_bytes(b"outerlab71/linear-form/v2", &[]);
    form.absorb(&mut tr);
    tr.absorb_field(b"outerlab71/v_claim", &[v]);
    let wt = proof.opening.weight.unwrap();
    tr.absorb_words(b"outerlab71/weight", &[wt as u64, (wt >> 64) as u64]);
    out += &format!("state {}\n", hex(&tr.state()));
    let fbp = FastBoolParams::for_num_vars(params.shape.num_vars).unwrap();
    let proj = proof.opening.fastbool_proj.as_ref().unwrap();
    let (cores, lambda) = verifier_absorb_and_sample(fbp, proj, &mut tr).unwrap();
    let lamy = proj.dot_lambda(&lambda);
    out += &ext("lambda0", lambda[0]);
    out += &ext("lamy", lamy);
    let c_sq: Ext5 = tr.challenge();
    let c_eval: Ext5 = tr.challenge();
    let c_zero: Ext5 = tr.challenge();
    out += &ext("c_sq", c_sq);
    out += &ext("c_eval", c_eval);
    out += &ext("c_zero", c_zero);
    let init = c_sq.mul_base(Fp::from_u128(wt)) + c_eval * v + lamy;
    let (fin, z) = verify_opening_sumcheck(&mut tr, init, &proof.opening.sumcheck_msgs);
    out += &ext("z0", z[0]);
    out += &ext("final_claim", fin);
    out += &ext("weight_at", form.weight_at(&z));
    out += &ext("aux", cores.eval_weight_at(&lambda, &z));
    out += &ext("sc_final", proof.opening.sumcheck_final);
    out
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn main() {
    let mut args = std::env::args().skip(1);
    let out = PathBuf::from(args.next().expect("output directory"));
    std::fs::create_dir_all(&out).unwrap();
    let mut lean_path = None;
    let mut debug = false;
    let mut scales = Vec::new();
    while let Some(a) = args.next() {
        if a == "--debug" {
            debug = true;
        } else if a == "--lean" {
            lean_path = Some(PathBuf::from(args.next().expect("--lean <path>")));
        } else {
            scales.push(a.parse::<usize>().expect("log_n"));
        }
    }
    if scales.is_empty() {
        scales = vec![16, 18, 20, 22];
    }

    let mut cases_tsv = String::from("log_n\tcase\tverdict\tfront\tbytes\tzero_bytes\n");
    let mut tail_tsv = String::from(
        "log_n\tm_rows\tn_col\tkappa_0\tkappa_1\tkappa_v\trounds\tmatrix_ring_terms\tjl_coeffs\tjl_entries\tjl_tiles\tfastbool_entries\n",
    );
    let mut profiles = String::new();
    for &log_n in &scales {
        let layout = layout_for(log_n);
        let params = OuterLab71Params::setup_norm1_for_tier(log_n, SecurityTier::Everyday80, [0x44; 32]).unwrap();
        let s = params.shape;
        let mut rng = SplitMix64::new(log_n as u64);
        let mut bits = vec![0u64; s.num_rings()];
        for w in bits[..(1usize << layout.hash_vars()) / 64].iter_mut() {
            *w = rng.next_u64();
        }
        let values: Vec<u64> = (0..layout.num_words).map(|_| rng.next_u64() % (layout.word_max + 1)).collect();
        place_words(&layout, &mut bits, &values);
        let r_h: Vec<Gf128> =
            (0..layout.hash_vars()).map(|_| Gf128(((rng.next_u64() as u128) << 64) | rng.next_u64() as u128)).collect();
        let st = DovetailStatement { layout, v_h: hash_claim(&layout, &r_h, &bits), r_h, balance: word_balance(&layout, &bits) };
        let state = commit_bits_packed(&params, &bits, [0x45; 32]);
        let root = state.root.to_wire_bytes();
        let proof = prove(&params, &state, &bits, &st, &mut KeccakChannel::new(PROTOCOL)).unwrap();
        let run = |st: &DovetailStatement, pf: &DovetailProof| {
            match verify(&params, &state.root, st, pf, &mut KeccakChannel::new(PROTOCOL)) {
                Ok(()) => "ok".to_string(),
                Err(e) => format!("{e:?}"),
            }
        };
        assert_eq!(run(&st, &proof), "ok");
        if debug {
            std::fs::write(out.join(format!("dovetail_n{log_n}_debug.txt")), debug_values(&params, &state.root, &st, &proof)).unwrap();
        }

        // The cases: (name, statement, proof, whether the EVM verifier's checks decide it).
        let mut cases: Vec<(&str, DovetailStatement, DovetailProof, bool)> = vec![("ok", st.clone(), proof.clone(), true)];
        let mut c = proof.clone();
        c.c_prime[190] += 2;
        cases.push(("lift_plus2", st.clone(), c, true));
        let mut c = proof.clone();
        c.c_prime[3] += P;
        cases.push(("lift_plus_p", st.clone(), c, true));
        let mut c = proof.clone();
        c.c_prime[40] ^= 1;
        let mut st_forged = st.clone();
        st_forged.v_h = st_forged.v_h.add(Gf128(1 << 40));
        cases.push(("lift_flip_parity_forged", st_forged, c, true));
        let mut st_v = st.clone();
        st_v.v_h = st_v.v_h.add(Gf128(1 << 40));
        cases.push(("v_h_flip", st_v, proof.clone(), true));
        let mut st_b = st.clone();
        st_b.balance += 1;
        cases.push(("balance_plus1", st_b, proof.clone(), true));
        let mut c = proof.clone();
        c.opening.weight = c.opening.weight.map(|w| w + 1);
        cases.push(("weight_plus1", st.clone(), c, true));
        let mut c = proof.clone();
        c.opening.fastbool_proj.as_mut().unwrap().y[7] += 1;
        cases.push(("fastbool_y", st.clone(), c, true));
        let mut c = proof.clone();
        if let OpeningSumcheckMsgs::Deg2(ref mut rounds) = c.opening.sumcheck_msgs {
            rounds[3][1] += Ext5::ONE;
        }
        cases.push(("sumcheck_msg", st.clone(), c, true));
        let mut c = proof.clone();
        c.opening.sumcheck_final += Ext5::ONE;
        cases.push(("sumcheck_final", st.clone(), c, true));
        let mut c = proof.clone();
        c.opening.row_evals[0] += Ext5::ONE;
        cases.push(("row_eval", st.clone(), c, true));
        // The row-evaluation commitment is read only by the `OuterLab71` tail.
        let mut c = proof.clone();
        c.opening.u_v[0].0[5] += Fp::ONE;
        cases.push(("tail_u_v", st.clone(), c, false));

        for (name, st_c, pf, front) in &cases {
            let verdict = run(st_c, pf);
            let mut data = statement_bytes(&root, &st_c.r_h, st_c.v_h, st_c.balance);
            data.extend_from_slice(&pf.to_bytes());
            let zeros = data.iter().filter(|&&b| b == 0).count();
            std::fs::write(out.join(format!("dovetail_n{log_n}_{name}.bin")), &data).unwrap();
            writeln!(cases_tsv, "{log_n}\t{name}\t{verdict}\t{}\t{}\t{zeros}", *front as u8, data.len()).unwrap();
        }

        // Work of the `OuterLab71` tail (`verifier.rs` step 4 and `setup.rs`'s matrix projections).
        let (plan, _) = params.lab_for(ColumnKind::Bit);
        let kind = ColumnKind::Bit;
        let matrix_terms = s.kappa_1 * kind.limb_count() * s.n_col
            + s.kappa_0 * s.len_root_witness()
            + s.kappa_v * s.len_gv()
            + plan.rounds.iter().map(|r| r.rank_a * r.bw + r.rank_o * (r.len_t_digits() + r.len_h_digits())).sum::<usize>();
        let reps = plan.tier.jl_reps();
        let jl_coeffs: usize = plan.rounds.iter().map(|r| r.arity * r.bw * 70).sum();
        let jl_tiles: usize = plan.rounds.iter().map(|r| (r.arity * r.bw * 70).div_ceil(136) * 64 * reps).sum();
        let fb = FastBoolParams::for_num_vars(log_n).unwrap();
        let w = [43usize, 43, 43, 43, 40];
        let fb_entries: usize = 4 * (43 * (1 << fb.exps[0]) + (1..5).map(|l| w[l] * w[l - 1] * (1 << fb.exps[l])).sum::<usize>());
        writeln!(
            tail_tsv,
            "{log_n}\t{}\t{}\t{}\t{}\t{}\t{}\t{matrix_terms}\t{jl_coeffs}\t{}\t{jl_tiles}\t{fb_entries}",
            s.m_rows,
            s.n_col,
            s.kappa_0,
            s.kappa_1,
            s.kappa_v,
            plan.rounds.len(),
            jl_coeffs * 256 * reps
        )
        .unwrap();

        let open_len = proof.opening.to_bytes().len();
        writeln!(
            profiles,
            "  {{ numVars := {log_n}, chunks := {:?}, wordMax := {}, numWords := {}, kappa0 := {}, mRows := {}, lCol := {},\n    \
             kappaV := {}, fbExps := {:?}, fbCap := {}, openBytes := {open_len},\n    descriptor := 0x{} }},",
            layout.chunks,
            layout.word_max,
            layout.num_words,
            s.kappa_0,
            s.m_rows,
            s.l_col,
            s.kappa_v,
            fb.exps,
            fb.cap_sq,
            hex(&params.transcript_descriptor())
        )
        .unwrap();
        eprintln!("log_n {log_n}: {} B of calldata data, opening {open_len} B", statement_bytes(&root, &st.r_h, st.v_h, st.balance).len() + proof.to_bytes().len());
    }
    std::fs::write(out.join("dovetail_cases.tsv"), &cases_tsv).unwrap();
    std::fs::write(out.join("dovetail_tail_work.tsv"), &tail_tsv).unwrap();
    print!("{cases_tsv}\n{tail_tsv}");

    if let Some(path) = lean_path {
        // Known answers: `GF(2^128)` products, the channel's start, and `KECCAK256` core columns.
        let mut rng = SplitMix64::new(0xd0e7);
        let mut gf = String::new();
        for i in 0..6 {
            let a = Gf128(((rng.next_u64() as u128) << 64) | rng.next_u64() as u128);
            let b = if i == 0 { Gf128(1 << 127) } else { Gf128(((rng.next_u64() as u128) << 64) | rng.next_u64() as u128) };
            let a = if i == 0 { Gf128(2) } else { a };
            write!(gf, "{}(0x{:x}, 0x{:x}, 0x{:x})", if i == 0 { "" } else { ", " }, a.0, b.0, a.mul(b).0).unwrap();
        }
        let seed: [u8; 32] = core::array::from_fn(|i| (7 * i + 3) as u8);
        let mut cols = String::new();
        for (i, (chain, layer, k)) in [(0, 0, 0), (1, 0, 5), (3, 4, 100), (2, 3, 343)].into_iter().enumerate() {
            write!(cols, "{}({chain}, {layer}, {k}, 0x{:x})", if i == 0 { "" } else { ", " }, keccak_column(&seed, chain, layer, k)).unwrap();
        }
        let mut ch = KeccakChannel::new(PROTOCOL);
        let h0 = ch.state();
        let w0 = ch.draw_word();
        let lean = format!(
            "-- SPDX-License-Identifier: AGPL-3.0-or-later\n\
             /-! Generated by `cargo run --profile test -p dsig-lattice-pcs --example evm_dovetail_fixtures -- <dir> --lean <this file>`.\n\
             The shapes `Dreggference.Evm.OuterLabDovetailVerifier` is emitted for (the `bench_dovetail` layouts on\n\
             `OuterLab71Params::setup_norm1_for_tier(log_n, SecurityTier::Everyday80, [0x44; 32])`) and known answers of the Rust side. -/\n\n\
             namespace Dreggference.Evm.OuterLabDovetail.Kat\n\n\
             /-- One deployed shape: the Dovetail layout, the `OuterLab71` shape fields the verifier reads, the\n\
             `FastBool` schedule, the opening's wire length, and `params.transcript_descriptor()` as a number. -/\n\
             structure Profile where\n  numVars : Nat\n  chunks : List Nat\n  wordMax : Nat\n  numWords : Nat\n  kappa0 : Nat\n  \
             mRows : Nat\n  lCol : Nat\n  kappaV : Nat\n  fbExps : List Nat\n  fbCap : Nat\n  openBytes : Nat\n  descriptor : Nat\n\n\
             def profiles : List Profile := [\n{}]\n\n\
             /-- `Gf128::mul` products `(a, b, a b)`. -/\ndef gf128Products : List (Nat × Nat × Nat) := [{gf}]\n\n\
             /-- `KeccakChannel::new(\"dsig-lattice-pcs/dovetail\")`: its state, then its first drawn word. -/\n\
             def chanH0 : Nat := 0x{}\ndef chanWord0 : Nat := 0x{w0:x}\n\n\
             /-- `keccak_column(seed, chain, layer, k)` for `seed[i] = 7 i + 3`. -/\n\
             def columns : List (Nat × Nat × Nat × Nat) := [{cols}]\n\n\
             end Dreggference.Evm.OuterLabDovetail.Kat\n",
            profiles.trim_end_matches(",\n").to_string() + "\n",
            hex(&h0)
        );
        std::fs::write(path, lean).unwrap();
    }
}
