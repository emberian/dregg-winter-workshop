//! Differential KAT between the PIOP half of the hiding-mode verifier (`verify_zk` before its WHIR
//! openings, `zk::verify_zk_unopened`) and the Lean model of it (`Dsig.Piop.PiopZkVerifier`, run
//! through the Fiat-Shamir channel of `Dsig.Piop.PiopZkFs`): honest proofs, proofs of
//! unsatisfying witnesses, proofs with one prover message changed, and proofs with a message of
//! the wrong length, on LogUp (`kripke_box`, `detvpa_json`) and LinMem (`umem_rw`) descriptors, with
//! the number of bus terms per committed inverse the public entry points use (`zk::psi_group_size`)
//! and, on `kripke_box`, with one, two and three; each line records its group size.
//!
//! Each case records the descriptor bytes, the public columns, the proof bytes up to the WHIR
//! openings (the Lean model stops where the commitment scheme starts) and the Rust verdict: the
//! rejection reason, or every claim the PIOP half leaves on the committed columns, the Libra
//! masks and the `psi` limbs, with its point and value. The `case2` lines are two-phase proofs of
//! `phase2_parity` (`zk::verify_zk2_unopened`), with the external bytes and the parity column the
//! verifier is given; its coefficient columns are computed from the challenge on both sides. Every honest proof also passes the whole
//! `verify_zk_closed`, WHIR openings included. `Dsig/Piop/PiopZkKatData.lean` holds the cases and
//! `Dsig/Piop/PiopZkKat.lean` checks the Lean verdict on each. This test fails if that file is not
//! what the Rust side produces now; with `DSIG_WRITE_PIOP_ZK_KAT=1` it rewrites it.

mod common;

use common::*;
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Transcript};
use dsig_piop::ir::ColumnKind;
use dsig_piop::zk::{
    WhirOpenings, ZkClaims, prove_zk_grouped, psi_group_size, verify_zk_closed_grouped, verify_zk_unopened_grouped, verify_zk2_unopened,
};
use dsig_piop::{
    Phase2Public, PiopDescriptor, PublicInputs, Witness, WitnessError, ZkPiopProof, ZkVerifyError, commit_zk, prove_zk, verify_zk2_closed,
};
use std::fmt::Write as _;

const OUT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/Dsig/Piop/PiopZkKatData.lean");

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn hex_exts(xs: &[Ext5]) -> String {
    xs.iter().map(|x| hex(&x.to_bytes())).collect()
}

fn verdict(r: Result<ZkClaims, ZkVerifyError>) -> String {
    match r {
        Ok(c) => {
            let mut s = String::from("ok");
            for e in &c.columns {
                write!(s, ";c{}.{}@{}={}", e.table, e.column, hex_exts(&e.point), hex_exts(&[e.value])).unwrap();
            }
            for e in &c.libra {
                write!(s, ";l{}.{}@{}={}", e.slot, e.ell, hex_exts(&[e.r]), hex_exts(&[e.value])).unwrap();
            }
            for e in &c.psi {
                write!(s, ";p{}.{}@{}={}", e.group, e.limb, hex_exts(&e.point), hex_exts(&[e.value])).unwrap();
            }
            s
        }
        Err(ZkVerifyError::Zerocheck { table }) => format!("zerocheck:{table}"),
        Err(ZkVerifyError::InverseCheck { table }) => format!("inverse:{table}"),
        Err(ZkVerifyError::ChannelBalance) => "channel".into(),
        Err(ZkVerifyError::Shape) => "shape".into(),
        Err(e) => panic!("the KAT has no case that ends in {e:?}"),
    }
}

/// The public columns as `ti.ci=v,v,…;…` (`-` if none).
fn publics(w: &Witness) -> String {
    let desc = w.descriptor();
    let p = w.public_inputs();
    let mut parts = Vec::new();
    for (ti, t) in desc.tables().iter().enumerate() {
        for (ci, c) in t.columns().iter().enumerate() {
            if c.kind() == ColumnKind::Public && !c.second_phase() {
                let vals: Vec<String> = p.get(t.name(), c.name()).unwrap().iter().map(|v| v.value().to_string()).collect();
                parts.push(format!("{ti}.{ci}={}", vals.join(",")));
            }
        }
    }
    if parts.is_empty() { "-".into() } else { parts.join(";") }
}

/// `to_bytes` up to the anchor flag: the commitments and every PIOP message, without the anchor
/// and the WHIR openings; then the second-phase commitment, if any (in `to_bytes` it follows the
/// openings).
fn piop_prefix(p: &ZkPiopProof) -> Vec<u8> {
    if let Some(p2) = &p.phase2 {
        let mut first = p.clone();
        first.phase2 = None;
        let mut out = piop_prefix(&first);
        let c = p2.commit.to_bytes();
        out.extend_from_slice(&(c.len() as u32).to_le_bytes());
        out.extend_from_slice(&c);
        return out;
    }
    let full = p.to_bytes();
    let (a, b) = p.whir_bytes();
    let whir = match &p.whir {
        WhirOpenings::Separate { psi, .. } => 1 + 4 + a + 1 + if psi.is_some() { 4 + b } else { 0 },
        WhirOpenings::Pair(_) | WhirOpenings::Ring71Tail(_) => 1 + 4 + a,
    };
    let tail = 1 + if p.anchor_eval.is_some() { 40 } else { 0 } + whir;
    let prefix = full[..full.len() - tail].to_vec();
    assert_eq!(prefix.len() + tail, full.len());
    assert!(ZkPiopProof::from_bytes(&full).is_ok(), "the full proof parses");
    prefix
}

fn bump(x: &mut Ext5) {
    *x = *x + Ext5::ONE;
}

/// Changes of one prover message (a value, or the length of a list), each on a fresh copy.
fn tampers(p: &ZkPiopProof) -> Vec<(&'static str, ZkPiopProof)> {
    type Edit = fn(&mut ZkPiopProof) -> bool;
    let edits: [(&str, Edit); 14] = [
        ("zc_mask_sum", |p| p.zerochecks.first_mut().map(|z| bump(&mut z.sumcheck.mask_sum)).is_some()),
        ("zc_round_first", |p| p.zerochecks.first_mut().map(|z| bump(&mut z.sumcheck.rounds[0][0])).is_some()),
        ("zc_round_last", |p| {
            p.zerochecks.last_mut().map(|z| bump(z.sumcheck.rounds.last_mut().unwrap().last_mut().unwrap())).is_some()
        }),
        ("zc_mask_eval", |p| p.zerochecks.first_mut().map(|z| bump(&mut z.sumcheck.mask_evals[1])).is_some()),
        ("zc_col_eval", |p| p.zerochecks.first_mut().and_then(|z| z.committed_evals.first_mut()).map(bump).is_some()),
        ("inv_round", |p| p.inv_checks.last_mut().map(|z| bump(&mut z.sumcheck.rounds[1][0])).is_some()),
        ("inv_col_eval", |p| p.inv_checks.first_mut().and_then(|z| z.committed_evals.first_mut()).map(bump).is_some()),
        ("inv_psi_eval", |p| p.inv_checks.first_mut().map(|z| bump(&mut z.psi_evals[2])).is_some()),
        ("ch_mask_sum", |p| p.channel_check.as_mut().map(|c| bump(&mut c.sumcheck.mask_sum)).is_some()),
        ("ch_psi_eval", |p| p.channel_check.as_mut().and_then(|c| c.table_evals.first_mut()).and_then(|t| t.1.get_mut(3)).map(bump).is_some()),
        ("ch_col_eval", |p| {
            p.channel_check.as_mut().and_then(|c| c.table_evals.last_mut().unwrap().0.first_mut()).map(bump).is_some()
        }),
        ("shape_zc_evals", |p| p.zerochecks.first_mut().map(|z| z.committed_evals.pop()).is_some()),
        ("shape_ch_rounds", |p| p.channel_check.as_mut().map(|c| c.sumcheck.rounds.pop()).is_some()),
        ("shape_inv_round", |p| p.inv_checks.first_mut().map(|z| z.sumcheck.rounds[0].push(Ext5::ZERO)).is_some()),
    ];
    edits
        .into_iter()
        .filter_map(|(name, edit)| {
            let mut q = p.clone();
            edit(&mut q).then_some((name, q))
        })
        .collect()
}

/// The tampers run on the second and third descriptors (all of them run on `kripke_box`).
const SOME: &[&str] = &["zc_col_eval", "inv_psi_eval", "ch_psi_eval", "ch_col_eval", "shape_ch_rounds"];

/// The honest case, then the tampers named in `tamper` (`None`: every one), with `k` bus terms per
/// committed inverse (`None`: `psi_group_size`, the public entry points').
fn cases(name: &str, k: Option<usize>, cbor: &[u8], w: &Witness, seed: u8, tamper: Option<&[&str]>, out: &mut String) {
    let auto = psi_group_size(w.descriptor());
    let k = k.unwrap_or(auto);
    let mut rng = XofRng::from_seed([seed; 32]);
    let (proof, _) = prove_zk_grouped(w, k, &mut rng, &mut Transcript::new(PROTOCOL)).expect("witness complete");
    if k == auto {
        // The public entry points are the grouped ones at the default size.
        let (same, _) = prove_zk(w, &mut XofRng::from_seed([seed; 32]), &mut Transcript::new(PROTOCOL)).unwrap();
        assert_eq!(same.to_bytes(), proof.to_bytes());
    }
    let pubs = publics(w);
    let mut emit = |label: String, p: &ZkPiopProof| {
        let r = verify_zk_unopened_grouped(&w.public_inputs(), p, k, &mut Transcript::new(PROTOCOL));
        writeln!(out, "case {label} {k} {} {} {pubs} {} {}", hex(PROTOCOL), hex(cbor), hex(&piop_prefix(p)), verdict(r)).unwrap();
    };
    emit(format!("{name}/proof"), &proof);
    if tamper == Some(&[]) {
        return;
    }
    verify_zk_closed_grouped(&w.public_inputs(), &proof, k, &mut Transcript::new(PROTOCOL)).expect("the honest proof verifies");
    for (t, q) in tampers(&proof) {
        if tamper.is_none_or(|names| names.contains(&t)) {
            emit(format!("{name}/{t}"), &q);
        }
    }
}

fn kat() -> String {
    let mut out = String::new();
    let box_desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let g = None;
    cases("box", g, KRIPKE_BOX_CBOR, &box_witness(&box_desc, &BOX_EDGES, &[0, 4, 9]), 1, None, &mut out);
    // One term per `psi`, groups of two, and of three (a last group shorter than the others).
    for (name, k, seed) in [("box_k1", 1, 1), ("box_k2", 2, 9), ("box_k3", 3, 8)] {
        cases(name, Some(k), KRIPKE_BOX_CBOR, &box_witness(&box_desc, &BOX_EDGES, &[0, 4, 9]), seed, Some(SOME), &mut out);
    }
    cases("box_bad_claim", g, KRIPKE_BOX_CBOR, &box_witness(&box_desc, &BOX_EDGES, &[3]), 2, Some(&[]), &mut out);
    // Every gate holds; only a pull fails, so only the channel check can reject.
    let omitted: Vec<(u64, u64)> = BOX_EDGES.iter().copied().filter(|e| *e != (3, 5)).collect();
    cases("box_omitted_edge", g, KRIPKE_BOX_CBOR, &box_witness(&box_desc, &omitted, &[3]), 3, Some(&[]), &mut out);
    cases("box_omitted_edge_k1", Some(1), KRIPKE_BOX_CBOR, &box_witness(&box_desc, &omitted, &[3]), 3, Some(&[]), &mut out);
    let vpa_desc = load(DETVPA_CBOR, DETVPA_PIN);
    cases("vpa", g, DETVPA_CBOR, &detvpa_witness(&vpa_desc, r#"{"a":"secret"}"#, 6..12), 4, Some(SOME), &mut out);
    let umem = load(UMEM_CBOR, UMEM_PIN);
    cases("umem", g, UMEM_CBOR, &umem_witness(&umem, 1, 0, 0, 2, 1, 0, 2, 5), 5, Some(SOME), &mut out);
    cases("umem_time_travel", g, UMEM_CBOR, &umem_witness(&umem, 2, 1, 5, 1, 0, 0, 2, 5), 6, Some(&[]), &mut out);
    cases("umem_bad_final", g, UMEM_CBOR, &umem_witness(&umem, 1, 0, 0, 2, 1, 0, 2, 6), 7, Some(&[]), &mut out);
    phase2_cases(&mut out);
    eval_cases(&mut out);
    out
}

/// The eval-check fixture `eval_product`: `A(X) V(X) - R(X) = 0`.
const EVAL_PRODUCT_CBOR: &[u8] = include_bytes!("../descriptors/eval_product.dsig.cbor");
const EVAL_PRODUCT_PIN: &str = "32947d222af674bab3a22bbeea8e036881aed4cace0376a1d1e2acf085387482";

fn eval_cases(out: &mut String) {
    let desc = load(EVAL_PRODUCT_CBOR, EVAL_PRODUCT_PIN);
    let make = |r: [u64; 4]| {
        let mut w = Witness::new(&desc);
        set(&mut w, "t", "a", &[2, 3, 0, 0]);
        set(&mut w, "t", "v", &[5, 7, 0, 0]);
        set(&mut w, "t", "r", &r);
        w
    };
    cases("eval_product", None, EVAL_PRODUCT_CBOR, &make([10, 29, 21, 0]), 10, Some(&["ch_col_eval", "shape_ch_rounds"]), out);
    cases("eval_product_bad", None, EVAL_PRODUCT_CBOR, &make([10, 29, 22, 0]), 11, Some(&[]), out);
}

/// The second-phase fixture `phase2_parity` (`Dsig.Ir.phase2ParityDescriptor`).
const PHASE2_CBOR: &[u8] = include_bytes!("../descriptors/phase2_parity.dsig.cbor");
const PHASE2_PIN: &str = "c19202713963161dfa82c17664288829301057ff4d3cb51535a20353aacac03f";
const X0: [u64; 4] = [1, 0, 1, 1];
const X1: [u64; 4] = [1, 1, 0, 1];

/// `a0, a1, b` at challenge `c`, as `PiopZkKat.phase2Pub`: row `j` is bit `j` of limb 0, 1, 2.
fn coeffs(c: Ext5) -> [Vec<u64>; 3] {
    core::array::from_fn(|l| (0..4).map(|j| (c.0[l].value() >> j) & 1).collect())
}

/// A two-phase proof whose prover takes its coefficients from `values` at the challenge, and
/// the parity bits `m` it computed.
fn phase2_proof(desc: &PiopDescriptor, external: &[u8], seed: u8, values: impl Fn(Ext5) -> [Vec<u64>; 3]) -> (ZkPiopProof, Vec<u64>) {
    let mut rng = XofRng::from_seed([seed; 32]);
    let mut t = Transcript::new(PROTOCOL);
    let mut w = Witness::new(desc);
    set(&mut w, "link", "x0", &X0);
    set(&mut w, "link", "x1", &X1);
    let p2 = commit_zk(&w, &mut rng, &mut t).unwrap().draw_phase2(external, &mut t);
    let k = values(p2.challenge());
    let s: Vec<u64> = (0..4).map(|j| k[0][j] * X0[j] + k[1][j] * X1[j] + k[2][j]).collect();
    let q: Vec<u64> = s.iter().map(|v| v / 2).collect();
    let m: Vec<u64> = s.iter().map(|v| v % 2).collect();
    let mult: Vec<u64> = (0..2).map(|v| q.iter().filter(|&&x| x == v).count() as u64).collect();
    for (col, v) in [("a0", &k[0]), ("a1", &k[1]), ("b", &k[2]), ("q", &q), ("m", &m)] {
        set(&mut w, "link", col, v);
    }
    set(&mut w, "bits", "mult", &mult);
    (p2.finish(&w, &mut rng, &mut t).unwrap().0, m)
}

/// The verifier's caller: `a0, a1, b` from the challenge, `m` given.
fn phase2_values<'d>(m: &[u64]) -> impl FnMut(Ext5, &mut Phase2Public<'d>) -> Result<(), WitnessError> + use<'d, '_> {
    move |c, p| {
        let k = coeffs(c);
        for (col, v) in [("a0", &k[0]), ("a1", &k[1]), ("b", &k[2]), ("m", &m.to_vec())] {
            p.set("link", col, fps(v))?;
        }
        Ok(())
    }
}

/// `case2` lines: the honest proof, proofs with one message changed, a proof whose prover used
/// the coefficients of another challenge, and the honest proof checked against other external
/// bytes. Each records the external bytes the verifier is given and the parity column `m`.
fn phase2_cases(out: &mut String) {
    let desc = load(PHASE2_CBOR, PHASE2_PIN);
    let ext: &[u8] = b"binary-half commitment";
    let m_col = desc.table("link").and_then(|(_, t)| t.column("m")).unwrap().0;
    let late = |m: &[u64]| format!("0.{m_col}={}", m.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(","));
    let mut emit = |label: &str, external: &[u8], p: &ZkPiopProof, m: &[u64]| {
        let public = PublicInputs::new(&desc);
        let mut values = phase2_values(m);
        let r = verify_zk2_unopened(&public, p, external, &mut values, &mut Transcript::new(PROTOCOL));
        writeln!(out, "case2 phase2/{label} {} {} {} - {} {} {} {}", psi_group_size(&desc), hex(PROTOCOL), hex(PHASE2_CBOR), hex(external), late(m), hex(&piop_prefix(p)), verdict(r))
            .unwrap();
    };
    let (proof, m) = phase2_proof(&desc, ext, 8, coeffs);
    verify_zk2_closed(&PublicInputs::new(&desc), &proof, ext, phase2_values(&m), &mut Transcript::new(PROTOCOL))
        .expect("the honest two-phase proof verifies");
    emit("proof", ext, &proof, &m);
    for (t, q) in tampers(&proof) {
        if ["zc_col_eval", "zc_round_first", "inv_psi_eval", "ch_col_eval", "shape_zc_evals"].contains(&t) {
            emit(t, ext, &q, &m);
        }
    }
    let (other, m_other) = phase2_proof(&desc, ext, 9, |c| coeffs(c + Ext5::ONE));
    emit("other_challenge_values", ext, &other, &m_other);
    emit("other_external", b"another commitment", &proof, &m);
}

#[test]
fn phase_two_binds_public_values_and_external_commitment() {
    let desc = load(PHASE2_CBOR, PHASE2_PIN);
    let external = b"binary-half commitment";
    let (proof, mut m) = phase2_proof(&desc, external, 8, coeffs);
    let public = PublicInputs::new(&desc);
    let verify = |external: &[u8], m: &[u64]| verify_zk2_closed(&public, &proof, external, phase2_values(m), &mut Transcript::new(PROTOCOL));
    verify(external, &m).unwrap();
    assert!(verify(b"another commitment", &m).is_err());
    m[0] ^= 1;
    assert!(verify(external, &m).is_err());
}

fn lean_file(kat: &str) -> String {
    let mut s = String::from(
        "/-\n# `Dsig.Piop.PiopZkKatData` — differential KAT cases for the hiding-mode PIOP verifier\n\n\
         Written by `crates/dsig-piop/tests/piop_zk_verifier_kat.rs` (`DSIG_WRITE_PIOP_ZK_KAT=1`); do \
         not edit. One case per line: name, protocol label, descriptor dCBOR, public columns, proof \
         bytes up to the WHIR openings, the Rust verdict.\n-/\nnamespace Dsig.Piop.PiopZkKat\n\n\
         def katLines : List String := [\n",
    );
    let lines: Vec<String> = kat.lines().map(|l| format!("  \"{l}\"")).collect();
    s.push_str(&lines.join(",\n"));
    s.push_str("\n]\n\nend Dsig.Piop.PiopZkKat\n");
    s
}

#[test]
fn lean_zk_kat_file_is_current() {
    let want = lean_file(&kat());
    if std::env::var("DSIG_WRITE_PIOP_ZK_KAT").is_ok() {
        std::fs::write(OUT, &want).unwrap();
        return;
    }
    let have = std::fs::read_to_string(OUT).expect("PiopZkKatData.lean exists (DSIG_WRITE_PIOP_ZK_KAT=1 writes it)");
    assert!(have == want, "PiopZkKatData.lean is stale: rerun with DSIG_WRITE_PIOP_ZK_KAT=1 and rerun the Lean check");
}

#[test]
fn eval_product_fixture_has_eval_check() {
    let d: PiopDescriptor = load(EVAL_PRODUCT_CBOR, EVAL_PRODUCT_PIN);
    assert_eq!(d.eval_checks().len(), 1);
}
