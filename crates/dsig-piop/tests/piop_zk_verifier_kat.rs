//! Differential KAT between the PIOP half of the hiding-mode verifier (`verify_zk` before its WHIR
//! openings, `zk::verify_zk_unopened`) and the Lean model of it (`Dsig.Piop.PiopZkVerifier`, run
//! through the Fiat-Shamir channel of `Dsig.Piop.PiopZkFs`): honest proofs, proofs of
//! unsatisfying witnesses, proofs with one prover message changed, and proofs with a message of
//! the wrong length, on LogUp (`kripke_box`, `detvpa_json`) and LinMem (`umem_rw`) descriptors.
//!
//! Each case records the descriptor bytes, the public columns, the proof bytes up to the WHIR
//! openings (the Lean model stops where the commitment scheme starts) and the Rust verdict: the
//! rejection reason, or every claim the PIOP half leaves on the committed columns, the Libra
//! masks and the `psi` limbs, with its point and value. Every honest proof also passes the whole
//! `verify_zk_closed`, WHIR openings included. `Dsig/Piop/PiopZkKatData.lean` holds the cases and
//! `Dsig/Piop/PiopZkKat.lean` checks the Lean verdict on each. This test fails if that file is not
//! what the Rust side produces now; with `DSIG_WRITE_PIOP_ZK_KAT=1` it rewrites it.

mod common;

use common::*;
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Transcript};
use dsig_piop::ir::ColumnKind;
use dsig_piop::zk::{WhirOpenings, ZkClaims, verify_zk_unopened};
use dsig_piop::{PiopDescriptor, Witness, ZkPiopProof, ZkVerifyError, prove_zk, verify_zk_closed};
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
                write!(s, ";p{}.{}@{}={}", e.term, e.limb, hex_exts(&e.point), hex_exts(&[e.value])).unwrap();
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
            if c.kind() == ColumnKind::Public {
                let vals: Vec<String> = p.get(t.name(), c.name()).unwrap().iter().map(|v| v.value().to_string()).collect();
                parts.push(format!("{ti}.{ci}={}", vals.join(",")));
            }
        }
    }
    if parts.is_empty() { "-".into() } else { parts.join(";") }
}

/// `to_bytes` up to the anchor flag: the commitments and every PIOP message, without the anchor
/// and the WHIR openings.
fn piop_prefix(p: &ZkPiopProof) -> Vec<u8> {
    let full = p.to_bytes();
    let (a, b) = p.whir_bytes();
    let whir = match &p.whir {
        WhirOpenings::Separate { psi, .. } => 1 + 4 + a + 1 + if psi.is_some() { 4 + b } else { 0 },
        WhirOpenings::Pair(_) => 1 + 4 + a,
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
        ("ch_psi_eval", |p| p.channel_check.as_mut().map(|c| bump(&mut c.table_evals[0].1[3])).is_some()),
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

/// The honest case, then the tampers named in `tamper` (`None`: every one).
fn cases(name: &str, cbor: &[u8], w: &Witness, seed: u8, tamper: Option<&[&str]>, out: &mut String) {
    let mut rng = XofRng::from_seed([seed; 32]);
    let (proof, _) = prove_zk(w, &mut rng, &mut Transcript::new(PROTOCOL)).expect("witness complete");
    let pubs = publics(w);
    let mut emit = |label: String, p: &ZkPiopProof| {
        let r = verify_zk_unopened(&w.public_inputs(), p, &mut Transcript::new(PROTOCOL));
        writeln!(out, "case {label} {} {} {pubs} {} {}", hex(PROTOCOL), hex(cbor), hex(&piop_prefix(p)), verdict(r)).unwrap();
    };
    emit(format!("{name}/proof"), &proof);
    if tamper == Some(&[]) {
        return;
    }
    verify_zk_closed(&w.public_inputs(), &proof, &mut Transcript::new(PROTOCOL)).expect("the honest proof verifies");
    for (t, q) in tampers(&proof) {
        if tamper.is_none_or(|names| names.contains(&t)) {
            emit(format!("{name}/{t}"), &q);
        }
    }
}

fn kat() -> String {
    let mut out = String::new();
    let box_desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    cases("box", KRIPKE_BOX_CBOR, &box_witness(&box_desc, &BOX_EDGES, &[0, 4, 9]), 1, None, &mut out);
    cases("box_bad_claim", KRIPKE_BOX_CBOR, &box_witness(&box_desc, &BOX_EDGES, &[3]), 2, Some(&[]), &mut out);
    // Every gate holds; only a pull fails, so only the channel check can reject.
    let omitted: Vec<(u64, u64)> = BOX_EDGES.iter().copied().filter(|e| *e != (3, 5)).collect();
    cases("box_omitted_edge", KRIPKE_BOX_CBOR, &box_witness(&box_desc, &omitted, &[3]), 3, Some(&[]), &mut out);
    let vpa_desc = load(DETVPA_CBOR, DETVPA_PIN);
    cases("vpa", DETVPA_CBOR, &detvpa_witness(&vpa_desc, r#"{"a":"secret"}"#, 6..12), 4, Some(SOME), &mut out);
    let umem = load(UMEM_CBOR, UMEM_PIN);
    cases("umem", UMEM_CBOR, &umem_witness(&umem, 1, 0, 0, 2, 1, 0, 2, 5), 5, Some(SOME), &mut out);
    cases("umem_time_travel", UMEM_CBOR, &umem_witness(&umem, 2, 1, 5, 1, 0, 0, 2, 5), 6, Some(&[]), &mut out);
    cases("umem_bad_final", UMEM_CBOR, &umem_witness(&umem, 1, 0, 0, 2, 1, 0, 2, 6), 7, Some(&[]), &mut out);
    out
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
fn descriptors_have_no_eval_checks() {
    // The Lean model refuses descriptors with eval checks (`ZErr.unmodelled`); the KAT uses none.
    for (cbor, pin) in [(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN), (DETVPA_CBOR, DETVPA_PIN), (UMEM_CBOR, UMEM_PIN)] {
        let d: PiopDescriptor = load(cbor, pin);
        assert!(d.eval_checks().is_empty());
    }
}
