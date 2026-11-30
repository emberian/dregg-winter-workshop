//! Differential KAT between `verify_deferring` and the Lean model of it
//! (`Dsig.Piop.PiopVerifier`, run through the Fiat-Shamir channel of `Dsig.Piop.PiopFs`): honest
//! proofs, proofs of unsatisfying witnesses, and proofs with one field element changed,
//! truncated or extended, on LogUp (`kripke_box`, `detvpa_json`) and LinMem (`umem_rw`)
//! descriptors, without and with deferred public columns. Each case records the descriptor
//! bytes, the public columns that are not deferred, the deferred list, the proof bytes and the
//! Rust verdict (rejection reason, or every evaluation claim). `Dsig/Piop/PiopKatData.lean` holds
//! the cases, and `Dsig/Piop/PiopKat.lean` checks that the Lean verdict is the same on every
//! one. This test fails if that file is not what the Rust side produces now; with
//! `DSIG_WRITE_PIOP_KAT=1` it rewrites it.

mod common;

use common::*;
use dsig_field::Transcript;
use dsig_piop::ir::ColumnKind;
use dsig_piop::{IdealOracle, PiopDescriptor, Proof, VerifyError, Witness, WitnessError, prove_deferring, verify_deferring};
use std::fmt::Write as _;

const OUT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/Dsig/Piop/PiopKatData.lean");

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn verdict(desc: &PiopDescriptor, r: Result<dsig_piop::Claims, VerifyError>) -> String {
    let tname = |ti: &str| ti.to_string();
    match r {
        Ok(c) => {
            let mut s = String::from("ok");
            for e in &c.evals {
                let v: Vec<u8> = e.value.to_bytes().to_vec();
                write!(s, ";{}.{}={}", e.table, e.column, hex(&v)).unwrap();
            }
            s
        }
        Err(VerifyError::Zerocheck { table }) => format!("zerocheck:{}", tname(&table)),
        Err(VerifyError::GkrLayer { table, layer }) => format!("gkrlayer:{table}:{layer}"),
        Err(VerifyError::GkrLeaf { table }) => format!("gkrleaf:{table}"),
        Err(VerifyError::ZeroDenominator { bus }) => format!("zeroden:{bus}"),
        Err(VerifyError::Unbalanced { buses }) => format!("unbalanced:{}", buses.join(",")),
        Err(VerifyError::EvalSumcheck { table }) => format!("evalsumcheck:{table}"),
        Err(VerifyError::EvalCheck) => "evalcheck".into(),
        Err(VerifyError::Truncated) => "parse:truncated".into(),
        Err(VerifyError::NonCanonical) => "parse:noncanonical".into(),
        Err(VerifyError::TrailingBytes) => "parse:trailing".into(),
        Err(VerifyError::CommitmentTooLarge) => "parse:commitment".into(),
        Err(VerifyError::PublicInputs(WitnessError::Deferred)) => "deferred".into(),
        Err(VerifyError::PublicInputs(e)) => {
            let _ = desc;
            format!("public:{e:?}")
        }
    }
}

/// The public columns that are not deferred, as `ti.ci=v,v,…;…`.
fn publics(w: &Witness, deferred: &[(usize, usize)]) -> String {
    let desc = w.descriptor();
    let p = w.public_inputs();
    let mut parts = Vec::new();
    for (ti, t) in desc.tables().iter().enumerate() {
        for (ci, c) in t.columns().iter().enumerate() {
            if c.kind() == ColumnKind::Public && !deferred.contains(&(ti, ci)) {
                let vals: Vec<String> = p.get(t.name(), c.name()).unwrap().iter().map(|v| v.value().to_string()).collect();
                parts.push(format!("{ti}.{ci}={}", vals.join(",")));
            }
        }
    }
    if parts.is_empty() { "-".into() } else { parts.join(";") }
}

/// The offset of the first prover field element (after the commitment blobs).
fn first_element(desc: &PiopDescriptor, bytes: &[u8]) -> usize {
    let committed = desc.tables().iter().filter(|t| t.columns().iter().any(|c| c.kind() == ColumnKind::Committed)).count();
    let mut at = 0;
    for _ in 0..committed {
        let len = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
        at += 4 + len;
    }
    at
}

fn deferred_str(deferred: &[(usize, usize)]) -> String {
    if deferred.is_empty() {
        return "-".into();
    }
    deferred.iter().map(|(ti, ci)| format!("{ti}.{ci}")).collect::<Vec<_>>().join(",")
}

fn cases(name: &str, cbor: &[u8], w: &Witness, deferred: &[(usize, usize)], tamper: bool, out: &mut String) {
    let desc = w.descriptor();
    let mut oracle = IdealOracle::new();
    let (proof, _) = prove_deferring(w, deferred, &mut oracle, &mut Transcript::new(PROTOCOL)).expect("witness complete");
    let bytes = proof.into_bytes();
    let pubs = publics(w, deferred);
    let dfr = deferred_str(deferred);
    let mut emit = |label: String, b: Vec<u8>| {
        let r = verify_deferring(&w.public_inputs(), deferred, &Proof::from_bytes(b.clone()), &mut Transcript::new(PROTOCOL));
        writeln!(out, "case {label} {} {} {pubs} {dfr} {} {}", hex(PROTOCOL), hex(cbor), hex(&b), verdict(desc, r)).unwrap();
    };
    emit(format!("{name}/proof"), bytes.clone());
    if !tamper {
        return;
    }
    let start = first_element(desc, &bytes);
    let elems = (bytes.len() - start) / 40;
    // Ten elements spread over the stream, each with its low bit flipped (still canonical
    // unless the value was p - 1).
    for j in 0..10 {
        let e = j * elems / 10 + (j % 3);
        let mut b = bytes.clone();
        b[start + 40 * e.min(elems - 1)] ^= 1;
        emit(format!("{name}/flip{e}"), b);
    }
    let mut b = bytes.clone();
    b[5] ^= 1;
    emit(format!("{name}/commit"), b);
    emit(format!("{name}/short"), bytes[..bytes.len() - 1].to_vec());
    emit(format!("{name}/long"), [bytes.clone(), vec![0]].concat());
}

/// A proof made with the deferred list `proved` checked against another list `deferred`
/// (`verify_deferring` rejects a list that is not strictly increasing or names a column that is
/// not public; a valid list other than the prover's binds another statement).
fn other_deferred(name: &str, cbor: &[u8], w: &Witness, proved: &[(usize, usize)], deferred: &[(usize, usize)], out: &mut String) {
    let desc = w.descriptor();
    let mut oracle = IdealOracle::new();
    let (proof, _) = prove_deferring(w, proved, &mut oracle, &mut Transcript::new(PROTOCOL)).expect("witness complete");
    let b = proof.into_bytes();
    let r = verify_deferring(&w.public_inputs(), deferred, &Proof::from_bytes(b.clone()), &mut Transcript::new(PROTOCOL));
    writeln!(out, "case {name} {} {} {} {} {} {}", hex(PROTOCOL), hex(cbor), publics(w, &[]), deferred_str(deferred), hex(&b), verdict(desc, r)).unwrap();
}

fn kat() -> String {
    let mut out = String::new();
    let box_desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    cases("box", KRIPKE_BOX_CBOR, &box_witness(&box_desc, &BOX_EDGES, &[0, 4, 9]), &[], true, &mut out);
    cases("box_bad_claim", KRIPKE_BOX_CBOR, &box_witness(&box_desc, &BOX_EDGES, &[3]), &[], false, &mut out);
    // Every gate holds; only the out_deg pin (box_degree) or the relation pull (edge_in_rel) fails.
    let omitted: Vec<(u64, u64)> = BOX_EDGES.iter().copied().filter(|e| *e != (3, 5)).collect();
    cases("box_omitted_edge", KRIPKE_BOX_CBOR, &box_witness(&box_desc, &omitted, &[3]), &[], false, &mut out);
    let substituted: Vec<(u64, u64)> = BOX_EDGES.iter().map(|e| if *e == (3, 5) { (3, 6) } else { *e }).collect();
    cases("box_substituted_edge", KRIPKE_BOX_CBOR, &box_witness(&box_desc, &substituted, &[3]), &[], false, &mut out);
    // Deferred public columns: their values are sent and come back as claims.
    let box_w = box_witness(&box_desc, &BOX_EDGES, &[0, 4, 9]);
    cases("box_deferred", KRIPKE_BOX_CBOR, &box_w, &[(0, 1), (0, 4)], true, &mut out);
    other_deferred("box_deferred_order", KRIPKE_BOX_CBOR, &box_w, &[], &[(0, 4), (0, 1)], &mut out);
    other_deferred("box_deferred_committed", KRIPKE_BOX_CBOR, &box_w, &[], &[(0, 0)], &mut out);
    other_deferred("box_deferred_other", KRIPKE_BOX_CBOR, &box_w, &[(0, 1), (0, 4)], &[(0, 4)], &mut out);
    let vpa_desc = load(DETVPA_CBOR, DETVPA_PIN);
    cases("vpa", DETVPA_CBOR, &detvpa_witness(&vpa_desc, r#"{"a":"secret"}"#, 6..12), &[], true, &mut out);
    // LinMem: a causal execution, a clock swap (a gate fails), and a final value the memory
    // trace does not produce (the memory bus is unbalanced).
    let umem = load(UMEM_CBOR, UMEM_PIN);
    cases("umem", UMEM_CBOR, &umem_witness(&umem, 1, 0, 0, 2, 1, 0, 2, 5), &[], true, &mut out);
    cases("umem_time_travel", UMEM_CBOR, &umem_witness(&umem, 2, 1, 5, 1, 0, 0, 2, 5), &[], false, &mut out);
    cases("umem_bad_final", UMEM_CBOR, &umem_witness(&umem, 1, 0, 0, 2, 1, 0, 2, 6), &[], false, &mut out);
    out
}

fn lean_file(kat: &str) -> String {
    let mut s = String::from(
        "/-\n# `Dsig.Piop.PiopKatData` — differential KAT cases for the PIOP verifier\n\nWritten by \
         `crates/dsig-piop/tests/piop_verifier_kat.rs` (`DSIG_WRITE_PIOP_KAT=1`); do not edit. One \
         case per line: name, protocol label, descriptor dCBOR, public columns, proof bytes, the Rust \
         verdict.\n-/\nnamespace Dsig.Piop.PiopKat\n\ndef katLines : List String := [\n",
    );
    let lines: Vec<String> = kat.lines().map(|l| format!("  \"{l}\"")).collect();
    s.push_str(&lines.join(",\n"));
    s.push_str("\n]\n\nend Dsig.Piop.PiopKat\n");
    s
}

#[test]
fn lean_kat_file_is_current() {
    let want = lean_file(&kat());
    if std::env::var("DSIG_WRITE_PIOP_KAT").is_ok() {
        std::fs::write(OUT, &want).unwrap();
        return;
    }
    let have = std::fs::read_to_string(OUT).expect("PiopKatData.lean exists (DSIG_WRITE_PIOP_KAT=1 writes it)");
    assert!(have == want, "PiopKatData.lean is stale: rerun with DSIG_WRITE_PIOP_KAT=1 and rerun the Lean check");
}
