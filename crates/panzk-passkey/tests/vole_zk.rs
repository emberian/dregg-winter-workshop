//! Zero knowledge of the passkey's binary half (`panzk_passkey::vole`), against a distinguisher
//! that holds everything the verifier holds.
//!
//! The authenticator's signature counter is secret: any counter above the stored one makes a
//! valid assertion, so the valid vector with counter 43 and with counter 44 are two witnesses of
//! one statement (the signature is P-256's and not in this half). The distinguisher holds `Delta`,
//! every key `q`, the batching coefficients `chi`, and both candidate assertions. For a candidate
//! it computes the honest wires `w'`, the tags `q + w' Delta` they would have, and the
//! Quicksilver sum `sum chi a1` from them; that sum is the prover's `A~` without the mask. Against
//! `Masking::NoQsMask` (a protocol that is sound and complete but sends the sum in the clear) it
//! names the counter the proof was made with; against the real protocol it names neither.

use panzk_passkey::statement::{Assertion, Statement};
use panzk_passkey::vole::VoleSystem;
use panzk_voleith::field::{Gf, and_bit};
use panzk_voleith::{Instance, Masking, Params, Proof, prove_with, verifier_view, verify_with};
use panzk_xorand::Lin;

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex")).collect()
}

fn valid() -> (Statement, Assertion) {
    let all: serde_json::Value = serde_json::from_str(include_str!("../vectors/assertions.json")).expect("json");
    let v = all.as_array().unwrap().iter().find(|v| v["name"] == "valid").expect("the valid vector");
    let (st, a) = (&v["statement"], &v["assertion"]);
    let s = |x: &serde_json::Value| x.as_str().expect("string").to_string();
    let cdj = unhex(&s(&a["client_data_json"]));
    let stmt = Statement {
        base: 1 << 20,
        rp_id: s(&st["rp_id"]).into_bytes(),
        challenge: unhex(&s(&st["challenge"])),
        origin: s(&st["origin"]),
        stored_sign_count: st["stored_sign_count"].as_u64().unwrap() as u32,
        require_uv: st["require_uv"].as_bool().unwrap(),
        key_commitment: unhex(&s(&st["key_commitment"])).try_into().unwrap(),
        cdj_len: cdj.len(),
    };
    let a = Assertion {
        auth_data: unhex(&s(&a["authenticator_data"])),
        client_data_json: cdj,
        cose_key: unhex(&s(&a["credential_public_key"])),
        blind: unhex(&s(&a["blind"])).try_into().unwrap(),
        sig_r: unhex(&s(&a["sig_r"])).try_into().unwrap(),
        sig_s: unhex(&s(&a["sig_s"])).try_into().unwrap(),
    };
    (stmt, a)
}

/// The assertion with signature counter `n` (bytes 33..37 of authData, big-endian).
fn with_counter(a: &Assertion, n: u32) -> Assertion {
    let mut b = a.clone();
    b.auth_data[33..37].copy_from_slice(&n.to_be_bytes());
    b
}

/// `sum chi a1` over the constraints in the prover's order (nonlinear rows, then claims), from
/// the wires `w` and their tags.
fn sum_a1(inst: &Instance<'_>, w: &[bool], tag: &[Gf], chi: &[Gf]) -> Gf {
    let form = |l: &Lin| (l.eval(w), l.ws.iter().fold(Gf::ZERO, |acc, &i| acc + tag[i as usize]));
    let rows = inst.circuit.rows().iter().filter(|r| !r.a.ws.is_empty() && !r.b.ws.is_empty());
    let mut chi = chi.iter();
    let mut acc = Gf::ZERO;
    for r in rows {
        let x = *chi.next().expect("a coefficient per constraint");
        let ((a, va), (b, vb), (_, vc)) = (form(&r.a), form(&r.b), form(&r.c));
        acc += x * (and_bit(vb, a) + and_bit(va, b) + vc + tag[r.out as usize]);
    }
    for (l, _) in &inst.claims {
        acc += *chi.next().expect("a coefficient per constraint") * form(l).1;
    }
    acc
}

/// The candidates whose wires reproduce `A~` from the verifier's view.
fn distinguish(sys: &VoleSystem, stmt: &Statement, inst: &Instance<'_>, p: &Params, proof: &Proof, cands: &[Assertion]) -> Vec<usize> {
    let (key, delta, chi) = verifier_view(inst, p, proof).expect("a verifier's view");
    (0..cands.len())
        .filter(|&i| {
            let w = sys.witness(stmt, &cands[i]).expect("a candidate's wires");
            let tag: Vec<Gf> = key.iter().zip(&w).map(|(&q, &b)| q + and_bit(delta, b)).collect();
            sum_a1(inst, &w, &tag, &chi) == proof.msg3.a_tilde
        })
        .collect()
}

#[test]
fn the_proof_hides_the_signature_counter() {
    let (stmt, a) = valid();
    assert!(stmt.stored_sign_count < 43, "both counters are above the stored one");
    let cands = [with_counter(&a, 43), with_counter(&a, 44)];
    let sys = VoleSystem::new(&stmt).unwrap();
    let (fixed, claims, _) = sys.instance(&stmt);
    let inst = Instance { circuit: sys.circuit(), fixed, claims };
    let p = Params::faest_128f();
    for (i, cand) in cands.iter().enumerate() {
        let w = sys.witness(&stmt, cand).unwrap();
        assert!(sys.holds(&stmt, &w), "counter {} is a witness of the statement", 43 + i);
        let leaky = prove_with(inst.clone(), &p, w.clone(), [i as u8; 32], Masking::NoQsMask).unwrap();
        assert_eq!(verify_with(&inst, &p, &leaky, Masking::NoQsMask), Ok(()), "the leaky variant is a working protocol");
        assert_eq!(distinguish(&sys, &stmt, &inst, &p, &leaky, &cands), vec![i], "without the mask the counter is named");
        let hiding = prove_with(inst.clone(), &p, w, [i as u8; 32], Masking::Full).unwrap();
        assert_eq!(verify_with(&inst, &p, &hiding, Masking::Full), Ok(()));
        assert_eq!(distinguish(&sys, &stmt, &inst, &p, &hiding, &cands), Vec::<usize>::new(), "the mask hides the counter");
    }
}
