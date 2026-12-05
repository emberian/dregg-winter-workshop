//! Zero knowledge, checked against a distinguisher that knows everything the verifier knows.
//!
//! With `Delta` and the keys `q`, a guess `w'` of the wires gives guessed tags
//! `v' = q + w' Delta`, which are the prover's tags exactly when `w' = w`. The distinguisher
//! recomputes `sum chi_k a1_k` from `v'` and compares it with `A~`. Without the Quicksilver mask
//! (`Masking::NoQsMask`) that sum is `A~` itself, so the distinguisher names the secret inputs;
//! with the mask, `A~` is offset by the uniform `u*` and matches no guess.

use panzk_voleith::field::{Gf, and_bit};
use panzk_voleith::{Instance, Masking, Params, prove_with, verifier_view, verify_with};
use panzk_xorand::{Circuit, Lin};

/// Two secret inputs feeding nonlinear rows, one public input; no claims, so every pin of the
/// secret inputs is a witness of the same statement.
const TEXT: &str = "xorand inputs 4 rows 5 outputs 0
4 | 0 0 | 0 1 | 0 2
5 | 1 | 0 4 | 0 0
6 | 0 4 | 0 5 | 0 3
7 | 1 1 | 0 6 2 | 0
8 | 0 | 0 | 1 7 3";

/// The rows the Quicksilver check batches, in the prover's order (nonlinear rows; no claims).
fn sum_a1(c: &Circuit, w: &[bool], tag: &[Gf], chi: &[Gf]) -> Gf {
    let form = |l: &Lin| (l.eval(w), l.ws.iter().fold(Gf::ZERO, |acc, &i| acc + tag[i as usize]));
    let rows = c.rows().iter().filter(|r| !r.a.ws.is_empty() && !r.b.ws.is_empty());
    rows.zip(chi).fold(Gf::ZERO, |acc, (r, &x)| {
        let ((a, va), (b, vb), (_, vc)) = (form(&r.a), form(&r.b), form(&r.c));
        acc + x * (and_bit(vb, a) + and_bit(va, b) + vc + tag[r.out as usize])
    })
}

/// The pins of `x0 x1 x2` whose wires reproduce `A~` from the verifier's view.
fn distinguish(c: &Circuit, inst: &Instance<'_>, p: &Params, proof: &panzk_voleith::Proof, x3: bool) -> Vec<[bool; 3]> {
    let (key, delta, chi) = verifier_view(inst, p, proof).unwrap();
    let mut hits = Vec::new();
    for g in 0..8u8 {
        let guess = [g & 1 == 1, g & 2 == 2, g & 4 == 4];
        let w = c.eval(&[guess[0], guess[1], guess[2], x3]);
        let tag: Vec<Gf> = key.iter().zip(&w).map(|(&q, &b)| q + and_bit(delta, b)).collect();
        if sum_a1(c, &w, &tag, &chi) == proof.msg3.a_tilde {
            hits.push(guess);
        }
    }
    hits
}

#[test]
fn without_the_mask_the_distinguisher_names_the_secret_and_with_it_names_nothing() {
    let c = Circuit::parse(TEXT).unwrap();
    for p in [Params::faest_128f(), Params::qrom_f()] {
        distinguisher_against(&c, &p);
    }
}

fn distinguisher_against(c: &Circuit, p: &Params) {
    let x3 = true;
    let inst = Instance { circuit: c, fixed: vec![(3, x3)], claims: vec![] };
    for g in 0..8u8 {
        let secret = [g & 1 == 1, g & 2 == 2, g & 4 == 4];
        let w = c.eval(&[secret[0], secret[1], secret[2], x3]);
        let leaky = prove_with(inst.clone(), p, w.clone(), [g; 32], Masking::NoQsMask).unwrap();
        assert_eq!(verify_with(&inst, p, &leaky, Masking::NoQsMask), Ok(()), "the leaky variant is still a working protocol");
        assert_eq!(distinguish(c, &inst, p, &leaky, x3), vec![secret], "the leaky variant gives the secret away");
        let hiding = prove_with(inst.clone(), p, w, [g; 32], Masking::Full).unwrap();
        assert_eq!(verify_with(&inst, p, &hiding, Masking::Full), Ok(()));
        assert_eq!(distinguish(c, &inst, p, &hiding, x3), Vec::<[bool; 3]>::new(), "the mask hides the sum");
    }
}
