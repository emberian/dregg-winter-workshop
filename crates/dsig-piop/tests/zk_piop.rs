//! End-to-end HVZK verification, mutation rejection, and two-witness distribution-independence
//! tests for `dsig_piop::zk` (`Libra` sumcheck masking + column blinding + `dsig-whir`).

mod common;

use common::*;
use dsig_field::fp::P;
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_piop::{IdealOracle, prove, prove_zk, verify_zk};

const BINS: usize = 16;

fn bin(v: Fp) -> usize {
    (v.value() as u128 * BINS as u128 / P as u128) as usize
}

fn chi_square_uniform(h: &[u64; BINS]) -> f64 {
    let total: u64 = h.iter().sum();
    let e = total as f64 / BINS as f64;
    h.iter().map(|&o| (o as f64 - e).powi(2) / e).sum()
}

fn chi_square_two_sample(a: &[u64; BINS], b: &[u64; BINS]) -> f64 {
    let (na, nb) = (a.iter().sum::<u64>() as f64, b.iter().sum::<u64>() as f64);
    a.iter()
        .zip(b)
        .filter(|(x, y)| **x + **y > 0)
        .map(|(&x, &y)| {
            let (x, y) = (x as f64, y as f64);
            let d = x * (nb / na).sqrt() - y * (na / nb).sqrt();
            d * d / (x + y)
        })
        .sum()
}

fn absorb_exts_into_hist(xs: &[Ext5], h: &mut [u64; BINS]) {
    for e in xs {
        for limb in e.0 {
            h[bin(limb)] += 1;
        }
    }
}

fn char_code(c: char) -> u64 {
    match c {
        '{' => 1,
        '}' => 2,
        '[' => 3,
        ']' => 4,
        '"' => 5,
        '\\' => 6,
        ',' => 8,
        ':' => 9,
        c if c.is_ascii_digit() => 10,
        c if c.is_ascii_alphabetic() => 7,
        c => panic!("no code for {c:?}"),
    }
}

fn vpa_doc_witness<'d>(desc: &'d dsig_piop::PiopDescriptor, text: &str, redacted: core::ops::Range<usize>) -> dsig_piop::Witness<'d> {
    let delta: Vec<Vec<u64>> =
        ["st", "ch", "red", "nxt", "call", "ret", "ssym"].iter().map(|c| fixed(desc, "delta", c)).collect();
    let find = |st: u64, ch: u64, red: u64| (0..64).find(|&k| delta[0][k] == st && delta[1][k] == ch && delta[2][k] == red).unwrap();
    let mut ch: Vec<u64> = text.chars().map(char_code).collect();
    ch.resize(32, 0);
    let red: Vec<u64> = (0..32).map(|i| redacted.contains(&i) as u64).collect();
    let mut cols = vec![vec![0u64; 32]; 6];
    let (mut mate, mut m_delta, mut m_range) = (vec![0u64; 32], vec![0u64; 64], vec![0u64; 32]);
    let (mut st, mut depth, mut stack) = (0u64, 0u64, Vec::new());
    for i in 0..32 {
        let k = find(st, ch[i], red[i]);
        m_delta[k] += 1;
        let (nxt, call, ret, ssym) = (delta[3][k], delta[4][k], delta[5][k], delta[6][k]);
        for (c, v) in [st, depth, nxt, call, ret, ssym].into_iter().enumerate() {
            cols[c][i] = v;
        }
        if call == 1 {
            stack.push(i as u64);
        }
        if ret == 1 {
            mate[i] = stack.pop().unwrap();
            m_range[i - mate[i] as usize - 1] += 1;
        }
        depth = depth + call - ret;
        st = nxt;
    }
    let mut w = dsig_piop::Witness::new(desc);
    set(&mut w, "tok", "ch", &ch);
    set(&mut w, "tok", "red", &red);
    set(&mut w, "tok", "pub_ch", &(0..32).map(|i| if red[i] == 1 { 0 } else { ch[i] }).collect::<Vec<_>>());
    for (name, col) in ["st", "depth", "nxt", "call", "ret", "ssym"].iter().zip(&cols) {
        set(&mut w, "tok", name, col);
    }
    set(&mut w, "tok", "mate", &mate);
    set(&mut w, "delta", "m", &m_delta);
    set(&mut w, "range", "m", &m_range);
    w
}

#[test]
fn zk_piop_accepts_honest_and_rejects_bad_witness() {
    let desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let w = box_witness(&desc, &BOX_EDGES, &[0, 4, 9]);
    let mut rng = XofRng::from_seed([11; 32]);
    let (proof, keccak) = prove_zk(&w, &mut rng, &mut Transcript::new(PROTOCOL)).unwrap();
    assert!(keccak.is_empty());
    let _ = verify_zk(&w.public_inputs(), &proof, &mut Transcript::new(PROTOCOL)).unwrap();

    // Also test a `Before` + `LinMem` + `LogUp` descriptor (`detvpa_json`) with redacted characters!
    let vpa_desc = load(DETVPA_CBOR, DETVPA_PIN);
    let vpa_w = vpa_doc_witness(&vpa_desc, r#"{"a":"secret"}"#, 6..12);
    let (vpa_proof, _) = prove_zk(&vpa_w, &mut rng, &mut Transcript::new(PROTOCOL)).unwrap();
    let _ = verify_zk(&vpa_w.public_inputs(), &vpa_proof, &mut Transcript::new(PROTOCOL)).unwrap();

    // Unsatisfying witness (claiming `box` holds at world 3 where successor 5 has `p = 0`) fails!
    let bad_w = box_witness(&desc, &BOX_EDGES, &[3]);
    let (bad_proof, _) = prove_zk(&bad_w, &mut rng, &mut Transcript::new(PROTOCOL)).unwrap();
    assert!(verify_zk(&bad_w.public_inputs(), &bad_proof, &mut Transcript::new(PROTOCOL)).is_err());
}

#[test]
fn distinct_witnesses_for_same_public_statement_produce_indistinguishable_uniform_round_polys() {
    // Same public statement on `detvpa_json`: positions 6..12 are redacted (`red = 1`), so two
    // distinct secret redacted JSON payloads (`"secret"` vs `"987654"`) share IDENTICAL `PublicInputs`!
    let desc = load(DETVPA_CBOR, DETVPA_PIN);
    let w_a = vpa_doc_witness(&desc, r#"{"a":"secret"}"#, 6..12);
    let w_b = vpa_doc_witness(&desc, r#"{"a":"987654"}"#, 6..12);
    assert_eq!(w_a.get("tok", "pub_ch"), w_b.get("tok", "pub_ch"));

    // Negative control first: unmasked `prove` is deterministic and immediately distinguishes `w_a` vs `w_b`.
    let mut oa = IdealOracle::new();
    let mut ob = IdealOracle::new();
    let (pa1, _) = prove(&w_a, &mut oa, &mut Transcript::new(PROTOCOL)).unwrap();
    let (pa2, _) = prove(&w_a, &mut IdealOracle::new(), &mut Transcript::new(PROTOCOL)).unwrap();
    let (pb1, _) = prove(&w_b, &mut ob, &mut Transcript::new(PROTOCOL)).unwrap();
    assert_eq!(pa1.as_bytes(), pa2.as_bytes(), "unmasked PIOP is deterministic and leaks witness");
    assert_ne!(pa1.as_bytes(), pb1.as_bytes(), "unmasked PIOP separates w_a and w_b");

    // Positive HVZK test: across fresh RNG seeds, EVERY sumcheck round message, mask sum, and
    // committed evaluation in `prove_zk(w_a)` and `prove_zk(w_b)` is uniform on `F_p` and
    // two-sample chi-square indistinguishable!
    let (mut sc_a, mut sc_b) = ([0u64; BINS], [0u64; BINS]);
    let (mut ev_a, mut ev_b) = ([0u64; BINS], [0u64; BINS]);
    for run in 0..8u8 {
        let mut rng_a = XofRng::from_seed([0xA0, run, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]);
        let mut rng_b = XofRng::from_seed([0xB0, run, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]);
        let (pa, _) = prove_zk(&w_a, &mut rng_a, &mut Transcript::new(PROTOCOL)).unwrap();
        let (pb, _) = prove_zk(&w_b, &mut rng_b, &mut Transcript::new(PROTOCOL)).unwrap();
        verify_zk(&w_a.public_inputs(), &pa, &mut Transcript::new(PROTOCOL)).unwrap();
        verify_zk(&w_b.public_inputs(), &pb, &mut Transcript::new(PROTOCOL)).unwrap();

        for (p, sc_h, ev_h) in [(&pa, &mut sc_a, &mut ev_a), (&pb, &mut sc_b, &mut ev_b)] {
            for z in &p.zerochecks {
                absorb_exts_into_hist(&[z.sumcheck.mask_sum], sc_h);
                for r in &z.sumcheck.rounds {
                    absorb_exts_into_hist(r, sc_h);
                }
                absorb_exts_into_hist(&z.committed_evals, ev_h);
            }
            for ic in &p.inv_checks {
                absorb_exts_into_hist(&[ic.sumcheck.mask_sum], sc_h);
                for r in &ic.sumcheck.rounds {
                    absorb_exts_into_hist(r, sc_h);
                }
                absorb_exts_into_hist(&ic.committed_evals, ev_h);
                absorb_exts_into_hist(&ic.psi_evals, ev_h);
            }
            if let Some(cc) = &p.channel_check {
                absorb_exts_into_hist(&[cc.sumcheck.mask_sum], sc_h);
                for r in &cc.sumcheck.rounds {
                    absorb_exts_into_hist(r, sc_h);
                }
                for (ce, pe) in &cc.table_evals {
                    absorb_exts_into_hist(ce, ev_h);
                    absorb_exts_into_hist(pe, ev_h);
                }
            }
        }
    }

    for (label, h) in [("sumcheck A", &sc_a), ("sumcheck B", &sc_b), ("evals A", &ev_a), ("evals B", &ev_b)] {
        let x2 = chi_square_uniform(h);
        assert!(x2 < 60.0, "{label} not uniform: chi^2 = {x2:.2}, hist={h:?}");
    }
    assert!(chi_square_two_sample(&sc_a, &sc_b) < 60.0, "sumcheck distributions differ");
    assert!(chi_square_two_sample(&ev_a, &ev_b) < 60.0, "column/helper eval distributions differ");
}

/// The proof bytes under a seeded rng, pinned by their Keccak-256: the box descriptor (one table
/// size) and `detvpa_json` (32- and 64-row tables on LogUp buses, so its smaller tables' bus terms
/// are lifted in the channel sumcheck). A prover change that keeps these digests changes nothing a
/// proof carries; one that changes them must say why and re-pin. Last re-pinned when every
/// committed table and the Libra masks moved into one batched commitment and opening.
#[test]
fn seeded_proof_bytes_are_pinned() {
    let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
    let digest = |w: &dsig_piop::Witness<'_>, seed: u8| {
        let (proof, _) = prove_zk(w, &mut XofRng::from_seed([seed; 32]), &mut Transcript::new(PROTOCOL)).unwrap();
        verify_zk(&w.public_inputs(), &proof, &mut Transcript::new(PROTOCOL)).expect("honest proof verifies");
        hex(&dsig_field::keccak::keccak256(&proof.to_bytes()))
    };
    let desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let vpa = load(DETVPA_CBOR, DETVPA_PIN);
    let got = [
        digest(&box_witness(&desc, &BOX_EDGES, &[0, 4, 9]), 11),
        digest(&vpa_doc_witness(&vpa, r#"{"a":"secret"}"#, 6..12), 12),
    ];
    println!("seeded proof digests: {got:?}");
    assert_eq!(
        got,
        [
            "867813a7d90aaa3043ae64cd68815869eede84dc208b4f37464d3e26e72e466b",
            "511d44757f74080ea6668fe2adf1fd09f197ee131c84f0bfb1cc5a7f8fe9a90a",
        ]
    );
}
