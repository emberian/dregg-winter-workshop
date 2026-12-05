//! End-to-end HVZK verification, mutation rejection, and two-witness distribution-independence
//! tests for `dsig_piop::zk` (`Libra` sumcheck masking + column blinding + `dsig-whir`).

mod common;

use common::*;
use dsig_field::fp::P;
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_piop::zk::{prove_zk_grouped, psi_group_size, verify_zk_closed_grouped};
use dsig_piop::{IdealOracle, prove, prove_zk, verify_zk_closed};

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

#[test]
fn zk_piop_accepts_honest_and_rejects_bad_witness() {
    let desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let w = box_witness(&desc, &BOX_EDGES, &[0, 4, 9]);
    let mut rng = XofRng::from_seed([11; 32]);
    let (proof, keccak) = prove_zk(&w, &mut rng, &mut Transcript::new(PROTOCOL)).unwrap();
    assert!(keccak.is_empty());
    let _ = verify_zk_closed(&w.public_inputs(), &proof, &mut Transcript::new(PROTOCOL)).unwrap();

    // Also test a `Before` + `LinMem` + `LogUp` descriptor (`detvpa_json`) with redacted characters!
    let vpa_desc = load(DETVPA_CBOR, DETVPA_PIN);
    let vpa_w = detvpa_witness(&vpa_desc, r#"{"a":"secret"}"#, 6..12);
    let (vpa_proof, _) = prove_zk(&vpa_w, &mut rng, &mut Transcript::new(PROTOCOL)).unwrap();
    let _ = verify_zk_closed(&vpa_w.public_inputs(), &vpa_proof, &mut Transcript::new(PROTOCOL)).unwrap();
    // A proof whose WHIR openings do not have the form the descriptor fixes is refused: the
    // `LogUp` descriptor uses staggered single-tree `Pair` opening, so dropping `psi_commit` is a
    // shape error.
    assert!(matches!(vpa_proof.whir, dsig_piop::zk::WhirOpenings::Pair(_)), "LogUp uses staggered single-tree Pair");
    let mut no_psi = vpa_proof.clone();
    no_psi.psi_commit = None;
    assert!(matches!(
        verify_zk_closed(&vpa_w.public_inputs(), &no_psi, &mut Transcript::new(PROTOCOL)),
        Err(dsig_piop::ZkVerifyError::Shape)
    ));

    // Unsatisfying witness (claiming `box` holds at world 3 where successor 5 has `p = 0`) fails!
    let bad_w = box_witness(&desc, &BOX_EDGES, &[3]);
    let (bad_proof, _) = prove_zk(&bad_w, &mut rng, &mut Transcript::new(PROTOCOL)).unwrap();
    assert!(verify_zk_closed(&bad_w.public_inputs(), &bad_proof, &mut Transcript::new(PROTOCOL)).is_err());
}

#[test]
fn distinct_witnesses_for_same_public_statement_produce_indistinguishable_uniform_round_polys() {
    // Same public statement on `detvpa_json`: positions 6..12 are redacted (`red = 1`), so two
    // distinct secret redacted JSON payloads (`"secret"` vs `"987654"`) share IDENTICAL `PublicInputs`!
    let desc = load(DETVPA_CBOR, DETVPA_PIN);
    let w_a = detvpa_witness(&desc, r#"{"a":"secret"}"#, 6..12);
    let w_b = detvpa_witness(&desc, r#"{"a":"987654"}"#, 6..12);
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
        verify_zk_closed(&w_a.public_inputs(), &pa, &mut Transcript::new(PROTOCOL)).unwrap();
        verify_zk_closed(&w_b.public_inputs(), &pb, &mut Transcript::new(PROTOCOL)).unwrap();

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
/// are lifted in the channel sumcheck), with `k` bus terms per committed inverse (`None`: the
/// public entry points' `psi_group_size`). A prover change that keeps these digests changes
/// nothing a proof carries; one that changes them must say why and re-pin. Re-pinned when every
/// committed table and the Libra masks moved into one batched commitment and opening, and
/// (`detvpa_json` only: the box descriptor has one table size, so its `psi` layout did not move)
/// when each `psi` limb column became a block at its own table's size, when every committed
/// column became its own block of the batch, when the public entry points moved to
/// `psi_group_size` bus terms per committed inverse, and when `dsig-whir` moved to 400-bit (`50 B`)
/// Merkle trees with 16-bit PoW grinding, leaf syndrome compression, and staggered single-tree pairs.
/// The current pins include the wider blinding faces on short tables and the smaller projection's
/// coefficient cap in unequal WHIR merges.
fn seeded_digests(k: Option<usize>) -> [String; 2] {
    let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
    let digest = |w: &dsig_piop::Witness<'_>, seed: u8| {
        let proof = match k {
            Some(k) => {
                let (proof, _) = prove_zk_grouped(w, k, &mut XofRng::from_seed([seed; 32]), &mut Transcript::new(PROTOCOL)).unwrap();
                verify_zk_closed_grouped(&w.public_inputs(), &proof, k, &mut Transcript::new(PROTOCOL)).expect("honest proof verifies");
                proof
            }
            None => {
                let (proof, _) = prove_zk(w, &mut XofRng::from_seed([seed; 32]), &mut Transcript::new(PROTOCOL)).unwrap();
                verify_zk_closed(&w.public_inputs(), &proof, &mut Transcript::new(PROTOCOL)).expect("honest proof verifies");
                proof
            }
        };
        hex(&dsig_field::keccak::keccak256(&proof.to_bytes()))
    };
    let desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let vpa = load(DETVPA_CBOR, DETVPA_PIN);
    let got = [
        digest(&box_witness(&desc, &BOX_EDGES, &[0, 4, 9]), 11),
        digest(&detvpa_witness(&vpa, r#"{"a":"secret"}"#, 6..12), 12),
    ];
    println!("seeded proof digests at k = {k:?} (psi_group_size: box {}, detvpa {}): {got:?}", psi_group_size(&desc), psi_group_size(&vpa));
    got
}

#[test]
fn seeded_proof_bytes_are_pinned() {
    for (cbor, pin) in [(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN), (DETVPA_CBOR, DETVPA_PIN)] {
        assert_eq!(psi_group_size(&load(cbor, pin)), 4);
    }
    assert_eq!(
        seeded_digests(None),
        [
            "aec4cb30333a6d399cd4c4ce44e12f5fae840590d69c45576fbd6d9c26d27c9d",
            "5a8f7bd8cdb3d7b4f600c07af7d47480e927a47bee26ffa2715b572ea4c7808c",
        ]
    );
}

/// One bus term per `psi` is the protocol before groups: the same bytes as it pinned.
#[test]
fn group_of_one_reproduces_the_per_term_proof_bytes() {
    assert_eq!(
        seeded_digests(Some(1)),
        [
            "9299734e128255160dbe184cd441a6b40ecebed98beb945c60563c1bfe33a5d6",
            "a9ba203d4017b07ead3f602d45754834801501ee596d8a1fc6d02ae2ad2a9863",
        ]
    );
}

#[path = "../../dsig-field/test-support/rank.rs"]
mod linear_algebra;

fn check_opening_rank(rows: usize, points: &[Vec<Ext5>]) {
    let matrix: Vec<Vec<Fp>> = points.iter().flat_map(|pt| {
        let weights = dsig_field::poly::eq_table(pt);
        (0..5).map(move |l| weights.iter().map(|w| w.0[l]).collect::<Vec<_>>())
    }).collect();
    // The blinding columns alone span the entire output. Thus *every* change
    // to the original rows can be cancelled, even when all openings are joined.
    let blind_rank = linear_algebra::rank(matrix.clone(), rows);
    assert_eq!(blind_rank, 5 * points.len());
    assert_eq!(linear_algebra::rank(matrix, 0), blind_rank);
}

#[test]
fn joint_openings_hide_every_original_cell_in_pinned_descriptors() {
    use dsig_piop::zk::blinded_column_vars;
    let mut rng = XofRng::from_seed([74; 32]);
    let descriptors: &[(&[u8], &str, &str)] = &[
        (include_bytes!("../../dsig-realcrypto/descriptors/p256_ecdsa_a_linked.dsig.cbor"),
         "91bc87e8b1a536ed7539f1501791c0136db2eb30355ef821b916a6f0684a37a8", "key"),
        (include_bytes!("../../dsig-certs/descriptors/nfa_absence_akia.dsig.cbor"),
         "4c96e225acbe0b416d53b2f46426a7731a638a13f300c50ad213febe99441c89", "bnd"),
        (include_bytes!("../../dsig-agg/descriptors/guardrail_turn.dsig.cbor"),
         "2944558460a846d7b442315884a6f4a48f8ffd52fc865756f608ed316e0e8d26", "turn"),
    ];
    let mut check = |n| {
        let points: Vec<_> = (0..3).map(|_| (0..blinded_column_vars(n)).map(|_| rng.ext5()).collect()).collect();
        check_opening_rank(1 << n, &points);
    };
    for &(bytes, pin, small) in descriptors {
        let desc = load(bytes, pin);
        assert_eq!(desc.table(small).unwrap().1.log_rows(), 1);
        for table in desc.tables() {
            check(table.log_rows());
        }
    }
    // Also exercise four-row columns independently of the current descriptor inventory.
    check(2);
}

#[test]
fn joint_rank_of_replayed_column_and_inverse_openings() {
    use std::collections::BTreeMap;
    let desc = load(DETVPA_CBOR, DETVPA_PIN);
    let w = detvpa_witness(&desc, r#"{"a":"secret"}"#, 6..12);
    let (proof, _) = prove_zk(&w, &mut XofRng::from_seed([62; 32]), &mut Transcript::new(PROTOCOL)).unwrap();
    let claims = dsig_piop::zk::verify_zk_unopened(&w.public_inputs(), &proof, &mut Transcript::new(PROTOCOL)).unwrap();
    let mut columns = BTreeMap::new();
    for c in claims.columns {
        columns.entry((c.table, c.column)).or_insert_with(Vec::new).push(c.point);
    }
    let mut inverses = BTreeMap::new();
    for c in claims.psi {
        inverses.entry((c.group, c.limb)).or_insert_with(Vec::new).push(c.point);
    }
    assert!(columns.values().any(|p| p.len() >= 2));
    assert!(inverses.values().any(|p| p.len() == 2));
    for ((table, _), mut points) in columns {
        // An eval check and a bus may repeat the same channel point.
        points.dedup();
        check_opening_rank(desc.tables()[table].rows(), &points);
    }
    for points in inverses.values() {
        // Discard the entire first quarter, which contains every original row.
        check_opening_rank(1 << (points[0].len() - 2), points);
    }
}
