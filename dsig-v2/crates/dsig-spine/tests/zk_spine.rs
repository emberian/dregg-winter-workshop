//! The zero-knowledge spine end to end on a boolean circuit with its copies: honest proofs
//! verify under both `Everyday80` (default) and `Standard128` (`QROM-128`), and a wrong wire,
//! wrong public input, tampered `mu_blind`, swapped commitment, swapped trace opening, non-zero
//! trace `U_k`, bad PoW nonce, flipped Merkle leaf/sibling, and profile downgrade are each rejected.

use dsig_binfield::{BinExt, BinTranscript, BinZkProfile, GF2_64};
use dsig_field::rng::XofRng;
use dsig_spine::Layout;
use dsig_spine::circuit::{CircuitTable, CircuitZkCo, Wire};
use dsig_spine::wiring::{Wiring, WiringZk};
use dsig_spine::zk::{ZkCoProver, ZkSpineError, ZkSpineProver, ZkSpineVerifier};

fn random_table(inputs: usize, n: usize, seed: u8) -> String {
    let mut rng = XofRng::from_seed([seed; 32]);
    let patterns = ["0 0 0 1", "0 1 1 0", "0 1 1 1", "1 1 0 0"];
    let mut s = format!("gates {n} inputs {inputs} outputs 8\n");
    for r in 0..n {
        if r < inputs {
            s.push_str("0 0 0 0 0 0 0\n");
        } else {
            let p = patterns[(rng.next_u64() % patterns.len() as u64) as usize];
            let (a, b) = (rng.next_u64() as usize % r, rng.next_u64() as usize % r);
            s.push_str(&format!("1 {p} {a} {b}\n"));
        }
    }
    s
}

struct Setup {
    table: CircuitTable,
    layout: Layout,
    inputs: Vec<bool>,
}

fn setup() -> Setup {
    let table = CircuitTable::parse(&random_table(64, 9000, 3)).unwrap();
    let layout = Layout::new(&[("prog", CircuitZkCo::segment_vars(&table))]).unwrap();
    assert_eq!(layout.bit_vars() + 1, 18);
    let mut rng = XofRng::from_seed([4; 32]);
    let inputs = (0..64).map(|_| rng.next_u64() & 1 == 1).collect();
    Setup { table, layout, inputs }
}

fn wiring(s: &Setup, co: &CircuitZkCo<'_>, public: &[bool]) -> Wiring {
    let mut w = Wiring::default();
    co.copies(&s.layout, &mut w);
    for (r, &b) in public.iter().enumerate() {
        w.fix(co.position(&s.layout, Wire::O, r), b);
    }
    w
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Tamper {
    None,
    MuBlind,
    /// The opening handed to `finish` carries another proof's commitment (committed after challenges).
    Commitments,
    /// The unified trace opening comes from another proof of the same statement.
    TraceOpening,
    /// Non-zero trace element injected into `U_k`.
    NonZeroTraceU,
    /// Corrupted PoW grinding nonce.
    BadPow,
    /// Flipped word in opened Merkle leaf.
    FlippedLeaf,
    /// Flipped byte in Merkle sibling.
    FlippedSibling,
    /// The circuit runs twice on the same segment.
    TwiceOnOneSegment,
}

fn prove_once(s: &Setup, data: &[u64], public: &[bool], profile: BinZkProfile, seed: u8) -> dsig_spine::zk::ZkOpening {
    let co = CircuitZkCo::new(&s.layout, "prog", &s.table).unwrap();
    let w = wiring(s, &co, public);
    let wz = WiringZk(&w);
    let shapes = vec![co.mask_degrees(&s.layout), wz.mask_degrees(&s.layout)];
    let mut rng = XofRng::from_seed([seed; 32]);
    let mut t = BinTranscript::new(b"zk-spine-test");
    let mut p = ZkSpineProver::commit_with_profile(s.layout.clone(), data, &shapes, b"stmt", profile, &mut rng, &mut t).unwrap();
    p.run(&co, &mut rng, &mut t).unwrap();
    p.run(&wz, &mut rng, &mut t).unwrap();
    p.open(&mut t).unwrap()
}

fn run(s: &Setup, data: Vec<u64>, public: &[bool], tamper_mu: bool) -> Result<(usize, usize), String> {
    run_t(s, data, public, BinZkProfile::Everyday80, if tamper_mu { Tamper::MuBlind } else { Tamper::None })
}

fn run_t(
    s: &Setup,
    data: Vec<u64>,
    public: &[bool],
    profile: BinZkProfile,
    tamper: Tamper,
) -> Result<(usize, usize), String> {
    let co = CircuitZkCo::new(&s.layout, "prog", &s.table).unwrap();
    let w = wiring(s, &co, public);
    let wz = WiringZk(&w);
    let twice = tamper == Tamper::TwiceOnOneSegment;
    let mut shapes = vec![co.mask_degrees(&s.layout)];
    if twice {
        shapes.push(co.mask_degrees(&s.layout));
    }
    shapes.push(wz.mask_degrees(&s.layout));
    let mut rng = XofRng::from_seed([9; 32]);
    let mut t = BinTranscript::new(b"zk-spine-test");
    let mut p = if profile == BinZkProfile::Everyday80 {
        ZkSpineProver::commit(s.layout.clone(), &data, &shapes, b"stmt", &mut rng, &mut t).unwrap()
    } else {
        ZkSpineProver::commit_with_profile(s.layout.clone(), &data, &shapes, b"stmt", profile, &mut rng, &mut t).unwrap()
    };
    let cp = p.run(&co, &mut rng, &mut t).map_err(|e| format!("prove circuit: {e:?}"))?;
    let cp2 = match twice {
        true => Some(p.run(&co, &mut rng, &mut t).map_err(|e| format!("prove circuit again: {e:?}"))?),
        false => None,
    };
    let wp = p.run(&wz, &mut rng, &mut t).map_err(|e| format!("prove wiring: {e:?}"))?;
    let mut opening = p.open(&mut t).map_err(|e| format!("open: {e:?}"))?;

    // Check canonical wire roundtrip on the honest opening.
    let opening_bytes = opening.to_bytes();
    assert_eq!(opening_bytes.len(), opening.byte_len());
    assert_eq!(dsig_spine::zk::ZkOpening::from_bytes(&opening_bytes), Some(opening.clone()));
    assert_eq!(opening.profile(), profile);

    let opening_size = opening.byte_len();
    let total_size = cp.byte_len() + wp.byte_len() + opening_size;
    let setup_opening = opening.clone();
    match tamper {
        Tamper::None | Tamper::TwiceOnOneSegment => {}
        Tamper::MuBlind => opening.mu_blind += BinExt::ONE,
        Tamper::Commitments => opening.commitment = prove_once(s, &data, public, profile, 21).commitment,
        Tamper::TraceOpening => opening.trace = prove_once(s, &data, public, profile, 22).trace,
        Tamper::NonZeroTraceU => opening.trace.u_trace[5] ^= dsig_binfield::gf64::trace_one_elem(),
        Tamper::BadPow => opening.trace.ligero.pow_nonce ^= 1,
        Tamper::FlippedLeaf => opening.trace.ligero.opened_cols[0] ^= GF2_64::ONE,
        Tamper::FlippedSibling => opening.trace.ligero.siblings[0] ^= 1,
    }
    let mut t = BinTranscript::new(b"zk-spine-test");
    let mut v = if profile == BinZkProfile::Everyday80 {
        ZkSpineVerifier::new(s.layout.clone(), &shapes, &setup_opening, b"stmt", &mut t).unwrap()
    } else {
        ZkSpineVerifier::new_with_profile(s.layout.clone(), &shapes, &setup_opening, b"stmt", profile, &mut t).unwrap()
    };
    v.run(&co, &cp, &mut t).map_err(|e| format!("circuit: {e:?}"))?;
    if let Some(cp2) = &cp2 {
        v.run(&co, cp2, &mut t).map_err(|e| format!("circuit again: {e:?}"))?;
    }
    v.run(&wz, &wp, &mut t).map_err(|e| format!("wiring: {e:?}"))?;
    v.finish(&opening, &mut t).map_err(|e| format!("finish: {e:?}"))?;
    Ok((total_size, opening_size))
}

fn honest(s: &Setup) -> Vec<u64> {
    let co = CircuitZkCo::new(&s.layout, "prog", &s.table).unwrap();
    let o = s.table.eval(&s.inputs);
    let mut data = vec![0u64; s.layout.words()];
    co.fill(&s.layout, &o, &mut data, &mut XofRng::from_seed([5; 32]));
    data
}

#[test]
fn honest_proofs_verify_and_tampering_is_rejected() {
    let s = setup();
    let data = honest(&s);

    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        let start = std::time::Instant::now();
        let (total, opening) = run_t(&s, data.clone(), &s.inputs, profile, Tamper::None).unwrap();
        println!(
            "zk spine ({profile:?}), 9000 gates: total={total} B (opening={opening} B), prove+verify {:?}",
            start.elapsed()
        );
    }

    // A wrong output wire that nothing reads: every copy holds, its gate row does not.
    let co = CircuitZkCo::new(&s.layout, "prog", &s.table).unwrap();
    let read: std::collections::HashSet<u32> = s.table.rows().iter().flat_map(|g| [g.opx, g.opy]).collect();
    let lonely = (64..s.table.rows().len()).rev().find(|&r| !read.contains(&(r as u32))).unwrap();
    let mut bad = data.clone();
    let p = co.position(&s.layout, Wire::O, lonely);
    bad[p / 64] ^= 1 << (p % 64);
    let err = run(&s, bad, &s.inputs, false).unwrap_err();
    assert!(err.starts_with("circuit: Coprocessor(Final)"), "{err}");

    // The verifier's public inputs differ in one bit.
    let mut public = s.inputs.clone();
    public[7] = !public[7];
    let err = run(&s, data.clone(), &public, false).unwrap_err();
    assert!(err.starts_with("wiring:"), "{err}");

    // The blinded evaluation at the opening point is changed after the fact.
    let err = run(&s, data.clone(), &s.inputs, true).unwrap_err();
    assert!(err.starts_with("finish: Ligero("), "{err}");

    // Non-zero trace `U_k`, bad PoW nonce, flipped Merkle leaf, flipped Merkle sibling rejected.
    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        assert_eq!(
            run_t(&s, data.clone(), &s.inputs, profile, Tamper::NonZeroTraceU).unwrap_err(),
            "finish: Ligero(TraceNonZero)"
        );
        assert_eq!(
            run_t(&s, data.clone(), &s.inputs, profile, Tamper::BadPow).unwrap_err(),
            "finish: Ligero(Pow)"
        );
        assert_eq!(
            run_t(&s, data.clone(), &s.inputs, profile, Tamper::FlippedLeaf).unwrap_err(),
            "finish: Ligero(CodewordConsistency)"
        );
        assert_eq!(
            run_t(&s, data.clone(), &s.inputs, profile, Tamper::FlippedSibling).unwrap_err(),
            "finish: Ligero(Merkle)"
        );
    }

    let _ = ZkSpineError::<()>::Blinding;
}

/// The verifier keeps the commitment it bound before the challenges: an opening that carries
/// another commitment is refused before anything is checked against it.
#[test]
fn regression_commitments_swapped_after_the_challenges() {
    let s = setup();
    let err = run_t(&s, honest(&s), &s.inputs, BinZkProfile::Everyday80, Tamper::Commitments).unwrap_err();
    assert_eq!(err, "finish: Commitment");
}

/// Another proof's trace opening is rejected.
#[test]
fn regression_mask_opening_of_another_proof() {
    let s = setup();
    let err = run_t(&s, honest(&s), &s.inputs, BinZkProfile::Everyday80, Tamper::TraceOpening).unwrap_err();
    assert!(err.starts_with("finish: Ligero("), "{err}");
}

/// A `Standard128` verifier MUST reject an `Everyday80` opening (no profile downgrade), and vice versa.
#[test]
fn profile_downgrade_is_rejected_by_verifier() {
    let s = setup();
    let data = honest(&s);
    let co = CircuitZkCo::new(&s.layout, "prog", &s.table).unwrap();
    let w = wiring(&s, &co, &s.inputs);
    let wz = WiringZk(&w);
    let shapes = vec![co.mask_degrees(&s.layout), wz.mask_degrees(&s.layout)];

    let opening_80 = prove_once(&s, &data, &s.inputs, BinZkProfile::Everyday80, 13);
    let err_down = ZkSpineVerifier::new_with_profile(
        s.layout.clone(),
        &shapes,
        &opening_80,
        b"stmt",
        BinZkProfile::Standard128,
        &mut BinTranscript::new(b"zk-spine-test"),
    )
    .err();
    assert_eq!(err_down, Some(ZkSpineError::ProfileMismatch));

    let opening_128 = prove_once(&s, &data, &s.inputs, BinZkProfile::Standard128, 14);
    let err_up = ZkSpineVerifier::new(
        s.layout.clone(),
        &shapes,
        &opening_128,
        b"stmt",
        &mut BinTranscript::new(b"zk-spine-test"),
    )
    .err();
    assert_eq!(err_up, Some(ZkSpineError::ProfileMismatch));
}

/// A second run of the circuit on the same segment evaluates each column's blinding rows at a
/// second point. The spine accepts it when the two points' `eq` vectors have joint rank 640 on
/// the column's blinding rows (`check_regions`), and the two runs then verify.
#[test]
fn a_second_run_on_one_segment_verifies_with_joint_rank() {
    let s = setup();
    run_t(&s, honest(&s), &s.inputs, BinZkProfile::Everyday80, Tamper::TwiceOnOneSegment).unwrap();
}
