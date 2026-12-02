//! The zero-knowledge spine end to end on a boolean circuit with its copies: honest proofs
//! verify, and a wrong wire, a wrong public input and a tampered batch are each rejected.

use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_spine::circuit::{CircuitTable, CircuitZkCo, Wire};
use dsig_spine::wiring::{Wiring, WiringZk};
use dsig_spine::zk::{ZkCoProver, ZkSpineError, ZkSpineProver, ZkSpineVerifier};
use dsig_spine::Layout;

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
    assert_eq!(layout.bit_vars() + 1, 18, "the smallest hiding table");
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
    Mu,
    /// The opening handed to `finish` carries another proof's mask commitment: masks committed
    /// after the challenges.
    Commitments,
    /// The mask bank's opening comes from another proof of the same statement.
    MaskOpening,
    /// The circuit runs twice on the same segment.
    TwiceOnOneSegment,
}

fn prove_once(s: &Setup, data: &[u64], public: &[bool], seed: u8) -> dsig_spine::zk::ZkOpening {
    let co = CircuitZkCo::new(&s.layout, "prog", &s.table).unwrap();
    let w = wiring(s, &co, public);
    let wz = WiringZk(&w);
    let shapes = vec![co.mask_degrees(&s.layout), wz.mask_degrees(&s.layout)];
    let mut rng = XofRng::from_seed([seed; 32]);
    let mut t = BinTranscript::new(b"zk-spine-test");
    let mut p = ZkSpineProver::commit(s.layout.clone(), data, &shapes, b"stmt", &mut rng, &mut t).unwrap();
    p.run(&co, &mut rng, &mut t).unwrap();
    p.run(&wz, &mut rng, &mut t).unwrap();
    p.open(&mut t).unwrap()
}

fn run(s: &Setup, data: Vec<u64>, public: &[bool], tamper_mu: bool) -> Result<usize, String> {
    run_t(s, data, public, if tamper_mu { Tamper::Mu } else { Tamper::None })
}

fn run_t(s: &Setup, data: Vec<u64>, public: &[bool], tamper: Tamper) -> Result<usize, String> {
    let tamper_mu = tamper == Tamper::Mu;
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
    let mut p = ZkSpineProver::commit(s.layout.clone(), &data, &shapes, b"stmt", &mut rng, &mut t).unwrap();
    let cp = p.run(&co, &mut rng, &mut t).map_err(|e| format!("prove circuit: {e:?}"))?;
    let cp2 = match twice {
        true => Some(p.run(&co, &mut rng, &mut t).map_err(|e| format!("prove circuit again: {e:?}"))?),
        false => None,
    };
    let wp = p.run(&wz, &mut rng, &mut t).map_err(|e| format!("prove wiring: {e:?}"))?;
    let mut opening = p.open(&mut t).map_err(|e| format!("open: {e:?}"))?;
    if tamper_mu {
        opening.mu += BinExt::ONE;
    }
    let size = cp.byte_len() + wp.byte_len() + opening.byte_len();
    let setup_opening = opening.clone();
    match tamper {
        Tamper::Commitments => opening.masks = prove_once(s, &data, public, 21).masks,
        Tamper::MaskOpening => opening.mask_opening = prove_once(s, &data, public, 22).mask_opening,
        _ => {}
    }
    let mut t = BinTranscript::new(b"zk-spine-test");
    let mut v = ZkSpineVerifier::new(s.layout.clone(), &shapes, &setup_opening, b"stmt", &mut t).unwrap();
    v.run(&co, &cp, &mut t).map_err(|e| format!("circuit: {e:?}"))?;
    if let Some(cp2) = &cp2 {
        v.run(&co, cp2, &mut t).map_err(|e| format!("circuit again: {e:?}"))?;
    }
    v.run(&wz, &wp, &mut t).map_err(|e| format!("wiring: {e:?}"))?;
    v.finish(&opening, &mut t).map_err(|e| format!("finish: {e:?}"))?;
    Ok(size)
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
    let start = std::time::Instant::now();
    let size = run(&s, data.clone(), &s.inputs, false).unwrap();
    println!("zk spine, 9000 gates: {size} bytes, prove+verify {:?}", start.elapsed());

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

    // The batched value at the opening point is changed after the fact.
    let err = run(&s, data, &s.inputs, true).unwrap_err();
    assert!(err.starts_with("finish: Batch"), "{err}");

    let _ = ZkSpineError::<()>::Blinding;
}

/// The verifier keeps the commitments it bound before the challenges: an opening that carries
/// others is refused before anything is checked against them.
#[test]
fn regression_commitments_swapped_after_the_challenges() {
    let s = setup();
    let err = run_t(&s, honest(&s), &s.inputs, Tamper::Commitments).unwrap_err();
    assert_eq!(err, "finish: Commitment");
}

/// Another proof's mask opening is rejected. This does not isolate the bank's binding: the donor's
/// opening was made under other challenges, so it can fail at its sumcheck before the bank's
/// Merkle paths are checked. Binding of the bank is the commitment check of
/// `regression_commitments_swapped_after_the_challenges` plus `zk_pcs`'s own tests.
#[test]
fn regression_mask_opening_of_another_proof() {
    let s = setup();
    let err = run_t(&s, honest(&s), &s.inputs, Tamper::MaskOpening).unwrap_err();
    assert!(err.starts_with("finish: Pcs"), "{err}");
}

/// A second run of the circuit on the same segment evaluates each column's blinding rows at a
/// second point. The spine accepts it when the two points' `eq` vectors have joint rank 640 on
/// the column's blinding rows (`check_regions`; refused below that rank by its unit test
/// `two_claims_on_one_region_need_joint_rank`), and the two runs then verify.
#[test]
fn a_second_run_on_one_segment_verifies_with_joint_rank() {
    let s = setup();
    run_t(&s, honest(&s), &s.inputs, Tamper::TwiceOnOneSegment).unwrap();
}
