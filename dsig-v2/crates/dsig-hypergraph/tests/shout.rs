//! Shout: completeness across dimensions, and rejection of every way to cheat a read.

use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::{Ext5, Fp, Transcript};
use dsig_hypergraph::shout_lookup::{Column, prove_from_indicators, prove_reads, verify_reads};
use dsig_hypergraph::{ShoutError, ShoutParams, ShoutProof};

fn transcript() -> Transcript {
    Transcript::new(b"dsig-hypergraph/shout-test")
}

struct Case {
    p: ShoutParams,
    table: Vec<Fp>,
    addresses: Vec<u32>,
    values: Vec<Fp>,
}

fn case(d: usize, log_b: usize, log_n: usize, seed: u64) -> Case {
    let p = ShoutParams { d, log_b, log_n };
    let mut rng = SplitMix64::new(seed);
    let k = 1usize << p.log_k();
    let table: Vec<Fp> = (0..k).map(|_| rng.fp()).collect();
    let addresses: Vec<u32> = (0..1usize << log_n).map(|_| (rng.next_u64() % k as u64) as u32).collect();
    let values = addresses.iter().map(|a| table[*a as usize]).collect();
    Case { p, table, addresses, values }
}

fn prove_cols(c: &Case, values: &[Fp], cols: &[Column]) -> ShoutProof {
    prove_from_indicators(&c.p, &c.table, values, cols, &mut transcript(), &mut XofRng::from_seed([3; 32])).unwrap()
}

fn check(c: &Case, values: &[Fp], proof: &ShoutProof) -> Result<(), ShoutError> {
    verify_reads(&c.p, &c.table, values, proof, &mut transcript())
}

#[test]
fn complete_across_dimensions() {
    for (d, log_b, log_n) in [(1, 4, 4), (2, 2, 6), (2, 4, 5), (4, 1, 5), (3, 2, 4), (8, 1, 3)] {
        let c = case(d, log_b, log_n, (d * 100 + log_b * 10 + log_n) as u64);
        let proof = prove_reads(&c.p, &c.table, &c.addresses, &mut transcript(), &mut XofRng::from_seed([1; 32])).unwrap();
        assert_eq!(check(&c, &c.values, &proof), Ok(()), "d={d} log_b={log_b} log_n={log_n}");
        assert_eq!(proof.read_evals.len(), d);
        assert_eq!(proof.cycle_rounds[0].len(), d + 1, "cycle phase has degree d + 1");
    }
}

#[test]
fn rejects_a_wrong_value() {
    let c = case(2, 3, 5, 7);
    let proof = prove_reads(&c.p, &c.table, &c.addresses, &mut transcript(), &mut XofRng::from_seed([1; 32])).unwrap();
    for j in [0, 13, 31] {
        let mut bad = c.values.clone();
        bad[j] += Fp::ONE;
        assert!(check(&c, &bad, &proof).is_err());
        // Proving the wrong values with honest indicators fails too.
        let p2 = prove_cols(&c, &bad, &c.p.indicators(&c.addresses));
        assert!(check(&c, &bad, &p2).is_err());
    }
    // Values of other addresses, with the indicators of those other addresses, verify only
    // against those values.
    let mut moved = c.addresses.clone();
    moved[4] ^= 1;
    let vals: Vec<Fp> = moved.iter().map(|a| c.table[*a as usize]).collect();
    let p3 = prove_cols(&c, &vals, &c.p.indicators(&moved));
    assert_eq!(check(&c, &vals, &p3), Ok(()));
    assert!(check(&c, &c.values, &p3).is_err());
}

/// Indicator columns that are not one-hot, each with values that make read checking hold.
#[test]
fn rejects_indicators_that_are_not_one_hot() {
    let c = case(2, 2, 6, 9);
    let b = 1u32 << c.p.log_b;
    let honest = c.p.indicators(&c.addresses);
    let j = 5usize;
    let cell = |k: u32| k + b * j as u32;
    let set = |cols: &[Column], dim: usize, entries: &[(u32, Fp)]| -> Vec<Column> {
        let mut out = cols.to_vec();
        out[dim].retain(|(x, _)| (*x >> c.p.log_b) as usize != j);
        out[dim].extend(entries.iter().copied());
        out[dim].sort_by_key(|x| x.0);
        out
    };
    let chunk0 = c.addresses[j] & (b - 1);
    let other = (chunk0 + 1) % b;
    let hi = (c.addresses[j] >> c.p.log_b) << c.p.log_b;
    let value_with = |cols: &[Column]| -> Vec<Fp> {
        // The value read checking would accept: sum over the (non-one-hot) product.
        let mut vals = c.values.clone();
        let w0: Vec<(u32, Fp)> = cols[0].iter().filter(|(x, _)| (*x >> c.p.log_b) as usize == j).copied().collect();
        vals[j] = w0.iter().map(|(x, v)| *v * c.table[(hi | (x & (b - 1))) as usize]).sum();
        vals
    };
    let attacks: Vec<(&str, Vec<Column>)> = vec![
        ("all-zero column", set(&honest, 0, &[])),
        ("two ones", set(&honest, 0, &[(cell(chunk0), Fp::ONE), (cell(other), Fp::ONE)])),
        ("2 and -1", set(&honest, 0, &[(cell(chunk0), Fp::TWO), (cell(other), -Fp::ONE)])),
        ("one half twice", set(&honest, 0, &[(cell(chunk0), Fp::TWO.inverse()), (cell(other), Fp::TWO.inverse())])),
    ];
    for (name, cols) in attacks {
        let vals = value_with(&cols);
        let proof = prove_cols(&c, &vals, &cols);
        let err = check(&c, &vals, &proof).unwrap_err();
        assert!(matches!(err, ShoutError::Whir(_) | ShoutError::Booleanity), "{name}: {err:?}");
    }
}

#[test]
fn rejects_tampering() {
    let c = case(2, 2, 6, 11);
    let proof = prove_reads(&c.p, &c.table, &c.addresses, &mut transcript(), &mut XofRng::from_seed([1; 32])).unwrap();
    assert_eq!(check(&c, &c.values, &proof), Ok(()));
    let bump = |e: &mut Ext5| *e += Ext5::ONE;
    let mut tampered = Vec::new();
    type Edit<'a> = Box<dyn Fn(&mut ShoutProof) + 'a>;
    let edits: Vec<Edit> = vec![
        Box::new(|p| bump(&mut p.address_rounds[0][0])),
        Box::new(|p| bump(&mut p.address_rounds[3][1])),
        Box::new(|p| bump(&mut p.f)),
        Box::new(|p| bump(&mut p.cycle_rounds[1][2])),
        Box::new(|p| bump(&mut p.read_evals[1])),
        Box::new(|p| bump(&mut p.bool_rounds[0][0])),
        Box::new(|p| bump(&mut p.bool_rounds[5][2])),
        Box::new(|p| bump(&mut p.bool_evals[0])),
        Box::new(|p| p.commitment.root[3] ^= 1),
        Box::new(|p| bump(&mut p.whir.final_poly[0])),
        Box::new(|p| {
            p.cycle_rounds.pop();
        }),
        Box::new(|p| {
            p.bool_evals.pop();
        }),
    ];
    for edit in &edits {
        let mut p = proof.clone();
        edit(&mut p);
        tampered.push(p);
    }
    for (i, p) in tampered.iter().enumerate() {
        assert!(check(&c, &c.values, p).is_err(), "tamper {i} accepted");
    }
    let mut other = case(2, 2, 6, 11);
    other.table[0] += Fp::ONE;
    assert!(verify_reads(&other.p, &other.table, &c.values, &proof, &mut transcript()).is_err());
}

#[test]
fn rejects_bad_shapes() {
    let c = case(2, 2, 6, 13);
    let mut short = c.addresses.clone();
    short.pop();
    assert!(prove_reads(&c.p, &c.table, &short, &mut transcript(), &mut XofRng::from_seed([1; 32])).is_err());
    let mut out_of_range = c.addresses.clone();
    out_of_range[0] = 1 << c.p.log_k();
    assert!(prove_reads(&c.p, &c.table, &out_of_range, &mut transcript(), &mut XofRng::from_seed([1; 32])).is_err());
}
