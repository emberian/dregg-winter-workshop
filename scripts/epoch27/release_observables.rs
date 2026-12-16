//! What does a coarse head response distinguish when all authorized
//! greedy decisions agree? Controlled experiment on fixed public traces.
//! Run on the private files produced by refine_head and head_certificate.
//! rustc --edition=2021 -O -C overflow-checks=yes release_observables.rs
//! ./release_observables capture p.i32
use std::fs::File;
use std::io::{BufReader, Read};

const V: usize = 248320;
const K: usize = 5120;
const ROWS: usize = 72;
const P: i64 = 65521;

fn read<const N: usize>(r: &mut impl Read) -> [u8; N] {
    let mut a = [0; N];
    r.read_exact(&mut a).unwrap();
    a
}

fn pivot(mut x: Vec<i64>, basis: &mut Vec<(usize, Vec<i64>)>) {
    for (i, row) in basis.iter() {
        let a = x[*i];
        for (v, w) in x.iter_mut().zip(row) {
            *v = (*v - a * w).rem_euclid(P);
        }
    }
    if let Some(i) = x.iter().position(|&v| v != 0) {
        let mut a = x[i];
        let mut z = 1;
        let mut power = P - 2;
        while power > 0 {
            if power & 1 != 0 {
                z = z * a % P;
            }
            a = a * a % P;
            power >>= 1;
        }
        for v in &mut x {
            *v = *v * z % P;
        }
        assert_eq!(x[i], 1);
        basis.push((i, x));
    }
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(args.len(), 3);
    let mut cap = BufReader::new(File::open(&args[1]).unwrap());
    let mut high = BufReader::new(File::open(&args[2]).unwrap());
    let mut movable = vec![true; V];
    let mut scores = vec![[0i32; ROWS]; V];
    let mut basis = vec![];
    let mut ranks = vec![];
    for t in 0..ROWS {
        let winner = u32::from_le_bytes(read(&mut cap)) as usize;
        let step = f32::from_le_bytes(read(&mut cap));
        assert!(step.is_finite() && step > 0.);
        let h = (0..K)
            .map(|_| {
                let x = i16::from_le_bytes(read(&mut cap));
                assert!((-511..=511).contains(&x));
                i64::from(x.div_euclid(4)).rem_euclid(P)
            })
            .collect();
        pivot(h, &mut basis);
        ranks.push(basis.len());
        let y: Vec<_> = (0..V).map(|_| f32::from_le_bytes(read(&mut cap))).collect();
        for (j, &v) in y.iter().enumerate() {
            assert!(v.is_finite() && (v < y[winner] || v == y[winner] && j >= winner));
            // Freeze every co-maximizer, including those losing the ID tie.
            if v == y[winner] {
                movable[j] = false;
            }
            scores[j][t] = i32::from_le_bytes(read(&mut high));
        }
    }
    assert_eq!(cap.read(&mut [0]).unwrap(), 0);
    assert_eq!(high.read(&mut [0]).unwrap(), 0);
    let mut ids: Vec<_> = (0..V).filter(|&j| movable[j]).collect();
    ids.sort_unstable_by_key(|&j| scores[j]);
    let n = ids.len();
    let mut lf = vec![0.0; n + 1];
    for i in 1..=n {
        lf[i] = lf[i - 1] + (i as f64).log2();
    }
    println!(
        "movable={n} frozen={} rank={} scalar_constraints={} rational_dimension_per_column_left={}",
        V - n,
        basis.len(),
        basis.len() * V,
        K - basis.len()
    );
    // Uniformly permute the movable rows as a thought experiment. The
    // observation orbit has cardinality n! / product(count(signature)!).
    // No secret rows or per-token scores leave this program.
    for draws in [1, 2, 4, 8, 16, 24, 48, 72] {
        let mut classes = 0;
        let mut singleton = 0;
        let mut max = 0;
        let mut bits = lf[n];
        for part in ids.chunk_by(|&i, &j| scores[i][..draws] == scores[j][..draws]) {
            classes += 1;
            singleton += usize::from(part.len() == 1);
            max = max.max(part.len());
            bits -= lf[part.len()];
        }
        println!("draws={draws} rank={} distinct={classes} singleton={singleton} largest_class={max} assignment_bits={bits:.3}",ranks[draws-1]);
    }
}
