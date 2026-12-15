//! Dense differential for the regular portion of the direct Boolean circuit.
//! Uses no private trace. Each linear gate form is read from Plan::forms.
#[allow(dead_code)]
mod p3_native_trace;
use p3_binary_field::{Poly64 as K, Poly192 as F};
use p3_native_trace::{Plan, START};
use std::io::{self, Read, Write};

const ZERO: F = F::new([K::new(0); 3]);
const ONE: F = F::new([K::new(1), K::new(0), K::new(0)]);

fn eq(point: &[F]) -> Vec<F> {
    let mut row = vec![ONE];
    for &r in point {
        let d = row.len();
        row.resize(2 * d, ZERO);
        for i in 0..d {
            let h = row[i] * r;
            row[i] += h;
            row[i + d] = h;
        }
    }
    row
}

fn oracle(plan: &Plan, data: &[u8]) -> [F; 2] {
    assert_eq!(data.len(), 1456);
    let args: Vec<F> = data[..46 * 24]
        .chunks_exact(24)
        .map(|b| {
            F::new(std::array::from_fn(|j| {
                K::from_le_bytes(b[j * 8..][..8].try_into().unwrap())
            }))
        })
        .collect();
    let uz = eq(&args[..6]);
    let words = eq(&args[6..22]);
    // A trace term reads the logical word as the XOR of two shares.
    // Distributivity reduces both coefficients to the lower 22 coordinates.
    let columns = eq(&args[22..44]);
    let public = std::array::from_fn::<u64, 44, _>(|j| {
        u64::from_le_bytes(data[46 * 24 + 8 * j..][..8].try_into().unwrap())
    });
    let mut offsets = [ZERO; 3];
    let mut matrices = [ZERO; 3];
    let mut count = 0;
    plan.forms(&public, |w, side, constant, terms| {
        if w >= START {
            return;
        }
        count += 1;
        for (z, &weight) in uz.iter().enumerate() {
            let gate = words[w] * weight;
            if constant >> z & 1 == 1 {
                offsets[side] += gate;
            }
            let mut line = ZERO;
            for term in terms {
                let bit = match term.tag {
                    0 => z,
                    5 => (z + term.arg as usize) % 64,
                    _ => panic!("unexpected term in regular form"),
                };
                line += columns[64 * term.word + bit];
            }
            matrices[side] += gate * line;
        }
    });
    assert_eq!(count, (42 * 24 + 6 * 12) * 25 * 3);
    let project = |x: [F; 3]| x[0] + args[45] * (x[1] + args[45] * x[2]);
    [project(offsets), project(matrices)]
}

fn main() {
    let mut data = vec![];
    io::stdin().read_to_end(&mut data).unwrap();
    let (bytes, samples) = data.split_at(p3_native_trace::PLAN_BYTES);
    let plan = Plan::parse(bytes).unwrap();
    assert_eq!(samples.len() % 1456, 0);
    for sample in samples.chunks_exact(1456) {
        for value in oracle(&plan, sample) {
            for x in value.coefficients() {
                io::stdout().write_all(&x.to_bits().to_le_bytes()).unwrap();
            }
        }
    }
}
