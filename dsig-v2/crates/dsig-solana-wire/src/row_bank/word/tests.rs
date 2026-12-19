extern crate std;

use super::*;
use crate::field::{GF2_64, fill_eq_table_f, mle_u64_with_eq_f, quad_next_claim_f};
use crate::row_tree::suffix::tower_word;
use std::{collections::BTreeMap, env, fs, vec, vec::Vec};

fn data(n: usize) -> Vec<u8> {
    let mut x = 71u64;
    (0..n)
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x as u8
        })
        .collect()
}

fn eval(frames: &[u8], statement: &[u8]) -> Vec<u8> {
    let mut scratch = vec![0; SCRATCH];
    for _ in 0..100 {
        if step(statement, frames, &mut scratch).unwrap() {
            return scratch;
        }
    }
    panic!("unfinished contraction")
}

// Independently run the forward recurrences on synthetic unmasked sends.
// This includes the two final-value slots later used by the claim batch.
#[test]
fn hidden_matches_forward() {
    let f = data(78 * 64);
    let scratch = eval(&f, &data(crate::row_stage::STATEMENT));
    let v = data(139 * 40);
    let send = |i: usize| F::read_le(&v, 40 * i);
    let scale = [send(111), send(112), send(113), send(114)];
    let mut out = vec![0; v.len()];
    let mut dot = hidden(&f, &scratch, &mut out, scale).unwrap();
    for i in 0..139 {
        dot ^= send(i) * F::read_le(&out, 40 * i);
    }
    let z = |i| draws::<1>(&f, i, 64)[0];
    let factor = |i: usize| F::read_le(&scratch, 40 * i);
    let mut a = F::ZERO;
    let xs = [0, 1, 2, 3].map(|x| F::from_gf64(GF2_64(tower_word(x))));
    for t in 0..18 {
        let y = [
            send(3 * t),
            a ^ send(3 * t),
            send(3 * t + 1),
            send(3 * t + 2),
        ];
        a = F::ZERO;
        for j in 0..4 {
            let mut w = y[j];
            for k in 0..4 {
                if k != j {
                    w = (w * (z(12 + t) ^ xs[k])).mul_gf64(GF2_64((xs[j] ^ xs[k]).0[0]).inverse());
                }
            }
            a ^= w;
        }
    }
    let mut b = send(54) ^ z(30) * (send(55) ^ z(30) * send(56)) ^ factor(1);
    let mut d = send(99);
    for t in 0..19 {
        b = quad_next_claim_f(b, send(57 + 2 * t), send(58 + 2 * t), z(31 + t));
        d = quad_next_claim_f(d, send(100 + 2 * t), send(101 + 2 * t), z(59 + t));
    }
    assert_eq!(
        dot,
        scale[0] * (a ^ (send(96) ^ send(56)) * factor(0))
            ^ scale[1] * (b ^ send(95) * factor(2))
            ^ scale[2] * (send(99) ^ factor(3))
            ^ scale[3] * (d ^ send(138) * factor(4))
    );
}

fn eq(point: &[F]) -> Vec<F> {
    let mut t = vec![F::ZERO; 1 << point.len()];
    fill_eq_table_f(point, &mut t);
    t
}

// Use the same committed Lean artifact as jsp2-plan-emit, keeping its sparse
// program entirely out of the dense reference calculation.
#[test]
#[cfg_attr(not(unix), ignore = "set RAW_JSP2 to the decompressed Lean port artifact")]
fn matches_dense_book() {
    let book = if let Some(path) = env::var_os("RAW_JSP2") {
        fs::read(path).unwrap()
    } else {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../dreggference/crates/dreggference-wire/artifacts/pool5_joinsplit_evm_d16_q.jsp.gz");
        let output = std::process::Command::new("gzip").arg("-dc").arg(path).output().unwrap();
        assert!(output.status.success(), "failed to decompress JSP2");
        output.stdout
    };
    assert_eq!(&book[..4], b"JSP2");
    let statement = data(crate::row_stage::STATEMENT);
    let f = data(78 * 64);
    let s = eval(&f, &statement);
    let r = draws::<18>(&f, 12, 64);
    let rho = draws::<19>(&f, 31, 64);
    let j = eq(&r[..6]);
    let i = eq(&r[6..]);
    let k = eq(&rho[..6]);
    let w = eq(&rho[6..]);
    let g = draws::<1>(&f, 30, 64)[0];
    let mut at = 22804 + 208;
    let mut c = F::ZERO;
    let mut weight = F::ZERO;
    let mut shifts = BTreeMap::new();
    for &e in &i[..2195] {
        for a in [F::ONE, g, g.square()] {
            let n = u64::from_le_bytes(book[at..at + 8].try_into().unwrap());
            c ^= e * a * mle_u64_with_eq_f(n, &j);
            let m = u32::from_le_bytes(book[at + 8..at + 12].try_into().unwrap());
            at += 12;
            for _ in 0..m {
                let word = u32::from_le_bytes(book[at..at + 4].try_into().unwrap()) as usize;
                let op = book[at + 4];
                let arg = book[at + 5] as usize;
                at += 6;
                let factor = *shifts.entry((op, arg)).or_insert_with(|| {
                    let mut sum = F::ZERO;
                    for t in 0usize..64 {
                        let src = match op {
                            0 => t,
                            1 => t.wrapping_sub(arg),
                            2 => t + arg,
                            3 => (t + arg).min(63),
                            5 => (t + arg) % 64,
                            _ => unreachable!(),
                        };
                        if src < 64 {
                            sum ^= j[t] * k[src];
                        }
                    }
                    sum
                });
                weight ^= e * a * w[word] * factor;
            }
        }
    }
    assert_eq!(at, book.len());
    assert_eq!(c, F::read_le(&s, 40));
    assert_eq!(weight, F::read_le(&s, 80));
    let er = eq(&draws::<12>(&f, 51, 40));
    // Only the public prefix is consumed. Avoid a 2^19-element table.
    let ep = draws::<19>(&f, 59, 64);
    let mut target = F::ZERO;
    let mut q = F::ZERO;
    for x in 0..44 * 64 {
        if statement[89 + x / 8] >> (x % 8) & 1 == 1 {
            target ^= er[x]
        }
        q ^= er[x] * eq_at_index_f(&ep, x);
    }
    assert_eq!(target, F::read_le(&s, 120));
    assert_eq!(q, F::read_le(&s, 160));
}
