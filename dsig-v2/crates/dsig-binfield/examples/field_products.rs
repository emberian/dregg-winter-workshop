//! Bench only: what one product costs in each challenge field when a caller writes `a * b` in a
//! loop generic over [`ChallengeField`], beside the slice kernels that do the same work in one
//! call. One thread, tables of `2^12` elements (in cache), the least time over `REPS` passes, with
//! nanoseconds and user instructions (Linux perf counter; zero elsewhere) per product:
//!
//! * `chain`: `x = x * y[i]` (each product waits for the last: the product's latency);
//! * `each`: `out[i] = a[i] * b[i]` (independent products, reduced one by one);
//! * `sum`: `acc += a[i] * b[i]` (what a per-element sum-check round does);
//! * `each64`: `out[i] = a[i].mul_gf64(g[i])`;
//! * `square`: `x = x.square()`;
//! * `mul_slice`, `dot`, `dot_gf64`: the kernels of the same shapes.
//!
//!     cargo run --profile measure -p dsig-binfield --example field_products
//!
//! The integrator builds examples as test binaries: `<binary> --ignored --exact measure --nocapture`.

use std::hint::black_box;
use std::time::Instant;

use dsig_binfield::ext::{dot, dot_gf64, mul_slice};
use dsig_binfield::{BinExt, BinExt192, BinTranscript, ChallengeField, GF2_64};
use dsig_field::traffic::instructions;

const N: usize = 1 << 12;
const REPS: usize = 200;

/// The least nanoseconds and the instructions of one pass of `f`, per element.
fn time(mut f: impl FnMut()) -> (f64, f64) {
    let (mut best, mut instr) = (f64::MAX, 0);
    for _ in 0..REPS {
        let (i, t) = (instructions(), Instant::now());
        f();
        let ns = t.elapsed().as_nanos() as f64;
        if ns < best {
            (best, instr) = (ns, instructions() - i);
        }
    }
    (best / N as f64, instr as f64 / N as f64)
}

#[inline(never)]
fn chain<E: ChallengeField>(x: E, y: &[E]) -> E {
    y.iter().fold(x, |acc, &v| acc * v)
}

#[inline(never)]
fn each<E: ChallengeField>(a: &[E], b: &[E], out: &mut [E]) {
    for ((o, &x), &y) in out.iter_mut().zip(a).zip(b) {
        *o = x * y;
    }
}

#[inline(never)]
fn sum<E: ChallengeField>(a: &[E], b: &[E]) -> E {
    a.iter().zip(b).fold(E::ZERO, |acc, (&x, &y)| acc + x * y)
}

#[inline(never)]
fn each64<E: ChallengeField>(a: &[E], g: &[GF2_64], out: &mut [E]) {
    for ((o, &x), &s) in out.iter_mut().zip(a).zip(g) {
        *o = x.mul_gf64(s);
    }
}

#[inline(never)]
fn squares<E: ChallengeField>(mut x: E, n: usize) -> E {
    for _ in 0..n {
        x = x.square();
    }
    x
}

fn run<E: ChallengeField>(bits: usize) {
    let mut t = BinTranscript::new(b"field_products");
    let a: Vec<E> = t.challenge_fields(N);
    let b: Vec<E> = t.challenge_fields(N);
    let g: Vec<GF2_64> = (0..N).map(|_| t.challenge_gf64()).collect();
    let mut out = vec![E::ZERO; N];
    let x = a[0];
    let rows: [(&str, (f64, f64)); 8] = [
        ("chain", time(|| drop(black_box(chain(black_box(x), black_box(&b)))))),
        ("each", time(|| each(black_box(&a), black_box(&b), black_box(&mut out)))),
        ("sum", time(|| drop(black_box(sum(black_box(&a), black_box(&b)))))),
        ("each64", time(|| each64(black_box(&a), black_box(&g), black_box(&mut out)))),
        ("square", time(|| drop(black_box(squares(black_box(x), N))))),
        ("mul_slice", time(|| mul_slice(black_box(&a), black_box(&b), black_box(&mut out)))),
        ("dot", time(|| drop(black_box(dot(black_box(&a), black_box(&b)))))),
        ("dot_gf64", time(|| drop(black_box(dot_gf64(black_box(&a), black_box(&g)))))),
    ];
    for (name, (ns, instr)) in rows {
        println!("{bits}\t{name}\t{ns:.2}\t{instr:.1}");
    }
}

fn measure_all() {
    println!(
        "# field_products (prototype): clmul={} elements={N}",
        std::env::var("DSIG_CLMUL").unwrap_or_else(|_| dsig_binfield::clmul::clmul_tiers()[0].to_string())
    );
    println!("width\tshape\tns\tinstr");
    run::<BinExt192>(192);
    run::<BinExt>(320);
}

fn main() {
    measure_all();
}

#[test]
#[ignore]
fn measure() {
    measure_all();
}
