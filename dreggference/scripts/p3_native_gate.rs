//! Direct Boolean gate sumcheck for a single Plonky3 bit commitment.
//!
//! Inputs are packed gate words [A, B, C] with A & B = C. Bit zero is
//! folded first. The caller owns the transcript, committed mask indices,
//! wire consistency, and the final authenticated opening.
//!
//! Let l(x) = x_0² + x_0 and A' = A + l(x) μ_A, and likewise for B,C.
//! We sum eq(r,x)(A' B' + C') + Σ_i m_i(x_i) Π_{j>i} x_j over the cube.
//! The m_i have zero Boolean sum. Their free coefficients are numbered
//! 0,2,...,degree. The verifier recovers coefficient 1 in each round
//! from the running claim. Previous masks affect only that coefficient.
//! This identity alone does not establish hiding or soundness of the PCS.
//!
//! The first four rounds use histograms of packed inputs. The access
//! pattern is data dependent. Use only within prover custody.
//!
//! The tests use a warm Plonky3 binary-field rlib and no shared Cargo build.
//! With P3_DEPS pointing at target/release/deps and the same Rust toolchain:
//! lib=$(printf %s "$P3_DEPS"/libp3_binary_field-*.rlib)
//! rustc --test --edition=2024 -O -C target-cpu=native -C codegen-units=1 \
//!   -L dependency="$P3_DEPS" --extern p3_binary_field="$lib" \
//!   dreggference/scripts/p3_native_gate.rs -o "$out/gate"
//! P3_NATIVE_FIXTURES="$fixtures" "$out/gate" --test-threads=1 --include-ignored

extern crate alloc;
use self::alloc::{string::String, vec, vec::Vec};
use p3_binary_field::{Poly64 as K, Poly192 as F};

const ZERO: F = F::new([K::new(0); 3]);
const ONE: F = F::new([K::new(1), K::new(0), K::new(0)]);
type Triple = [F; 3];

fn equality(point: &[F]) -> Vec<F> {
    let mut v = Vec::with_capacity(1 << point.len());
    v.push(ONE);
    for &x in point {
        for j in 0..v.len() {
            let d = v[j] * x;
            v[j] += d;
            v.push(d);
        }
    }
    v
}

// Evaluate every 2^k-bit vector at a k-coordinate point, k <= 4.
// Entry j of the table is the MLE of the little-endian bits of j.
fn images(point: &[F]) -> Vec<F> {
    let mut v = Vec::with_capacity(1 << (1 << point.len()));
    v.push(ZERO);
    for x in equality(point) {
        for j in 0..v.len() {
            v.push(v[j] + x);
        }
    }
    v
}

// Histogram at k: weights eq(r[k+1..],suffix) accumulated by the pair
// of original 2^k-bit A,B vectors, separately for left, right, and XOR.
fn tally(hist: &mut [Triple], m: usize, a: usize, b: usize, w: F) {
    let mask = (1usize << m) - 1;
    let lo = (a & mask) | ((b & mask) << m);
    let hi = ((a >> m) & mask) | (b & (mask << m));
    hist[lo][0] += w;
    hist[hi][1] += w;
    hist[lo ^ hi][2] += w;
}

fn histograms(gates: &[[u64; 3]], r: &[F]) -> [Vec<Triple>; 4] {
    let mut h: [Vec<Triple>; 4] = core::array::from_fn(|i| vec![[ZERO; 3]; 1 << (2 << i)]);
    let eq = equality(&r[4..]);
    for (&[a, b, _], chunks) in gates.iter().zip(eq.chunks_exact(4)) {
        for (i, &w) in chunks.iter().enumerate() {
            tally(
                &mut h[3],
                8,
                (a >> (16 * i)) as usize,
                (b >> (16 * i)) as usize,
                w,
            );
        }
    }
    // Summing over the high bit of the next smaller block recovers
    // the needed marginals. The XOR bucket is only used in the product.
    for k in (0..3).rev() {
        let m = 1 << k;
        let (small, large) = h.split_at_mut(k + 1);
        for (index, &[l, h, _]) in large[0].iter().enumerate() {
            let w = l + r[k + 1] * (l + h);
            tally(&mut small[k], m, index, index >> (2 * m), w);
        }
    }
    h
}

fn first(hist: &[Triple], r: F, masks: &[F]) -> [F; 5] {
    let [a, b, c] = [masks[0], masks[1], masks[2]];
    // With a Boolean suffix both endpoints are valid. The unmasked
    // product residual is l(T)*d where d = ΔA ΔB. The masked one is
    // l(T) * (d + v0 + T(v0+v1)) + l(T)^2 * μ_A μ_B.
    let d = hist[3][2];
    let v = |i: usize| c + a * (hist[2][i] + hist[3][i]) + b * (hist[1][i] + hist[3][i]);
    let (v0, v1) = (v(0), v(1));
    let c4 = a * b;
    let c3 = v0 + v1;
    let c2 = d + v1 + c4;
    let c1 = d + v0;
    let u = ONE + r;
    [ZERO, c1 + u * c2, c2 + u * c3, c3 + u * c4, c4]
}

fn cubic([p0, p1, d]: Triple, r: F, prefix: F) -> Triple {
    // p0 and p1 are endpoint sums, d the coefficient of T².
    // Multiply by prefix*(1+r+T) and skip the coefficient of T.
    [
        prefix * ((ONE + r) * p0),
        prefix * (p0 + p1 + r * d),
        prefix * d,
    ]
}

fn packed(hist: &[Triple], coins: &[F], shift: Triple) -> Triple {
    let v = images(coins);
    let mut sums = [ZERO; 3];
    for (index, &[l, h, m]) in hist.iter().enumerate() {
        let (a, b) = (index % v.len(), index / v.len());
        let (x, y) = (v[a], v[b]);
        let residual = (x + shift[0]) * (y + shift[1]) + v[a & b] + shift[2];
        sums[0] += l * residual;
        sums[1] += h * residual;
        sums[2] += m * (x * y);
    }
    sums
}

fn dense(gates: &[[u64; 3]], coins: &[F], shift: Triple) -> Vec<Triple> {
    let v = images(coins);
    let mut rows = Vec::with_capacity(4 * gates.len());
    for row in gates {
        for i in 0..4 {
            rows.push(core::array::from_fn(|j| {
                v[((row[j] >> (16 * i)) & 0xffff) as usize] + shift[j]
            }));
        }
    }
    rows
}

fn message(rows: &[Triple], eq: &[F]) -> Triple {
    let mut sums = [ZERO; 3];
    for (pair, &w) in rows.chunks_exact(2).zip(eq) {
        let [a, b, c] = pair[0];
        let [x, y, z] = pair[1];
        sums[0] += w * (a * b + c);
        sums[1] += w * (x * y + z);
        sums[2] += w * ((a + x) * (b + y));
    }
    sums
}

/// Deliver each free coefficient vector to the Fiat–Shamir transcript
/// *before* receiving its challenge. Return the three masked readings.
/// The outer proof must use the same masks in the inner linear check.
pub fn prove(
    gates: &[[u64; 3]],
    r: &[F],
    masks: &[F],
    round: impl FnMut(&[F]) -> F,
) -> Result<Triple, String> {
    if r.len() != 22 {
        return Err("expected 22 gate coordinates".into());
    }
    prove_rows(gates, r, masks, round)
}

pub(crate) fn prove_rows(
    gates: &[[u64; 3]],
    r: &[F],
    masks: &[F],
    mut round: impl FnMut(&[F]) -> F,
) -> Result<Triple, String> {
    if gates.len() * 64 != 1 << r.len() || masks.len() != 5 + 3 * r.len() {
        return Err("bad gate or mask count".into());
    }
    if gates.iter().any(|&[a, b, c]| a & b != c) {
        return Err("unsatisfied Boolean gate".into());
    }
    let hist = histograms(gates, r);
    let mut m0 = first(&hist[0], r[0], masks);
    for (x, &m) in m0.iter_mut().zip(&masks[3..8]) {
        *x += m;
    }
    let t = round(&m0);
    if t == ZERO || t == ONE {
        return Err("first gate challenge in Boolean domain".into());
    }
    let mut prefix = ONE + r[0] + t;
    let mut coins = vec![t];
    let shift: Triple = core::array::from_fn(|j| t * (ONE + t) * masks[j]);
    let mut next = |k: usize, sums: Triple| {
        let mut msg = cubic(sums, r[k], prefix);
        for (x, &m) in msg.iter_mut().zip(&masks[5 + 3 * k..]) {
            *x += m;
        }
        let t = round(&msg);
        prefix *= ONE + r[k] + t;
        t
    };
    for k in 1..4 {
        coins.push(next(k, packed(&hist[k], &coins, shift)));
    }
    drop(hist);
    let mut rows = dense(gates, &coins, shift);
    let mut eq = equality(&r[5..]);
    for k in 4..r.len() {
        let t = next(k, message(&rows, &eq));
        for j in 0..rows.len() / 2 {
            let (lo, hi) = (rows[2 * j], rows[2 * j + 1]);
            rows[j] = core::array::from_fn(|i| lo[i] + t * (lo[i] + hi[i]));
        }
        rows.truncate(rows.len() / 2);
        for j in 0..eq.len() / 2 {
            eq[j] = eq[2 * j] + eq[2 * j + 1];
        }
        eq.truncate(eq.len() / 2);
    }
    Ok(rows[0])
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Samples(u64);
    impl Samples {
        fn word(&mut self) -> u64 {
            let mut s = self.0;
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            self.0 = s;
            s
        }
        fn field(&mut self) -> F {
            F::new(core::array::from_fn(|_| K::new(self.word())))
        }
        fn gate(&mut self) -> [u64; 3] {
            let (a, b) = (self.word(), self.word());
            [a, b, a & b]
        }
    }

    // Check the full polynomial by evaluating all remaining Boolean
    // assignments. The first five binary variables are not treated specially.
    fn raw_mle(gates: &[[u64; 3]], point: &[F]) -> Triple {
        let mut values: Vec<Triple> = gates
            .iter()
            .flat_map(|g| {
                (0..64).map(move |i| g.map(|x| if (x >> i) & 1 == 1 { ONE } else { ZERO }))
            })
            .collect();
        for &t in point {
            for j in 0..values.len() / 2 {
                let (a, b) = (values[2 * j], values[2 * j + 1]);
                values[j] = core::array::from_fn(|k| (ONE + t) * a[k] + t * b[k]);
            }
            values.truncate(values.len() / 2);
        }
        values[0]
    }
    fn evaluate(c0: F, c1: F, cs: &[F], x: F) -> F {
        let mut p = ZERO;
        for &c in cs.iter().rev() {
            p = p * x + c;
        }
        (p * x + c1) * x + c0
    }
    fn m(masks: &[F], i: usize, t: F) -> F {
        let msg = if i == 0 {
            &masks[3..8]
        } else {
            &masks[5 + 3 * i..8 + 3 * i]
        };
        evaluate(
            msg[0],
            msg[1..].iter().copied().fold(ZERO, |x, y| x + y),
            &msg[1..],
            t,
        )
    }
    fn direct(gates: &[[u64; 3]], r: &[F], masks: &[F], x: &[F]) -> F {
        let v = raw_mle(gates, x);
        let [a, b, c]: Triple = core::array::from_fn(|j| v[j] + masks[j] * (x[0] + x[0] * x[0]));
        let w = r.iter().zip(x).fold(ONE, |p, (&t, &u)| p * (ONE + t + u));
        let mut value = w * (a * b + c);
        for i in 0..r.len() {
            value += x[i + 1..].iter().fold(m(masks, i, x[i]), |p, &y| p * y);
        }
        value
    }
    fn evaluate_msg(previous: F, msg: &[F], t: F) -> F {
        let linear = msg[1..].iter().copied().fold(previous, |p, x| p + x);
        evaluate(msg[0], linear, &msg[1..], t)
    }
    #[test]
    fn dense_polynomial_differential() {
        for seed in [1, 314, 1215] {
            let mut s = Samples(seed);
            let n = 7;
            let gates: Vec<_> = (0..2).map(|_| s.gate()).collect();
            let r: Vec<_> = (0..n).map(|_| s.field()).collect();
            let masks: Vec<_> = (0..5 + 3 * n).map(|_| s.field()).collect();
            let mut prefix = vec![];
            let mut running = ZERO;
            let end = prove_rows(&gates, &r, &masks, |msg| {
                assert_eq!(msg.len(), if prefix.is_empty() { 5 } else { 3 });
                let remain = n - prefix.len() - 1;
                for t in [ZERO, ONE, s.field(), s.field(), s.field(), s.field()] {
                    let mut eval = ZERO;
                    for j in 0..(1 << remain) {
                        let mut x = prefix.clone();
                        x.push(t);
                        x.extend((0..remain).map(|k| if (j >> k) & 1 == 0 { ZERO } else { ONE }));
                        eval += direct(&gates, &r, &masks, &x);
                    }
                    assert_eq!(eval, evaluate_msg(running, msg, t));
                }
                let t = s.field();
                running = evaluate_msg(running, msg, t);
                prefix.push(t);
                t
            })
            .unwrap();
            assert_eq!(running, direct(&gates, &r, &masks, &prefix));
            let plain = raw_mle(&gates, &prefix);
            let z = prefix[0] + prefix[0] * prefix[0];
            assert_eq!(end, core::array::from_fn(|j| plain[j] + z * masks[j]));
        }
    }

    fn full(gates: &[[u64; 3]]) {
        let mut s = Samples(311);
        let mut r = [(); 22].map(|_| s.field());
        // Mixed endpoints also exercise zero-weight and unit-weight cases.
        r[3] = ZERO;
        r[8] = ONE;
        let masks = [(); 71].map(|_| s.field());
        let mut messages = vec![];
        let mut coins = vec![];
        let now = std::time::Instant::now();
        let [a, b, c] = prove(gates, &r, &masks, |msg| {
            messages.push(msg.to_vec());
            let t = s.field();
            coins.push(t);
            t
        })
        .unwrap();
        eprintln!("22 rounds in {:?}", now.elapsed());
        assert_eq!(messages.len(), 22);
        assert_eq!(messages.iter().map(|v| v.len() * 24).sum::<usize>(), 1632);
        let mask = coins
            .iter()
            .enumerate()
            .fold(ZERO, |p, (j, &t)| p * t + m(&masks, j, t));
        let eq = r
            .iter()
            .zip(&coins)
            .fold(ONE, |p, (&x, &y)| p * (ONE + x + y));
        let read = |messages: &[Vec<F>]| {
            messages
                .iter()
                .zip(&coins)
                .fold(ZERO, |claim, (msg, &t)| evaluate_msg(claim, msg, t))
        };
        assert_eq!(read(&messages), eq * (a * b + c) + mask);
        for j in 0..messages.len() {
            for k in 0..messages[j].len() {
                let mut wrong = messages.clone();
                wrong[j][k] += ONE;
                assert_ne!(read(&wrong), eq * (a * b + c) + mask);
            }
        }
        assert_ne!(read(&messages), eq * (a * b + c + ONE) + mask);
    }

    #[test]
    fn full_shape_and_refusals() {
        let mut s = Samples(812);
        let mut gates: Vec<_> = (0..65536).map(|_| s.gate()).collect();
        full(&gates);
        let masks = [(); 71].map(|_| s.field());
        let r = [(); 22].map(|_| s.field());
        assert!(prove(&gates, &r, &masks, |_| ZERO).is_err());
        assert!(prove(&gates, &r, &masks, |_| ONE).is_err());
        assert!(prove(&gates, &r[..21], &masks, |_| unreachable!()).is_err());
        assert!(prove(&gates, &r, &masks[..70], |_| unreachable!()).is_err());
        assert!(prove(&gates[..65535], &r, &masks, |_| unreachable!()).is_err());
        gates[65535][2] ^= 1 << 63;
        assert!(prove(&gates, &r, &masks, |_| unreachable!()).is_err());
    }
    #[test]
    #[ignore = "requires p3_native_trace fixtures in P3_NATIVE_FIXTURES"]
    fn actual_layouts() {
        let dir = std::path::PathBuf::from(std::env::var_os("P3_NATIVE_FIXTURES").unwrap());
        for name in ["transfer", "partial", "withdraw"] {
            let data = std::fs::read(dir.join(name).join("gates.bin")).unwrap();
            assert_eq!(data.len(), 65536 * 24);
            let rows: Vec<_> = data
                .chunks_exact(24)
                .map(|src| {
                    core::array::from_fn(|k| {
                        u64::from_le_bytes(src[8 * k..8 * k + 8].try_into().unwrap())
                    })
                })
                .collect();
            eprintln!("{name}");
            full(&rows);
        }
    }
}
