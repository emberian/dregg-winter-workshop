// Exact arithmetic screens. Public coefficients from already exported proofs.
use dsig_binfield::{BinExt as E, GF2_64 as K, pcs::RingFrobCoeffs};
use std::{
    io::{self, Read},
    time::Instant,
};

fn read(d: &[u8]) -> E {
    E::from_bytes(d[..40].try_into().unwrap())
}
fn eq(xs: &[E]) -> Vec<E> {
    let mut v = vec![E::ONE];
    for &x in xs {
        let n = v.len();
        for j in 0..n {
            let h = x * v[j];
            v[j] ^= h;
            v.push(h);
        }
    }
    v
}
fn dot(a: &[E], b: &[E]) -> E {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(E::ZERO, |s, (&x, &y)| s ^ (x * y))
}
fn update(f: &mut Vec<E>, r: E) {
    let n = f.len() / 2;
    for k in 0..n {
        f[k] = f[2 * k] ^ ((f[2 * k] ^ f[2 * k + 1]) * r);
    }
    f.truncate(n);
}
fn direct(x: E, powers: &[E]) -> E {
    let mut s = E::ZERO;
    for (i, k) in x.0.into_iter().enumerate() {
        let mut word = k.0;
        while word != 0 {
            s ^= powers[64 * i + word.trailing_zeros() as usize];
            word &= word - 1;
        }
    }
    s
}
fn frob(x: E, coef: &[E]) -> E {
    let mut p = x;
    coef.iter().fold(E::ZERO, |s, &c| {
        let a = s ^ (c * p);
        p = p.square();
        a
    })
}
fn flip(i: usize) -> usize {
    i ^ ((i & 3) << 3)
}
fn rot(j: usize) -> usize {
    j / 2 | (j & 1) << 8
}
// Sum the five permuted row coordinates and nine column coordinates exactly.
fn terminal(z: &[E], r: &[E], x: &[E], coeff: &[E]) -> E {
    let mut zs = z.to_vec();
    let mut h = E::ZERO;
    for &c in coeff {
        let w = |a: usize, b: usize| E::ONE ^ zs[a] ^ x[b];
        let pair = |i: usize, j: usize| {
            let a = zs[9 + i];
            let b = zs[9 + j];
            (E::ONE ^ a ^ r[i]) * (E::ONE ^ b ^ r[j]) ^ a * r[i]
        };
        let row = pair(0, 3) * pair(1, 4) * (E::ONE ^ zs[11] ^ r[2]);
        let col = (0..9)
            .map(|k| w(k, (k + 1) % 9))
            .reduce(|a, b| a * b)
            .unwrap();
        h ^= c * row * col;
        for a in &mut zs {
            *a = a.square();
        }
    }
    h
}
#[allow(dead_code)]
#[path = "../../dsig-v2/crates/dsig-solana-wire/src/keccak.rs"]
mod keccak;
fn draw(seed: &mut [u8; 32], msg: &[E]) -> E {
    let mut input = seed.to_vec();
    for x in msg {
        input.extend_from_slice(&x.to_bytes());
    }
    *seed = keccak::host_keccak256(&input);
    let mut v = [0u8; 40];
    v[..32].copy_from_slice(seed);
    E::from_bytes(&v)
}
fn sc(y: &[E], h: &[E], seed: &mut [u8; 32], proof: &mut Vec<E>) -> (E, E, E, Vec<E>) {
    let mut coins = vec![];
    let mut sigma = dot(y, h);
    let (mut a, mut b) = (y.to_vec(), h.to_vec());
    for _ in 0..9 {
        let (mut c0, mut c2) = (E::ZERO, E::ZERO);
        for j in (0..a.len()).step_by(2) {
            c0 ^= a[j] * b[j];
            c2 ^= (a[j] ^ a[j + 1]) * (b[j] ^ b[j + 1]);
        }
        proof.extend([c0, c2]);
        let t = draw(seed, &[c0, c2]);
        coins.push(t);
        sigma = c0 ^ t * (sigma ^ c2 ^ t * c2);
        update(&mut a, t);
        update(&mut b, t);
    }
    assert_eq!(sigma, a[0] * b[0]);
    (sigma, a[0], b[0], coins)
}
// z and the cyclotomic parameters are frozen. The 24 public coordinates
// parameterize the coefficient polynomial and the permuted row/column map.
fn twist(mut x: E, n: usize) -> E {
    for _ in 0..n {
        x = x.square();
    }
    x
}
struct Orbit {
    terms: Vec<E>,
    dual: Vec<[E; 69]>,
}
impl Orbit {
    fn new(z: &[E]) -> Self {
        let x = E::from_gf64(K(2));
        let mut xp = [E::ONE; 64];
        for i in 1..64 {
            xp[i] = xp[i - 1] * x;
        }
        let mut yp = [E::ONE; 5];
        for i in 1..5 {
            yp[i] = yp[i - 1].mul_y();
        }
        let mut d = [E::ZERO; 69];
        for i in 0..64 {
            let mut v = xp[63 - i];
            for m in [1, 3, 4] {
                if i < m {
                    v ^= xp[m - 1 - i];
                }
            }
            d[i] = v * (xp[2] ^ E::ONE).inverse();
        }
        for i in 0..5 {
            let mut v = yp[4 - i];
            if i < 2 {
                v ^= yp[1 - i];
            }
            d[64 + i] = v * yp[4].inverse();
        }
        let mut dual = Vec::new();
        let mut terms = Vec::new();
        let mut zs = z.to_vec();
        for _ in 0..320 {
            terms.extend_from_slice(&zs);
            for v in &mut zs {
                *v = v.square();
            }
            dual.push(d);
            for v in &mut d {
                *v = v.square();
            }
        }
        Self { terms, dual }
    }
    fn eval(&self, start: usize, size: usize, a: &[E], check: Option<&[E]>) -> E {
        let mut mono = vec![E::ONE];
        for k in 14..20 {
            let len = mono.len();
            for j in 0..len {
                mono.push(mono[j] * a[k]);
            }
        }
        let mut acc = E::ZERO;
        for j in start..start + size {
            let z = &self.terms[14 * j..][..14];
            let d = &self.dual[j];
            let u = dot(&mono, &d[..64]);
            let v = d[64] ^ dot(&a[20..24], &d[65..69]);
            let c = u * v;
            if let Some(expected) = check {
                assert_eq!(c, expected[j]);
            }
            acc ^= terminal(z, &a[..5], &a[5..14], &[c]);
        }
        acc
    }
}
fn line(a: &[E], b: &[E], t: E) -> Vec<E> {
    a.iter().zip(b).map(|(&x, &y)| x ^ (x ^ y) * t).collect()
}
fn control(
    z: &[E],
    r: &[E],
    coins: &[E],
    powers: &[E],
    expected: &[E],
    start: E,
    seed: &mut [u8; 32],
    proof: &mut Vec<E>,
) {
    proof.push(start);
    draw(seed, &[start]);
    let orbit = Orbit::new(z);
    let mut a = r.to_vec();
    a.extend_from_slice(coins);
    for j in 0..6 {
        a.push(powers[1 << j]);
    }
    for j in 1..5 {
        a.push(powers[64 * j]);
    }
    assert_eq!(orbit.eval(0, 320, &a, Some(expected)), start);
    let mut current = start;
    let mut wrong = start ^ E::ONE;
    let mut work = std::time::Duration::ZERO;
    let mut at = 0;
    for m in [160, 80, 40, 20, 10, 5] {
        let b: Vec<_> = a.iter().map(|&x| twist(x, m)).collect();
        let v = orbit.eval(at + m, m, &a, None);
        let u = twist(current ^ v, m);
        let bad = twist(wrong ^ v, m);
        assert_eq!(orbit.eval(at + m, m, &b, None), u);
        // Public interpolator sends P(0) and 20 Newton coefficients of
        // (P+lerp(v,u))/(T*(T+1)), before receiving the next challenge.
        let now = Instant::now();
        let mut q = [E::ZERO; 20];
        for (i, y) in q.iter_mut().enumerate() {
            let t = K(2 + i as u64);
            let p = orbit.eval(at + m, m, &line(&a, &b, E::from_gf64(t)), None);
            *y = (p ^ v ^ (u ^ v).mul_gf64(t)).mul_gf64((t * (t ^ K(1))).inverse());
        }
        for j in 1..20 {
            for i in (j..20).rev() {
                q[i] = (q[i] ^ q[i - 1]).mul_gf64(K(((i + 2) ^ (i + 2 - j)) as u64).inverse());
            }
        }
        work += now.elapsed();
        let mut message = vec![v];
        message.extend_from_slice(&q);
        proof.extend_from_slice(&message);
        let t = draw(seed, &message);
        let mut vq = q[19];
        for i in (0..19).rev() {
            vq = q[i] ^ vq * (t ^ E::from_gf64(K((i + 2) as u64)));
        }
        let adjustment = t * (t ^ E::ONE) * vq;
        current = v ^ t * (u ^ v) ^ adjustment;
        wrong = v ^ t * (bad ^ v) ^ adjustment;
        a = line(&a, &b, t);
        at += m;
        assert_eq!(orbit.eval(at, m, &a, None), current);
    }
    // Final verifier needs no orbit table. Start at z^(2^315), apply
    // four forward squarings per coordinate. Dual coefficients are static.
    let terminal_input = &orbit.terms[315 * 14..][..14];
    for i in 0..14 {
        assert_eq!(twist(terminal_input[i], 5), z[i]);
    }
    let answer = orbit.eval(315, 5, &a, None);
    let mut folded = E::ZERO;
    for j in 315..320 {
        let u = twist(E::from_gf64(K(2)), j);
        let mut p = E::ONE;
        for k in 0..6 {
            p = p * (a[14 + k] ^ twist(u, k));
        }
        let u2 = u.square();
        let h =
            (p ^ u2 * u ^ u2 ^ E::ONE ^ a[14] * (u2 ^ u) ^ a[15] * (u ^ E::ONE) ^ a[14] * a[15])
                * (u2 ^ E::ONE).inverse();
        let v = orbit.dual[j][64] ^ dot(&a[20..24], &orbit.dual[j][65..69]);
        let t: Vec<_> = terminal_input.iter().map(|&x| twist(x, j - 315)).collect();
        folded ^= terminal(&t, &a[..5], &a[5..14], &[h * v]);
    }
    assert_eq!(folded, answer);
    assert_eq!(answer, current);
    // Optional split point. The EVM may evaluate the last five terms up
    // front and check this complete preimage after replaying all coins.
    proof.push(current);
    proof.extend_from_slice(&a);
    assert_ne!(answer, wrong);
    println!(
        "Native reduced 320 -> 5, 6/6 quotient identities passed, {work:?} helper, changed claim refused"
    );
}

fn main() {
    let mut d = Vec::new();
    io::stdin().read_to_end(&mut d).unwrap();
    let mut it = d.chunks_exact(40).map(read);
    let mut take = |n| it.by_ref().take(n).collect::<Vec<_>>();
    let eta = take(1)[0];
    let alpha = take(1)[0];
    let z = take(14);
    let r = take(5);
    let native = take(1)[0];
    let bank = take(578);
    let y = take(512);
    let expected = take(512);
    let lanes = take(64);
    let result = take(1)[0];
    assert!(it.next().is_none());
    let lam = eq(&r);
    let rows = eq(&z[9..]);
    let cols = eq(&z[..9]);
    let mut powers = [E::ONE; 320];
    for i in 1..320 {
        powers[i] = powers[i - 1] * alpha;
    }
    let mut addressed = vec![E::ZERO; 512];
    for (s, w) in bank.iter().enumerate() {
        let mut p = *w;
        for j in 5 * s..5 * s + 5 {
            let addr = j / 192 * 256 + 64 + j % 192;
            let col = (addr & 255) * 2 + ((addr >> 8) & 1);
            addressed[col] ^= p * lam[flip(addr >> 9)];
            p = p.mul_y();
        }
    }
    let bank_claim = dot(&y, &addressed);
    let contribution = bank_claim * eta;
    let h = (0..512)
        .map(|j| {
            let w = cols[rot(j)];
            (0..32).fold(E::ZERO, |s, i| {
                s ^ lam[i] * direct(rows[flip(i)] * w, &powers)
            })
        })
        .collect::<Vec<_>>();
    assert!(
        h.iter()
            .zip(&addressed)
            .zip(&expected)
            .all(|((&a, &b), &v)| a ^ eta * b == v)
    );
    assert_eq!(dot(&y, &h) ^ contribution, native);
    // The EVM has already verified the bank contribution. Bind the
    // residual and every input to the remaining public equation.
    let mut transcript = b"JSP2/phi/v2".to_vec();
    for x in [alpha]
        .iter()
        .chain(&z)
        .chain(&r)
        .chain(&[native ^ contribution])
        .chain(&y[..72])
        .chain(&y[128..])
    {
        transcript.extend_from_slice(&x.to_bytes());
    }
    let mut seed = keccak::host_keccak256(&transcript);
    let mut proof = Vec::new();
    let (_, f, g, coins) = sc(&y, &h, &mut seed, &mut proof);
    let c = RingFrobCoeffs::new(&powers);
    let start = Instant::now();
    let val = terminal(&z, &r, &coins, c.coeffs());
    let dt = start.elapsed();

    assert_eq!(g, val);
    control(
        &z,
        &r,
        &coins,
        &powers,
        c.coeffs(),
        val,
        &mut seed,
        &mut proof,
    );
    assert_eq!(proof.len(), 170);
    if let Some(output) = std::env::args().nth(1) {
        let bytes: Vec<u8> = proof.iter().flat_map(|x| x.to_bytes()).collect();
        std::fs::write(output, bytes).unwrap();
        return;
    }
    assert_eq!(dot(&y, &eq(&coins)), f);
    assert_eq!(c.coeffs().iter().filter(|x| **x != E::ZERO).count(), 320);
    let alt = &powers[..64];
    let h2 = (0..512)
        .map(|j| {
            let w = cols[rot(j)];
            (0..32).fold(E::ZERO, |s, i| s ^ lam[i] * frob(rows[flip(i)] * w, alt))
        })
        .collect::<Vec<_>>();
    let (q2, f2, g2, coins2) = sc(&y, &h2, &mut seed, &mut proof);
    let begin = Instant::now();
    let val2 = terminal(&z, &r, &coins2, alt);
    let dt2 = begin.elapsed();
    assert_eq!(g2, val2);
    assert_eq!(q2, f2 * val2);
    assert_ne!(dot(&y, &h2) ^ contribution, native);
    let initial = |map: &dyn Fn(E) -> E| {
        lanes
            .iter()
            .enumerate()
            .fold(E::ZERO, |s, (i, &v)| s ^ map(v).mul_gf64(K(1 << i)))
    };
    assert_eq!(initial(&|x| direct(x, &powers)), result);
    let alt_sum = initial(&|x| frob(x, alt));
    let alt_short = (0..64)
        .map(|i| {
            let mut s = E::ZERO;
            for (j, &v) in lanes.iter().enumerate() {
                let mut v = v;
                for _ in 0..i {
                    v = v.square();
                }
                s ^= v.mul_gf64(K(1 << j));
            }
            powers[i] * s
        })
        .reduce(|a, b| a ^ b)
        .unwrap();
    assert_eq!(alt_sum, alt_short);
    println!(
        "native h[512], bank and final sigma matched. Unpermuted columns and row permutation reduced exactly; both column sumchecks passed. Native 320-term closing {:?}, proposed 64-term {:?}.",
        dt, dt2
    );
}
