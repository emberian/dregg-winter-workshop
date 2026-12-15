//! Same GF320 relation for the bit commitment and the word PCS.
use p3_binary_field::{Poly64 as K, Poly192 as F};
use p3_multilinear_util::point::Point;

#[allow(dead_code)]
#[path = "../../dsig-v2/crates/dsig-solana-wire/src/keccak.rs"]
mod keccak;
pub(super) use keccak::host_keccak256 as hash;

pub(super) const O: K = K::new(0);
pub(super) const Z: F = F::new([O; 3]);
pub(super) const I: F = F::new([K::new(1), O, O]);
pub(super) type Word = [K; 5];
type Row = [F; 15];

pub(super) fn word(bytes: &[u8]) -> Word {
    std::array::from_fn(|i| K::from_le_bytes(bytes[8 * i..][..8].try_into().unwrap()))
}
pub(super) fn plus(a: Word, b: Word) -> Word {
    std::array::from_fn(|i| a[i] + b[i])
}

// All products use the genuine quintic extension over the JSP2 base field,
// including after multilinear folding, when the coefficients lie in F.
pub(super) fn product<T: Copy + std::ops::Mul<Output = T> + std::ops::AddAssign>(
    a: &[T],
    b: &[T],
    zero: T,
) -> [T; 5] {
    let mut p = [zero; 9];
    for i in 0..5 {
        for j in 0..5 {
            p[i + j] += a[i] * b[j];
        }
    }
    for i in (5..9).rev() {
        let h = p[i];
        p[i - 5] += h;
        p[i - 3] += h;
    }
    p[..5].try_into().unwrap()
}

fn draw(state: &mut [u8; 32], msg: &[F]) -> F {
    let mut wire = state.to_vec();
    for x in msg {
        for limb in x.coefficients() {
            wire.extend_from_slice(&limb.to_bits().to_le_bytes())
        }
    }
    *state = hash(&wire);
    F::new(std::array::from_fn(|i| {
        K::from_le_bytes(state[i * 8..][..8].try_into().unwrap())
    }))
}

fn residual(row: &Row, beta: F, linear: bool) -> F {
    let c = product(&row[..5], &row[5..10], Z);
    (0..5).rev().fold(Z, |x, i| {
        x * beta + c[i] + if linear { row[i + 10] } else { Z }
    })
}

fn project(xs: &[F], beta: F) -> F {
    xs.iter().rev().fold(Z, |a, &b| a * beta + b)
}

// Verify a 3-coefficient-per-round proof. Only the final 15 openings are
// supplied separately. The caller still has to authenticate those openings.
fn verify(
    beta: F,
    eta: F,
    mut s: F,
    point: &[F],
    mut state: [u8; 32],
    proof: &[[F; 3]],
    open: &Row,
) -> bool {
    let mut eq = I;
    for (&r, msg) in point.iter().zip(proof) {
        let t = draw(&mut state, msg);
        eq *= I + r + t;
        let [a, c, d] = *msg;
        s = a + t * (s + c + d + t * (c + t * d));
    }
    eq * residual(open, beta, true) + eta * project(&open[10..], beta) == s
}

pub(super) fn field_bytes<'a>(values: impl IntoIterator<Item = &'a F>) -> Vec<u8> {
    values
        .into_iter()
        .flat_map(|x| {
            x.coefficients()
                .into_iter()
                .flat_map(|y| y.to_bits().to_le_bytes())
        })
        .collect()
}

pub(super) fn reduce(
    rows: &[[K; 15]],
    n: usize,
    packet: &[u8],
    root_bytes: &[u8],
    dot: bool,
) -> (Point<F>, F, Vec<u8>) {
    assert!(n.is_power_of_two() && n >= rows.len());
    let mut seed = if dot {
        assert_eq!(packet.len(), 23160 + 23344 + 40);
        assert_eq!(rows.len(), 571);
        b"JSP2/residual-dot/v1".to_vec()
    } else {
        b"JSP2/public-products/control/v1".to_vec()
    };
    seed.extend_from_slice(&hash(packet));
    seed.extend_from_slice(root_bytes);
    let mut state = hash(&seed);
    let beta = draw(&mut state, &[]);
    // The packet ends in the five claimed sum limbs. They and the
    // commitment precede both projection draws.
    let (eta, initial) = if dot {
        let eta = draw(&mut state, &[]);
        let sum = word(&packet[packet.len() - 40..]);
        let actual = rows
            .iter()
            .fold([O; 5], |v, r| plus(v, r[10..].try_into().unwrap()));
        assert_eq!(sum, actual);
        (eta, eta * project(&sum.map(F::from), beta))
    } else {
        (Z, Z)
    };
    let point: Vec<_> = (0..n.ilog2()).map(|_| draw(&mut state, &[])).collect();
    let start = state;
    let mut eq = vec![I];
    for &t in &point {
        for i in 0..eq.len() {
            let d = eq[i] * t;
            eq[i] += d;
            eq.push(d);
        }
    }
    let mut data: Vec<Row> = rows.iter().map(|row| row.map(F::from)).collect();
    data.resize(n, [Z; 15]);
    let mut proof = Vec::new();
    let mut challenges = Vec::new();
    while data.len() > 1 {
        let end = data.len() / 2;
        let mut msg = [Z; 3];
        for j in 0..end {
            let (a, b) = (&data[2 * j], &data[2 * j + 1]);
            let diff = std::array::from_fn(|k| a[k] + b[k]);
            let (e, h) = (eq[2 * j], eq[2 * j] + eq[2 * j + 1]);
            let p0 = residual(a, beta, true);
            let p2 = residual(&diff, beta, false);
            let p1 = residual(b, beta, true) + p0 + p2;
            msg[0] += e * p0 + eta * project(&a[10..], beta);
            msg[1] += e * p2 + h * p1;
            msg[2] += h * p2;
        }
        let t = draw(&mut state, &msg);
        challenges.push(t);
        proof.push(msg);
        for i in 0..end {
            let (a, b) = (data[2 * i], data[2 * i + 1]);
            data[i] = std::array::from_fn(|j| a[j] + t * (a[j] + b[j]));
            eq[i] = eq[2 * i] + t * (eq[2 * i] + eq[2 * i + 1]);
        }
        data.truncate(end);
        eq.truncate(end);
    }
    // Independent dense terminal oracle, deliberately not a PCS.
    let mut opening = [Z; 15];
    for (i, row) in rows.iter().enumerate() {
        let weight = challenges.iter().enumerate().fold(I, |v, (j, &x)| {
            v * if (i >> j) & 1 == 0 { I + x } else { x }
        });
        for k in 0..15 {
            opening[k] += weight * row[k]
        }
    }
    assert_eq!(opening, data[0]);
    assert!(verify(beta, eta, initial, &point, start, &proof, &opening));
    for i in 0..15 {
        let mut bad = opening;
        bad[i] += I;
        // A changed factor can still satisfy multiplication when its
        // counterpart vanishes. The endpoint must also be opened at
        // the committed root. In particular, do not assume a nonzero trace.
        assert_eq!(
            verify(beta, eta, initial, &point, start, &proof, &bad),
            eq[0] * (residual(&bad, beta, true) + residual(&opening, beta, true))
                + eta * (project(&bad[10..], beta) + project(&opening[10..], beta))
                == Z
        );
    }
    for i in 0..proof.len() * 3 {
        let mut bad = proof.clone();
        bad[i / 3][i % 3] += I;
        assert!(!verify(beta, eta, initial, &point, start, &bad, &opening));
    }
    // Combine 15 authenticated endpoints and one zero pad at a random
    // four-coordinate position after absorbing the alleged endpoints.
    let mut mixed = opening.to_vec();
    mixed.push(Z);
    let mut variables = Vec::new();
    for i in 0..4 {
        let x = draw(&mut state, if i == 0 { &opening } else { &[] });
        variables.push(x);
        mixed = mixed
            .chunks_exact(2)
            .map(|v| v[0] + x * (v[0] + v[1]))
            .collect();
    }
    let point = Point::new(
        challenges
            .iter()
            .rev()
            .chain(variables.iter().rev())
            .copied()
            .collect(),
    );
    let messages = field_bytes(proof.iter().flatten().chain(opening.iter()));
    (point, mixed[0], messages)
}
