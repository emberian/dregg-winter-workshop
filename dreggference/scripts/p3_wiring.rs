//! One cubic sumcheck couples every GF320 product and its two wire forms.
//! The verifier computes transposed weights in full, including publication checks.
use p3_binary_field::{Poly64 as K, Poly192 as F};
use p3_binary_pcs::whir::{CommitmentParams, WeightedClaim, WeightedOpening, preset::keccak64};
use p3_keccak::Keccak256Hash;
use p3_multilinear_util::point::Point;
use std::io::{self, Read};
#[allow(dead_code)]
#[path = "../../dsig-v2/crates/dsig-solana-wire/src/keccak.rs"]
mod keccak;
use keccak::host_keccak256 as hash;

const N: usize = 8192;
const SOURCES: usize = 942;
const D: usize = 579;
const O: K = K::new(0);
const Z: F = F::new([O; 3]);
const I: F = F::new([K::new(1), O, O]);
type Row = [F; 15];

fn blend(a: &Row, b: &Row, t: F) -> Row {
    std::array::from_fn(|i| a[i] + (a[i] + b[i]) * t)
}
fn project(a: &[F], b: F) -> F {
    a.iter().rev().fold(Z, |x, &y| x * b + y)
}
fn product(row: &Row, b: F) -> F {
    let mut p = [Z; 9];
    for i in 0..5 {
        for j in 0..5 {
            p[i + j] += row[i] * row[j + 5]
        }
    }
    for i in (5..9).rev() {
        let k = p[i];
        p[i - 3] += k;
        p[i - 5] += k;
    }
    project(&p[..5], b)
}

fn draw(s: &mut [u8; 32], msg: &[F]) -> F {
    let mut wire = s.to_vec();
    for x in msg {
        for l in x.coefficients() {
            wire.extend_from_slice(&l.to_bits().to_le_bytes())
        }
    }
    *s = hash(&wire);
    F::new(std::array::from_fn(|j| {
        K::from_le_bytes(s[j * 8..][..8].try_into().unwrap())
    }))
}
fn eq(xs: &[F]) -> Vec<F> {
    let mut v = vec![I];
    for &x in xs {
        for i in 0..v.len() {
            let h = v[i] * x;
            v[i] += h;
            v.push(h)
        }
    }
    v
}
fn main() {
    let mut data = vec![];
    io::stdin().read_to_end(&mut data).unwrap();
    let honest = data[0] == 1;
    let mut rest = &data[4..];
    let mut take = |n| {
        let (a, b) = rest.split_at(n);
        rest = b;
        a
    };
    let root = take(33);
    let public: Vec<F> = take((SOURCES + D) * 40)
        .chunks_exact(8)
        .map(|k| F::from(K::from_le_bytes(k.try_into().unwrap())))
        .collect();
    let mut ix = || u16::from_le_bytes(take(2).try_into().unwrap()) as usize;
    let forms: Vec<Vec<usize>> = (0..2 * N + D)
        .map(|_| (0..ix()).map(|_| ix()).collect())
        .collect();
    let raw = take(7636 * 120);
    let packet = rest;
    let mut rows = vec![[Z; 15]; N];
    let mut words = vec![0u64; N * 16];
    for (i, x) in raw.chunks_exact(8).enumerate() {
        let v = K::from_le_bytes(x.try_into().unwrap());
        rows[i / 15][i % 15] = F::from(v);
        words[i / 15 * 16 + i % 15] = v.to_bits();
    }
    let pcs = keccak64::witness_commitment(
        23,
        &CommitmentParams {
            security_bits: 104,
            query_grinding: 0,
            log_inv_rate: 5,
            first_folding: 4,
            first_reduction: 2,
            folding: 4,
            commitment_ood: true,
        },
        1,
    )
    .unwrap();
    let sponge = || keccak64::Challenger::from_hasher(Vec::new(), Keccak256Hash);
    let mut prover = sponge();
    let (commit, witness) = pcs.commit(words, &mut prover).unwrap();
    assert_eq!(postcard::to_allocvec(&commit).unwrap(), root);
    // Commit public oracles and program as well as the actual row commitment.
    let mut seed = b"JSP2/products-and-wiring/control-v1".to_vec();
    seed.extend_from_slice(&hash(&data[4..data.len() - packet.len() - raw.len()]));
    seed.extend_from_slice(&hash(packet));
    let mut s = hash(&seed);
    let beta = draw(&mut s, &[]);
    let tau = draw(&mut s, &[]);
    let eta = draw(&mut s, &[]);
    let r: Vec<_> = (0..13).map(|_| draw(&mut s, &[])).collect();
    let mut e = eq(&r);
    let mut weights = vec![Z; SOURCES + N];
    let mut rhs = Z;
    for (i, source) in forms.iter().enumerate() {
        let h = e[i % N] * [I, tau, tau * tau][i / N];
        for &k in source {
            weights[k] += h;
        }
        if i >= 2 * N {
            let j = SOURCES + i - 2 * N;
            rhs += h * project(&public[5 * j..5 * j + 5], beta);
        }
    }
    for (c, &w) in public.chunks_exact(5).zip(&weights[..SOURCES]) {
        rhs += w * project(c, beta);
    }
    let mut wc = weights[SOURCES..].to_vec();
    let c = |v: &Row| project(&v[10..], beta);
    let g = |v: &Row| {
        product(v, beta) + c(v) + eta * (project(&v[..5], beta) + tau * project(&v[5..10], beta))
    };
    let eval = |v: &Row, e: F, w: F| e * g(v) + eta * w * c(v);
    let mut lhs = Z;
    for j in 0..N {
        assert_eq!(product(&rows[j], beta), c(&rows[j]));
        lhs += eval(&rows[j], e[j], wc[j]);
    }
    assert_eq!(lhs == eta * rhs, honest);
    println!(
        "projected equality: {}, commitment matches",
        lhs == eta * rhs
    );

    let start = s;
    let mut messages = vec![];
    let mut coins = vec![];
    for _ in 0..13 {
        let n = rows.len() / 2;
        let mut msg = [Z; 3];
        for i in 0..n {
            let j = 2 * i;
            let a = &rows[j];
            let b = &rows[j + 1];
            let delta = std::array::from_fn(|k| a[k] + b[k]);
            let (slope, dc) = (e[j] + e[j + 1], wc[j] + wc[j + 1]);
            let p2 = product(&delta, beta);
            msg[0] += eval(a, e[j], wc[j]);
            msg[1] += e[j] * p2 + slope * (g(a) + g(b) + p2) + eta * dc * c(&delta);
            msg[2] += slope * p2;
        }
        let t = draw(&mut s, &msg);
        messages.push(msg);
        coins.push(t);
        for i in 0..n {
            let j = 2 * i;
            rows[i] = blend(&rows[j], &rows[j + 1], t);
            e[i] = e[j] + t * (e[j] + e[j + 1]);
            wc[i] = wc[j] + t * (wc[j] + wc[j + 1]);
        }
        rows.truncate(n);
    }
    // Reconstruct the verifier's equality and wire weights at the closing point.
    let mut state = start;
    let mut claim = eta * rhs;
    let mut match_r = I;
    for (&r, msg) in r.iter().zip(&messages) {
        let t = draw(&mut state, msg);
        let [a, b, d] = *msg;
        claim = a + t * (claim + b + d + t * (b + t * d));
        match_r *= I + r + t;
    }
    let weight = weights[SOURCES..]
        .iter()
        .zip(eq(&coins))
        .fold(Z, |v, (&a, b)| v + a * b);
    assert_eq!((weight, match_r, state), (wc[0], e[0], s));
    let open = rows[0];
    let closed = eval(&open, match_r, weight) == claim;
    assert_eq!(closed, honest);

    // Even the all-zero table gives a true opening. It is the joint
    // sumcheck equation above that distinguishes the two executions.
    let mut columns = open.to_vec();
    columns.push(Z);
    let mut p = vec![];
    for i in 0..4 {
        let t = draw(&mut state, if i == 0 { &open } else { &[] });
        p.push(t);
        columns = columns
            .chunks_exact(2)
            .map(|v| v[0] + t * (v[0] + v[1]))
            .collect();
    }
    let high = Point::new(coins.iter().rev().chain(p.iter().rev()).copied().collect());
    let reading = WeightedClaim {
        opening: WeightedOpening {
            high,
            low_weights: (0..64).map(|i| F::from(K::new(1 << i))).collect(),
        },
        value: columns[0],
    };
    let claims = std::slice::from_ref(&reading);
    let opening = pcs.open(witness, claims, &[], &mut prover).unwrap();
    let bytes = postcard::to_allocvec(&opening).unwrap();
    let decoded: keccak64::OpeningProof = postcard::from_bytes(&bytes).unwrap();
    let mut verifier = sponge();
    pcs.observe(&commit, &mut verifier);
    assert!(pcs.verify(&commit, claims, &decoded, &mut verifier).is_ok());
    let zeros = bytes.iter().filter(|&&x| x == 0).count();
    println!(
        "WHIR verified, {} bytes, {} zeros, {} calldata floor for opening alone. Joint check: {closed}",
        bytes.len(),
        zeros,
        21000 + 40 * bytes.len() - 30 * zeros
    );
}
