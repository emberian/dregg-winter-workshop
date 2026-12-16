//! Prove a batch of supplied ordinary-map answers by sumchecking only
//! the child coordinates. All inputs are public. This does not check a PCS.
use p3_binary_field::{Poly64 as K, Poly192 as F};
use p3_keccak::Keccak256Hash;
use p3_symmetric::CryptographicHasher;
use std::{
    io::{Read, Write},
    time::Instant,
};

const Z: F = F::new([K::new(0); 3]);
const I: F = F::new([K::new(1), K::new(0), K::new(0)]);
const D: usize = 46;
fn at(i: usize) -> F {
    F::new([K::new(i as u64), K::new(0), K::new(0)])
}
fn field(b: &[u8]) -> F {
    F::new(std::array::from_fn(|i| {
        K::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap())
    }))
}
fn hash(b: &[u8]) -> [u8; 32] {
    Keccak256Hash.hash_slice(b)
}
fn pair(a: &[F], b: &[F], x: F) -> Vec<F> {
    a.iter().zip(b).map(|(&a, &b)| a + x * (a + b)).collect()
}
fn packed(x: F, basis: &[u8]) -> [u8; 32] {
    let mut out = [0; 32];
    for (i, w) in x.coefficients().iter().enumerate() {
        let mut bits = w.to_bits();
        while bits != 0 {
            let offset = (i * 64 + bits.trailing_zeros() as usize) * 32;
            for j in 0..32 {
                out[j] ^= basis[offset + j]
            }
            bits &= bits - 1;
        }
    }
    out
}
// Nodes are distinct polynomial-basis words. At distance k the
// denominator is the XOR of node indices, not the integer k.
fn interpolate(mut y: [F; D + 1]) -> [F; D + 1] {
    let inv: [F; 64] = std::array::from_fn(|i| at(i).invert_or_zero());
    for k in 1..=D {
        for j in (k..=D).rev() {
            y[j] = (y[j] + y[j - 1]) * inv[j ^ (j - k)];
        }
    }
    for k in (0..D).rev() {
        for j in k..D {
            y[j] += at(k) * y[j + 1]
        }
    }
    y
}
// Public relay entry. Bind all 46 coordinates by replaying the child
// transcript, and derive the 44 public projections before folding rows.
type Gate = (usize, usize, usize);
fn execute(x: &[F], program: &[Gate], c: usize, m: usize) -> [F; 2] {
    let mut regs = Vec::with_capacity(92 + program.len());
    regs.extend([Z, I]);
    regs.extend_from_slice(&x[..90]);
    for &(product, a, b) in program {
        regs.push(if product == 1 {
            regs[a] * regs[b]
        } else {
            regs[a] + regs[b]
        });
    }
    [regs[c], regs[m]]
}

fn public_row(packet: &[u8], vk: &[u8], salted: bool, payload: &mut Vec<u8>) -> Vec<F> {
    assert_eq!(packet.len(), 3192);
    // Only the child transcript changes. The shared certificate commits
    // to the resulting public points and uses the same wiring polynomial.
    let init: &[u8] = if salted { b"DWWP3S03\x04" } else { b"" };
    let next: &[u8] = if salted { b"DWWP3S03\x05" } else { b"" };
    let mut state = hash(&[init, vk, &packet[..384]].concat());
    let mut pos = 384;
    let mut draw = |len: usize| {
        state = hash(&[next, &state[..], &packet[pos..pos + len]].concat());
        pos += len;
        <[u8; 24]>::try_from(&state[..24]).unwrap()
    };
    for _ in 0..22 {
        draw(0);
    }
    let mut words = Vec::with_capacity(46);
    for j in 0..22 {
        words.push(draw(if j == 0 { 120 } else { 72 }));
    }
    let gamma = draw(72);
    draw(0);
    let selector = draw(24);
    for _ in 0..22 {
        words.push(draw(48));
    }
    words.extend([selector, gamma]);
    assert_eq!(pos, 3168);
    payload.extend_from_slice(words.as_flattened());
    payload.extend_from_slice(&packet[..352]);
    let mut row: Vec<F> = words.iter().map(|x| field(x)).collect();
    let mut weights = vec![I];
    for &coin in &row[..6] {
        for i in 0..weights.len() {
            let hi = weights[i] * coin;
            weights[i] += hi;
            weights.push(hi);
        }
    }
    for bytes in packet[..352].chunks_exact(8) {
        let mut bits = u64::from_le_bytes(bytes.try_into().unwrap());
        let mut val = Z;
        while bits != 0 {
            val += weights[bits.trailing_zeros() as usize];
            bits &= bits - 1;
        }
        row.push(val);
    }
    row
}

fn main() {
    // Internal test driver format. No caller-selected gates reach the EVM.
    let mut input = vec![];
    std::io::stdin().read_to_end(&mut input).unwrap();
    let mut data = input.as_slice();
    let mut take = |n| {
        let (part, rest) = data.split_at(n);
        data = rest;
        part
    };
    let mut num = || u32::from_be_bytes(take(4).try_into().unwrap()) as usize;
    let (n, c, m, count) = (num(), num(), num(), num());
    assert!([2, 4, 8, 16].contains(&n));
    let program: Vec<_> = take(count * 4)
        .chunks_exact(4)
        .map(|op| {
            let w = u32::from_be_bytes(op.try_into().unwrap()) as usize;
            (w >> 31, (w >> 16) & 32767, w & 32767)
        })
        .collect();
    let basis = take(192 * 32);
    let start = Instant::now();
    let mut args = std::env::args().skip(1);
    let (joint, salted) = match args.next().as_deref() {
        None => (false, false),
        Some("--joint") => (true, false),
        Some("--joint-s03") => (true, true),
        _ => panic!("expected --joint or --joint-s03"),
    };
    assert!(args.next().is_none());
    let mut outputs = Vec::new();
    let mut state: [u8; 32] = take(32).try_into().unwrap();
    let mut table: Vec<Vec<F>> = Vec::with_capacity(n);
    if joint {
        let vk = take(32);
        for _ in 0..n {
            let mut row = public_row(take(3192), vk, salted, &mut outputs);
            for answer in execute(&row, &program, c, m) {
                outputs.extend(packed(answer, basis));
                row.push(answer);
            }
            table.push(row);
        }
        let domain = b"DWW/P3/axis/v1";
        let mut header = [0u8; 96];
        header[32 - domain.len()..32].copy_from_slice(domain);
        header[32..64].copy_from_slice(&state);
        header[95] = n as u8;
        state = hash(&[&header[..], &outputs].concat());
    } else {
        for _ in 0..n {
            table.push(take(92 * 24).chunks_exact(24).map(field).collect());
        }
    }
    assert!(data.is_empty());
    let beta = field(&state);
    for row in &mut table {
        let matrix = row.pop().unwrap();
        row[90] = matrix + beta * row[90];
    }
    let eval = |x: &[F]| {
        let [constant, matrix] = execute(x, &program, c, m);
        matrix + beta * constant + x[90]
    };
    let mut rho = vec![];
    for _ in 0..n.ilog2() {
        state = hash(&state);
        rho.push(field(&state))
    }
    let mut claim = Z;
    for i in 0..rho.len() {
        let pairs = table.chunks_exact(2);
        let mut y = [Z; D + 1];
        for (j, p) in pairs.enumerate() {
            let weight = rho[i + 1..]
                .iter()
                .enumerate()
                .fold(I, |w, (k, &t)| if (j >> k) & 1 == 1 { w * t } else { w });
            for (node, v) in y.iter_mut().enumerate() {
                *v += weight * eval(&pair(&p[0], &p[1], at(node)));
            }
        }
        assert_eq!(claim, y[0] + rho[i] * y[1]);
        let coeff = interpolate(y);
        let mut round = state.to_vec();
        for x in coeff {
            round.extend(packed(x, basis))
        }
        outputs.extend_from_slice(&round[32..]);
        state = hash(&round);
        let r = field(&state);
        claim = coeff.iter().rev().fold(Z, |v, &x| x + r * v);
        table = table
            .chunks_exact(2)
            .map(|p| pair(&p[0], &p[1], r))
            .collect();
    }
    assert_eq!(claim, eval(&table[0]));
    eprintln!(
        "axis n={n} prover {:.3} ms",
        start.elapsed().as_secs_f64() * 1e3
    );
    std::io::stdout().write_all(&outputs).unwrap();
}
