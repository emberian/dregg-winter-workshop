//! Native and browser advice for one Plonky3 23-variable Boolean opening.
//! No access to the witness. Inputs are derived from the public recording.
//! The EVM verifies the reductions independently.

extern crate alloc;

use alloc::vec::Vec;
use p3_binary_field::{Poly64 as K, Poly192 as F};

const Z: F = F::new([K::new(0); 3]);
const I: F = F::new([K::new(1), K::new(0), K::new(0)]);
const DOMAIN: &[u8; 16] = b"P3Ring/native/v1";

/// Parse a recording of u32-LE length, message, 32-byte Keccak digest.
/// This is a prover-side convenience. Only the verifier replays the hashes.
/// Returns empty for invalid framing or an unsupported profile.
pub fn first_draws(trace: &[u8], rate: usize) -> Vec<u8> {
    let q = match rate {
        5 => [43, 31, 22],
        8 => [27, 22, 17],
        _ => return Vec::new(),
    };
    extract(trace, q, [4, 4, 4], 5, false)
        .map(|(draws, _)| draws)
        .unwrap_or_default()
}

/// The field draws of a recorded opening, and the raw index word of each
/// query in transcript order (the screen before release reads both). With
/// `grind`, each query phase first samples the 8 bytes of its grinding check.
pub(crate) fn extract<const N: usize>(
    mut trace: &[u8],
    q: [usize; N],
    folds: [usize; N],
    tail: usize,
    grind: bool,
) -> Option<(Vec<u8>, Vec<u64>)> {
    let mut out = Vec::with_capacity(768);
    let mut words = Vec::with_capacity(q.iter().sum());
    let mut read = |n: usize, queries: usize| -> Option<()> {
        let pow = if grind && queries > 0 { 8 } else { 0 };
        let skip = pow + queries * 8;
        let mut buffer = Vec::with_capacity(skip + 24 * n + 31);
        while buffer.len() < skip + 24 * n {
            let size = u32::from_le_bytes(trace.get(..4)?.try_into().ok()?) as usize;
            trace = trace.get(4..)?.get(size..)?;
            buffer.extend(trace.get(..32)?.iter().rev().copied());
            trace = trace.get(32..)?;
        }
        words.extend(
            buffer[pow..skip]
                .chunks_exact(8)
                .map(|b| u64::from_le_bytes(b.try_into().unwrap())),
        );
        out.extend_from_slice(&buffer[skip..skip + 24 * n]);
        Some(())
    };
    read(9, 0)?;
    read(1, 0)?;
    read(1, 0)?;
    for (round, count) in q.into_iter().enumerate() {
        for _ in 0..folds[round] {
            read(1, 0)?;
        }
        if round + 1 < N {
            read(1, 0)?;
            read(1, count)?;
        } else {
            read(0, count)?;
        }
    }
    for _ in 0..tail {
        read(1, 0)?;
    }
    (trace.is_empty() && out.len() == 24 * (9 + 2 * N + tail + folds.iter().sum::<usize>()))
        .then_some((out, words))
}

fn field(bytes: &[u8]) -> F {
    F::new(core::array::from_fn(|i| {
        K::from_le_bytes(bytes[8 * i..][..8].try_into().unwrap())
    }))
}
fn push(bytes: &mut Vec<u8>, x: F) {
    for limb in x.coefficients() {
        bytes.extend_from_slice(&limb.to_bits().to_le_bytes())
    }
}
fn twist(mut x: F, m: usize) -> F {
    for _ in 0..m {
        x = x * x;
    }
    x
}
fn cube(x: F) -> F {
    let [a, b, c] = x.coefficients();
    F::new([c, a + c, b])
}
struct Fixed<const HIGH: usize> {
    point: [F; HIGH],
    powers: [K; 6],
    inverse: K,
}
fn orbit<const HIGH: usize>(mut point: [F; HIGH]) -> Vec<Fixed<HIGH>> {
    let mut d = K::new(2);
    let mut inverse = K::new(5).invert_or_zero();
    (0..192)
        .map(|_| {
            let mut x = d;
            let powers = core::array::from_fn(|_| {
                let v = x;
                x = x * x;
                v
            });
            let item = Fixed {
                point,
                powers,
                inverse,
            };
            d = d * d;
            inverse = inverse * inverse;
            point = point.map(|x| x * x);
            item
        })
        .collect()
}

// Compose the 17 equality factors with the two cubic selector bits and
// six base selector bits. Each restriction to a line has degree at most 25.
fn evaluate<const HIGH: usize>(
    orbit: &[Fixed<HIGH>],
    start: usize,
    end: usize,
    values: &[F; 25],
) -> F {
    let (a, b) = (values[0], values[1]);
    let z0 = (I + a) * (I + b);
    let (mut z1, mut z2) = ((I + a) * b, a * (I + b));
    // All retained intervals start at a multiple of three.
    let mut low = [Z; 4];
    low[0] = I;
    for k in 0..2 {
        for j in 0..(1 << k) {
            let v = low[j] * values[7 - k];
            low[j] += v;
            low[j + (1 << k)] = v;
        }
    }
    for x in &values[2..6] {
        for v in &mut low {
            *v *= I + *x;
        }
    }
    let [a, b, c, d] = low;
    let mut result = Z;
    for item in &orbit[start..end] {
        let mut p = z0 + cube(cube(z1) + z2);
        (z1, z2) = (z1 + z2, z1);
        for (&x, &t) in item.point.iter().zip(&values[8..]) {
            p *= I + x + t;
        }
        let mut q = I;
        for (&x, &k) in values[2..8].iter().rev().zip(&item.powers) {
            q *= x + (I + x) * k;
        }
        // Dual basis correction for X^64 + X^4 + X^3 + X + 1.
        let v = item.powers[0];
        q += a + c + d + (b + c + (a + b + a * v) * v) * v;
        result += p * (q * item.inverse);
    }
    result
}

/// Input = value(24) || high point(408) || low point(144) || tensor(1536)
/// || 32 transcript draws(768), in raw little-endian limb order.
/// Output = initial weight(24) and six lines of 25 field elements each.
pub fn advice(input: &[u8], hash: impl Fn(&[u8]) -> [u8; 32]) -> Option<Vec<u8>> {
    if input.len() != 2880 {
        return None;
    }
    fold_advice::<17>(input, DOMAIN, (11..15).chain(17..21).chain(23..32), hash)
}

/// ExitP's opening: WHIR folds 5 (draws 11 to 15) over 23 first-tree
/// queries, then 4 (draws 18 to 21) over 17, then sends the last 6 (draws
/// 22 to 27); 28 field draws. Returns the draws and the raw index words.
pub(crate) fn exit_draws(trace: &[u8]) -> Option<(Vec<u8>, Vec<u64>)> {
    extract(trace, [23, 17], [5, 4], 6, true)
}

/// Input = value(24) || high point(360) || low point(144) || tensor(1536).
/// The opening's 15 packed variables fold as 5, 4 and the last 6.
pub fn exit_advice(
    opening: &[u8],
    trace: &[u8],
    hash: impl Fn(&[u8]) -> [u8; 32],
) -> Option<Vec<u8>> {
    if opening.len() != 2064 {
        return None;
    }
    let (draws, _) = exit_draws(trace)?;
    let input = [opening, &draws].concat();
    fold_advice::<15>(&input, b"P3Ring/exit5/v04", (11..16).chain(18..28), hash)
}

fn fold_advice<const HIGH: usize>(
    input: &[u8],
    domain: &[u8; 16],
    folds: impl DoubleEndedIterator<Item = usize>,
    hash: impl Fn(&[u8]) -> [u8; 32],
) -> Option<Vec<u8>> {
    let orbit = orbit::<HIGH>(core::array::from_fn(|j| field(&input[24 + 24 * j..])));
    // ExitP has one fewer equality factor. Unused coordinates of the
    // common degree-25 line evaluator stay zero.
    let mut xs = [Z; 25];
    let draw_start = (HIGH + 7) * 24 + 1536;
    for (x, j) in xs.iter_mut().zip((0..8).chain(folds.rev())) {
        *x = field(&input[draw_start + 24 * j..]);
    }
    let mut current = evaluate(&orbit, 0, 192, &xs);
    let mut out = Vec::with_capacity(3624);
    push(&mut out, current);
    let mut state = hash(&[&domain[..], input, &out].concat());
    let mut start = 0;
    for m in [96, 48, 24, 12, 6, 3] {
        start += m;
        let delta = xs.map(|x| x + twist(x, m));
        let at = |t: F| core::array::from_fn(|j| xs[j] + t * delta[j]);
        let v = evaluate(&orbit, start, start + m, &xs);
        let u = twist(current + v, m);
        let mut q = [Z; 24];
        for (j, y) in q.iter_mut().enumerate() {
            let t = K::new(j as u64 + 2);
            let p = evaluate(&orbit, start, start + m, &at(F::from(t)));
            *y = (p + v + (u + v) * t) * (t * (t + K::new(1))).invert_or_zero();
        }
        for i in 1..24 {
            for j in (i..24).rev() {
                q[j] = (q[j] + q[j - 1]) * K::new(((j + 2) ^ (j + 2 - i)) as u64).invert_or_zero();
            }
        }
        let previous = out.len();
        push(&mut out, v);
        for c in q {
            push(&mut out, c);
        }
        state = hash(&[&state[..], &out[previous..]].concat());
        let t = field(&state);
        let mut p = q[23];
        for j in (0..23).rev() {
            p = q[j] + (t + F::from(K::new(j as u64 + 2))) * p;
        }
        current = v + t * (u + v + (I + t) * p);
        xs = at(t);
    }
    (current == evaluate(&orbit, 189, 192, &xs)).then_some(out)
}
