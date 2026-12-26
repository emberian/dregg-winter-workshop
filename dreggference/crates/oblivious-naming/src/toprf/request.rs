// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact witness checks for the blinded request. A rejection-sampled
//! representation proof alone bounds responses, not the witness. In addition
//! we check the full quadratic system over Q_STREAM by VOLE-in-the-head.
//!
//! In each independent repetition seed i commits to a random vector v_i.
//! Publish d = w - sum v_i. Opening all seeds except h gives the verifier
//! z = h*d + sum (h-i)*v_i = a + h*w, where a = -sum i*v_i. For homogeneous
//! quadratic checks F, F(a+h*w,h) has leading coefficient F(w,1). Before h
//! is drawn, bind the constant and linear coefficients of a random linear
//! combination. An extra, uncorrected VOLE masks these two coefficients.
//! The verifier checks this line at h. Use independent batching coins after
//! all corrections are fixed, then derive all hidden indices together.
//! This is an experimental argument, without a QROM security reduction.
use super::*;
use dsig_field::keccak::{PI_SRC, RC12, RHO};

const PARTIES: usize = 128;
const REPS: usize = 22;
const INPUT: usize = 160 * 8;
const FLAGS: usize = 2 * (9 + 1) * TOPRF_RING_D;
const GATES: usize = 12 * (1280 + 320 + 1600 + 3200);
const START: usize = FLAGS + INPUT + 127;
const WIRES: usize = START + GATES;
const ROW: usize = WIRES * 8 + PARTIES * 32 + 16;
pub(super) const BYTES: usize = 32 + REPS * ROW;
type Seed = [u8; 32];
const DOMAIN: &[u8] = b"DRGTOPRF/EXACT/v3";

/// The fixed-width private input is the scope tag, handle with zero padding
/// and a length byte. The relation proves knowledge of an encoded input.
/// It does not attest ownership or enforce name registration policy.
pub(super) fn encode(scope: &[u8; 32], input: &[u8]) -> Zeroizing<[u8; 160]> {
    let mut x = Zeroizing::new([0; 160]);
    x[..32].copy_from_slice(scope);
    x[32..32 + input.len()].copy_from_slice(input);
    x[159] = input.len() as u8;
    x
}

const SUFFIX: [u64; 5] = [u64::from_le_bytes(*b"TOPRF-H3"), 0, 0, 0, 1 << 63];

pub(super) fn hash(x: &[u8; 160]) -> Zeroizing<[Signed; 6]> {
    let mut state = Zeroizing::new([0u64; 25]);
    for (word, bytes) in state.iter_mut().zip(x.chunks_exact(8)) {
        *word = u64::from_le_bytes(bytes.try_into().unwrap());
    }
    state[20..].copy_from_slice(&SUFFIX);
    dsig_field::keccak::keccak_p12(&mut state);
    Zeroizing::new(std::array::from_fn(|i| {
        std::array::from_fn(|j| H_BOUND * (1 - 2 * ((state[4 * i + j / 64] >> (j % 64)) & 1) as i64))
    }))
}

/// Shared circuit traversal for the private gate trace and homogeneous checks.
/// At point t a public one is represented by t. XOR(x,y) = x + y - 2xy.
struct Circuit<'a> {
    trace: &'a mut Vec<u64>,
    writing: bool,
    cursor: usize,
    t: u64,
    coin: u64,
    residual: u64,
}

impl Circuit<'_> {
    fn check(&mut self, value: u64) {
        self.residual = add_q(mul_q(self.residual, self.coin), value);
    }

    fn gate(&mut self, value: u64) -> u64 {
        if self.writing {
            self.trace.push(value);
        }
        let z = self.trace[self.cursor];
        self.cursor += 1;
        self.check(sub_q(value, mul_q(z, self.t)));
        z
    }

    fn xor(&mut self, a: u64, b: u64) -> u64 {
        let p = mul_q(a, b);
        self.gate(sub_q(mul_q(self.t, add_q(a, b)), add_q(p, p)))
    }

    fn permute(&mut self) -> Zeroizing<Vec<u64>> {
        let mut a = Zeroizing::new(self.trace[FLAGS..FLAGS + INPUT].to_vec());
        for word in SUFFIX {
            for j in 0..64 {
                a.push(((word >> j) & 1) * self.t);
            }
        }
        let mut c = Zeroizing::new([0; 320]);
        let mut b = Zeroizing::new([0; 1600]);
        for rc in RC12 {
            for k in 0..320 {
                c[k] = a[k];
                for j in 1..5 {
                    c[k] = self.xor(c[k], a[k + 320 * j]);
                }
            }
            for x in 0..5 {
                for j in 0..64 {
                    let d = self.xor(c[64 * ((x + 4) % 5) + j], c[64 * ((x + 1) % 5) + (j + 63) % 64]);
                    for y in 0..5 {
                        let k = 64 * (x + 5 * y) + j;
                        a[k] = self.xor(a[k], d);
                    }
                }
            }
            for (dst, src) in PI_SRC.into_iter().enumerate() {
                for j in 0..64 {
                    b[64 * dst + (j + RHO[src] as usize) % 64] = a[64 * src + j];
                }
            }
            for k in 0..1600 {
                let row = k / 320 * 320;
                let l = b[row + (k + 64) % 320];
                let r = b[row + (k + 128) % 320];
                let and = self.gate(mul_q(sub_q(self.t, l), r));
                a[k] = self.xor(b[k], and);
                if k < 64 && (rc >> k) & 1 == 1 {
                    a[k] = sub_q(self.t, a[k]);
                }
            }
        }
        debug_assert_eq!(self.cursor, WIRES);
        a
    }
}

pub(super) fn witness(short: &[Signed; 9], shift: usize, neg: bool, x: &[u8; 160]) -> Zeroizing<Vec<u64>> {
    let mut w = Zeroizing::new(Vec::with_capacity(WIRES));
    for &z in short.iter().flatten() {
        w.extend([u64::from(z == 1), u64::from(z == -1)]);
    }
    w.resize(FLAGS, 0);
    w[FLAGS - 512 + shift * 2 + neg as usize] = 1;
    for byte in x {
        for i in 0..8 {
            w.push(u64::from((byte >> i) & 1));
        }
    }
    w.extend((1u8..=127).map(|len| u64::from(len == x[159])));
    Circuit {
        trace: &mut w,
        writing: true,
        cursor: START,
        t: 1,
        coin: 0,
        residual: 0,
    }
    .permute();
    w
}

fn constraints(params: &ToprfPublicParams, b: &Blocks, z: &mut Vec<u64>, t: u64, coin: u64) -> u64 {
    let mut c = Circuit {
        trace: z,
        writing: false,
        cursor: START,
        t,
        coin,
        residual: 0,
    };
    for i in 0..START {
        let x = c.trace[i];
        c.check(mul_q(x, sub_q(x, t)));
    }
    let mut count = 0;
    for &x in &c.trace[FLAGS - 512..FLAGS] {
        count = add_q(count, x);
    }
    c.check(mul_q(t, sub_q(count, t)));
    // One length selector, tied to the final byte and zero padding.
    // All checks are homogeneous of degree two, including the public t.
    let mut end = 0;
    let mut len = 0;
    for j in 0..127 {
        for k in 0..8 {
            c.check(mul_q(end, c.trace[FLAGS + 8 * (32 + j) + k]));
        }
        let bit = c.trace[FLAGS + INPUT + j];
        end = add_q(end, bit);
        len = add_q(len, mul_q((j + 1) as u64, bit));
    }
    for k in 0..8 {
        len = sub_q(len, mul_q(1 << k, c.trace[FLAGS + 8 * 159 + k]));
    }
    c.check(mul_q(t, sub_q(end, t)));
    c.check(mul_q(t, len));
    let h = c.permute();
    let signed = |i: usize| RingPoly256 {
        coeffs: std::array::from_fn(|j| {
            let k = i * 512 + 2 * j;
            sub_q(c.trace[k], c.trace[k + 1])
        }),
    };
    let w: Vec<_> = (0..10).map(signed).collect();
    let ar = params.blind_product(&w[..3]);
    for i in 0..6 {
        let hi = RingPoly256 {
            coeffs: std::array::from_fn(|j| {
                let bit = h[i * 256 + j];
                mul_q(H_BOUND as u64, sub_q(t, add_q(bit, bit)))
            }),
        };
        let m = w[9].mul(&hi);
        for j in 0..256 {
            let linear = add_q(ar[i].coeffs[j], w[3 + i].coeffs[j]);
            let diff = sub_q(linear, mul_q(t, b[i].coeffs[j]));
            c.check(add_q(mul_q(t, diff), m.coeffs[j]));
        }
    }
    c.residual
}

fn commit(seed: &Seed, rep: u8, i: u8) -> Seed {
    tshake32(&[DOMAIN, b"leaf", &[rep, i], seed])
}

fn fields(seed: &Seed, rep: u8, i: u8, bytes: &mut [u8]) {
    // Eight-block SIMD stream, with fixed-size chunks so a single
    // expansion never needs its own worker pool.
    let mut stream = dsig_field::rng::XofRng::from_seed(tshake32(&[DOMAIN, b"expand", &[rep, i], seed]));
    for chunk in bytes.chunks_mut(56 * 136) {
        stream.fill(chunk);
    }
    // Rejection sampling at the 58-bit boundary. A replacement stream is
    // disjoint from the original XOF and from every other coordinate.
    for (j, chunk) in bytes.chunks_exact_mut(8).enumerate() {
        let mut v = u64::from_le_bytes(chunk.try_into().unwrap()) & ((1 << 58) - 1);
        let mut retry = 0u32;
        while v >= TOPRF_Q {
            let raw = tshake32(&[
                DOMAIN,
                b"retry",
                seed,
                &[rep, i],
                &(j as u32).to_le_bytes(),
                &retry.to_le_bytes(),
            ]);
            v = u64::from_le_bytes(raw[..8].try_into().unwrap()) & ((1 << 58) - 1);
            retry += 1;
        }
        chunk.copy_from_slice(&v.to_le_bytes());
    }
}

fn words(bytes: &[u8]) -> impl Iterator<Item = u64> + '_ {
    bytes.chunks_exact(8).map(|a| u64::from_le_bytes(a.try_into().unwrap()))
}

fn batching(root: &Seed, rep: u8) -> u64 {
    let x = tshake32(&[DOMAIN, b"batch", root, &[rep]]);
    u64::from_le_bytes(x[..8].try_into().unwrap()) % TOPRF_Q
}

fn challenges(root: &Seed, lines: &[u8]) -> [u8; REPS] {
    let mut h = [0; REPS];
    tshake_into(&[DOMAIN, b"open", root, lines], &mut h);
    h.map(|v| v & 127)
}

pub(super) fn prove(
    params: &ToprfPublicParams,
    b: &Blocks,
    statement: &Seed,
    secret: &Seed,
    w: &[u64],
) -> Vec<u8> {
    let mut seeds = Zeroizing::new(vec![0u8; REPS * PARTIES * 32]);
    tshake_into(&[DOMAIN, b"seeds", secret, statement], &mut seeds);
    let mut buf = Zeroizing::new(vec![0; (WIRES + 1) * 8]);
    let mut first = Vec::with_capacity(REPS * ROW);
    let mut masks = Vec::with_capacity(REPS);
    let mut extra = Zeroizing::new(Vec::with_capacity(REPS));
    for rep in 0..REPS {
        // Each sum fits in 72 bits, so reduce once after all parties.
        let mut av = Zeroizing::new(vec![0u128; WIRES + 1]);
        let mut dv = Zeroizing::new(vec![0u64; WIRES + 1]);
        for i in 0..PARTIES {
            let off = (rep * PARTIES + i) * 32;
            let seed = (&seeds[off..off + 32]).try_into().unwrap();
            first.extend(commit(seed, rep as u8, i as u8));
            fields(seed, rep as u8, i as u8, &mut buf);
            for (j, v) in words(&buf).enumerate() {
                av[j] += i as u128 * u128::from(v);
                dv[j] = add_q(dv[j], v);
            }
        }
        let reduce = |&v: &u128| neg_q((v % TOPRF_Q as u128) as u64);
        extra.push((reduce(&av[WIRES]), dv[WIRES]));
        for (j, &v) in w.iter().enumerate() {
            first.extend(sub_q(v, dv[j]).to_le_bytes());
        }
        masks.push(Zeroizing::new(av[..WIRES].iter().map(reduce).collect::<Vec<_>>()));
    }
    let root = tshake32(&[DOMAIN, b"commit", statement, &first]);
    let mut lines = Vec::new();
    for (rep, a) in masks.iter_mut().enumerate() {
        let coin = batching(&root, rep as u8);
        let c0 = constraints(params, b, a, 0, coin);
        for (v, &s) in a.iter_mut().zip(w) {
            *v = add_q(*v, s);
        }
        let c1 = sub_q(constraints(params, b, a, 1, coin), c0);
        lines.extend(add_q(c0, extra[rep].0).to_le_bytes());
        lines.extend(add_q(c1, extra[rep].1).to_le_bytes());
    }
    let hidden = challenges(&root, &lines);
    for (rep, row) in first.chunks_exact_mut(ROW - 16).enumerate() {
        for i in 0..PARTIES {
            if i == usize::from(hidden[rep]) {
                continue;
            }
            let off = (rep * PARTIES + i) * 32;
            row[i * 32..i * 32 + 32].copy_from_slice(&seeds[off..off + 32]);
        }
    }
    let mut proof = Vec::with_capacity(BYTES);
    proof.extend(root);
    proof.extend(lines);
    proof.extend(first);
    proof
}

pub(super) fn verify(params: &ToprfPublicParams, b: &Blocks, statement: &Seed, proof: &[u8]) -> bool {
    if proof.len() != BYTES {
        return false;
    }
    let root = proof[..32].try_into().unwrap();
    let (lines, rows) = proof[32..].split_at(REPS * 16);
    let hidden = challenges(root, lines);
    let mut first = rows.to_vec();
    for (rep, row) in first.chunks_exact_mut(ROW - 16).enumerate() {
        for i in 0..PARTIES {
            if i == usize::from(hidden[rep]) {
                continue;
            }
            let chunk = &mut row[i * 32..i * 32 + 32];
            let hash = commit((&*chunk).try_into().unwrap(), rep as u8, i as u8);
            chunk.copy_from_slice(&hash);
        }
    }
    if root != &tshake32(&[DOMAIN, b"commit", statement, &first]) {
        return false;
    }
    let mut buf = vec![0; (WIRES + 1) * 8];
    for (rep, row) in rows.chunks_exact(ROW - 16).enumerate() {
        let h = hidden[rep] as u64;
        let mut total = vec![0u128; WIRES + 1];
        let mut z = Vec::with_capacity(WIRES + 1);
        for v in words(&row[PARTIES * 32..]) {
            if v >= TOPRF_Q {
                return false;
            }
            z.push(mul_q(h, v));
        }
        z.push(0);
        for i in 0..PARTIES {
            if i == h as usize {
                continue;
            }
            let seed = (&row[i * 32..i * 32 + 32]).try_into().unwrap();
            fields(seed, rep as u8, i as u8, &mut buf);
            let factor = sub_q(h, i as u64);
            for (x, v) in total.iter_mut().zip(words(&buf)) {
                *x += u128::from(factor) * u128::from(v);
            }
        }
        for (x, v) in z.iter_mut().zip(total) {
            *x = add_q(*x, (v % TOPRF_Q as u128) as u64);
        }
        let extra = z.pop().unwrap();
        let mut line = words(&lines[rep * 16..]);
        let (a, b1) = (line.next().unwrap(), line.next().unwrap());
        if a >= TOPRF_Q || b1 >= TOPRF_Q {
            return false;
        }
        let check = constraints(params, b, &mut z, h, batching(root, rep as u8));
        if add_q(check, extra) != add_q(a, mul_q(h, b1)) {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nonzero_witness_matches_each_matrix_row_and_both_rotation_signs() {
        let p = ToprfCommitteeSetup::deal_deterministic(1, 1, 1, &[19; 32]).unwrap().public;
        let x = encode(&[17; 32], &[0xa5; 127]);
        let h = hash(&x);
        let short: [Signed; 9] = std::array::from_fn(|i| ternary(&[i as u8; 32]));
        for (shift, neg) in [(0, true), (1, false), (127, true), (255, false)] {
            let mut w = witness(&short, shift, neg, &x);
            let b = Box::new(std::array::from_fn(|i| {
                let m = RingPoly256::from_signed(&h[i]).mul_monomial(shift, neg);
                let mut sum = m.add(&RingPoly256::from_signed(&short[i + 3]));
                for j in 0..3 {
                    sum = sum.add(&p.crs[3 * i + j].mul(&RingPoly256::from_signed(&short[j])));
                }
                sum
            }));
            assert_eq!(constraints(&p, &b, &mut w, 1, 0xabc123), 0);
            let mut wrong = witness(&short, shift, !neg, &x);
            assert_ne!(constraints(&p, &b, &mut wrong, 1, 0xabc123), 0);
        }
    }

    #[test]
    fn arithmetization_checks_the_encoded_input_and_signed_shift() {
        let p = ToprfCommitteeSetup::deal_deterministic(1, 1, 1, &[11; 32])
            .unwrap()
            .public;
        let x = encode(&[4; 32], b"alice");
        let h = hash(&x);
        let mut w = witness(&[[0; 256]; 9], 255, true, &x);
        let mut b: Blocks = Box::new(std::array::from_fn(|i| {
            RingPoly256::from_signed(&h[i]).mul_monomial(255, true)
        }));
        let coin = 0x100001b3;
        assert_eq!(constraints(&p, &b, &mut w, 1, coin), 0);
        for index in [0, FLAGS - 1, FLAGS, START - 1, WIRES - 1] {
            w[index] ^= 1;
            assert_ne!(constraints(&p, &b, &mut w, 1, coin), 0);
            w[index] ^= 1;
        }
        let original = b[2].coeffs[3];
        for large in [1 << 20, 1 << 40] {
            b[2].coeffs[3] = large;
            assert_ne!(constraints(&p, &b, &mut w, 1, coin), 0);
            b[2].coeffs[3] = original;
        }
        let mut padded = x;
        padded[90] = 1;
        let mut bad = witness(&[[0; 256]; 9], 255, true, &padded);
        let h = hash(&padded);
        let encoded = Box::new(std::array::from_fn(|i| {
            RingPoly256::from_signed(&h[i]).mul_monomial(255, true)
        }));
        assert_ne!(constraints(&p, &encoded, &mut bad, 1, coin), 0);
    }
}
