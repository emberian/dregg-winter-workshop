//! Three-party evaluation of [`TensorProgram`] barriers on additive shares over `M31`.
//!
//! Every private node value `v` is held as `v = [v]_0 + [v]_1 + [v]_2` over `M31`. Linear nodes are local.
//! Everything else is exact (bit for bit equal to [`crate::program::run_clear`]) and built from three kinds
//! of dealt correlation:
//!
//! * **bit triples** `c = a & b`, XOR-shared, for GMW AND gates;
//! * **daBits**, one random bit shared both by XOR and additively over `M31`, to convert back;
//! * **matrix triples** `C = A B` over `M31`, for products of two private operands.
//!
//! Rounding shifts (requantization, the SGD step) and `Clip` first convert a shared `x` with `|x| <= RANGE`
//! into XOR shares of the 31 bits of `x + RANGE`: a carry-save step over the three arithmetic shares, a
//! Kogge-Stone adder and a conditional subtraction of `p`. The shift or the comparisons then run on the bits.
//!
//! ## Security
//! Semi-honest, dishonest majority: any two parties together see uniform shares, and every value opened
//! between parties is masked by a correlation of which each party knows only its own share. This rests on the
//! dealer ([`deal`]) being honest and colluding with no party, which holds when the dealer is the owner of
//! the data. Nothing here authenticates shares, so a deviating party can corrupt the result.
//!
//! The control flow never depends on a secret, so the dealer learns the exact correlation sequence by running
//! the evaluator once on zeros ([`plan`]).

use std::collections::HashMap;

use dragons_breath_core::field::{fadd, fmul, fneg, fsub, lift, matmul, Mat, Xof};

use crate::program::{NodeId, Op, TensorProgram, FRAC, RANGE};

pub const PARTIES: usize = 3;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MpcError(pub String);

impl std::fmt::Display for MpcError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for MpcError {}

fn err<T>(m: impl Into<String>) -> Result<T, MpcError> {
    Err(MpcError(m.into()))
}

/// One correlation request, in consumption order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Request {
    /// `words` 64-bit words of AND triples.
    Triple { words: usize },
    /// `n` daBits.
    DaBits { n: usize },
    /// `A (m x k)`, `B (k x n)`, `C = A B`.
    Matrix { m: usize, k: usize, n: usize },
}

pub struct Triple {
    pub a: Vec<u64>,
    pub b: Vec<u64>,
    pub c: Vec<u64>,
}

pub struct DaBits {
    pub xor: Vec<u64>,
    pub add: Vec<u32>,
}

pub struct MatTriple {
    pub a: Mat,
    pub b: Mat,
    pub c: Mat,
}

/// What a party is given: a PRG seed, and for party 0 the correction terms that make the correlations hold.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CorrShare {
    pub seed: [u8; 32],
    pub corrections: Vec<u8>,
}

/// A party's view of the dealt correlations.
pub struct Correlations {
    party: usize,
    prg: Xof,
    corrections: Vec<u8>,
    pos: usize,
}

fn words(prg: &mut Xof, n: usize) -> Vec<u64> {
    let mut b = vec![0u8; 8 * n];
    prg.bytes(&mut b);
    b.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}

fn field(prg: &mut Xof, n: usize) -> Vec<u32> {
    (0..n).map(|_| prg.m31()).collect()
}

impl Correlations {
    pub fn new(party: usize, share: CorrShare) -> Correlations {
        Correlations { party, prg: Xof::new(&[b"DRAGONSBREATH/MPC3/CORR/v1", &share.seed]), corrections: share.corrections, pos: 0 }
    }

    fn take(&mut self, n: usize) -> Result<&[u8], MpcError> {
        let Some(s) = self.corrections.get(self.pos..self.pos + n) else { return err("correlations exhausted") };
        self.pos += n;
        Ok(s)
    }
    fn take_words(&mut self, n: usize) -> Result<Vec<u64>, MpcError> {
        Ok(self.take(8 * n)?.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect())
    }
    fn take_field(&mut self, n: usize) -> Result<Vec<u32>, MpcError> {
        Ok(self.take(4 * n)?.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect())
    }

    pub fn triple(&mut self, n: usize) -> Result<Triple, MpcError> {
        let a = words(&mut self.prg, n);
        let b = words(&mut self.prg, n);
        let c = if self.party == 0 { self.take_words(n)? } else { words(&mut self.prg, n) };
        Ok(Triple { a, b, c })
    }
    pub fn dabits(&mut self, n: usize) -> Result<DaBits, MpcError> {
        let xor = words(&mut self.prg, n.div_ceil(64));
        let add = if self.party == 0 { self.take_field(n)? } else { field(&mut self.prg, n) };
        Ok(DaBits { xor, add })
    }
    pub fn matrix(&mut self, m: usize, k: usize, n: usize) -> Result<MatTriple, MpcError> {
        let a = Mat::from_vec(m, k, field(&mut self.prg, m * k));
        let b = Mat::from_vec(k, n, field(&mut self.prg, k * n));
        let c = if self.party == 0 { self.take_field(m * n)? } else { field(&mut self.prg, m * n) };
        Ok(MatTriple { a, b, c: Mat::from_vec(m, n, c) })
    }
}

/// The dealer: correlations for `requests`, one share per party, from `entropy` (fresh per session).
pub fn deal(requests: &[Request], entropy: &[u8; 32]) -> [CorrShare; 3] {
    let seeds: [[u8; 32]; 3] = std::array::from_fn(|p| {
        let mut s = [0u8; 32];
        Xof::new(&[b"DRAGONSBREATH/MPC3/DEAL/v1", entropy, &[p as u8]]).bytes(&mut s);
        s
    });
    let mut prgs: Vec<Xof> = seeds.iter().map(|s| Xof::new(&[b"DRAGONSBREATH/MPC3/CORR/v1", s])).collect();
    let mut cor = Vec::new();
    for r in requests {
        match *r {
            Request::Triple { words: n } => {
                let (mut a, mut b) = (vec![0u64; n], vec![0u64; n]);
                let mut c_rest = vec![0u64; n];
                for (p, prg) in prgs.iter_mut().enumerate() {
                    a.iter_mut().zip(words(prg, n)).for_each(|(x, y)| *x ^= y);
                    b.iter_mut().zip(words(prg, n)).for_each(|(x, y)| *x ^= y);
                    if p != 0 {
                        c_rest.iter_mut().zip(words(prg, n)).for_each(|(x, y)| *x ^= y);
                    }
                }
                for i in 0..n {
                    cor.extend_from_slice(&((a[i] & b[i]) ^ c_rest[i]).to_le_bytes());
                }
            }
            Request::DaBits { n } => {
                let mut bits = vec![0u64; n.div_ceil(64)];
                let mut rest = vec![0u32; n];
                for (p, prg) in prgs.iter_mut().enumerate() {
                    bits.iter_mut().zip(words(prg, n.div_ceil(64))).for_each(|(x, y)| *x ^= y);
                    if p != 0 {
                        rest.iter_mut().zip(field(prg, n)).for_each(|(x, y)| *x = fadd(*x, y));
                    }
                }
                for i in 0..n {
                    let bit = (bits[i / 64] >> (i % 64) & 1) as u32;
                    cor.extend_from_slice(&fsub(bit, rest[i]).to_le_bytes());
                }
            }
            Request::Matrix { m, k, n } => {
                let (mut a, mut b, mut c_rest) = (Mat::zeros(m, k), Mat::zeros(k, n), Mat::zeros(m, n));
                for (p, prg) in prgs.iter_mut().enumerate() {
                    a.add_assign(&Mat::from_vec(m, k, field(prg, m * k)));
                    b.add_assign(&Mat::from_vec(k, n, field(prg, k * n)));
                    if p != 0 {
                        c_rest.add_assign(&Mat::from_vec(m, n, field(prg, m * n)));
                    }
                }
                let mut c = matmul(&a, &b);
                c.sub_assign(&c_rest);
                c.d.iter().for_each(|v| cor.extend_from_slice(&v.to_le_bytes()));
            }
        }
    }
    let mut cor = Some(cor);
    std::array::from_fn(|p| CorrShare { seed: seeds[p], corrections: if p == 0 { cor.take().unwrap() } else { Vec::new() } })
}

/// What the evaluator needs from its surroundings.
pub trait Env {
    fn party(&self) -> usize;
    /// Publish this party's XOR share and return the XOR of all three.
    fn open_xor(&mut self, mine: &[u64]) -> Result<Vec<u64>, MpcError>;
    /// Publish this party's additive share and return the sum of all three.
    fn open_add(&mut self, mine: &[u32]) -> Result<Vec<u32>, MpcError>;
    fn triple(&mut self, words: usize) -> Result<Triple, MpcError>;
    fn dabits(&mut self, n: usize) -> Result<DaBits, MpcError>;
    fn matrix(&mut self, m: usize, k: usize, n: usize) -> Result<MatTriple, MpcError>;
    /// A share of `x W` (`x W^T` when `trans`) for the public weight of node `w`, given a share of `x`.
    fn contract(&mut self, node: NodeId, x: &Mat, w: NodeId, trans: bool) -> Result<Mat, MpcError>;
    /// Called with every node's share as it is produced.
    fn observe(&mut self, _node: NodeId, _share: &Mat) {}
}

// ---------------------------------------------------------------------------------------------
// Bit-sliced XOR shares
// ---------------------------------------------------------------------------------------------

/// `n` integers in bit-sliced form: `planes[i]` holds bit `i` of every one of them.
#[derive(Clone)]
struct Bits {
    n: usize,
    planes: Vec<Vec<u64>>,
}

impl Bits {
    fn slice(values: &[u64], width: usize) -> Bits {
        let n = values.len();
        let mut planes = vec![vec![0u64; n.div_ceil(64)]; width];
        for (j, &v) in values.iter().enumerate() {
            for (i, p) in planes.iter_mut().enumerate() {
                p[j / 64] |= (v >> i & 1) << (j % 64);
            }
        }
        Bits { n, planes }
    }
    fn zero(n: usize, width: usize) -> Bits {
        Bits { n, planes: vec![vec![0u64; n.div_ceil(64)]; width] }
    }
    /// The public constant `v`: party 0 holds it, the others hold zero.
    fn constant(party: usize, v: u64, n: usize, width: usize) -> Bits {
        let mut b = Bits::zero(n, width);
        if party == 0 {
            for (i, p) in b.planes.iter_mut().enumerate() {
                if v >> i & 1 == 1 {
                    p.iter_mut().for_each(|w| *w = !0);
                }
            }
        }
        b
    }
    fn resized(&self, width: usize) -> Bits {
        let mut b = self.clone();
        b.planes.resize(width, vec![0u64; self.n.div_ceil(64)]);
        b
    }
}

fn xor(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(x, y)| x ^ y).collect()
}

fn not(party: usize, a: &[u64]) -> Vec<u64> {
    if party == 0 {
        a.iter().map(|x| !x).collect()
    } else {
        a.to_vec()
    }
}

/// Elementwise AND of every pair, all in one round.
fn and_many<E: Env>(env: &mut E, pairs: &[(&[u64], &[u64])]) -> Result<Vec<Vec<u64>>, MpcError> {
    let total: usize = pairs.iter().map(|p| p.0.len()).sum();
    if total == 0 {
        return Ok(pairs.iter().map(|_| Vec::new()).collect());
    }
    let t = env.triple(total)?;
    let mut masked = Vec::with_capacity(2 * total);
    for (i, v) in pairs.iter().flat_map(|p| p.0).enumerate() {
        masked.push(v ^ t.a[i]);
    }
    for (i, v) in pairs.iter().flat_map(|p| p.1).enumerate() {
        masked.push(v ^ t.b[i]);
    }
    let open = env.open_xor(&masked)?;
    let (d, e) = open.split_at(total);
    let lead = env.party() == 0;
    let mut z = (0..total).map(|i| t.c[i] ^ (d[i] & t.b[i]) ^ (e[i] & t.a[i]) ^ if lead { d[i] & e[i] } else { 0 });
    Ok(pairs.iter().map(|p| z.by_ref().take(p.0.len()).collect()).collect())
}

/// `x + y mod 2^width` (Kogge-Stone).
fn add<E: Env>(env: &mut E, x: &Bits, y: &Bits) -> Result<Bits, MpcError> {
    let width = x.planes.len();
    debug_assert_eq!(width, y.planes.len());
    let p0: Vec<Vec<u64>> = (0..width).map(|i| xor(&x.planes[i], &y.planes[i])).collect();
    let mut g = {
        let pairs: Vec<(&[u64], &[u64])> = (0..width).map(|i| (&x.planes[i][..], &y.planes[i][..])).collect();
        and_many(env, &pairs)?
    };
    let mut p = p0.clone();
    let mut d = 1;
    while d < width {
        let out = {
            let mut pairs: Vec<(&[u64], &[u64])> = (d..width).map(|i| (&p[i][..], &g[i - d][..])).collect();
            pairs.extend((d..width).map(|i| (&p[i][..], &p[i - d][..])));
            and_many(env, &pairs)?
        };
        let (gs, ps) = out.split_at(width - d);
        for i in d..width {
            g[i] = xor(&g[i], &gs[i - d]);
            p[i] = ps[i - d].clone();
        }
        d *= 2;
    }
    let mut planes = p0;
    for i in 1..width {
        planes[i] = xor(&planes[i], &g[i - 1]);
    }
    Ok(Bits { n: x.n, planes })
}

/// XOR shares of the 31 bits of `x + RANGE`, from additive shares of `x` with `|x| <= RANGE`.
fn offset_bits<E: Env>(env: &mut E, x: &[u32]) -> Result<Bits, MpcError> {
    let me = env.party();
    let n = x.len();
    let own: Vec<u64> = x.iter().map(|&s| if me == 0 { fadd(s, RANGE as u32) } else { s } as u64).collect();
    let own = Bits::slice(&own, 33);
    let none = Bits::zero(n, 33);
    // carry-save over the three arithmetic shares s0, s1, s2: maj = ((s0^s2) & (s1^s2)) ^ s2
    let ac = if me == 0 || me == 2 { &own } else { &none };
    let bc = if me == 1 || me == 2 { &own } else { &none };
    let pairs: Vec<(&[u64], &[u64])> = (0..32).map(|i| (&ac.planes[i][..], &bc.planes[i][..])).collect();
    let both = and_many(env, &pairs)?;
    let mut carry = Bits::zero(n, 33);
    for i in 0..32 {
        carry.planes[i + 1] = if me == 2 { xor(&both[i], &own.planes[i]) } else { both[i].clone() };
    }
    let s = add(env, &own, &carry)?;
    // s mod (2^31 - 1): t = lo + hi, then subtract p exactly when t + 1 reaches 2^31
    let lo = Bits { n, planes: s.planes[..31].to_vec() }.resized(32);
    let hi = Bits { n, planes: s.planes[31..33].to_vec() }.resized(32);
    let t = add(env, &lo, &hi)?;
    let t1 = add(env, &t, &Bits::constant(me, 1, n, 32))?;
    let diff: Vec<Vec<u64>> = (0..31).map(|i| xor(&t.planes[i], &t1.planes[i])).collect();
    let pairs: Vec<(&[u64], &[u64])> = diff.iter().map(|d| (&t1.planes[31][..], &d[..])).collect();
    let sel = and_many(env, &pairs)?;
    Ok(Bits { n, planes: (0..31).map(|i| xor(&t.planes[i], &sel[i])).collect() })
}

/// Additive shares of the integers held in `b`.
fn to_additive<E: Env>(env: &mut E, b: &Bits) -> Result<Vec<u32>, MpcError> {
    let (n, w) = (b.n, b.planes.len());
    let per = n.div_ceil(64);
    let mut das = Vec::with_capacity(w);
    let mut masked = Vec::with_capacity(w * per);
    for plane in &b.planes {
        let d = env.dabits(n)?;
        masked.extend(xor(plane, &d.xor));
        das.push(d.add);
    }
    let open = env.open_xor(&masked)?;
    let lead = env.party() == 0;
    let mut out = vec![0u32; n];
    for i in 0..w {
        let scale = lift(1i64 << i);
        for j in 0..n {
            // b = c xor r = c + r - 2 c r, with c public
            let c = open[i * per + j / 64] >> (j % 64) & 1 == 1;
            let r = das[i][j];
            let share = if c { fadd(fneg(r), u32::from(lead)) } else { r };
            out[j] = fadd(out[j], fmul(scale, share));
        }
    }
    Ok(out)
}

fn sub_public<E: Env>(env: &E, mut x: Vec<u32>, v: i64) -> Vec<u32> {
    if env.party() == 0 {
        let v = lift(v);
        x.iter_mut().for_each(|a| *a = fsub(*a, v));
    }
    x
}

/// Shares of `floor((x + 2^(k-1)) / 2^k)` for `|x| <= RANGE` and `k >= 1`.
pub fn shift_round<E: Env>(env: &mut E, x: &[u32], k: u32) -> Result<Vec<u32>, MpcError> {
    if k == 0 {
        return err("shift by zero");
    }
    if k > 30 {
        // 2^(k-1) > RANGE, so the result is zero for every x in range
        return Ok(vec![0; x.len()]);
    }
    let u = offset_bits(env, x)?.resized(32);
    // x + 2^(k-1) = (u + 2^(k-1) + 1) - 2^30, and 2^k divides 2^30
    let c = Bits::constant(env.party(), (1u64 << (k - 1)) + 1, x.len(), 32);
    let t = add(env, &u, &c)?;
    let y = to_additive(env, &Bits { n: x.len(), planes: t.planes[k as usize..].to_vec() })?;
    Ok(sub_public(env, y, 1i64 << (30 - k)))
}

/// XOR share of `[u >= v]` for `u` of 31 bits and a public `0 <= v <= 2^31`.
fn at_least<E: Env>(env: &mut E, u: &Bits, v: u64) -> Result<Vec<u64>, MpcError> {
    let c = Bits::constant(env.party(), (1u64 << 31) - v, u.n, 32);
    let s = add(env, &u.resized(32), &c)?;
    Ok(s.planes[31].clone())
}

/// `lo, hi` restricted to what a value in range can be compared against.
fn clip_limits(lo: i64, hi: i64) -> Result<(i64, i64), MpcError> {
    if lo > hi || lo > RANGE || hi < -RANGE {
        return err("clip range lies outside the representable values");
    }
    Ok((lo.max(-RANGE), hi.min(RANGE)))
}

/// Shares of `clamp(x, lo, hi)`.
pub fn clip<E: Env>(env: &mut E, x: &[u32], lo: i64, hi: i64) -> Result<Vec<u32>, MpcError> {
    let (lo, hi) = clip_limits(lo, hi)?;
    let me = env.party();
    let (lo_u, hi_u) = ((lo + RANGE) as u64, (hi + RANGE) as u64);
    let u = offset_bits(env, x)?;
    let ge_lo = at_least(env, &u, lo_u)?;
    let below = not(me, &ge_lo);
    let above = at_least(env, &u, hi_u + 1)?;
    let (cl, ch) = (Bits::constant(me, lo_u, x.len(), 31), Bits::constant(me, hi_u, x.len(), 31));
    let dl: Vec<Vec<u64>> = (0..31).map(|i| xor(&u.planes[i], &cl.planes[i])).collect();
    let dh: Vec<Vec<u64>> = (0..31).map(|i| xor(&u.planes[i], &ch.planes[i])).collect();
    let mut pairs: Vec<(&[u64], &[u64])> = dl.iter().map(|d| (&below[..], &d[..])).collect();
    pairs.extend(dh.iter().map(|d| (&above[..], &d[..])));
    let sel = and_many(env, &pairs)?;
    let planes = (0..31).map(|i| xor(&xor(&u.planes[i], &sel[i]), &sel[31 + i])).collect();
    let y = to_additive(env, &Bits { n: x.len(), planes })?;
    Ok(sub_public(env, y, RANGE))
}

/// Shares of `if lo < x < hi { dy } else { 0 }`.
pub fn clip_vjp<E: Env>(env: &mut E, x: &[u32], dy: &[u32], lo: i64, hi: i64) -> Result<Vec<u32>, MpcError> {
    let me = env.party();
    let n = x.len();
    let u = offset_bits(env, x)?;
    let du = offset_bits(env, dy)?;
    let gt = if lo < -RANGE { Bits::constant(me, 1, n, 1).planes.remove(0) } else { at_least(env, &u, (lo.min(RANGE) + RANGE) as u64 + 1)? };
    let lt = if hi > RANGE {
        Bits::constant(me, 1, n, 1).planes.remove(0)
    } else {
        let ge = at_least(env, &u, (hi.max(-RANGE) + RANGE) as u64)?;
        not(me, &ge)
    };
    let inside = and_many(env, &[(&gt, &lt)])?.remove(0);
    // select between du and the encoding of zero
    let zero = Bits::constant(me, RANGE as u64, n, 31);
    let d: Vec<Vec<u64>> = (0..31).map(|i| xor(&du.planes[i], &zero.planes[i])).collect();
    let pairs: Vec<(&[u64], &[u64])> = d.iter().map(|d| (&inside[..], &d[..])).collect();
    let sel = and_many(env, &pairs)?;
    let planes = (0..31).map(|i| xor(&zero.planes[i], &sel[i])).collect();
    let y = to_additive(env, &Bits { n, planes })?;
    Ok(sub_public(env, y, RANGE))
}

/// Shares of `X Y` over `M31` for two shared operands, using one matrix triple.
fn product<E: Env>(env: &mut E, x: &Mat, y: &Mat) -> Result<Mat, MpcError> {
    let t = env.matrix(x.r, x.c, y.c)?;
    let (mut d, mut e) = (x.clone(), y.clone());
    d.sub_assign(&t.a);
    e.sub_assign(&t.b);
    let mut masked = d.d;
    masked.extend_from_slice(&e.d);
    let mut open = env.open_add(&masked)?;
    let e = Mat::from_vec(y.r, y.c, open.split_off(x.r * x.c));
    let d = Mat::from_vec(x.r, x.c, open);
    let mut z = t.c;
    z.add_assign(&matmul(&d, &t.b));
    z.add_assign(&matmul(&t.a, &e));
    if env.party() == 0 {
        z.add_assign(&matmul(&d, &e));
    }
    Ok(z)
}

// ---------------------------------------------------------------------------------------------
// Programs
// ---------------------------------------------------------------------------------------------

/// Whether every node of `prog` has a shared-evaluation rule. The `f64` barriers (`RmsNorm`, `SiLU`, `GeLU`,
/// `Softmax`, `RoPE` and their VJPs) have none.
pub fn check_supported(prog: &TensorProgram) -> Result<(), MpcError> {
    for (i, op) in prog.ops.iter().enumerate() {
        match op {
            Op::Input { .. }
            | Op::Param { .. }
            | Op::Public { .. }
            | Op::Contract { .. }
            | Op::MatMulPriv { .. }
            | Op::BatchedEinsum { .. }
            | Op::Add { .. }
            | Op::Sub { .. }
            | Op::Neg { .. }
            | Op::ClipVjp { .. }
            | Op::SgdUpdate { .. } => {}
            Op::Clip { lo, hi, .. } => {
                clip_limits(*lo, *hi)?;
            }
            other => return err(format!("node {i}: {other:?} has no shared evaluation")),
        }
    }
    Ok(())
}

fn requantize<E: Env>(env: &mut E, acc: Mat) -> Result<Mat, MpcError> {
    Ok(Mat::from_vec(acc.r, acc.c, shift_round(env, &acc.d, FRAC)?))
}

/// Evaluate `prog` on this party's shares of the `Input` and `Param` leaves; returns its share of every node
/// (`Public` nodes are left zero: weights are public and referenced only by contractions).
pub fn evaluate<E: Env>(env: &mut E, prog: &TensorProgram, leaves: &HashMap<NodeId, Mat>) -> Result<Vec<Mat>, MpcError> {
    check_supported(prog)?;
    let mut v: Vec<Mat> = Vec::with_capacity(prog.ops.len());
    for (i, op) in prog.ops.iter().enumerate() {
        let (r, c) = prog.shapes[i];
        let val = match op {
            Op::Public { .. } => Mat::zeros(r, c),
            Op::Input { .. } | Op::Param { .. } => match leaves.get(&i) {
                Some(m) if (m.r, m.c) == (r, c) => m.clone(),
                _ => return err(format!("leaf share {i} is missing or misshapen")),
            },
            Op::Contract { a, w, trans_w } => {
                let acc = env.contract(i, &v[*a], *w, *trans_w)?;
                if (acc.r, acc.c) != (r, c) {
                    return err(format!("contraction {i} returned {}x{}", acc.r, acc.c));
                }
                requantize(env, acc)?
            }
            Op::MatMulPriv { a, b, ta, tb } => {
                let x = if *ta { v[*a].transpose() } else { v[*a].clone() };
                let y = if *tb { v[*b].transpose() } else { v[*b].clone() };
                let acc = product(env, &x, &y)?;
                requantize(env, acc)?
            }
            Op::BatchedEinsum { a, b, batch, ta, tb } => {
                let (ar, br) = (v[*a].r / batch, v[*b].r / batch);
                let mut d = Vec::with_capacity(r * c);
                for j in 0..*batch {
                    let x = v[*a].rows(j * ar, (j + 1) * ar);
                    let y = v[*b].rows(j * br, (j + 1) * br);
                    let x = if *ta { x.transpose() } else { x };
                    let y = if *tb { y.transpose() } else { y };
                    d.extend(product(env, &x, &y)?.d);
                }
                requantize(env, Mat::from_vec(r, c, d))?
            }
            Op::Add { a, b } => {
                let mut m = v[*a].clone();
                m.add_assign(&v[*b]);
                m
            }
            Op::Sub { a, b } => {
                let mut m = v[*a].clone();
                m.sub_assign(&v[*b]);
                m
            }
            Op::Neg { a } => Mat::from_vec(r, c, v[*a].d.iter().map(|&x| fneg(x)).collect()),
            Op::Clip { a, lo, hi } => Mat::from_vec(r, c, clip(env, &v[*a].d, *lo, *hi)?),
            Op::ClipVjp { x, dy, lo, hi } => Mat::from_vec(r, c, clip_vjp(env, &v[*x].d, &v[*dy].d, *lo, *hi)?),
            Op::SgdUpdate { param, grad, lr_shift } => {
                let step = shift_round(env, &v[*grad].d, *lr_shift)?;
                Mat::from_vec(r, c, v[*param].d.iter().zip(step).map(|(&p, s)| fsub(p, s)).collect())
            }
            _ => return err("unsupported node"),
        };
        env.observe(i, &val);
        v.push(val);
    }
    Ok(v)
}

/// Records the correlation sequence of a program.
struct Planner<'a> {
    prog: &'a TensorProgram,
    log: Vec<Request>,
}

impl Env for Planner<'_> {
    fn party(&self) -> usize {
        1
    }
    fn open_xor(&mut self, mine: &[u64]) -> Result<Vec<u64>, MpcError> {
        Ok(vec![0; mine.len()])
    }
    fn open_add(&mut self, mine: &[u32]) -> Result<Vec<u32>, MpcError> {
        Ok(vec![0; mine.len()])
    }
    fn triple(&mut self, n: usize) -> Result<Triple, MpcError> {
        self.log.push(Request::Triple { words: n });
        Ok(Triple { a: vec![0; n], b: vec![0; n], c: vec![0; n] })
    }
    fn dabits(&mut self, n: usize) -> Result<DaBits, MpcError> {
        self.log.push(Request::DaBits { n });
        Ok(DaBits { xor: vec![0; n.div_ceil(64)], add: vec![0; n] })
    }
    fn matrix(&mut self, m: usize, k: usize, n: usize) -> Result<MatTriple, MpcError> {
        self.log.push(Request::Matrix { m, k, n });
        Ok(MatTriple { a: Mat::zeros(m, k), b: Mat::zeros(k, n), c: Mat::zeros(m, n) })
    }
    fn contract(&mut self, node: NodeId, _x: &Mat, _w: NodeId, _trans: bool) -> Result<Mat, MpcError> {
        let (r, c) = self.prog.shapes[node];
        Ok(Mat::zeros(r, c))
    }
}

/// The correlations an evaluation of `prog` consumes, in order.
pub fn plan(prog: &TensorProgram) -> Result<Vec<Request>, MpcError> {
    let zeros: HashMap<NodeId, Mat> = prog
        .ops
        .iter()
        .enumerate()
        .filter(|(_, o)| matches!(o, Op::Input { .. } | Op::Param { .. }))
        .map(|(i, _)| (i, Mat::zeros(prog.shapes[i].0, prog.shapes[i].1)))
        .collect();
    let mut p = Planner { prog, log: Vec::new() };
    evaluate(&mut p, prog, &zeros)?;
    Ok(p.log)
}

/// Split `m` into three uniform additive shares.
pub fn split(m: &Mat, rng: &mut Xof) -> [Mat; 3] {
    let a = Mat::rand(m.r, m.c, rng);
    let b = Mat::rand(m.r, m.c, rng);
    let mut c = m.clone();
    c.sub_assign(&a);
    c.sub_assign(&b);
    [a, b, c]
}

/// The sum of three shares.
pub fn reconstruct(s: [&Mat; 3]) -> Mat {
    let mut m = s[0].clone();
    m.add_assign(s[1]);
    m.add_assign(s[2]);
    m
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::{lora_step, run_clear, stencil, Demo, IMat, ONE};
    use std::sync::mpsc::{channel, Receiver, Sender};

    /// Three threads, channels for openings, local contraction (public weights are linear in the share).
    struct Local {
        me: usize,
        corr: Correlations,
        tx: Vec<Sender<Vec<u64>>>,
        rx: Vec<Receiver<Vec<u64>>>,
        weights: HashMap<NodeId, Mat>,
    }

    impl Local {
        fn swap(&mut self, mine: &[u64]) -> Vec<Vec<u64>> {
            self.tx.iter().for_each(|t| t.send(mine.to_vec()).unwrap());
            self.rx.iter().map(|r| r.recv().unwrap()).collect()
        }
    }

    impl Env for Local {
        fn party(&self) -> usize {
            self.me
        }
        fn open_xor(&mut self, mine: &[u64]) -> Result<Vec<u64>, MpcError> {
            Ok(self.swap(mine).iter().fold(mine.to_vec(), |a, b| xor(&a, b)))
        }
        fn open_add(&mut self, mine: &[u32]) -> Result<Vec<u32>, MpcError> {
            let wide: Vec<u64> = mine.iter().map(|&x| x as u64).collect();
            Ok(self.swap(&wide).iter().fold(mine.to_vec(), |a, b| a.iter().zip(b).map(|(&x, &y)| fadd(x, y as u32)).collect()))
        }
        fn triple(&mut self, n: usize) -> Result<Triple, MpcError> {
            self.corr.triple(n)
        }
        fn dabits(&mut self, n: usize) -> Result<DaBits, MpcError> {
            self.corr.dabits(n)
        }
        fn matrix(&mut self, m: usize, k: usize, n: usize) -> Result<MatTriple, MpcError> {
            self.corr.matrix(m, k, n)
        }
        fn contract(&mut self, _node: NodeId, x: &Mat, w: NodeId, trans: bool) -> Result<Mat, MpcError> {
            let w = &self.weights[&w];
            Ok(if trans { matmul(x, &w.transpose()) } else { matmul(x, w) })
        }
    }

    fn run3(prog: &TensorProgram, leaves: &HashMap<NodeId, IMat>) -> Vec<IMat> {
        let mut rng = Xof::new(&[b"mpc3-test"]);
        let mut shares: [HashMap<NodeId, Mat>; 3] = Default::default();
        let mut weights = HashMap::new();
        for (i, op) in prog.ops.iter().enumerate() {
            match op {
                Op::Input { .. } | Op::Param { .. } => {
                    for (p, s) in split(&leaves[&i].to_field(), &mut rng).into_iter().enumerate() {
                        shares[p].insert(i, s);
                    }
                }
                Op::Public { .. } => {
                    weights.insert(i, leaves[&i].to_field());
                }
                _ => {}
            }
        }
        let corr = deal(&plan(prog).unwrap(), &[3u8; 32]);
        let mut txs: Vec<Vec<Sender<Vec<u64>>>> = vec![Vec::new(), Vec::new(), Vec::new()];
        let mut rxs: Vec<Vec<Receiver<Vec<u64>>>> = vec![Vec::new(), Vec::new(), Vec::new()];
        for a in 0..3 {
            for b in 0..3 {
                if a != b {
                    let (t, r) = channel();
                    txs[a].push(t);
                    rxs[b].push(r);
                }
            }
        }
        let mut envs = Vec::new();
        for (p, (c, (tx, rx))) in corr.into_iter().zip(txs.into_iter().zip(rxs)).enumerate() {
            envs.push(Local { me: p, corr: Correlations::new(p, c), tx, rx, weights: weights.clone() });
        }
        let out: Vec<Vec<Mat>> = std::thread::scope(|s| {
            let hs: Vec<_> = envs.into_iter().zip(&shares).map(|(mut e, l)| s.spawn(move || evaluate(&mut e, prog, l).unwrap())).collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        (0..prog.ops.len()).map(|i| IMat::from_field(&reconstruct([&out[0][i], &out[1][i], &out[2][i]]))).collect()
    }

    fn assert_matches_clear(prog: &TensorProgram, leaves: &HashMap<NodeId, IMat>) {
        let clear = run_clear(prog, leaves).unwrap();
        let shared = run3(prog, leaves);
        for (i, op) in prog.ops.iter().enumerate() {
            if !matches!(op, Op::Public { .. }) {
                assert_eq!(shared[i], clear[i], "node {i} {op:?}");
            }
        }
    }

    /// Edge values of the representable range, then random ones.
    fn probe_values(bound: i64, n: usize, tag: &str) -> Vec<i64> {
        let mut x = Xof::new(&[b"probe", tag.as_bytes()]);
        let mut v = vec![0, 1, -1, bound, -bound, bound - 1, 1 - bound, 127, 128, -128, -129, 255, 256, -256, -257];
        v.retain(|a| a.abs() <= bound);
        while v.len() < n {
            let small = x.below(2) == 0;
            let b = if small { bound.min(5000) } else { bound };
            v.push(x.below(2 * b as u64 + 1) as i64 - b);
        }
        v
    }

    fn row(v: Vec<i64>) -> IMat {
        IMat { r: 1, c: v.len(), d: v }
    }

    #[test]
    fn shifts_and_clips_are_exact_over_the_whole_range() {
        let n = 200;
        let mut p = TensorProgram::new();
        let x = p.add(Op::Param { r: 1, c: n, bound: RANGE }).unwrap();
        for (lo, hi) in [(0, 1024), (-256, 256), (-RANGE, RANGE), (-5, -5), (i64::MIN / 2, 0), (0, i64::MAX / 2)] {
            p.add(Op::Clip { a: x, lo, hi }).unwrap();
        }
        let dy = p.add(Op::Input { r: 1, c: n, bound: RANGE }).unwrap();
        for (lo, hi) in [(-256, 256), (0, 1), (i64::MIN / 2, 100), (-100, i64::MAX / 2), (-RANGE, RANGE)] {
            p.add(Op::ClipVjp { x, dy, lo, hi }).unwrap();
        }
        let mut leaves = HashMap::new();
        let mut xs = probe_values(RANGE, n, "x");
        xs[20..32].copy_from_slice(&[-6, -5, -4, 99, 100, -100, -101, 1023, 1024, 1025, 2, -2]);
        leaves.insert(x, row(xs));
        leaves.insert(dy, row(probe_values(RANGE, n, "dy")));
        assert_matches_clear(&p, &leaves);

        for k in [1u32, 2, 8, 15, 29, 30, 31, 40] {
            let mut p = TensorProgram::new();
            let half = RANGE / 2;
            let w = p.add(Op::Param { r: 1, c: 64, bound: half }).unwrap();
            let g = p.add(Op::Input { r: 1, c: 64, bound: RANGE }).unwrap();
            p.add(Op::SgdUpdate { param: w, grad: g, lr_shift: k }).unwrap();
            let mut leaves = HashMap::new();
            leaves.insert(w, row(probe_values(half, 64, "w")));
            leaves.insert(g, row(probe_values(RANGE, 64, &format!("g{k}"))));
            assert_matches_clear(&p, &leaves);
        }
    }

    fn demo_matches(d: &Demo, steps: usize) {
        let mut leaves = d.leaves.clone();
        for _ in 0..steps {
            assert_matches_clear(&d.prog, &leaves);
            let v = run_clear(&d.prog, &leaves).unwrap();
            d.advance(&mut leaves, &v);
        }
    }

    #[test]
    fn lora_training_steps_and_stencil_match_clear() {
        demo_matches(&lora_step(4, 12, 3, 6).unwrap(), 3);
        demo_matches(&stencil(3, 4, 4, 3).unwrap(), 1);
    }

    #[test]
    fn batched_products_match_clear() {
        let mut p = TensorProgram::new();
        let a = p.add(Op::Param { r: 6, c: 4, bound: 2 * ONE }).unwrap();
        let b = p.add(Op::Param { r: 12, c: 5, bound: 2 * ONE }).unwrap();
        p.add(Op::BatchedEinsum { a, b, batch: 3, ta: false, tb: false }).unwrap();
        let mut leaves = HashMap::new();
        leaves.insert(a, IMat { r: 6, c: 4, d: probe_values(2 * ONE, 24, "a") });
        leaves.insert(b, IMat { r: 12, c: 5, d: probe_values(2 * ONE, 60, "b") });
        assert_matches_clear(&p, &leaves);
    }

    #[test]
    fn float_barriers_are_refused() {
        let d = crate::program::classifier(2, 8, 8, 3).unwrap();
        assert!(plan(&d.prog).is_err());
    }
}
