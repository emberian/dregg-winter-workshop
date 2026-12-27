// SPDX-License-Identifier: AGPL-3.0-or-later
//! One high-arity reduction of a common relaxed Hadamard evaluation.
//!
//! The transcript runs on the host. The folded private witness must stay
//! inside the outer prover. A fold is neither a hiding proof nor spend
//! authorization. The single-fold check decides the accumulator only. For
//! exact input checks use verify_batch, including in a private decider.
//! See Dsig.Crypto.HighArityRingFold for the coordinate-fork experiment.
#![forbid(unsafe_code)]

use dsig_field::keccak::Shake256;
// These buffers have fixed length and are never resized. Use the slab's
// existing volatile wipe on both success and early error returns.
struct PrivateBuffer<T: Copy + Default>(Vec<T>);

impl<T: Copy + Default> Drop for PrivateBuffer<T> {
    fn drop(&mut self) {
        crate::streaming_vole::zeroize_slice(&mut self.0, T::default());
    }
}

/// FlowCurve Q1, distinct from dsig_field::fp::P (FlowCurve Q0).
pub const Q: u64 = (1 << 61) - 139_263;
const PSI: u64 = 0x1aa8_c38b_4bd5_0051;
pub const B: u64 = 8192;
pub const CHALLENGE_BOUND: u64 = 127;
pub const ROWS: usize = 3;
pub const MAX_ARITY: usize = 1024;
pub const MIN_ARITY: usize = 64;
const MAX_WIDTH: usize = 1 << 20;
const _: () = {
    let r = MAX_ARITY as u64 * CHALLENGE_BOUND * B;
    assert!(r * r < Q / 2 && r + r < Q);
};

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum FoldError {
    Shape,
    NonCanonical,
    Norm,
    Evaluation,
    Commitment,
    Sumcheck,
    Transcript,
    Opening,
}

type Result<T> = core::result::Result<T, FoldError>;

#[inline]
fn add(x: u64, y: u64) -> u64 {
    let v = x + y;
    if v >= Q { v - Q } else { v }
}

#[inline]
fn sub(x: u64, y: u64) -> u64 {
    if x < y { x + Q - y } else { x - y }
}

#[inline]
fn mul(x: u64, y: u64) -> u64 {
    // x*y < 2^122. Fold 2^61 = 139263 twice. The second result
    // is below 2^61 + 139263^2 and needs at most one subtraction.
    const MASK: u128 = (1 << 61) - 1;
    let z = x as u128 * y as u128;
    let z = (z & MASK) + (z >> 61) * 139_263;
    let z = ((z & MASK) + (z >> 61) * 139_263) as u64;
    if z >= Q { z - Q } else { z }
}

fn pow(mut x: u64, mut n: u64) -> u64 {
    let mut y = 1;
    while n != 0 {
        if n & 1 == 1 {
            y = mul(y, x);
        }
        x = mul(x, x);
        n >>= 1;
    }
    y
}

fn residue(x: i64) -> u64 {
    x.rem_euclid(Q as i64) as u64
}

fn word(s: &mut Shake256, x: u64) {
    s.update(&x.to_le_bytes());
}

fn sample(s: &mut Shake256) -> u64 {
    loop {
        let mut b = [0; 8];
        s.squeeze(&mut b);
        let x = u64::from_le_bytes(b) & ((1 << 61) - 1);
        if x < Q {
            return x;
        }
    }
}

fn digest(s: Shake256) -> [u8; 32] {
    let mut bytes = [0; 32];
    s.finalize_into(&mut bytes);
    bytes
}

/// Cooley-Tukey / Gentleman-Sande in FlowCurve's bit-reversed odd-root
/// order. Flat contiguous half-butterflies also work for the degree-64 subring.
struct Ntt {
    forward: Vec<u64>,
    inverse: Vec<u64>,
    scale: u64,
}

impl Ntt {
    fn new(d: usize) -> Self {
        let root = pow(PSI, (256 / d) as u64);
        let table = |psi| {
            (0..d)
                .map(|i| {
                    let j = i.reverse_bits() >> (usize::BITS - d.trailing_zeros());
                    pow(psi, j as u64)
                })
                .collect()
        };
        Self {
            forward: table(root),
            inverse: table(pow(root, Q - 2)),
            scale: pow(d as u64, Q - 2),
        }
    }

    fn forward(&self, a: &mut [u64]) {
        let mut half = a.len() / 2;
        while half > 0 {
            let start = a.len() / (2 * half);
            for (chunk, &z) in a.chunks_exact_mut(2 * half).zip(&self.forward[start..]) {
                let (l, r) = chunk.split_at_mut(half);
                for (x, y) in l.iter_mut().zip(r) {
                    let t = mul(z, *y);
                    *y = sub(*x, t);
                    *x = add(*x, t);
                }
            }
            half >>= 1;
        }
    }

    fn inverse(&self, a: &mut [u64]) {
        let mut half = 1;
        while half < a.len() {
            let start = a.len() / (2 * half);
            for (chunk, &z) in a.chunks_exact_mut(2 * half).zip(&self.inverse[start..]) {
                let (l, r) = chunk.split_at_mut(half);
                for (x, y) in l.iter_mut().zip(r) {
                    let t = sub(*x, *y);
                    *x = add(*x, *y);
                    *y = mul(t, z);
                }
            }
            half <<= 1;
        }
        for x in a {
            *x = mul(*x, self.scale);
        }
    }
}

/// A,B,C and a public linear coordinate at a common evaluation point.
/// Each sparse entry is (coefficient index, canonical weight).
pub type Forms = [Vec<(usize, u64)>; 4];

/// Pin seed, shape, forms and point at the receiver. No prover-supplied key.
pub struct RingKey {
    d: usize,
    width: usize,
    ntt: Ntt,
    matrix: Vec<u64>,
    forms: Forms,
    r: u64,
    id: [u8; 32],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelaxedRingInstance {
    pub cm: Vec<u64>,
    pub u_scalar: u64,
    pub x_pub: u64,
    pub r_pt: u64,
    pub v_claim: [u64; 3],
    pub error: u64,
}

impl RelaxedRingInstance {
    fn absorb(&self, s: &mut Shake256) {
        for &c in &self.cm {
            word(s, c);
        }
        for x in [self.u_scalar, self.x_pub, self.r_pt, self.error]
            .into_iter()
            .chain(self.v_claim)
        {
            word(s, x);
        }
    }

    fn product(&self) -> u64 {
        sub(
            mul(self.v_claim[0], self.v_claim[1]),
            mul(self.u_scalar, self.v_claim[2]),
        )
    }
}

/// Exact lifted norm, before any modular conversion. Fail early on a
/// single outlier, including i64::MIN, and never sum beyond the budget.
fn check_norm(w: &[i64], b: u64) -> Result<()> {
    let mut left = b
        .checked_mul(b)
        .filter(|&v| v < Q / 2)
        .ok_or(FoldError::Norm)?;
    for x in w {
        let v = x.unsigned_abs();
        if v > b {
            return Err(FoldError::Norm);
        }
        left = left.checked_sub(v * v).ok_or(FoldError::Norm)?;
    }
    Ok(())
}

impl RingKey {
    pub fn new(d: usize, cols: usize, seed: [u8; 32], r: u64, forms: Forms) -> Result<Self> {
        if !matches!(d, 64 | 256) || cols == 0 || cols > MAX_WIDTH / d {
            return Err(FoldError::Shape);
        }
        let width = d * cols;
        let mut s = Shake256::new();
        s.update(b"dsig/lf3/Q1/negacyclic/v1").update(&seed);
        for x in [d as u64, cols as u64, ROWS as u64, Q, B, CHALLENGE_BOUND, r] {
            word(&mut s, x);
        }
        if r >= Q {
            return Err(FoldError::NonCanonical);
        }
        for form in &forms {
            word(&mut s, form.len() as u64);
            for &(i, c) in form {
                if i >= width || c >= Q {
                    return Err(FoldError::Shape);
                }
                word(&mut s, i as u64);
                word(&mut s, c);
            }
        }
        let id = digest(s);
        let mut xof = Shake256::new();
        xof.update(b"dsig/lf3/matrix/v1").update(&id);
        let ntt = Ntt::new(d);
        let mut matrix: Vec<_> = (0..ROWS * width).map(|_| sample(&mut xof)).collect();
        for poly in matrix.chunks_exact_mut(d) {
            ntt.forward(poly);
        }
        Ok(Self {
            d,
            width,
            ntt,
            matrix,
            forms,
            r,
            id,
        })
    }

    pub fn width(&self) -> usize {
        self.width
    }
    pub fn commitment_bytes(&self) -> usize {
        ROWS * self.d * 8
    }

    fn commit(&self, w: &[i64]) -> Vec<u64> {
        let mut a = PrivateBuffer(w.iter().copied().map(residue).collect::<Vec<_>>());
        for p in a.0.chunks_exact_mut(self.d) {
            self.ntt.forward(p);
        }
        let mut cm = vec![0; ROWS * self.d];
        for (out, row) in cm
            .chunks_exact_mut(self.d)
            .zip(self.matrix.chunks_exact(self.width))
        {
            for (p, v) in row.chunks_exact(self.d).zip(a.0.chunks_exact(self.d)) {
                for ((c, x), y) in out.iter_mut().zip(p).zip(v) {
                    *c = add(*c, mul(*x, *y));
                }
            }
            self.ntt.inverse(out);
        }
        cm
    }

    pub fn ajtai_commit(&self, w: &[i64]) -> Result<Vec<u64>> {
        if w.len() != self.width {
            return Err(FoldError::Shape);
        }
        check_norm(w, B)?;
        Ok(self.commit(w))
    }

    fn eval(&self, w: &[i64]) -> [u64; 4] {
        self.forms
            .each_ref()
            .map(|f| f.iter().fold(0, |v, &(i, c)| add(v, mul(c, residue(w[i])))))
    }

    /// Construct a row with the externally specified relaxation and public input.
    pub fn instance(
        &self,
        w: &[i64],
        u_scalar: u64,
        x_pub: u64,
        error: u64,
    ) -> Result<RelaxedRingInstance> {
        let cm = self.ajtai_commit(w)?;
        let [a, b, c, x] = self.eval(w);
        if x != x_pub {
            return Err(FoldError::Evaluation);
        }
        let inst = RelaxedRingInstance {
            cm,
            u_scalar,
            x_pub,
            r_pt: self.r,
            v_claim: [a, b, c],
            error,
        };
        self.public_check(&inst)?;
        Ok(inst)
    }

    fn public_check(&self, x: &RelaxedRingInstance) -> Result<()> {
        if x.cm.len() != self.d * ROWS || x.r_pt != self.r {
            return Err(FoldError::Shape);
        }
        if x.cm.iter().chain(&x.v_claim).any(|&c| c >= Q)
            || [x.u_scalar, x.x_pub, x.error].iter().any(|&c| c >= Q)
        {
            return Err(FoldError::NonCanonical);
        }
        if x.product() != x.error {
            return Err(FoldError::Evaluation);
        }
        Ok(())
    }

    fn open(&self, x: &RelaxedRingInstance, w: &[i64], bound: u64) -> Result<()> {
        if w.len() != self.width {
            return Err(FoldError::Shape);
        }
        check_norm(w, bound)?;
        let [a, b, c, h] = self.eval(w);
        if [a, b, c] != x.v_claim || h != x.x_pub {
            return Err(FoldError::Evaluation);
        }
        if self.commit(w) != x.cm {
            return Err(FoldError::Commitment);
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Default)]
struct Point([u64; 6]);

impl Point {
    fn blend(self, y: Self, t: u64) -> Self {
        Self(core::array::from_fn(|i| {
            add(self.0[i], mul(t, sub(y.0[i], self.0[i])))
        }))
    }
    fn score(self) -> u64 {
        let [weight, a, b, u, c, e] = self.0;
        mul(weight, sub(sub(mul(a, b), mul(u, c)), e))
    }
}

fn round_message(points: &[Point]) -> [u64; 4] {
    let mut message = [0; 4];
    for pair in points.chunks(2) {
        let right = pair.get(1).copied().unwrap_or_default();
        for (t, slot) in message.iter_mut().enumerate() {
            *slot = add(*slot, pair[0].blend(right, t as u64).score());
        }
    }
    message
}

fn reduce(points: &mut Vec<Point>, t: u64) -> u64 {
    let n = points.len().div_ceil(2);
    let mut total = 0;
    for i in 0..n {
        let x = points[2 * i].blend(points.get(2 * i + 1).copied().unwrap_or_default(), t);
        total = add(total, x.score());
        points[i] = x;
    }
    points.truncate(n);
    total
}

/// One relaxed instance and one log-sized cubic transcript. No private
/// opening or per-spend proofs are included.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FoldProof {
    pub folded: RelaxedRingInstance,
    pub rounds: Vec<[u64; 4]>,
    pub root: [u8; 32],
}

impl FoldProof {
    /// Canonical outer statement, including the ordered input root.
    pub fn outer_words(&self) -> Vec<u64> {
        let mut words = vec![self.folded.cm.len() as u64, self.rounds.len() as u64];
        words.extend(
            self.root
                .chunks_exact(8)
                .map(|x| u64::from_le_bytes(x.try_into().unwrap())),
        );
        words.extend(&self.folded.cm);
        words.extend([
            self.folded.u_scalar,
            self.folded.x_pub,
            self.folded.r_pt,
            self.folded.error,
        ]);
        words.extend(self.folded.v_claim);
        words.extend(self.rounds.iter().flatten().copied());
        words
    }
}

/// Not serializable or Debug. Keep this inside the private decider.
pub struct FoldOutput {
    pub proof: FoldProof,
    opening: PrivateBuffer<i64>,
}

impl FoldOutput {
    pub fn private_opening(&self) -> &[i64] {
        &self.opening.0
    }
}

fn begin(
    key: &RingKey,
    context: &[u8; 32],
    xs: &[RelaxedRingInstance],
) -> Result<([u8; 32], Vec<i64>)> {
    if !(MIN_ARITY..=MAX_ARITY).contains(&xs.len()) {
        return Err(FoldError::Shape);
    }
    let mut s = Shake256::new();
    s.update(b"dsig/lf3/batch/v1")
        .update(&key.id)
        .update(context);
    word(&mut s, xs.len() as u64);
    for x in xs {
        key.public_check(x)?;
        x.absorb(&mut s);
    }
    let root = digest(s);
    let mut coins = Shake256::new();
    coins.update(b"dsig/lf3/alpha/v1").update(&root);
    let mut alpha = Vec::with_capacity(xs.len());
    // Uniform signed scalars +-1..126. A coordinate fork can reach 127.
    while alpha.len() < xs.len() {
        let mut v = [0];
        coins.squeeze(&mut v);
        if v[0] < 252 {
            let i = i64::from(v[0]);
            alpha.push(if i < 126 { i - 126 } else { i - 125 });
        }
    }
    Ok((root, alpha))
}

fn combine_public(key: &RingKey, xs: &[RelaxedRingInstance], alpha: &[i64]) -> RelaxedRingInstance {
    let mut out = RelaxedRingInstance {
        cm: vec![0; ROWS * key.d],
        u_scalar: 0,
        x_pub: 0,
        r_pt: key.r,
        v_claim: [0; 3],
        error: 0,
    };
    for (x, &a) in xs.iter().zip(alpha) {
        let a = residue(a);
        let acc = |s: &mut u64, t: u64| *s = add(*s, mul(a, t));
        for (s, &t) in out.cm.iter_mut().zip(&x.cm) {
            acc(s, t);
        }
        for (s, t) in out.v_claim.iter_mut().zip(x.v_claim) {
            acc(s, t);
        }
        acc(&mut out.u_scalar, x.u_scalar);
        acc(&mut out.x_pub, x.x_pub);
    }
    out.error = out.product();
    out
}

/// All rows are public. Replay each cubic exactly on the shrinking table,
/// including at the freshly drawn challenge. No inverse in R_q is needed.
fn sumcheck(root: &[u8; 32], xs: &[RelaxedRingInstance], alpha: &[i64]) -> Result<Vec<[u64; 4]>> {
    let mut points: Vec<_> = xs
        .iter()
        .zip(alpha)
        .map(|(x, &w)| {
            let [a, b, c] = x.v_claim;
            Point([residue(w), a, b, x.u_scalar, c, x.error])
        })
        .collect();
    let mut ch = Shake256::new();
    ch.update(b"dsig/lf3/cubic/v1").update(root);
    let mut claim = 0;
    let mut messages = Vec::new();
    while points.len() > 1 {
        let m = round_message(&points);
        if add(m[0], m[1]) != claim {
            return Err(FoldError::Sumcheck);
        }
        for x in m {
            word(&mut ch, x);
        }
        let t = sample(&mut ch.clone());
        word(&mut ch, t);
        claim = reduce(&mut points, t);
        messages.push(m);
    }
    if points[0].score() != claim {
        return Err(FoldError::Sumcheck);
    }
    Ok(messages)
}

fn private_mix<W: AsRef<[i64]>>(
    key: &RingKey,
    xs: &[RelaxedRingInstance],
    ws: &[W],
    alpha: &[i64],
) -> Result<PrivateBuffer<i64>> {
    if ws.len() != xs.len() {
        return Err(FoldError::Shape);
    }
    let mut z = PrivateBuffer(vec![0; key.width]);
    for ((x, w), &a) in xs.iter().zip(ws).zip(alpha) {
        let w = w.as_ref();
        key.open(x, w, B)?;
        // Every partial sum is bounded by M * 127 * B < 2^31.
        for (s, &c) in z.0.iter_mut().zip(w) {
            *s += a * c;
        }
    }
    Ok(z)
}

fn radius(n: usize) -> u64 {
    n as u64 * CHALLENGE_BOUND * B
}

pub struct HighArityProver<'a> {
    pub key: &'a RingKey,
    pub context: [u8; 32],
}

impl HighArityProver<'_> {
    pub fn fold_batch<W: AsRef<[i64]>>(
        &self,
        instances: &[RelaxedRingInstance],
        witnesses: &[W],
    ) -> Result<FoldOutput> {
        let (root, alpha) = begin(self.key, &self.context, instances)?;
        let opening = private_mix(self.key, instances, witnesses, &alpha)?;
        let rounds = sumcheck(&root, instances, &alpha)?;
        let folded = combine_public(self.key, instances, &alpha);
        self.key
            .open(&folded, &opening.0, radius(instances.len()))?;
        Ok(FoldOutput {
            proof: FoldProof {
                folded,
                rounds,
                root,
            },
            opening,
        })
    }
}

pub struct HighArityVerifier<'a> {
    pub key: &'a RingKey,
    pub context: [u8; 32],
}

/// A host-checked public transcript with a private opening still due.
/// The immutable borrows bind the coefficients to these exact statements.
/// An outer verifier must fix the same public data and coefficients.
#[must_use = "the private opening is still due"]
pub struct FoldObligation<'a> {
    key: &'a RingKey,
    xs: &'a [RelaxedRingInstance],
    proof: &'a FoldProof,
    alpha: Vec<i64>,
}

impl FoldObligation<'_> {
    pub fn coefficients(&self) -> &[i64] {
        &self.alpha
    }

    /// Arithmetic only, with a pre-expanded key. No transcript or XOF.
    pub fn check_opening(&self, z: &[i64]) -> Result<()> {
        self.key.open(&self.proof.folded, z, radius(self.xs.len()))
    }

    /// The individual and aggregate opening equations, including all
    /// integer bounds. No calls to the transcript from this point on.
    pub fn check_batch<W: AsRef<[i64]>>(&self, ws: &[W], z: &[i64]) -> Result<()> {
        let expected = private_mix(self.key, self.xs, ws, &self.alpha)?;
        if expected.0.as_slice() != z {
            return Err(FoldError::Opening);
        }
        self.check_opening(z)
    }
}

impl<'k> HighArityVerifier<'k> {
    /// Host part of verification. The result alone proves no private fact.
    pub fn prepare<'a>(
        &self,
        xs: &'a [RelaxedRingInstance],
        proof: &'a FoldProof,
    ) -> Result<FoldObligation<'a>>
    where
        'k: 'a,
    {
        let (root, alpha) = begin(self.key, &self.context, xs)?;
        if root != proof.root || combine_public(self.key, xs, &alpha) != proof.folded {
            return Err(FoldError::Transcript);
        }
        if sumcheck(&root, xs, &alpha)? != proof.rounds {
            return Err(FoldError::Sumcheck);
        }
        Ok(FoldObligation {
            key: self.key,
            xs,
            proof,
            alpha,
        })
    }

    /// Decide only the folded opening. No claim of knowledge of each
    /// short input follows from one small-scalar transcript.
    pub fn verify_fold(
        &self,
        xs: &[RelaxedRingInstance],
        proof: &FoldProof,
        z: &[i64],
    ) -> Result<()> {
        self.prepare(xs, proof)?.check_opening(z)
    }

    /// Full private relation for an outer prover with all openings.
    pub fn verify_batch<W: AsRef<[i64]>>(
        &self,
        xs: &[RelaxedRingInstance],
        ws: &[W],
        proof: &FoldProof,
        z: &[i64],
    ) -> Result<()> {
        self.prepare(xs, proof)?.check_batch(ws, z)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture(d: usize, n: usize) -> (RingKey, Vec<RelaxedRingInstance>, Vec<Vec<i64>>) {
        let key = RingKey::new(
            d,
            4,
            [15; 32],
            11,
            [
                vec![(0, 1)],
                vec![(d, 1)],
                vec![(2 * d, 1)],
                vec![(3 * d, 1)],
            ],
        )
        .unwrap();
        let mut xs = Vec::new();
        let mut ws = Vec::new();
        for i in 0..n {
            let mut w = vec![0; key.width()];
            w[0] = i as i64 % 29 - 13;
            w[d] = i as i64 % 31 - 10;
            w[2 * d] = w[0] * w[d];
            w[3 * d] = i as i64;
            w[d - 1] = -(i as i64) - 1;
            w[3 * d + 17] = 17;
            xs.push(key.instance(&w, 1, i as u64, 0).unwrap());
            ws.push(w);
        }
        (key, xs, ws)
    }

    #[test]
    fn lean_commitment_and_sumcheck_kats() {
        let mut key = RingKey::new(64, 1, [0; 32], 0, Default::default()).unwrap();
        key.matrix.fill(0);
        key.matrix[0] = 2;
        key.matrix[63] = 3;
        key.ntt.forward(&mut key.matrix[..64]);
        let mut w = vec![0; 64];
        w[0] = 5;
        w[1] = 7;
        let cm = key.ajtai_commit(&w).unwrap();
        assert_eq!((cm[0], cm[1], cm[63]), (2305843009213554678, 14, 15));
        assert_eq!(cm.iter().filter(|&&x| x != 0).count(), 3);
        let mut points = vec![Point([2, 3, 5, 1, 15, 0]), Point([7, 11, 13, 2, 70, 3])];
        assert_eq!(round_message(&points), [0, 0, 216, 918]);
        assert_eq!(reduce(&mut points, 4), 2376);
    }

    #[test]
    fn both_degrees_match_schoolbook() {
        for d in [64, 256] {
            let ntt = Ntt::new(d);
            let mut s = Shake256::new();
            s.update(b"LF3 reference");
            let mut a: Vec<_> = (0..d).map(|_| sample(&mut s)).collect();
            let mut b: Vec<_> = (0..d).map(|_| sample(&mut s)).collect();
            a[0] = Q - 1;
            b[0] = Q - 1;
            let mut expected = vec![0; d];
            for (i, &x) in a.iter().enumerate() {
                for (j, &y) in b.iter().enumerate() {
                    let t = ((x as u128 * y as u128) % Q as u128) as u64;
                    assert_eq!(mul(x, y), t);
                    if i + j < d {
                        expected[i + j] = add(expected[i + j], t);
                    } else {
                        expected[i + j - d] = sub(expected[i + j - d], t);
                    }
                }
            }
            ntt.forward(&mut a);
            ntt.forward(&mut b);
            for (x, y) in a.iter_mut().zip(b) {
                *x = mul(*x, y);
            }
            ntt.inverse(&mut a);
            assert_eq!(a, expected);
        }
    }

    fn roundtrip(d: usize, n: usize) {
        let (key, xs, ws) = fixture(d, n);
        let context = [0xab; 32];
        let out = HighArityProver { key: &key, context }
            .fold_batch(&xs, &ws)
            .unwrap();
        let v = HighArityVerifier { key: &key, context };
        let obligation = v.prepare(&xs, &out.proof).unwrap();
        assert_eq!(obligation.coefficients().len(), n);
        obligation.check_batch(&ws, out.private_opening()).unwrap();
        v.verify_fold(&xs, &out.proof, out.private_opening())
            .unwrap();
        v.verify_batch(&xs, &ws, &out.proof, out.private_opening())
            .unwrap();
        assert_eq!(
            out.proof.rounds.len(),
            n.next_power_of_two().ilog2() as usize
        );
        assert_eq!(key.commitment_bytes(), d * 24);
        assert_eq!(
            out.proof.outer_words().len() * 8,
            key.commitment_bytes() + 104 + 32 * out.proof.rounds.len()
        );
        assert!(out.proof.rounds.iter().any(|r| r[2] != 0));
    }
    #[test]
    fn m64() {
        roundtrip(256, 64);
    }
    #[test]
    fn m256() {
        roundtrip(256, 256);
    }
    #[test]
    fn m1024_and_ragged() {
        roundtrip(64, 1024);
        roundtrip(64, 65);
    }

    #[test]
    fn tamper_and_bad_shapes() {
        let (key, mut xs, mut ws) = fixture(64, 64);
        let prover = HighArityProver {
            key: &key,
            context: [3; 32],
        };
        let v = HighArityVerifier {
            key: &key,
            context: prover.context,
        };
        let out = prover.fold_batch(&xs, &ws).unwrap();
        let z = out.private_opening();
        let p = &out.proof;
        let mut q = p.clone();
        q.rounds[3][2] ^= 1;
        assert_eq!(v.verify_fold(&xs, &q, z), Err(FoldError::Sumcheck));
        q = p.clone();
        q.folded.cm[0] ^= 1;
        assert_eq!(v.verify_fold(&xs, &q, z), Err(FoldError::Transcript));
        assert!(
            HighArityVerifier {
                key: &key,
                context: [2; 32]
            }
            .verify_fold(&xs, p, z)
            .is_err()
        );
        assert!(matches!(
            prover.fold_batch(&xs[..63], &ws[..63]),
            Err(FoldError::Shape)
        ));
        assert!(prover.fold_batch(&xs, &ws[..63]).is_err());
        assert!(begin(&key, &[0; 32], &vec![xs[0].clone(); 1025]).is_err());
        xs.swap(0, 1);
        assert!(v.verify_fold(&xs, p, z).is_err());
        xs.swap(0, 1);
        ws[1][17] += 1;
        assert!(matches!(
            prover.fold_batch(&xs, &ws),
            Err(FoldError::Commitment)
        ));
        xs[1].cm[31] = Q;
        assert_eq!(v.verify_fold(&xs, p, z), Err(FoldError::NonCanonical));
        xs[1].cm.clear();
        assert_eq!(v.verify_fold(&xs, p, z), Err(FoldError::Shape));
    }

    #[test]
    fn exact_norm_and_wraparound() {
        let (key, xs, mut ws) = fixture(64, 64);
        let prover = HighArityProver {
            key: &key,
            context: [0; 32],
        };
        let out = prover.fold_batch(&xs, &ws).unwrap();
        let v = HighArityVerifier {
            key: &key,
            context: prover.context,
        };
        let mut z = out.private_opening().to_vec();
        z[42] += Q as i64;
        assert_eq!(key.commit(&z), out.proof.folded.cm);
        assert_eq!(v.verify_fold(&xs, &out.proof, &z), Err(FoldError::Norm));
        for c in [i64::MIN, i64::MAX, Q as i64, 8193] {
            ws[0][12] = c;
            assert!(matches!(prover.fold_batch(&xs, &ws), Err(FoldError::Norm)));
        }
        assert_eq!(check_norm(&[8192, 0], B), Ok(()));
        assert_eq!(check_norm(&[8192, 1], B), Err(FoldError::Norm));
    }

    // Test-only explicit coins for the special-soundness experiment. Each
    // opening is generated independently from the full witness table.
    fn branch(
        key: &RingKey,
        xs: &[RelaxedRingInstance],
        ws: &[Vec<i64>],
        root: [u8; 32],
        coins: &[i64],
    ) -> FoldOutput {
        let z = (0..key.width())
            .map(|j| coins.iter().zip(ws).map(|(c, w)| c * w[j]).sum())
            .collect();
        FoldOutput {
            proof: FoldProof {
                root,
                rounds: sumcheck(&root, xs, coins).unwrap(),
                folded: combine_public(key, xs, coins),
            },
            opening: PrivateBuffer(z),
        }
    }

    // The decider receives the two openings and their proofs only. Neither
    // generation witnesses nor alternative host seeds are available to it.
    fn extract_edge(
        v: &HighArityVerifier<'_>,
        xs: &[RelaxedRingInstance],
        i: usize,
        anchor: &FoldOutput,
        fork: &FoldOutput,
    ) -> Result<Vec<i64>> {
        let (root, mut coins) = begin(v.key, &v.context, xs)?;
        v.verify_fold(xs, &anchor.proof, anchor.private_opening())?;
        coins[i] += 1;
        assert!(coins[i].unsigned_abs() <= CHALLENGE_BOUND);
        if fork.proof.root != root || combine_public(v.key, xs, &coins) != fork.proof.folded {
            return Err(FoldError::Transcript);
        }
        if sumcheck(&root, xs, &coins)? != fork.proof.rounds {
            return Err(FoldError::Sumcheck);
        }
        let y = fork.private_opening();
        let z = anchor.private_opening();
        v.key.open(&fork.proof.folded, y, radius(xs.len()))?;
        let projection: i128 = y
            .iter()
            .zip(z)
            .map(|(&a, &b)| {
                let (a, b) = (a as i128, b as i128);
                a * a + b * b - 2 * a * b
            })
            .sum();
        if projection > i128::from(B * B) {
            return Err(FoldError::Norm);
        }
        let lifted: Vec<_> = y.iter().zip(z).map(|(a, b)| a - b).collect();
        assert_eq!(
            projection,
            lifted.iter().map(|v| i128::from(*v).pow(2)).sum::<i128>()
        );
        v.key.open(&xs[i], &lifted, B)?;
        Ok(lifted)
    }

    #[test]
    fn coordinate_forks_and_shortening() {
        let (key, mut xs, ws) = fixture(64, 64);
        let c = xs[0].v_claim[2];
        xs[0] = key.instance(&ws[0], 2, 0, sub(0, c)).unwrap();
        assert_ne!(xs[0].error, 0);
        let v = HighArityVerifier {
            key: &key,
            context: [7; 32],
        };
        let (root, alpha) = begin(&key, &v.context, &xs).unwrap();
        let anchor = branch(&key, &xs, &ws, root, &alpha);
        let mut extracted = Vec::new();
        for i in 0..xs.len() {
            let mut beta = alpha.clone();
            beta[i] += 1;
            let mut fork = branch(&key, &xs, &ws, root, &beta);
            // Host Fiat-Shamir verification pins alpha, never beta.
            assert!(matches!(
                v.prepare(&xs, &fork.proof),
                Err(FoldError::Transcript)
            ));
            extracted.push(extract_edge(&v, &xs, i, &anchor, &fork).unwrap());
            fork.proof.rounds[1][2] ^= 1;
            assert_eq!(
                extract_edge(&v, &xs, i, &anchor, &fork),
                Err(FoldError::Sumcheck)
            );
        }
        assert_eq!(extracted, ws);
        v.verify_batch(&xs, &extracted, &anchor.proof, anchor.private_opening())
            .unwrap();
    }

    #[test]
    fn folded_radii_do_not_imply_the_edge_bound() {
        let (key, mut xs, mut ws) = fixture(64, 64);
        // This coefficient is outside all four linear forms. The fixture
        // uses the unchecked ring map to construct an over-budget statement.
        ws[0][42] = B as i64 + 1;
        xs[0].cm = key.commit(&ws[0]);
        let v = HighArityVerifier {
            key: &key,
            context: [9; 32],
        };
        let (root, mut coins) = begin(&key, &v.context, &xs).unwrap();
        let anchor = branch(&key, &xs, &ws, root, &coins);
        coins[0] += 1;
        let fork = branch(&key, &xs, &ws, root, &coins);
        v.verify_fold(&xs, &anchor.proof, anchor.private_opening())
            .unwrap();
        key.open(&fork.proof.folded, fork.private_opening(), radius(xs.len()))
            .unwrap();
        assert_eq!(
            extract_edge(&v, &xs, 0, &anchor, &fork),
            Err(FoldError::Norm)
        );
        assert_eq!(
            v.verify_batch(&xs, &ws, &anchor.proof, anchor.private_opening()),
            Err(FoldError::Norm)
        );
    }
}
