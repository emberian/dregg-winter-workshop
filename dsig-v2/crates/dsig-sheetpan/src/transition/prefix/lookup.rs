//! Binary packed canopy lookup, following Keccak on the same Slab run.
//! The 20 address bits give ten base-four digits and hence a degree-11
//! product round. The final address bit participates in the verification
//! even though the packed arena repeats its lower half.
//!
//! Append [PackedLookup::regions] to the unified verifier. Continue
//! the common transcript with [PackedLookup::record], bind the resulting
//! absorb spans and squeeze destinations, and route both claims from
//! [PackedLookup::boundary_slots] to the joint inner reduction. No native
//! acceptance flag or separate inter-segment copy is needed here.

use crate::gadgets::{
    emit_sumcheck_deg2_lagrange_rows, fill_sumcheck_deg2_lagrange, fill_sumcheck_deg3,
};
use crate::structured::{RowBinExtLin as L, RowBinExtRegion as Region, RowBinExtTerm as T};
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use dsig_binfield::{BinExt as E, BinTranscript};
use dsig_field::Field;
use dsig_slab::{CoVerifier, Layout, SegId, SelfShoutCo, SelfShoutProof, ShoutDigitBase};

pub const SEGMENT_VARS: usize = 20;
const K: usize = 20;
const D: usize = K / 2;
const N: usize = 13;
const DV: usize = 4;
const Q: usize = 7 + N;
const OH: usize = DV + N;

// 8-slot lanes for the two quadratic chains and the cubic chain.
const ADDRESS: usize = 0;
const HOT: usize = ADDRESS + K + 1;
const LINEAR: usize = HOT + OH + 1;
// 64-slot lanes for the product chain. Each message is contiguous.
const PROD: usize = 8;
const _: () = assert!((LINEAR + Q + 1) * 8 <= PROD * 64);
// Remaining lanes contain auxiliary messages, draws and products.
const TAU_J: usize = (PROD + N + 1) * 64;
const TAU_I: usize = TAU_J + 6;
const READ: usize = TAU_I + N;
const TABLE: usize = READ + 1;
const EVAL: usize = TABLE + 1;
const DIGITS: usize = EVAL + 1;
const TAU_M: usize = DIGITS + D;
const TAU_I2: usize = TAU_M + DV;
const BETA: usize = TAU_I2 + N;
const FINALS: usize = BETA + 1;
const GAMMA: usize = FINALS + 6;
const VALUE: usize = GAMMA + 1;

fn r_k(i: usize) -> usize {
    (ADDRESS + i) * 8 + 3
}
fn r_i(i: usize) -> usize {
    (PROD + i) * 64 + 1
}
fn z(i: usize) -> usize {
    (HOT + i) * 8 + 4
}
fn rho(i: usize) -> usize {
    (LINEAR + i) * 8 + 3
}

pub(super) fn read(w: &[u64], slot: usize) -> E {
    Region::read_slot(w, 0, slot, 0)
}
pub(super) fn put(w: &mut [u64], slot: usize, value: E) {
    Region::write_slot(w, 0, slot, 0, value)
}
pub(super) fn at(id: usize) -> L {
    L::zero().with_term(T::fixed((id % 64) as u32, 0, (id / 64) as u32))
}
fn sum(it: impl IntoIterator<Item = L>) -> L {
    it.into_iter().fold(L::zero(), |acc, v| acc.xor_with(&v))
}
pub(super) fn one() -> L {
    L::constant(E::ONE)
}

#[derive(Clone, Copy, Debug)]
pub struct PackedLookup {
    pub seg: SegId,
}

/// Canonical wire words. Fixed framing words are checked by the codec
/// and shape checks. All other words are proof payload, addressed by
/// segment-relative word offset inside the lookup segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WireWord {
    Fixed(u64),
    Witness(usize),
}

// Reserve the packed layout for both forms. Only live slots enter the transcript.
#[derive(Clone, Copy)]
pub(super) enum Form {
    Packed,
    Single { arena: SegId, queries: SegId },
}
impl Form {
    // Address, row, digit, linear and one-hot dimensions.
    fn shape(self) -> (usize, usize, usize, usize, usize) {
        let (k, n) = match self {
            Self::Packed => (K, N),
            Self::Single { .. } => (18, 10),
        };
        (k, n, k / 2, 7 + n, DV + n)
    }
}

pub(super) struct Lookup {
    pub seg: SegId,
    pub form: Form,
}
impl PackedLookup {
    fn core(&self) -> Lookup {
        Lookup {
            seg: self.seg,
            form: Form::Packed,
        }
    }
    pub fn proof_words(&self) -> Vec<WireWord> {
        self.core().proof_words()
    }
    pub fn challenge_slots(&self) -> Vec<usize> {
        self.core().challenge_slots()
    }
    pub fn boundary_slots(&self) -> [(Vec<usize>, usize); 2] {
        self.core().boundary_slots()
    }
    pub fn regions(&self) -> Vec<Region> {
        self.core().regions()
    }
    pub fn record(
        &self,
        rec: &mut TranscriptRecorder,
        dst: &mut Vec<SqueezeDstSpan>,
        proof: &SelfShoutProof,
        words: &mut [u64],
    ) -> Result<(), &'static str> {
        self.core().record(rec, dst, proof, words)
    }
}

impl Lookup {
    /// Every word of SelfShoutProof::to_bytes in order. Counts and flags
    /// are wire framing only and do not enter the absorb stream.
    pub fn proof_words(&self) -> Vec<WireWord> {
        let (k, n, d, q, oh) = self.form.shape();
        fn fields(out: &mut Vec<WireWord>, base: usize, n: usize) {
            for i in base..base + n {
                out.extend((0..5).map(|j| WireWord::Witness(i * 8 + j)));
            }
        }
        fn rounds(out: &mut Vec<WireWord>, n: usize, d: usize, start: impl Fn(usize) -> usize) {
            out.extend([WireWord::Fixed(n as u64), WireWord::Fixed(d as u64)]);
            for i in 0..n {
                fields(out, start(i), d);
            }
        }
        let mut out = vec![];
        fields(&mut out, READ, 1);
        rounds(&mut out, k, 2, |i| r_k(i) - 2);
        fields(&mut out, TABLE, 2);
        rounds(&mut out, n, d + 1, |i| r_i(i) + 1);
        out.push(WireWord::Fixed(d as u64));
        fields(&mut out, DIGITS, d);
        out.push(WireWord::Fixed(1));
        rounds(&mut out, oh, 3, |i| z(i) - 3);
        fields(&mut out, FINALS, 6);
        rounds(&mut out, q, 2, |i| rho(i) - 2);
        fields(&mut out, VALUE, 1);
        out
    }

    /// Segment-relative extension slots in squeeze order.
    pub fn challenge_slots(&self) -> Vec<usize> {
        let (k, n, _, q, oh) = self.form.shape();
        (TAU_J..TAU_I + n)
            .chain((0..k).map(r_k))
            .chain((0..n).map(r_i))
            .chain(TAU_M..TAU_I2 + n)
            .chain([BETA])
            .chain((0..oh).map(z))
            .chain([GAMMA])
            .chain((0..q).map(rho))
            .collect()
    }
}

impl Lookup {
    /// Segment-relative extension slots (eight words each), ordered
    /// arena then queries. Split off each last coordinate (view), lift
    /// through the corresponding child segment, then append the view.
    pub fn boundary_slots(&self) -> [(Vec<usize>, usize); 2] {
        let (k, _, _, q, _) = self.form.shape();
        // The packed arena repeats its lower half. Only it drops one bit.
        let bits = k - usize::from(matches!(self.form, Form::Packed));
        let arena = (TAU_J..TAU_I).chain((0..bits).map(r_k)).collect();
        [(arena, TABLE), ((0..q).map(rho).collect(), VALUE)]
    }

    pub fn regions(&self) -> Vec<Region> {
        let (k, _, _, q, oh) = self.form.shape();
        let mut chains = Region::new(self.seg, 8, 3);
        emit_sumcheck_deg2_lagrange_rows(&mut chains, ADDRESS, k);
        crate::lean_piece::deg3_chain(&mut chains, HOT, oh)
            .expect("Dsig.Sheetpan.Chain.deg3 at the one-hot chain of a registered lookup");
        emit_sumcheck_deg2_lagrange_rows(&mut chains, LINEAR, q);
        let mut other = Region::new(self.seg, 5, 6);
        other.tail_lane_end = 0; // The chain region checks all slot tails.
        product_chain(&mut other, self.form);
        endpoints(&mut other, self.form);
        vec![chains, other]
    }

    /// Record every absorb and squeeze, starting after the Keccak below
    /// value, ending just before the next Slab run index. Does not call
    /// the native verifier. Shape errors are distinct from failed rows.
    pub fn record(
        &self,
        rec: &mut TranscriptRecorder,
        dst: &mut Vec<SqueezeDstSpan>,
        proof: &SelfShoutProof,
        words: &mut [u64],
    ) -> Result<(), &'static str> {
        let (k, n, d, q, oh) = self.form.shape();
        let Some((hot, finals)) = &proof.one_hot else {
            return Err("missing one-hot check");
        };
        if words.len() != 1 << (SEGMENT_VARS - 6)
            || proof.prod_finals.len() != d
            || [
                (&proof.k_rounds, k, 2),
                (&proof.prod_rounds, n, d + 1),
                (hot, oh, 3),
                (&proof.lin_rounds, q, 2),
            ]
            .iter()
            .any(|(rs, n, d)| rs.len() != *n || rs.iter().any(|r| r.len() != *d))
        {
            return Err("SelfShout shape");
        }
        words.fill(0);
        let mut tape = Tape {
            seg: self.seg,
            rec,
            dst,
            w: words,
        };
        tape.rec.absorb_const_small(&[4, k as u8, n as u8, 6]);
        let ids = match self.form {
            Form::Packed => [0, 1],
            Form::Single { arena, queries } => [arena.0 as u64, queries.0 as u64],
        };
        tape.rec.absorb_const_words(&ids);
        for i in TAU_J..TAU_I + n {
            tape.draw(i);
        }
        tape.send(READ, &[proof.read]);
        let rk = tape.rounds(&proof.k_rounds, r_k);
        tape.send(TABLE, &[proof.t_val, proof.e_val]);
        for (i, msg) in proof.prod_rounds.iter().enumerate() {
            tape.send(r_i(i) + 1, msg);
            tape.draw(r_i(i));
        }
        tape.send(DIGITS, &proof.prod_finals);
        for i in (TAU_M..TAU_I2 + n).chain([BETA]) {
            tape.draw(i);
        }
        let zp = tape.rounds(hot, z);
        tape.send(FINALS, finals);
        tape.draw(GAMMA);
        let rq = tape.rounds(&proof.lin_rounds, rho);
        tape.send(VALUE, &[proof.value]);
        fill_sumcheck_deg2_lagrange(words, ADDRESS, proof.read, &proof.k_rounds, &rk);
        fill_sumcheck_deg3(words, HOT, E::ZERO, hot, &zp);
        put(words, PROD * 64, proof.e_val);

        // The product round SIMD rows have a loop-carried claim.
        // All other assignments have one lane; checks have C = 0.
        let mut reg = Region::new(self.seg, 5, 6);
        product_chain(&mut reg, self.form);
        for lane in PROD..PROD + n {
            execute(&reg, words, lane);
        }
        reg.rows.clear();
        endpoints(&mut reg, self.form);
        execute(&reg, words, 0);
        let target = read(words, LINEAR * 8);
        fill_sumcheck_deg2_lagrange(words, LINEAR, target, &proof.lin_rounds, &rq);
        Ok(())
    }
}

pub(super) struct Tape<'a> {
    pub(super) seg: SegId,
    pub(super) rec: &'a mut TranscriptRecorder,
    pub(super) dst: &'a mut Vec<SqueezeDstSpan>,
    pub(super) w: &'a mut [u64],
}
impl Tape<'_> {
    pub(super) fn send(&mut self, id: usize, vs: &[E]) {
        self.rec.absorb_witness_exts(self.seg, id * 8, vs);
        for (j, &x) in vs.iter().enumerate() {
            put(self.w, id + j, x);
        }
    }
    pub(super) fn draw(&mut self, id: usize) -> E {
        self.dst.push(SqueezeDstSpan {
            sqz_word_offset: self.rec.squeezed_words(),
            sqz_word_stride: 0,
            seg: self.seg,
            base_word: id * 8,
            stride_words: 0,
            count: 1,
            elem_words: 5,
        });
        let v = self.rec.challenge_ext().0;
        put(self.w, id, v);
        v
    }
    pub(super) fn rounds(&mut self, msgs: &[Vec<E>], slot: impl Fn(usize) -> usize) -> Vec<E> {
        msgs.iter()
            .enumerate()
            .map(|(i, msg)| {
                let r = slot(i);
                self.send(r - msg.len(), msg);
                self.draw(r)
            })
            .collect()
    }
}

pub(super) fn execute(reg: &Region, w: &mut [u64], lane: usize) {
    for row in &reg.rows {
        if row.c.terms.is_empty() {
            continue;
        }
        let [to] = row.c.terms.as_slice() else {
            unreachable!()
        };
        let dst = to.lane_ref.resolve(lane);
        let eval = |v: &L| Region::eval_lin_words(v, w, 6, lane);
        let value = eval(&row.a) * eval(&row.b);
        put(w, dst * 64 + to.slot as usize, value);
    }
}

// Interpolate the six pairs (x,x+1) on the additive nodes. The pair
// polynomial q_x(r)=(r+x)(r+x+1) depends only on r^2+r. At x and
// x+1 all other pairs' q values are equal and nonzero. Only these fixed
// field constants need inverses, even when r is a node.
fn product_chain(r: &mut Region, form: Form) {
    let (_, n, d, _, _) = form.shape();
    let mut next = 2 + d + 1;
    let mut mul = |a: L, b: L| {
        let result = L::same(next as u32);
        r.push_mul(PROD, n, a, b, result.clone());
        next += 1;
        result
    };
    let x: [E; 6] = core::array::from_fn(|i| E::domain_node((i * 2) as u64));
    let c = x.map(|x| x.square() ^ x);
    let mut q = c.map(|v| L::same(1).with_term(T::same_frob(1, 1)).with_const(v));
    // The single-view product is degree ten. Its last factor is (r+x10).
    let single = matches!(form, Form::Single { .. });
    if single {
        q[5] = L::same(1).with_const(x[5]);
    }
    let pair: [L; 3] = core::array::from_fn(|i| mul(q[2 * i].clone(), q[2 * i + 1].clone()));
    let other: [L; 3] =
        core::array::from_fn(|i| mul(pair[(i + 1) % 3].clone(), pair[(i + 2) % 3].clone()));
    let y = |i: usize| match i {
        0 => L::same(2),
        1 => L::same(0).with_same(2),
        _ => L::same(i as u32 + 1),
    };
    let mut total = L::zero();
    for i in 0..6 {
        let d = (0..6)
            .filter(|&j| j != i)
            .fold(E::ONE, |a, j| a * (c[i] ^ c[j]));
        let scaled = if single && i == 5 {
            mul(y(10), L::constant(d.inverse()))
        } else if single {
            // Remove the absent node x11 from each endpoint denominator.
            let diff = x[i] ^ x[5];
            let inv = d.inverse();
            let lo = mul(y(i * 2), L::constant((diff ^ E::ONE) * inv));
            let hi = mul(y(i * 2 + 1), L::constant(diff * inv));
            lo.xor_with(&mul(lo.xor_with(&hi), L::same(1).with_const(x[i])))
        } else {
            let slope = y(i * 2).xor_with(&y(i * 2 + 1));
            let line = y(i * 2).xor_with(&mul(slope, L::same(1).with_const(x[i])));
            mul(line, L::constant(d.inverse()))
        };
        let rest = mul(q[i ^ 1].clone(), other[i / 2].clone());
        total = total.xor_with(&mul(scaled, rest));
    }
    assert!(next <= 64);
    r.push_mul(
        PROD,
        n,
        total,
        one(),
        L::zero().with_term(T::shifted(0, 0, 1)),
    );
}

// Fixed-slot scalar gates for the four end checks.
pub(super) struct Gates<'a> {
    pub(super) reg: &'a mut Region,
    pub(super) next: usize,
}
impl Gates<'_> {
    pub(super) fn mul(&mut self, a: L, b: L) -> L {
        let out = at(self.next);
        self.next += 1;
        self.reg.push_mul(0, 1, a, b, out.clone());
        out
    }
    pub(super) fn check(&mut self, id: usize, rhs: L) {
        self.reg
            .push_mul(0, 1, at(id).xor_with(&rhs), one(), L::zero());
    }
    pub(super) fn eq(
        &mut self,
        n: usize,
        a: impl Fn(usize) -> usize,
        b: impl Fn(usize) -> usize,
    ) -> L {
        (0..n).fold(one(), |p, i| {
            self.mul(p, at(a(i)).xor_with(&at(b(i))).with_const(E::ONE))
        })
    }
    pub(super) fn table(&mut self, n: usize, id: impl Fn(usize) -> usize) -> Vec<L> {
        let mut eq = vec![one()];
        for j in 0..n {
            for i in 0..eq.len() {
                let hi = self.mul(eq[i].clone(), at(id(j)));
                eq[i] = eq[i].xor_with(&hi);
                eq.push(hi);
            }
        }
        eq
    }
    fn dot(&mut self, a: &[L], b: &[L]) -> L {
        assert_eq!(a.len(), b.len());
        sum(a.iter().zip(b).map(|(a, b)| self.mul(a.clone(), b.clone())))
    }
}

pub(super) fn one_hot_poly(values: [L; 6], beta: L, mut mul: impl FnMut(L, L) -> L) -> L {
    let v = |i: usize| values[i].clone();
    let e1 = sum((0..4).map(v)).with_const(E::ONE);
    let e2 = sum((0..3).map(|i| mul(v(i), sum((i + 1..4).map(v)))));
    let bit0 = sum([v(4), v(1), v(3)]);
    let bit1 = sum([v(5), v(2), v(3)]);
    [bit0, e2, e1]
        .into_iter()
        .fold(bit1, |h, c| c.xor_with(&mul(beta.clone(), h)))
}

fn endpoints(reg: &mut Region, form: Form) {
    let (k, n, d, q, oh) = form.shape();
    let mut g = Gates {
        reg,
        next: VALUE + 1,
    };
    g.check(ADDRESS * 8, at(READ));
    let te = g.mul(at(TABLE), at(EVAL));
    g.check((ADDRESS + k) * 8, te);
    g.check(PROD * 64, at(EVAL));
    let mut product = g.eq(n, |i| TAU_I + i, r_i);
    for i in 0..d {
        product = g.mul(product, at(DIGITS + i));
    }
    g.check((PROD + n) * 64, product);

    // Zero-check over the real digits, excluding padded
    // positions in the digit hypercube.
    g.check(HOT * 8, L::zero());
    let tm = g.table(DV, |i| TAU_M + i);
    let zm = g.table(DV, z);
    let em = g.dot(&tm[..d], &zm[..d]);
    let ei = g.eq(n, |i| TAU_I2 + i, |i| z(DV + i));
    let eq = g.mul(em, ei);
    let hot = one_hot_poly(
        core::array::from_fn(|i| at(FINALS + i)),
        at(BETA),
        |a, b| g.mul(a, b),
    );
    let reduced = g.mul(eq, hot);
    g.check((HOT + oh) * 8, reduced);

    // The same gamma powers batch the read, digit products and six
    // one-hot evaluations on both sides of the linear reduction.
    let mut gamma = vec![one()];
    for i in 0..d + 6 {
        gamma.push(g.mul(gamma[i].clone(), at(GAMMA)));
    }
    let vals: Vec<_> = std::iter::once(READ)
        .chain(DIGITS..DIGITS + d)
        .chain(FINALS..FINALS + 6)
        .map(at)
        .collect();
    let target = g.dot(&gamma, &vals);
    g.reg.push_mul(0, 1, target, one(), at(LINEAR * 8));

    // The 64 low columns hold the value. The upper half contains
    // 4*d indicators, then 2*d address bits and finally unused padding.
    let row = |i| rho(7 + i);
    let ai = g.eq(n, |i| TAU_I + i, row);
    let aj = g.eq(6, |i| TAU_J + i, rho);
    let read = g.mul(ai, aj);
    let lo = g.mul(read, at(rho(6)).with_const(E::ONE));
    let col = g.table(6, rho);
    let mut products = vec![];
    for m in 0..d {
        let digit = g.table(2, |i| r_k(2 * m + i));
        products.push(g.dot(&digit, &col[4 * m..4 * m + 4]));
    }
    let mut one_hot = vec![];
    for j in 0..6 {
        let cells: Vec<_> = (0..d)
            .map(|m| {
                let c = if j < 4 {
                    4 * m + j
                } else {
                    4 * d + 2 * m + j - 4
                };
                col[c].clone()
            })
            .collect();
        one_hot.push(g.dot(&zm[..d], &cells));
    }
    let prod_cols = g.dot(&gamma[1..d + 1], &products);
    let hot_cols = g.dot(&gamma[d + 1..], &one_hot);
    let prod_row = g.eq(n, r_i, row);
    let hot_row = g.eq(n, |i| z(DV + i), row);
    let upper = g
        .mul(prod_cols, prod_row)
        .xor_with(&g.mul(hot_cols, hot_row));
    let weight = lo.xor_with(&g.mul(at(rho(6)), upper));
    let expected = g.mul(weight, at(VALUE));
    g.check((LINEAR + q) * 8, expected);
    assert!(g.next <= 1 << (SEGMENT_VARS - 9));
}

/// Differential only. Start both transcripts immediately after packed
/// Keccak's last absorb. The native lookup verifier supplies the reference
/// claims and the next challenge, never a witness for the circuit.
pub fn check_recording(
    mut rec: TranscriptRecorder,
    mut native: BinTranscript,
    proof: &SelfShoutProof,
) -> Result<(), String> {
    let co_layout = Layout::new(&[("arena", 26), ("queries", 20)]).map_err(|e| format!("{e:?}"))?;
    let co = SelfShoutCo::new(
        &co_layout,
        "arena",
        "queries",
        K,
        N,
        6,
        ShoutDigitBase::Base4,
    )
    .map_err(|e| format!("{e:?}"))?;
    let claims = co
        .verify(&co_layout, proof, &mut native)
        .map_err(|e| format!("{e:?}"))?;
    let lookup = PackedLookup { seg: SegId(0) };
    let mut dst = vec![];
    let mut words = vec![0; 1 << (SEGMENT_VARS - 6)];
    let prefix = rec.squeezed_words();
    lookup.record(&mut rec, &mut dst, proof, &mut words)?;
    for region in lookup.regions() {
        region
            .check_witness(&words)
            .map_err(|e| format!("packed SelfShout row {e:?}"))?;
    }
    if claims.len() != 2 {
        return Err("packed SelfShout claim count".into());
    }
    for ((point, value), (want, v)) in lookup.boundary_slots().into_iter().zip(claims) {
        if read(&words, value) != v
            || point
                .iter()
                .enumerate()
                .any(|(i, &id)| read(&words, id) != want[i])
        {
            return Err("packed SelfShout claim mismatch".into());
        }
    }
    if rec.challenge_ext().0 != native.challenge_ext() {
        return Err("packed SelfShout transcript mismatch".into());
    }
    let trace = rec.finish();
    let expected = lookup.proof_words();
    let encoded: Vec<_> = expected
        .iter()
        .flat_map(|word| {
            match word {
                WireWord::Fixed(c) => *c,
                WireWord::Witness(i) => words[*i],
            }
            .to_le_bytes()
        })
        .collect();
    if encoded != proof.to_bytes() {
        return Err("packed SelfShout wire map mismatch".into());
    }
    // Compare physical sources, not just values: a collision between
    // equal-valued proof fields must not hide a wrong transcript route.
    let n = K + N + OH + Q + 5;
    let start = trace
        .witness_spans
        .len()
        .checked_sub(n)
        .ok_or("missing SelfShout spans")?;
    let witness = expected.iter().filter_map(|word| match word {
        WireWord::Witness(id) => Some((lookup.seg, *id)),
        WireWord::Fixed(_) => None,
    });
    let absorbed = trace.witness_spans[start..].iter().flat_map(|s| {
        (0..s.words_per_lane()).map(move |j| (s.seg, s.base_word + 8 * (j / 5) + j % 5))
    });
    if !witness.eq(absorbed) {
        return Err("packed SelfShout absorb map mismatch".into());
    }
    let challenges = lookup.challenge_slots();
    let src: Vec<_> = trace
        .call_outputs
        .iter()
        .zip(trace.call_used_words)
        .flat_map(|(o, n)| o[..n].iter().copied())
        .collect();
    if challenges.len() != dst.len()
        || src.len() != prefix + 5 * (dst.len() + 1)
        || dst.iter().enumerate().any(|(i, s)| {
            let a = prefix + 5 * i;
            s.sqz_word_offset != a
                || s.seg != lookup.seg
                || s.base_word != challenges[i] * 8
                || s.elem_words != 5
                || s.count != 1
                || src[a..a + 5] != words[s.base_word..s.base_word + 5]
        })
    {
        return Err("packed SelfShout squeeze mismatch".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::unified::{UnifiedStepCo, UnifiedStepSpec};
    use dsig_binfield::{BinTarget, wire::Reader};
    use dsig_field::rng::XofRng;
    use dsig_slab::{Bits, SlabOpening, SlabProver, SlabVerifier};

    #[test]
    #[ignore = "set DWW_SDW1 and DWW_SDW1_STATEMENT to matching exports"]
    fn actual_packed_lookup() {
        use crate::keccak_gkr::packed::{PackedKeccak, STATEMENT};
        use dsig_keccak_gkr::{GkrProof, Variant};
        let get = |key| std::fs::read(std::env::var_os(key).unwrap()).unwrap();
        let proof = get("DWW_SDW1");
        let statement = get("DWW_SDW1_STATEMENT");
        // Two seals and their pair, as issued by the payment fixture.
        let mut r = Reader::new(&proof);
        r.tag(b"SDW1").unwrap();
        r.part(64).unwrap();
        let mut next = || {
            let n = r.count().unwrap();
            r.part(n).unwrap()
        };
        let keccak = GkrProof::from_bytes(next()).unwrap();
        let lookup = SelfShoutProof::from_bytes(next()).unwrap();
        next();
        next();
        let opening = SlabOpening::from_bytes(next()).unwrap();
        let params = crate::transition::join::wrap::params().unwrap();
        let layout = Layout::new(&[("verifiers", 29)]).unwrap();
        let label = b"dsig-sheetpan/wrap-input/v1";
        let mut native = BinTranscript::new(label);
        let _ = SlabVerifier::new_with_params(
            layout.clone(),
            &opening.commitment,
            params.clone(),
            &statement,
            &mut native,
        )
        .unwrap();
        native.absorb_word(b"run", 0);
        let _claims = dsig_keccak_gkr::verify(
            Variant::TurboShake12,
            32768,
            STATEMENT,
            &keccak,
            &mut native,
        )
        .unwrap();
        let mut rec = TranscriptRecorder::new(label);
        rec.absorb_const_words(&params.descriptor_words());
        rec.absorb_const_words(&layout.descriptor_words());
        rec.absorb_const_header(&statement);
        rec.absorb_const_digest(&opening.commitment.root);
        rec.absorb_const_word(0);
        let kg = PackedKeccak { seg: SegId(1) };
        kg.record(&mut rec, &mut vec![], &keccak, &mut vec![0; 1 << 17])
            .unwrap();
        check_recording(rec, native, &lookup).unwrap();
    }

    #[test]
    fn degree_ten_chain_at_every_node() {
        let mut reg = Region::new(SegId(0), 5, 6);
        product_chain(
            &mut reg,
            Form::Single {
                arena: SegId(1),
                queries: SegId(2),
            },
        );
        let mut rng = XofRng::from_seed([53; 32]);
        let mut random = || E([(); 5].map(|_| dsig_binfield::GF2_64(rng.next_u64())));
        for first in [0, 10] {
            let mut words = vec![0; 1 << (SEGMENT_VARS - 6)];
            let mut claim = random();
            put(&mut words, PROD * 64, claim);
            for i in 0..10 {
                let r = if first + i < 11 {
                    E::domain_node((first + i) as u64)
                } else {
                    random()
                };
                let msg = [(); 10].map(|_| random());
                put(&mut words, r_i(i), r);
                for (j, &v) in msg.iter().enumerate() {
                    put(&mut words, r_i(i) + 1 + j, v);
                }
                execute(&reg, &mut words, PROD + i);
                claim = dsig_field::sumcheck::reduce_round(claim, &msg, 10, r).unwrap();
                assert_eq!(read(&words, (PROD + i + 1) * 64), claim);
            }
            reg.check_witness(&words).unwrap();
        }
    }

    #[test]
    fn degree_eleven_chain_at_every_node() {
        let mut reg = Region::new(SegId(0), 5, 6);
        product_chain(&mut reg, Form::Packed);
        let mut words = vec![0; 1 << (SEGMENT_VARS - 6)];
        let mut rng = XofRng::from_seed([41; 32]);
        let mut random = || E([(); 5].map(|_| dsig_binfield::GF2_64(rng.next_u64())));
        let mut claim = random();
        put(&mut words, PROD * 64, claim);
        for i in 0..N {
            let r = if i < 12 {
                E::domain_node(i as u64)
            } else {
                random()
            };
            let msg = [(); 11].map(|_| random());
            put(&mut words, r_i(i), r);
            for (j, &v) in msg.iter().enumerate() {
                put(&mut words, r_i(i) + 1 + j, v);
            }
            execute(&reg, &mut words, PROD + i);
            claim = dsig_field::sumcheck::reduce_round(claim, &msg, 11, r).unwrap();
            assert_eq!(read(&words, (PROD + i + 1) * 64), claim);
        }
        reg.check_witness(&words).unwrap();
    }

    #[test]
    fn binary_canopy_lookup() {
        let label = b"packed-lookup-test";
        let mut rng = XofRng::from_seed([55; 32]);
        let virtual_layout = Layout::new(&[("arena", 26), ("queries", 20)]).unwrap();
        let co = SelfShoutCo::new(
            &virtual_layout,
            "arena",
            "queries",
            K,
            N,
            6,
            ShoutDigitBase::Base4,
        )
        .unwrap();
        let mut table = vec![0; virtual_layout.words()];
        let mut arena: Vec<_> = (0..1 << (K - 1)).map(|_| rng.next_u64()).collect();
        arena.extend_from_within(..);
        let queries: Vec<_> = (0..1 << N)
            .map(|i| {
                let a = (i >> 12) << 18 | (rng.next_u64() as usize & ((1 << 18) - 1));
                (a, arena[a])
            })
            .collect();
        co.fill_arena(&virtual_layout, &arena, &mut table);
        co.fill_queries(&virtual_layout, &queries, &mut table);
        let (proof, _) = dsig_slab::CoProver::prove(
            &co,
            &Bits {
                layout: &virtual_layout,
                words: &table,
            },
            &mut rng,
            &mut BinTranscript::new(label),
        )
        .unwrap();
        check_recording(
            TranscriptRecorder::new(label),
            BinTranscript::new(label),
            &proof,
        )
        .unwrap();
        let layout = Layout::new(&[("lookup", SEGMENT_VARS)]).unwrap();
        let lookup = PackedLookup {
            seg: layout.id("lookup").unwrap(),
        };
        let spec = UnifiedStepSpec {
            word_regions: vec![],
            binext_regions: lookup.regions(),
            link_ranges: vec![],
            link_triples: vec![],
            dynamic_positions: vec![],
            min_link_dims: [0; 3],
            bshout: None,
            ring_frob: None,
            fft_gkr: None,
            transcript: None,
            squeeze: None,
        };
        spec.validate(&layout).unwrap();
        let fill = |proof: &SelfShoutProof| {
            let mut words = vec![0; layout.words()];
            lookup
                .record(
                    &mut TranscriptRecorder::new(label),
                    &mut vec![],
                    proof,
                    &mut words,
                )
                .unwrap();
            words
        };
        let check = |words: &[u64]| {
            spec.check_witness(
                &Bits {
                    layout: &layout,
                    words,
                },
                &[],
            )
        };
        let decide = |words: Vec<u64>| {
            let mut tp = BinTranscript::new(label);
            let mut sp = SlabProver::commit(
                layout.clone(),
                words,
                BinTarget::Classical128,
                label,
                &mut tp,
            )
            .unwrap();
            let u = UnifiedStepCo {
                spec: &spec,
                vk_digest: spec.spec_digest(),
                dynamic_values: &[],
                prior_claims: &[],
            };
            let up = sp
                .run(&u, &mut XofRng::from_seed([9; 32]), &mut tp)
                .unwrap();
            let op = sp.open(&mut tp).unwrap();
            let mut tv = BinTranscript::new(label);
            let mut sv = SlabVerifier::new(
                layout.clone(),
                &op.commitment,
                BinTarget::Classical128,
                label,
                &mut tv,
            )
            .unwrap();
            sv.run(&u, &up, &mut tv).is_ok() && sv.finish(&op, &mut tv).is_ok()
        };
        let mut words = fill(&proof);
        check(&words).unwrap();
        assert!(decide(words.clone()));
        for slot in [r_k(19), r_k(18), r_i(12), rho(19), TABLE, VALUE] {
            words[8 * slot] ^= 1;
            assert!(check(&words).is_err());
            words[8 * slot] ^= 1;
        }
        // Invalid shapes must not partially consume the shared transcript.
        for shrink in [
            |p: &mut SelfShoutProof| {
                p.one_hot = None;
            },
            |p: &mut SelfShoutProof| {
                p.prod_rounds[0].pop();
            },
            |p: &mut SelfShoutProof| {
                p.k_rounds.pop();
            },
            |p: &mut SelfShoutProof| {
                p.lin_rounds[19].push(E::ONE);
            },
            |p: &mut SelfShoutProof| {
                p.prod_finals.pop();
            },
        ] {
            let mut malformed = proof.clone();
            shrink(&mut malformed);
            let mut rec = TranscriptRecorder::new(label);
            let mut dst = vec![];
            assert!(
                lookup
                    .record(&mut rec, &mut dst, &malformed, &mut words)
                    .is_err()
            );
            assert!(dst.is_empty());
            assert_eq!(
                rec.challenge_ext().0,
                BinTranscript::new(label).challenge_ext()
            );
        }
        let mut bad = proof.clone();
        bad.prod_rounds[12][10] ^= E::ONE;
        assert!(!decide(fill(&bad)));
        for change in [
            |p: &mut SelfShoutProof| p.k_rounds[19][1] ^= E::ONE,
            |p: &mut SelfShoutProof| p.prod_finals[9] ^= E::ONE,
            |p: &mut SelfShoutProof| p.one_hot.as_mut().unwrap().1[5] ^= E::ONE,
            |p: &mut SelfShoutProof| p.lin_rounds[19][0] ^= E::ONE,
        ] {
            let mut changed = proof.clone();
            change(&mut changed);
            assert!(
                co.verify(&virtual_layout, &changed, &mut BinTranscript::new(label))
                    .is_err()
            );
            assert!(check(&fill(&changed)).is_err());
        }
    }
}
