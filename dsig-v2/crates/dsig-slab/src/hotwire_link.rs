// SPDX-License-Identifier: AGPL-3.0-or-later
//! Unordered regional rows read a shared boundary state, and contiguous
//! memory ports read a block through one base. Run after committing the bit
//! table and open every returned claim.
//!
//! For each virtual read q the index sum-check proves
//!   y_q = sum_j S_q(j) A_q(j),
//!   A_q(j) = sum_g w_q(g) [sigma(g) + after_q = j].
//! S_q gathers the requested columns of S. A fresh combination of these A_q
//! evaluations joins the parity equation sum_g eq(r, sigma(g)) = [j<T]~(r)
//! and the mirror equations in one row sum-check. The T rows and T covered
//! cycles force a bijection. S[0] and S[T] are pinned separately, and each
//! interior state has just one slot, shared between two steps.
//!
//! The block reduction has the same row rounds, with offsets split over
//! all digits (Binary Jolt §5.3). The RAM argument supplies the shifted
//! read/write weights and the host supplies byte addresses. Neither
//! reduction proves the host computation.
//! See Dsig.Piop.HotwireLink, TwistPorts and HotwireCarry.

use crate::pointer_link::{bits_point, fold_shared, mirror_pi};
use crate::skew_mosaic::MemBatch;
use crate::twist::one_hot::{mirror_product, mirror_tables};
use crate::{Bits, Claim, Layout, PointerLinkCo, SegId};
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::robp::{IntervalRobpW2, Mat2, PrefixRobpW2};
use dsig_binfield::{BinExt as F, BinTranscript};
use dsig_field::poly::{eq_at_index, eq_table, mle_eval};
use dsig_field::sumcheck::{prove_multivariate, verify_rounds};
use std::collections::BTreeSet;

const TAG: &[u8] = b"dsig-slab/hotwire";
const ZERO: F = F::ZERO;
const ONE: F = F::ONE;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Shape,
    Address,
    Pointer,
    Index,
    Rows,
}

type Result<T> = std::result::Result<T, Error>;

fn vars(n: usize) -> usize {
    usize::BITS as usize - n.saturating_sub(1).leading_zeros() as usize
}

fn segment(l: &Layout, id: SegId, n: usize) -> Result<()> {
    if l.segments().get(id.0).is_some_and(|s| s.vars == n) && n < usize::BITS as usize {
        Ok(())
    } else {
        Err(Error::Shape)
    }
}

fn bind_sizes(t: &mut BinTranscript, items: &[usize]) {
    t.absorb_count(TAG, items.len());
    for &n in items {
        t.absorb_count(TAG, n);
    }
}

fn bind_claim(t: &mut BinTranscript, (point, value): &Claim) {
    t.absorb_count(TAG, point.len());
    t.absorb_ext(TAG, point);
    t.absorb_ext(TAG, &[*value]);
}

#[derive(Clone, Debug)]
struct Digits {
    widths: Vec<usize>,
    bits: usize,
    stride: usize,
}

impl Digits {
    fn new(widths: &[usize]) -> Result<Self> {
        if widths.is_empty()
            || widths.len() > 61
            || widths.iter().any(|w| !(1..=dsig_twist::MAX_DIGIT_BITS).contains(w))
        {
            return Err(Error::Shape);
        }
        let bits = widths.iter().sum();
        if bits > 61 {
            return Err(Error::Shape);
        }
        let stored: usize = widths.iter().map(|w| 1usize << w).sum();
        Ok(Self {
            widths: widths.to_vec(),
            bits,
            stride: vars(stored).max(6),
        })
    }

    /// (first address bit, first indicator, radix)
    fn chunks(&self) -> impl Iterator<Item = (usize, usize, usize)> + '_ {
        self.widths.iter().scan((0, 0), |(shift, first), &w| {
            let result = (*shift, *first, 1 << w);
            *shift += w;
            *first += 1 << w;
            Some(result)
        })
    }

    fn encode(&self, base: u64) -> Result<Vec<u64>> {
        if base >> self.bits != 0 {
            return Err(Error::Address);
        }
        let mut words = vec![0; 1 << (self.stride - 6)];
        for (shift, first, radix) in self.chunks() {
            let bit = first + ((base >> shift) as usize & (radix - 1));
            words[bit / 64] |= 1 << (bit % 64);
        }
        Ok(words)
    }

    /// Linear coefficients of Λ_i[a,b], in row-major order.
    fn shifted(&self, offset: usize, r: &[F]) -> Term {
        let mut forms = Vec::new();
        for (shift, first, radix) in self.chunks() {
            let digit = ((offset as u64 >> shift) as usize) & (radix - 1);
            let eq = eq_table(&r[shift..shift + radix.ilog2() as usize]);
            if offset == 0 {
                // No carry can be generated. Only Λ_i[0,0] is reachable.
                forms.push(Linear { first, coeffs: eq });
                continue;
            }
            for incoming in 0..2 {
                for outgoing in 0..2 {
                    forms.push(Linear::new(first, radix, |v| {
                        let sum = v + digit + incoming;
                        if sum / radix == outgoing { eq[sum % radix] } else { ZERO }
                    }));
                }
            }
        }
        Term::new(if offset == 0 { Body::Direct } else { Body::Carry }, forms)
    }

    fn overflow(&self, offset: usize) -> Term {
        let mut forms = Vec::new();
        for (shift, first, radix) in self.chunks() {
            let digit = ((offset as u64 >> shift) as usize) & (radix - 1);
            forms.push(Linear::new(first, radix, |v| F::from_bit(v + digit >= radix)));
            forms.push(Linear::new(first, radix, |v| F::from_bit(v + digit + 1 == radix)));
        }
        Term::new(Body::Overflow, forms)
    }

    fn byte_address(&self, point: &[F]) -> Term {
        let weights = eq_table(point);
        let forms = self
            .chunks()
            .map(|(shift, first, radix)| {
                Linear::new(first, radix, |v| {
                    (0..radix.ilog2() as usize)
                        .filter(|&b| v & (1 << b) != 0)
                        .map(|b| weights[3 + shift + b])
                        .sum()
                })
            })
            .collect();
        Term::new(Body::Address, forms)
    }

    fn mirror(&self, point: &[F], alpha: Vec<F>) -> Term {
        let mut forms = Vec::new();
        let mut reflected = Vec::new();
        let mut target = ZERO;
        for ((shift, first, radix), &weight) in self.chunks().zip(&alpha) {
            let r = &point[shift..shift + radix.ilog2() as usize];
            let (x, y) = mirror_tables(r);
            forms.push(Linear { first, coeffs: x });
            reflected.push(Linear { first, coeffs: y });
            target += weight * mirror_pi(r);
        }
        forms.extend(reflected);
        Term::new(Body::Mirror { alpha, target }, forms)
    }
}

/// Same functionals on packed rows for the prover and on openings for the verifier.
struct Linear {
    first: usize,
    coeffs: Vec<F>,
}

impl Linear {
    fn new(first: usize, radix: usize, coefficient: impl Fn(usize) -> F) -> Self {
        Self {
            first,
            coeffs: (0..radix).map(coefficient).collect(),
        }
    }

    fn packed(&self, words: &[u64]) -> F {
        self.coeffs
            .iter()
            .enumerate()
            .filter_map(|(v, &c)| {
                let i = self.first + v;
                (words[i / 64] & (1 << (i % 64)) != 0).then_some(c)
            })
            .sum()
    }

    fn opened(&self, bits: &[F]) -> F {
        self.coeffs.iter().zip(&bits[self.first..]).map(|(&c, &v)| c * v).sum()
    }
}

enum Body {
    Direct,
    Carry,
    Overflow,
    Address,
    Mirror { alpha: Vec<F>, target: F },
}

impl Body {
    fn combine(&self, values: &[F]) -> F {
        match self {
            Self::Direct => values.iter().copied().product(),
            Self::Carry => {
                let mut row = [ONE, ZERO];
                for matrix in values.chunks_exact(4) {
                    let m = Mat2 {
                        m: [[matrix[0], matrix[1]], [matrix[2], matrix[3]]],
                    };
                    row = m.left_mul_vec(row);
                }
                row[0]
            }
            Self::Overflow => values.chunks_exact(2).fold(ZERO, |carry, gp| gp[0] + gp[1] * carry),
            Self::Address => values.iter().copied().sum(),
            Self::Mirror { alpha, target } => {
                let (direct, reflected) = values.split_at(alpha.len());
                mirror_product(&mut crate::hidden::Plain, alpha, direct, reflected) + *target
            }
        }
    }
}

/// Sum_{i<n} eq(local,i) eq(global,start+i). Track carry in start+i and
/// borrow in (n-1)-i. Missing high coordinates of local are fixed to zero.
fn window(local: &[F], global: &[F], start: usize, n: usize) -> F {
    if n == 0 {
        return ZERO;
    }
    let mut states = [[ONE, ZERO], [ZERO, ZERO]];
    for (b, &y) in global.iter().enumerate() {
        let x = local.get(b).copied().unwrap_or(ZERO);
        let mut next = [[ZERO; 2]; 2];
        for (carry, by_borrow) in states.into_iter().enumerate() {
            for (borrow, weight) in by_borrow.into_iter().enumerate() {
                for (bit, p) in [ONE + x, x].into_iter().enumerate() {
                    let sum = ((start >> b) & 1) + bit + carry;
                    let debt = usize::from((((n - 1) >> b) & 1) < bit + borrow);
                    next[sum / 2][debt] += weight * p * if sum % 2 == 0 { ONE + y } else { y };
                }
            }
        }
        states = next;
    }
    states[0][0]
}

struct Weight {
    start: usize,
    count: usize,
    point: Option<Vec<F>>,
    scale: F,
}

impl Weight {
    fn at(&self, z: &[F]) -> F {
        self.scale
            * match &self.point {
                Some(r) => window(r, z, self.start, self.count),
                None => IntervalRobpW2::new(z.len(), self.start as u128, (self.start + self.count) as u128).eval(z),
            }
    }

    fn add_to(&self, out: &mut [F]) {
        let part = &mut out[self.start..self.start + self.count];
        if let Some(r) = &self.point {
            for (v, p) in part.iter_mut().zip(eq_table(r)) {
                *v += self.scale * p;
            }
        } else {
            for v in part {
                *v += self.scale;
            }
        }
    }
}

struct Term {
    body: Body,
    forms: Vec<Linear>,
    weights: Vec<Weight>,
}

impl Term {
    fn new(body: Body, forms: Vec<Linear>) -> Self {
        Self {
            body,
            forms,
            weights: Vec::new(),
        }
    }

    fn weighted(&mut self, start: usize, count: usize, point: &[F], scale: F) {
        self.weights.push(Weight {
            start,
            count,
            point: Some(point.to_vec()),
            scale,
        });
    }

    /// Public masks decompose into differences of prefixes.
    fn masked(&mut self, mask: impl Iterator<Item = bool>, point: &[F], scale: F) {
        let mut live = false;
        for (i, used) in mask.chain([false]).enumerate() {
            if live != used && i > 0 {
                self.weighted(0, i, point, scale);
            }
            live = used;
        }
    }

    fn at(&self, bits: &[F], z: &[F]) -> F {
        let inputs: Vec<_> = self.forms.iter().map(|linear| linear.opened(bits)).collect();
        self.weights.iter().map(|w| w.at(z)).sum::<F>() * self.body.combine(&inputs)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RowProof {
    pub rounds: Vec<Vec<F>>,
    /// All bit columns of one row, at the row sum-check point.
    pub bits: Vec<F>,
}

struct Rows<'a> {
    digits: &'a Digits,
    seg: SegId,
    vars: usize,
    terms: Vec<Term>,
    target: F,
}

impl Rows<'_> {
    fn degree(&self) -> usize {
        (self.digits.widths.len() + 1).max(3)
    }

    fn prove(&self, table: &Bits<'_>, t: &mut BinTranscript) -> (RowProof, Claim) {
        let words = table.segment(self.seg);
        let mut tables = Vec::new();
        for term in &self.terms {
            let mut weight = vec![ZERO; 1 << self.vars];
            for w in &term.weights {
                w.add_to(&mut weight);
            }
            tables.push(weight);
            for form in &term.forms {
                tables.push(
                    words
                        .chunks_exact(1 << (self.digits.stride - 6))
                        .map(|row| form.packed(row))
                        .collect(),
                );
            }
        }
        let (rounds, z, _) = prove_multivariate(t, TAG, tables, self.degree(), |mut values| {
            let mut sum = ZERO;
            for term in &self.terms {
                let (weight, rest) = values.split_first().unwrap();
                let (inputs, tail) = rest.split_at(term.forms.len());
                sum += *weight * term.body.combine(inputs);
                values = tail;
            }
            sum
        });
        let bits = fold_shared(words, self.digits.stride + self.vars, self.digits.stride, &z);
        let claim = self.open(table.layout, &z, &bits, t);
        (RowProof { rounds, bits }, claim)
    }

    fn verify(&self, layout: &Layout, proof: &RowProof, t: &mut BinTranscript) -> Result<Claim> {
        if proof.bits.len() != 1 << self.digits.stride {
            return Err(Error::Shape);
        }
        let (z, last) =
            verify_rounds(t, TAG, self.target, &proof.rounds, self.vars, self.degree()).ok_or(Error::Shape)?;
        if self.terms.iter().map(|term| term.at(&proof.bits, &z)).sum::<F>() != last {
            return Err(Error::Rows);
        }
        Ok(self.open(layout, &z, &proof.bits, t))
    }

    fn open(&self, layout: &Layout, z: &[F], bits: &[F], t: &mut BinTranscript) -> Claim {
        // Bind row values before compressing their bit axis.
        t.absorb_ext(TAG, bits);
        let mut point = t.challenge_exts(self.digits.stride);
        let value = mle_eval(bits, &point);
        point.extend_from_slice(z);
        (layout.lift(self.seg, &point), value)
    }
}

/// Virtual entry (after=false) or exit (true), indexed by bit, word in
/// columns, then lane. Inactive lanes in the region read zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VirtualRead {
    pub region: usize,
    pub after: bool,
    pub columns: Vec<usize>,
    pub claim: Claim,
}

impl VirtualRead {
    /// An aligned interval is already a subcube of the state table.
    fn aligned(&self) -> bool {
        let first = self.columns[0];
        first.is_multiple_of(self.columns.len()) && self.columns.iter().enumerate().all(|(i, &c)| c == first + i)
    }

    fn lanes(&self) -> &[F] {
        &self.claim.0[6 + vars(self.columns.len())..]
    }
    fn weights(&self) -> Vec<F> {
        eq_table(&self.claim.0[6..6 + vars(self.columns.len())])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CycleProof {
    pub rounds: Vec<Vec<F>>,
    pub access: Vec<F>,
    /// One evaluation per aligned read, otherwise one per requested column.
    pub state: Vec<Vec<F>>,
    pub rows: RowProof,
}

#[derive(Clone, Debug)]
pub struct CycleLink {
    pointers: SegId,
    states: SegId,
    steps: usize,
    active: Vec<usize>,
    starts: Vec<usize>,
    tiers: Vec<usize>,
    entry: Vec<u64>,
    exit: Vec<u64>,
    digits: Digits,
}

impl CycleLink {
    /// One packed pointer per live row, concatenating regions without gaps.
    /// States are S[0..=steps], each padded to a power of two in words.
    pub fn new(
        layout: &Layout,
        pointers: SegId,
        states: SegId,
        steps: usize,
        active: Vec<usize>,
        entry: Vec<u64>,
        exit: Vec<u64>,
    ) -> Result<Self> {
        if pointers == states || steps == 0 || steps > 1 << 24 || entry.is_empty() || entry.len() != exit.len() {
            return Err(Error::Shape);
        }
        let mut total = 0usize;
        let mut starts = Vec::with_capacity(active.len());
        for &n in &active {
            starts.push(total);
            total = total.checked_add(n).ok_or(Error::Shape)?;
        }
        if total != steps {
            return Err(Error::Shape);
        }
        let widths = PointerLinkCo::chunk_widths(vars(steps + 1)).ok_or(Error::Shape)?;
        let digits = Digits::new(&widths)?;
        let link = Self {
            pointers,
            states,
            steps,
            active,
            starts,
            tiers: Vec::new(),
            entry,
            exit,
            digits,
        };
        link.check(layout)?;
        Ok(link)
    }

    /// Require the cycles of each tier to cover its own public interval,
    /// in addition to the global parity check. The registered region order
    /// has one contiguous group for each tier.
    pub fn with_tiers(mut self, tiers: Vec<usize>) -> Result<Self> {
        if tiers.len() != self.active.len() || !tiers.is_sorted() {
            return Err(Error::Shape);
        }
        self.tiers = tiers;
        Ok(self)
    }

    fn check(&self, layout: &Layout) -> Result<()> {
        segment(layout, self.pointers, 6 + vars(self.steps))?;
        segment(layout, self.states, 6 + vars(self.entry.len()) + self.digits.bits)
    }

    pub fn encode(&self, cycle: usize) -> Result<u64> {
        if cycle >= self.steps {
            return Err(Error::Pointer);
        }
        Ok(PointerLinkCo::encode_pointer(&self.digits.widths, cycle))
    }

    fn decode(&self, pointer: u64) -> Result<usize> {
        let mut cycle = 0usize;
        for (shift, first, radix) in self.digits.chunks() {
            let value = (pointer >> first) & (u64::MAX >> (64 - radix));
            if !value.is_power_of_two() {
                return Err(Error::Pointer);
            }
            cycle |= (value.trailing_zeros() as usize) << shift;
        }
        if cycle >= self.steps {
            return Err(Error::Pointer);
        }
        Ok(cycle)
    }

    fn state_point(&self, layout: &Layout, col: usize, low: &[F], cycle: &[F]) -> Vec<F> {
        let mut point = low.to_vec();
        let free = low.len() - 6;
        point.extend(bits_point::<F>(col >> free, vars(self.entry.len()) - free));
        point.extend_from_slice(cycle);
        layout.lift(self.states, &point)
    }

    fn bind(
        &self,
        layout: &Layout,
        reads: &[VirtualRead],
        continues: &[(usize, Claim)],
        t: &mut BinTranscript,
    ) -> Result<(Vec<Claim>, Vec<F>)> {
        self.check(layout)?;
        t.absorb_header(TAG, b"dsig-slab/hotwire-cycle/v1");
        bind_sizes(t, &[self.pointers.0, self.states.0, self.steps, self.entry.len()]);
        bind_sizes(t, &self.active);
        bind_sizes(t, &self.tiers);
        t.absorb_words(TAG, &self.entry);
        t.absorb_words(TAG, &self.exit);
        t.absorb_count(TAG, reads.len());
        for read in reads {
            let n = *self.active.get(read.region).ok_or(Error::Shape)?;
            if !read.columns.len().is_power_of_two()
                || read.columns.iter().any(|&i| i >= self.entry.len())
                || read.claim.0.len() != 6 + vars(read.columns.len()) + vars(n)
            {
                return Err(Error::Shape);
            }
            bind_sizes(t, &[read.region, usize::from(read.after)]);
            bind_sizes(t, &read.columns);
            bind_claim(t, &read.claim);
        }
        t.absorb_count(TAG, continues.len());
        for (region, claim) in continues {
            let count = *self.active.get(*region).ok_or(Error::Shape)?;
            if claim.0.len() != 6 + vars(count) {
                return Err(Error::Shape);
            }
            t.absorb_count(TAG, *region);
            bind_claim(t, claim);
        }
        let free = self.entry.len().trailing_zeros() as usize;
        let low = t.challenge_exts(6 + free);
        let mut claims = Vec::new();
        for (j, words) in [(0, &self.entry), (self.steps, &self.exit)] {
            let cycle = bits_point(j, self.digits.bits);
            for (block, part) in words.chunks_exact(1 << free).enumerate() {
                let z = self.state_point(layout, block << free, &low, &cycle);
                claims.push((z, mle_eval_bits(part, &low)));
            }
        }
        Ok((claims, t.challenge_exts(reads.len())))
    }

    /// Bind all access values before drawing fresh coefficients, so an
    /// access defect cannot be chosen to cancel another defect or parity.
    fn rows(
        &self,
        reads: &[VirtualRead],
        continues: &[(usize, Claim)],
        r: &[F],
        access: &[F],
        t: &mut BinTranscript,
    ) -> Rows<'_> {
        let n = vars(self.steps);
        let mut input = self.digits.shifted(0, r);
        input.weights.push(Weight {
            start: 0,
            count: self.steps,
            point: None,
            scale: ONE,
        });
        let mut output = self.digits.shifted(1, r);
        let mut target = PrefixRobpW2::new(r.len(), self.steps as u128).eval(r);
        let mut start = 0;
        for tier in self.tiers.chunk_by(|a, b| a == b) {
            let end = start + tier.len();
            let scale = t.challenge_ext();
            let weight = Weight {
                start: self.starts[start],
                count: self.active[start..end].iter().sum(),
                point: None,
                scale,
            };
            target += weight.at(r);
            input.weights.push(weight);
            start = end;
        }
        for (q, &value) in reads.iter().zip(access) {
            let mu = t.challenge_ext();
            let term = if q.after { &mut output } else { &mut input };
            term.weighted(self.starts[q.region], self.active[q.region], q.lanes(), mu);
            target += mu * value;
        }
        let mut mirror = self.digits.mirror(r, t.challenge_exts(self.digits.widths.len()));
        mirror.weighted(0, self.steps, &t.challenge_exts(n), ONE);
        let mut terms = vec![input, mirror];
        if !continues.is_empty() {
            let mut last = self.digits.shifted(0, &bits_point(self.steps - 1, self.digits.bits));
            for (region, (z, y)) in continues {
                let (bits, lanes) = z.split_at(6);
                let count = self.active[*region];
                let scale = t.challenge_ext();
                let bit_zero = eq_at_index(bits, 0);
                let live = PrefixRobpW2::new(lanes.len(), count as u128).eval(lanes);
                // Each live row has flag one except the unique final step.
                target += scale * (*y + bit_zero * live);
                last.weighted(self.starts[*region], count, lanes, scale * bit_zero);
            }
            terms.push(last);
        }
        if !output.weights.is_empty() {
            terms.push(output);
        }
        Rows {
            digits: &self.digits,
            seg: self.pointers,
            vars: n,
            terms,
            target,
        }
    }

    fn index_final(
        &self,
        layout: &Layout,
        reads: &[VirtualRead],
        r: &[F],
        access: &[F],
        state: &[Vec<F>],
        beta: &[F],
        claims: &mut Vec<Claim>,
        t: &mut BinTranscript,
    ) -> Result<F> {
        if access.len() != reads.len() || state.len() != reads.len() {
            return Err(Error::Shape);
        }
        t.absorb_ext(TAG, access);
        let mut result = ZERO;
        for (k, q) in reads.iter().enumerate() {
            let aligned = q.aligned();
            if state[k].len() != if aligned { 1 } else { q.columns.len() } {
                return Err(Error::Shape);
            }
            t.absorb_ext(TAG, &state[k]);
            let value = if aligned {
                let low = &q.claim.0[..6 + vars(q.columns.len())];
                claims.push((self.state_point(layout, q.columns[0], low, r), state[k][0]));
                state[k][0]
            } else {
                let mut gathered = ZERO;
                for ((&col, &y), w) in q.columns.iter().zip(&state[k]).zip(q.weights()) {
                    claims.push((self.state_point(layout, col, &q.claim.0[..6], r), y));
                    gathered += w * y;
                }
                gathered
            };
            result += beta[k] * access[k] * value;
        }
        Ok(result)
    }

    pub fn prove(
        &self,
        table: &Bits<'_>,
        reads: &[VirtualRead],
        t: &mut BinTranscript,
    ) -> Result<(CycleProof, Vec<Claim>)> {
        self.prove_with_flags(table, reads, &[], t)
    }

    /// The host supplies one claim on its continue word per region, at a
    /// fresh point indexed by bit and local lane. Padding flags are zero.
    pub fn prove_with_flags(
        &self,
        table: &Bits<'_>,
        reads: &[VirtualRead],
        continues: &[(usize, Claim)],
        t: &mut BinTranscript,
    ) -> Result<(CycleProof, Vec<Claim>)> {
        if table.words.len() != table.layout.words() {
            return Err(Error::Shape);
        }
        let (mut claims, beta) = self.bind(table.layout, reads, continues, t)?;
        let pointers = table.segment(self.pointers);
        let states = table.segment(self.states);
        let stride = 1 << vars(self.entry.len());
        let w = self.digits.bits;
        let mut tables = Vec::new();
        for q in reads {
            let mut weight = vec![ZERO; 1 << w];
            let start = self.starts[q.region];
            for (lane, eq) in eq_table(q.lanes()).into_iter().take(self.active[q.region]).enumerate() {
                let j = self.decode(pointers[start + lane])? + usize::from(q.after);
                weight[j] += eq;
            }
            tables.push(weight);
            let bit_weights = eq_table(&q.claim.0[..6]);
            let lut = dsig_binfield::poly::WordBitMap::new(bit_weights.as_slice().try_into().unwrap());
            let gather = q.weights();
            tables.push(
                states
                    .chunks_exact(stride)
                    .map(|row| {
                        q.columns
                            .iter()
                            .zip(&gather)
                            .map(|(&col, &scale)| scale * lut.eval(row[col]))
                            .sum()
                    })
                    .collect(),
            );
        }
        let (rounds, r, finals) = if reads.is_empty() {
            (Vec::new(), t.challenge_exts(w), Vec::new())
        } else {
            prove_multivariate(t, TAG, tables, 2, |v| {
                beta.iter()
                    .zip(v.chunks_exact(2))
                    .map(|(&b, pair)| b * pair.iter().copied().product::<F>())
                    .sum()
            })
        };
        let access: Vec<_> = finals.iter().step_by(2).copied().collect();
        let mut state = Vec::new();
        if !reads.is_empty() {
            let low = 6 + vars(self.entry.len());
            let mut unfolded = None;
            for (q, &value) in reads.iter().zip(finals.iter().skip(1).step_by(2)) {
                if q.aligned() {
                    state.push(vec![value]);
                    continue;
                }
                let at_r = unfolded.get_or_insert_with(|| fold_shared(states, low + w, low, &r));
                let bit = eq_table(&q.claim.0[..6]);
                state.push(
                    q.columns
                        .iter()
                        .map(|&c| at_r[64 * c..64 * c + 64].iter().zip(&bit).map(|(&x, &y)| x * y).sum())
                        .collect(),
                );
            }
        }
        self.index_final(table.layout, reads, &r, &access, &state, &beta, &mut claims, t)?;
        let (rows, claim) = self.rows(reads, continues, &r, &access, t).prove(table, t);
        claims.push(claim);
        Ok((
            CycleProof {
                rounds,
                access,
                state,
                rows,
            },
            claims,
        ))
    }

    pub fn verify(
        &self,
        layout: &Layout,
        reads: &[VirtualRead],
        proof: &CycleProof,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>> {
        self.verify_with_flags(layout, reads, &[], proof, t)
    }

    /// The caller must also authenticate the supplied host claims.
    pub fn verify_with_flags(
        &self,
        layout: &Layout,
        reads: &[VirtualRead],
        continues: &[(usize, Claim)],
        proof: &CycleProof,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>> {
        let (mut claims, beta) = self.bind(layout, reads, continues, t)?;
        let w = self.digits.bits;
        let (r, last) = if reads.is_empty() {
            if !proof.rounds.is_empty() {
                return Err(Error::Shape);
            }
            (t.challenge_exts(w), ZERO)
        } else {
            let initial = reads.iter().zip(&beta).map(|(q, &b)| q.claim.1 * b).sum();
            verify_rounds(t, TAG, initial, &proof.rounds, w, 2).ok_or(Error::Shape)?
        };
        if self.index_final(layout, reads, &r, &proof.access, &proof.state, &beta, &mut claims, t)? != last {
            return Err(Error::Index);
        }
        let rows = self.rows(reads, continues, &r, &proof.access, t);
        claims.push(rows.verify(layout, &proof.rows, t)?);
        Ok(claims)
    }
}

/// A physical byte range represented by one RAM-relative word index.
#[derive(Clone, Debug)]
pub struct BlockPort {
    digits: Digits,
    indicators: Vec<u64>,
    words: usize,
}

impl BlockPort {
    pub fn new(base: u64, words: usize, ram_base: u64, widths: &[usize]) -> Result<Self> {
        let digits = Digits::new(widths)?;
        if (base | ram_base) & 7 != 0 || words == 0 || words as u64 > 1 << digits.bits {
            return Err(Error::Address);
        }
        let word = base.checked_sub(ram_base).ok_or(Error::Address)? / 8;
        let indicators = digits.encode(word)?;
        if (words - 1) as u64 > (u64::MAX - base) / 8 {
            return Err(Error::Address);
        }
        let overflow = digits.overflow(words - 1);
        let inputs: Vec<_> = overflow.forms.iter().map(|form| form.packed(&indicators)).collect();
        if overflow.body.combine(&inputs) != ZERO {
            return Err(Error::Address);
        }
        Ok(Self {
            digits,
            indicators,
            words,
        })
    }

    pub fn indicators(&self) -> &[u64] {
        &self.indicators
    }

    /// Publicly masked offset indicator. Reads above the last word are zero.
    pub fn shifted(&self, offset: usize, address: &[F]) -> Result<F> {
        if address.len() != self.digits.bits {
            return Err(Error::Shape);
        }
        if offset >= self.words {
            return Ok(ZERO);
        }
        // TwistPorts.chainEntry_eq_walk. The private constructor sets one
        // bit per digit, so only one carry path is reachable. The row
        // sum-check still evaluates the full matrices on folded rows.
        let mut carry = 0;
        let mut value = ONE;
        for (shift, first, radix) in self.digits.chunks() {
            let digit = (0..radix)
                .find(|v| {
                    let i = first + v;
                    self.indicators[i / 64] & (1 << (i % 64)) != 0
                })
                .ok_or(Error::Pointer)?;
            let addend = ((offset as u64 >> shift) as usize) & (radix - 1);
            let sum = digit + addend + carry;
            carry = sum / radix;
            value *= eq_at_index(&address[shift..shift + radix.ilog2() as usize], sum % radix);
        }
        Ok(if carry == 0 { value } else { ZERO })
    }
}

impl MemBatch {
    pub fn block_port(&self, ram_base: u64, widths: &[usize]) -> Result<BlockPort> {
        BlockPort::new(self.base, self.cells.len(), ram_base, widths)
    }
}

/// RAM word indices are relative to byte address zero in this reduction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BlockRead {
    /// Byte-address MLE of a regional window, bit first and row second.
    Bases { start: usize, count: usize, claim: Claim },
    /// MLE over records of [offset < n] eq(address, A + offset).
    Shifted {
        offset: usize,
        address: Vec<F>,
        claim: Claim,
    },
}

pub type BlockProof = RowProof;

#[derive(Clone, Debug)]
pub struct BlockLink {
    bases: SegId,
    digits: Digits,
    lengths: Vec<usize>,
}

impl BlockLink {
    /// Public lengths in record order. A zero-length span has no port.
    pub fn new(layout: &Layout, bases: SegId, widths: Vec<usize>, lengths: Vec<usize>) -> Result<Self> {
        let digits = Digits::new(&widths)?;
        if lengths.is_empty() || lengths.iter().any(|&n| n == 0 || n as u64 > 1 << digits.bits) {
            return Err(Error::Shape);
        }
        segment(layout, bases, digits.stride + vars(lengths.len()))?;
        Ok(Self { bases, digits, lengths })
    }

    fn rows(&self, layout: &Layout, reads: &[BlockRead], t: &mut BinTranscript) -> Result<Rows<'_>> {
        let count = self.lengths.len();
        let n = vars(count);
        segment(layout, self.bases, self.digits.stride + n)?;
        t.absorb_header(TAG, b"dsig-slab/hotwire-block/v1");
        t.absorb_count(TAG, self.bases.0);
        bind_sizes(t, &self.digits.widths);
        bind_sizes(t, &self.lengths);
        t.absorb_count(TAG, reads.len());
        for read in reads {
            match read {
                BlockRead::Bases {
                    start,
                    count: len,
                    claim,
                } => {
                    if !start.checked_add(*len).is_some_and(|end| end <= count) || claim.0.len() != 6 + vars(*len) {
                        return Err(Error::Shape);
                    }
                    bind_sizes(t, &[0, *start, *len]);
                    bind_claim(t, claim);
                }
                BlockRead::Shifted { offset, address, claim } => {
                    if address.len() != self.digits.bits
                        || claim.0.len() != n
                        || *offset as u64 >= 1 << self.digits.bits
                    {
                        return Err(Error::Shape);
                    }
                    bind_sizes(t, &[1, *offset]);
                    t.absorb_ext(TAG, address);
                    bind_claim(t, claim);
                }
            }
        }
        let r = t.challenge_exts(self.digits.bits);
        let tau = t.challenge_exts(n);
        let mut mirror = self.digits.mirror(&r, t.challenge_exts(self.digits.widths.len()));
        mirror.weighted(0, count, &tau, ONE);
        let mut terms = vec![mirror];
        for len in self.lengths.iter().copied().collect::<BTreeSet<_>>() {
            let mut bound = self.digits.overflow(len - 1);
            bound.masked(self.lengths.iter().map(|&m| m == len), &tau, t.challenge_ext());
            terms.push(bound);
        }
        let mut target = ZERO;
        for read in reads {
            let scale = t.challenge_ext();
            match read {
                BlockRead::Bases { start, count, claim } => {
                    let mut addr = self.digits.byte_address(&claim.0[..6]);
                    addr.weighted(*start, *count, &claim.0[6..], scale);
                    terms.push(addr);
                    target += scale * claim.1;
                }
                BlockRead::Shifted { offset, address, claim } => {
                    let mut shifted = self.digits.shifted(*offset, address);
                    shifted.masked(self.lengths.iter().map(|&m| m > *offset), &claim.0, scale);
                    terms.push(shifted);
                    target += scale * claim.1;
                }
            }
        }
        Ok(Rows {
            digits: &self.digits,
            seg: self.bases,
            vars: n,
            terms,
            target,
        })
    }

    pub fn prove(
        &self,
        table: &Bits<'_>,
        reads: &[BlockRead],
        t: &mut BinTranscript,
    ) -> Result<(BlockProof, Vec<Claim>)> {
        if table.words.len() != table.layout.words() {
            return Err(Error::Shape);
        }
        let (proof, claim) = self.rows(table.layout, reads, t)?.prove(table, t);
        Ok((proof, vec![claim]))
    }

    pub fn verify(
        &self,
        layout: &Layout,
        reads: &[BlockRead],
        proof: &BlockProof,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>> {
        Ok(vec![self.rows(layout, reads, t)?.verify(layout, proof, t)?])
    }
}

#[cfg(test)]
mod tests;
