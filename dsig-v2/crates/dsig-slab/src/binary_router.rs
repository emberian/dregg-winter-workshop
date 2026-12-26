// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shifts and sub-word stores as bit routings, with nothing committed for them ([`BinaryRouterCo`]).
//!
//! In a shift, and in a store of one to eight bytes into a 64-bit word, every output bit is zero or a
//! fixed sum of input bits, and the instruction says which. Magnetar (Setty 2026, section 5.4) writes
//! this as
//!
//! ```text
//! Y(o, j) = sum_(u, h) X(u, j) Q(h, j) R(o, u, h),
//! ```
//!
//! `Y` the output word of lane `j`, `X` its source bits, `Q` the selector of the routing `h` in use and
//! `R` public. All of them are words the lane already holds; [`Routing`] is the table `R`.
//!
//! The routing index `h` is a string of digits, and `Q(h, j)` is the product of one factor a digit
//! ([`Selector`]): a field of `2^v` bits with at most one set, or a single bit of the lane, whose two
//! indicators are `1 + b` and `b`. So a shift takes its amount from the six low bits of the amount
//! word as they are, or from one-hot fields where a table read has left those.
//!
//! # The argument
//!
//! 1. At a random `(r_o, r_j)` the prover sends `y = Y~(r_o, r_j)`: a claim on the table.
//! 2. **Routing rounds**, over `(u, h)`, degree 2: `y = sum_(u, h) W(u, h) R~(r_o, u, h)` with
//!    `W(u, h) = sum_j eq(r_j, j) X(u, j) Q(h, j)`. They end at `(r_u, r_h)`; the prover sends
//!    `w = W~(r_u, r_h)` and the verifier evaluates `R~(r_o, r_u, r_h)` itself in a fixed number of
//!    products ([`Routing::eval`]).
//! 3. **Lane rounds**: `w = sum_j eq(r_j, j) X~(r_u, j) prod_i Q_i~(r_(h_i), j)`. In the same rounds,
//!    for each one-hot field, a random multiple of `0 = sum_j eq(r_j, j) (Q_i~(r_(h_i), j)^3 +
//!    C(r_(h_i)) Q_i~(r_(h_i)', j))`: the collision check of [`crate::twist::one_hot`] at the point
//!    where the field is opened anyway. One-hotness costs one evaluation a field and no round.
//! 4. Every value is a point claim on the table: the output, each source word, each selector, and the
//!    second point of each one-hot field.
//!
//! The coprocessor says what the output is for the routing the lane's selector names. That the
//! selector names the instruction's routing (the shift's kind, the store's width, the amount) and that
//! a store stays inside its word (`offset + width <= 8`; bytes past it are dropped here) is the
//! caller's statement about those words.
//!
//! In Lean, `Dsig.Piop.BinaryRouter` proves the routing program evaluates the extension of the
//! Boolean table (`Tape.validated_eq`). A table with two selector bits set in one field or a wrong output
//! is accepted with probability at most `((6 + n) + 2 (p + q) + 1 + D n) / |E|`, for `2^n` lanes, `p + q`
//! routing rounds and lane rounds of degree `D` (`binaryRouter_sound`); and a lane whose selector names a
//! shift or a store holds the shifted word or `old ^ new` (`laneOk_shift`, `laneOk_store`).

use std::sync::LazyLock;

use dsig_binfield::poly::WordBitMap;
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinExt, BinTranscript, ChallengeField};
use dsig_field::par;
use dsig_field::poly::eq_table;
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{bind, prove_multivariate_with, quadratic_message};

use crate::hidden::{Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx, verify_quad_rounds, verify_rounds};
use crate::layout::Layout;
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use crate::twist::one_hot::{LaneHost, collision, eq_points, field_bits, frobenius_point};

const LABEL: &[u8] = b"dsig-spine/binary-router";
const LABEL_OUT: &[u8] = b"dsig-spine/binary-router/out";
const LABEL_ROUTE: &[u8] = b"dsig-spine/binary-router/route";
const LABEL_LANE: &[u8] = b"dsig-spine/binary-router/lane";
const LABEL_EVALS: &[u8] = b"dsig-spine/binary-router/evals";

/// Bit variables of a word.
const WORD: usize = 6;

/// The kind of a 64-bit shift, the top digit of [`Routing::Shift64`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShiftKind {
    Left,
    Right,
    /// Fills with the sign bit.
    ArithmeticRight,
    /// Bits past the top come back at the bottom. A rotation right by `s` is one left by `64 - s`.
    RotateLeft,
}

/// A public routing table `R(o, u, h)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Routing {
    /// `h = amount + 64 kind`, one source word; the output is the shifted word.
    Shift64,
    /// `h = amount + 32 kind`. The low 32 bits shift independently, then zero extend.
    Shift32,
    /// `h = log2(bytes) + 4 offset`, sources the old memory word and the stored register; the output is
    /// `old ^ new`, `new` the old word with bytes `offset ..` replaced by the register's low bytes.
    Store64,
}

impl Routing {
    /// Variables of the routing index `h`.
    pub const fn index_vars(self) -> usize {
        match self {
            Self::Shift64 => 8,
            Self::Shift32 => 7,
            Self::Store64 => 5,
        }
    }

    /// `log2` of the number of source words.
    const fn source_vars(self) -> usize {
        match self {
            Self::Shift64 | Self::Shift32 => 0,
            Self::Store64 => 1,
        }
    }

    pub const fn sources(self) -> usize {
        1 << self.source_vars()
    }

    pub const fn shift(kind: ShiftKind, amount: usize) -> usize {
        assert!(amount < 64);
        amount
            + 64 * match kind {
                ShiftKind::Left => 0,
                ShiftKind::Right => 1,
                ShiftKind::ArithmeticRight => 2,
                ShiftKind::RotateLeft => 3,
            }
    }

    pub const fn shift32(kind: ShiftKind, amount: usize) -> usize {
        assert!(amount < 32);
        amount + Self::shift(kind, 0) / 2
    }

    /// The index of a store of `2^log_bytes` bytes from byte `offset`.
    pub const fn store(log_bytes: usize, offset: usize) -> usize {
        assert!(log_bytes < 4 && offset < 8);
        log_bytes + 4 * offset
    }

    /// The sources `u` (bit `b` of source word `s` is `b + 64 s`) that output bit `o` sums under `h`.
    pub fn route(self, o: usize, h: usize) -> impl Iterator<Item = usize> {
        let (a, b) = match self {
            Self::Shift32 if o >= 32 => (None, None),
            Self::Shift64 | Self::Shift32 => {
                let width = if self == Self::Shift32 { 32 } else { 64 };
                let (amount, kind) = (h % width, h / width);
                let u = match kind {
                    0 => o.checked_sub(amount),
                    1 => Some(o + amount).filter(|&u| u < width),
                    2 => Some((o + amount).min(width - 1)),
                    _ => Some((o + width - amount) % width),
                };
                (u, None)
            }
            Self::Store64 => {
                let (bytes, offset) = (1usize << (h % 4), h / 4);
                let byte = o / 8;
                if byte >= offset && byte < offset + bytes { (Some(o), Some(64 + o - 8 * offset)) } else { (None, None) }
            }
        };
        a.into_iter().chain(b)
    }

    /// The output word of `sources` under the routing `h`.
    pub fn apply(self, sources: &[u64], h: usize) -> u64 {
        (0..64).fold(0, |y, o| y | self.route(o, h).fold(0, |bit, u| bit ^ ((sources[u / 64] >> (u % 64)) & 1)) << o)
    }

    /// Evaluate Lean's straight-line program for `R~(o, u, h)`. The inputs are the two field
    /// constants, then the three points in little-endian order. The last instruction is the result.
    pub fn eval<E: ChallengeField>(self, o: &[E], u: &[E], h: &[E]) -> E {
        self.eval_with(o, u, h, [E::ZERO, E::ONE], |a, b| a + b, |a, b| a * b)
    }

    fn eval_with<T: Copy>(self, o: &[T], u: &[T], h: &[T], constants: [T; 2], add: impl Fn(T, T) -> T, mul: impl Fn(T, T) -> T) -> T {
        assert_eq!((o.len(), u.len(), h.len()), (WORD, WORD + self.source_vars(), self.index_vars()));
        let [shift64, shift32, store64] = &*PROGRAMS;
        let code = match self {
            Self::Shift64 => shift64,
            Self::Shift32 => shift32,
            Self::Store64 => store64,
        };
        let mut slots = Vec::with_capacity(2 + o.len() + u.len() + h.len() + code.len());
        slots.extend(constants);
        slots.extend_from_slice(o);
        slots.extend_from_slice(u);
        slots.extend_from_slice(h);
        for &(op, i, j) in code {
            let (a, b) = (slots[usize::from(i)], slots[usize::from(j)]);
            slots.push(if op == 0 { add(a, b) } else { mul(a, b) });
        }
        *slots.last().unwrap()
    }

    /// `R~(r_o, u, h)` for every Boolean `(u, h)`, at `u + 2^(6 + source_vars) h`.
    fn table<E: ChallengeField>(self, r_o: &[E]) -> Vec<E> {
        let source_bits = 64 * self.sources();
        let eq = eq_table(r_o);
        let mut out = vec![E::ZERO; source_bits << self.index_vars()];
        for (h, row) in out.chunks_exact_mut(source_bits).enumerate() {
            for (o, &e) in eq.iter().enumerate() {
                for u in self.route(o, h) {
                    row[u] += e;
                }
            }
        }
        out
    }
}

const ROUTER_BYTES: &[u8] = include_bytes!("../descriptors/binary_router.bin");
const ROUTER_SHA3_256: &str = "2f29971a67b76a9b0447266b3071c322b14bb9959fed5d1f12d684193d0d9f25";

type RouterPrograms = [Vec<(u8, u16, u16)>; 3];

static PROGRAMS: LazyLock<RouterPrograms> = LazyLock::new(|| {
    let pin: [u8; 32] = std::array::from_fn(|i| u8::from_str_radix(&ROUTER_SHA3_256[2 * i..2 * i + 2], 16).unwrap());
    assert_eq!(dsig_field::keccak::sha3_256(ROUTER_BYTES), pin, "stale binary_router.bin");
    read_programs(ROUTER_BYTES).expect("invalid binary_router.bin from dsig/binary-router")
});

/// BR01 has three programs with a little-endian u32 instruction count each. An instruction
/// names an operation (0 adds, 1 multiplies) and two earlier slots as little-endian u16s.
fn read_programs(bytes: &[u8]) -> Option<RouterPrograms> {
    let mut rest = bytes.strip_prefix(b"BR01")?;
    let mut programs = RouterPrograms::default();
    for (routing, code) in [Routing::Shift64, Routing::Shift32, Routing::Store64].into_iter().zip(&mut programs) {
        let (count, body) = rest.split_first_chunk::<4>()?;
        let n = usize::try_from(u32::from_le_bytes(*count)).ok()?;
        let inputs = 2 + WORD + WORD + routing.source_vars() + routing.index_vars();
        if n == 0 || n > usize::from(u16::MAX) + 1 - inputs {
            return None;
        }
        let (instructions, tail) = body.split_at_checked(5 * n)?;
        rest = tail;
        code.reserve(n);
        for &[op, a, b, c, d] in instructions.as_chunks::<5>().0 {
            let (i, j) = (u16::from_le_bytes([a, b]), u16::from_le_bytes([c, d]));
            if op > 1 || usize::from(i.max(j)) >= inputs + code.len() {
                return None;
            }
            code.push((op, i, j));
        }
    }
    rest.is_empty().then_some(programs)
}

/// The factor of one digit of the routing index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Selector {
    /// `2^vars` positions of the lane from `at`, a multiple of `2^vars`: indicator `v` of the digit's
    /// value `v`, at most one set (checked here). All clear selects no routing and the output is zero.
    OneHot { at: usize, vars: usize },
    /// The digit is one bit, position `at` of the lane.
    Bit { at: usize },
}

impl Selector {
    pub const fn vars(self) -> usize {
        match self {
            Self::OneHot { vars, .. } => vars,
            Self::Bit { .. } => 1,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RouterError {
    /// The host is not a segment of that shape, a word or field lies outside the lane, or the
    /// selectors' digits do not make up the routing index.
    Shape,
    /// The routing rounds do not end at `w R~`.
    Route,
    /// The lane rounds do not end at their summand of the sent values.
    Lane,
    /// A routing challenge fell on one of the two roots of `1 + x + x^2`; the proof is made again
    /// under another statement or salt.
    Challenge,
}

/// `output = Routing(sources, selector)` in every lane of a segment, over the challenge field `E`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinaryRouterCo<E: ChallengeField = BinExt> {
    routing: Routing,
    host: LaneHost,
    output: usize,
    sources: Vec<usize>,
    selectors: Vec<Selector>,
    field: core::marker::PhantomData<E>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinaryRouterProof<E: ChallengeField = BinExt> {
    /// `Y~(r_o, r_j)`.
    pub output: E,
    /// `[c0, c2]` of each routing round.
    pub route_rounds: Vec<[E; 2]>,
    /// `W~(r_u, r_h)`.
    pub routed: E,
    pub lane_rounds: Vec<Vec<E>>,
    /// At the lane point: each source word at `r_u`, each selector (a one-hot field at its digit's
    /// point, a bit as it is), then each one-hot field at its second point.
    pub evals: Vec<E>,
}

impl<E: ChallengeField> BinaryRouterProof<E> {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.ext(self.output);
        w.count(self.route_rounds.len());
        w.exts(self.route_rounds.as_flattened());
        w.ext(self.routed);
        w.rounds(&self.lane_rounds);
        w.count(self.evals.len());
        w.exts(&self.evals);
        w.finish()
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let output = r.field()?;
        let n = r.count_within(64, 2 * E::BYTES)?;
        let route: Vec<E> = r.fields(2 * n)?;
        let routed = r.field()?;
        let lane_rounds = r.field_rounds()?;
        let n = r.count_within(64, E::BYTES)?;
        let evals = r.fields(n)?;
        r.finish()?;
        Some(Self { output, route_rounds: route.chunks_exact(2).map(|p| [p[0], p[1]]).collect(), routed, lane_rounds, evals })
    }

    /// The elements in the order they were sent.
    pub fn elements(&self) -> Vec<E> {
        let mut out = vec![self.output];
        out.extend(self.route_rounds.as_flattened());
        out.push(self.routed);
        out.extend(self.lane_rounds.iter().flatten());
        out.extend(&self.evals);
        out
    }
}

impl BinaryRouterCo {
    /// `output` and `sources` are words of the lane; `selectors` are the digits of the routing index,
    /// low digit first.
    pub fn new(layout: &Layout, host: LaneHost, routing: Routing, output: usize, sources: Vec<usize>, selectors: Vec<Selector>) -> Result<Self, RouterError> {
        let co = Self { routing, host, output, sources, selectors, field: core::marker::PhantomData };
        if co.fits(layout) { Ok(co) } else { Err(RouterError::Shape) }
    }
}

/// The verifier's coins of the lane rounds, and what it computes from the routing point.
struct LaneCoins<E> {
    r_u: Vec<E>,
    /// `eq` of the source-word variables.
    source_weights: Vec<E>,
    /// The digit's point of each selector.
    digits: Vec<Vec<E>>,
    /// Per one-hot selector: its index, `C(r)`, `r'` and its random weight.
    collisions: Vec<(usize, E, Vec<E>, E)>,
}

impl<E: ChallengeField> BinaryRouterCo<E> {
    /// The same router over the challenge field `F`.
    pub fn over<F: ChallengeField>(self) -> BinaryRouterCo<F> {
        let Self { routing, host, output, sources, selectors, .. } = self;
        BinaryRouterCo { routing, host, output, sources, selectors, field: core::marker::PhantomData }
    }

    fn fits(&self, layout: &Layout) -> bool {
        self.host.fits(layout)
            && self.sources.len() == self.routing.sources()
            && self.sources.iter().chain([&self.output]).all(|&w| w >> self.host.word_vars == 0)
            && self.selectors.iter().map(|s| s.vars()).sum::<usize>() == self.routing.index_vars()
            && self.selectors.iter().all(|&s| match s {
                Selector::OneHot { at, vars } => vars > 0 && self.host.has_field(at, vars),
                Selector::Bit { at } => self.host.has_field(at, 0),
            })
    }

    fn one_hot(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.selectors.len()).filter(|&i| matches!(self.selectors[i], Selector::OneHot { .. }))
    }

    fn source_bit_vars(&self) -> usize {
        WORD + self.routing.source_vars()
    }

    fn route_vars(&self) -> usize {
        self.source_bit_vars() + self.routing.index_vars()
    }

    /// Degree of a lane round: `eq`, the source, one factor a digit; a collision term has degree 4.
    fn lane_degree(&self) -> usize {
        let product = 2 + self.selectors.len();
        if self.one_hot().next().is_some() { product.max(4) } else { product }
    }

    fn values(&self) -> usize {
        self.sources.len() + self.selectors.len() + self.one_hot().count()
    }

    /// Write the routing index `h` into the lane's selector positions.
    pub fn select(&self, lane: &mut [u64], mut h: usize) {
        for &s in &self.selectors {
            let digit = h & ((1 << s.vars()) - 1);
            h >>= s.vars();
            let mut set = |at: usize, bit: bool| lane[at / 64] = lane[at / 64] & !(1 << (at % 64)) | u64::from(bit) << (at % 64);
            match s {
                Selector::OneHot { at, vars } => (0..1 << vars).for_each(|v| set(at + v, v == digit)),
                Selector::Bit { at } => set(at, digit == 1),
            }
        }
    }

    /// Write the output word the lane's sources and selector give.
    pub fn solve(&self, lane: &mut [u64]) {
        let sources: Vec<u64> = self.sources.iter().map(|&s| lane[s]).collect();
        lane[self.output] = self.indices(lane).into_iter().fold(0, |y, h| y ^ self.routing.apply(&sources, h));
    }

    /// The routing indices the lane's selector sets: one, or none; more when a one-hot field holds more
    /// than one bit, so that the prover's sums are those of the lane's words whatever they are.
    fn indices(&self, lane: &[u64]) -> Vec<usize> {
        let (mut out, mut shift) = (vec![0usize], 0);
        for &s in &self.selectors {
            let digits: Vec<usize> = match s {
                Selector::OneHot { at, vars } => field_bits(lane, at, 1 << vars).collect(),
                Selector::Bit { at } => vec![((lane[at / 64] >> (at % 64)) & 1) as usize],
            };
            out = digits.iter().flat_map(|d| out.iter().map(move |h| h | d << shift)).collect();
            shift += s.vars();
        }
        out
    }

    /// `W(u, h) = sum_j eq(r_j, j) X(u, j) Q(h, j)`. A lane adds its weight to one entry of a
    /// sixteen-entry table for each nibble of each source; the bits' sums are read off the tables.
    fn routed_table(&self, words: &[u64], eq: &[E]) -> Vec<E> {
        let sources = self.sources.len();
        let row = sources * 256;
        let word_vars = self.host.word_vars;
        let nibbles = par::fold_range(
            self.host.lanes(),
            1 << 12,
            || vec![E::ZERO; row << self.routing.index_vars()],
            |mut acc, j| {
                let lane = &words[j << word_vars..(j + 1) << word_vars];
                let mut add = |h: usize| {
                    let tables = &mut acc[row * h..row * (h + 1)];
                    for (&s, tables) in self.sources.iter().zip(tables.chunks_exact_mut(256)) {
                        let mut w = lane[s];
                        for table in tables.chunks_exact_mut(16) {
                            table[(w & 15) as usize] += eq[j];
                            w >>= 4;
                        }
                    }
                };
                match self.single_index(lane) {
                    Some(h) => add(h),
                    None => self.indices(lane).into_iter().for_each(add),
                }
                acc
            },
            |mut a, b| {
                a.iter_mut().zip(b).for_each(|(x, y)| *x += y);
                a
            },
        );
        nibbles
            .chunks_exact(16)
            .flat_map(|t| (0..4).map(move |b| (1..16).filter(|v| v >> b & 1 == 1).fold(E::ZERO, |acc, v| acc + t[v])))
            .collect()
    }

    /// The routing index of a lane whose one-hot fields hold one bit each and lie in one word.
    fn single_index(&self, lane: &[u64]) -> Option<usize> {
        let (mut h, mut shift) = (0, 0);
        for &s in &self.selectors {
            let digit = match s {
                Selector::OneHot { at, vars } => {
                    let bits = (lane[at / 64] >> (at % 64)) & u64::MAX.checked_shr(64u32.checked_sub(1 << vars)?)?;
                    if !bits.is_power_of_two() {
                        return None;
                    }
                    bits.trailing_zeros() as usize
                }
                Selector::Bit { at } => ((lane[at / 64] >> (at % 64)) & 1) as usize,
            };
            h |= digit << shift;
            shift += s.vars();
        }
        Some(h)
    }

    fn describe(&self, h: &mut PublicHeader<'_>) {
        let mut words = vec![match self.routing {
            Routing::Shift64 => 0,
            Routing::Store64 => 1,
            Routing::Shift32 => 2,
        }];
        words.extend(self.host.describe());
        words.push(self.output as u64);
        words.extend(self.sources.iter().map(|&s| s as u64));
        for &s in &self.selectors {
            words.extend(match s {
                Selector::OneHot { at, vars } => [vars as u64, at as u64],
                Selector::Bit { at } => [0, at as u64],
            });
        }
        h.absorb_count(LABEL, words.len());
        h.absorb_words(LABEL, &words);
    }

    fn bind(&self, h: &mut PublicHeader<'_>) -> (Vec<E>, Vec<E>) {
        self.describe(h);
        (h.draw_fields(WORD), h.draw_fields(self.host.lane_vars))
    }

    /// What follows from the routing point: `draw` gives the collision terms' weights.
    fn lane_coins(&self, point: &[E], draw: impl FnOnce(usize) -> Vec<E>) -> Result<LaneCoins<E>, RouterError> {
        let (source, mut index) = point.split_at(self.source_bit_vars());
        let digits: Vec<Vec<E>> = self
            .selectors
            .iter()
            .map(|s| {
                let (digit, rest) = index.split_at(s.vars());
                index = rest;
                digit.to_vec()
            })
            .collect();
        let gamma = draw(self.one_hot().count());
        let collisions = self
            .one_hot()
            .zip(gamma)
            .map(|(i, g)| frobenius_point(&digits[i]).map(|(c, twisted)| (i, c, twisted, g)).ok_or(RouterError::Challenge))
            .collect::<Result<_, _>>()?;
        Ok(LaneCoins { r_u: source[..WORD].to_vec(), source_weights: eq_table(&source[WORD..]), digits, collisions })
    }

    /// The lane summand's bracket from the values at a lane point, in the order of
    /// [`BinaryRouterProof::evals`]: `x prod_i q_i + sum_i g_i (q_i^3 + C_i q_i')`.
    fn summand<A: Algebra<E>>(&self, a: &mut A, coins: &LaneCoins<E>, v: &[A::V]) -> A::V {
        let (sources, rest) = v.split_at(self.sources.len());
        let (selectors, second) = rest.split_at(self.selectors.len());
        let mut product = sources.iter().zip(&coins.source_weights).fold(A::V::from(E::ZERO), |acc, (x, &w)| acc + x.clone() * w);
        for ((s, q), digit) in self.selectors.iter().zip(selectors).zip(&coins.digits) {
            let factor = match s {
                Selector::OneHot { .. } => q.clone(),
                Selector::Bit { .. } => q.clone() + A::V::from(E::ONE + digit[0]),
            };
            product = a.mul(product, factor);
        }
        for ((i, c, _, g), y) in coins.collisions.iter().zip(second) {
            product = product + collision(a, &selectors[*i], y, *c) * *g;
        }
        product
    }

    fn claims<V: Clone>(&self, layout: &Layout, r_o: &[E], r_j: &[E], output: V, coins: &LaneCoins<E>, z: &[E], v: &[V]) -> Vec<(Vec<E>, V)> {
        let host = &self.host;
        let mut out = vec![(host.lift(layout, 64 * self.output, r_o, r_j), output)];
        let mut v = v.iter().cloned();
        let mut push = |at: usize, low: &[E]| out.push((host.lift(layout, at, low, z), v.next().expect("a value a claim")));
        self.sources.iter().for_each(|s| push(64 * s, &coins.r_u));
        for (s, digit) in self.selectors.iter().zip(&coins.digits) {
            match *s {
                Selector::OneHot { at, .. } => push(at, digit),
                Selector::Bit { at } => push(at, &[]),
            }
        }
        for (i, _, twisted, _) in &coins.collisions {
            let Selector::OneHot { at, .. } = self.selectors[*i] else { unreachable!("a collision term is a one-hot field's") };
            push(at, twisted);
        }
        out
    }

    /// The tables of the lane rounds, in the order of [`BinaryRouterProof::evals`].
    fn lane_tables(&self, words: &[u64], coins: &LaneCoins<E>) -> Vec<Vec<E>> {
        let host = &self.host;
        let weights: [E; 64] = eq_table(&coins.r_u).try_into().expect("six variables");
        let map = WordBitMap::new(&weights);
        let word = |w: usize| -> Vec<E> { par::map_range(host.lanes(), 1 << 10, |j| map.eval(words[(j << host.word_vars) + w])) };
        let mut tables: Vec<Vec<E>> = self.sources.iter().map(|&s| word(s)).collect();
        for (s, digit) in self.selectors.iter().zip(&coins.digits) {
            tables.push(match *s {
                Selector::OneHot { at, .. } => host.field_values(words, at, &eq_table(digit)),
                Selector::Bit { at } => host.field_values(words, at, &[E::ONE]),
            });
        }
        for (i, _, twisted, _) in &coins.collisions {
            let Selector::OneHot { at, .. } = self.selectors[*i] else { unreachable!("a collision term is a one-hot field's") };
            tables.push(host.field_values(words, at, &eq_table(twisted)));
        }
        tables
    }
}

impl<E: ChallengeField> Coprocessor<E> for BinaryRouterCo<E> {
    type Proof = BinaryRouterProof<E>;
    type Error = RouterError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        HiddenShape {
            sends: 2 + 2 * self.route_vars() + self.host.lane_vars * self.lane_degree() + self.values(),
            products: self.selectors.len() + 2 * self.one_hot().count(),
        }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_, E>) -> Result<(Self::Proof, Vec<Claim<E>>), RouterError> {
        if !self.fits(table.layout) {
            return Err(RouterError::Shape);
        }
        let words = table.segment(self.host.seg);
        let (r_o, r_j) = tx.bind_public_header(|h| self.bind(h));
        let eq = eq_table(&r_j);
        let output_map = WordBitMap::new(&eq_table(&r_o).try_into().expect("six variables"));
        let y = par::fold_range(
            self.host.lanes(),
            1 << 10,
            || E::ZERO,
            |acc, j| acc + output_map.eval(words[(j << self.host.word_vars) + self.output]) * eq[j],
            |a, b| a + b,
        );
        self.prove_rounds(table, &r_o, &r_j, y, eq, tx)
    }

    fn verify_in<A: Algebra<E>>(
        &self,
        layout: &Layout,
        proof: &Self::Proof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<E>, A::V)>, RouterError> {
        if !self.fits(layout) || proof.evals.len() != self.values() {
            return Err(RouterError::Shape);
        }
        let (r_o, r_j) = self.bind(&mut PublicHeader::new(t));
        let output = a.recv(t, LABEL_OUT, &[proof.output]).remove(0);
        self.verify_rounds(layout, proof, &r_o, &r_j, output, a, t)
    }
}

impl<E: ChallengeField> BinaryRouterCo<E> {
    fn bind_at(&self, layout: &Layout, claim: &Claim<E>, t: &mut BinTranscript) -> Result<(), RouterError> {
        if !self.fits(layout) || claim.0.len() != WORD + self.host.lane_vars {
            return Err(RouterError::Shape);
        }
        t.absorb_word(LABEL, u64::from_le_bytes(*b"BRCLAIM1"));
        self.describe(&mut PublicHeader::new(t));
        t.absorb_ext(LABEL, &claim.0);
        Ok(())
    }

    /// Transparent reduction of an existing output claim at (bit, lane). The output slot
    /// need not be populated. Only reads sources and selector fields. The returned claims
    /// refer to the logical table and still require their own openings or owner reductions.
    pub fn prove_at(&self, table: &Bits<'_>, claim: &Claim<E>, t: &mut BinTranscript) -> Result<(BinaryRouterProof<E>, Vec<Claim<E>>), RouterError> {
        self.bind_at(table.layout, claim, t)?;
        if table.words.len() != table.layout.words() {
            return Err(RouterError::Shape);
        }
        let (o, j) = claim.0.split_at(WORD);
        let (proof, mut claims) = self.prove_rounds(table, o, j, claim.1, eq_table(j), &mut Tx::plain(t))?;
        claims.remove(0);
        Ok((proof, claims))
    }

    /// Verify at the caller's point and value. A store increment must also be bound to
    /// Twist. A virtual shift has no output opening. Never discard the remaining claims.
    pub fn verify_at(&self, layout: &Layout, claim: &Claim<E>, proof: &BinaryRouterProof<E>, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, RouterError> {
        self.bind_at(layout, claim, t)?;
        if proof.output != claim.1 || proof.evals.len() != self.values() {
            return Err(RouterError::Shape);
        }
        let (o, j) = claim.0.split_at(WORD);
        t.absorb_ext(LABEL_OUT, &[claim.1]);
        let mut claims = self.verify_rounds(layout, proof, o, j, claim.1, &mut Plain, t)?;
        claims.remove(0);
        Ok(claims)
    }

    fn prove_rounds(&self, table: &Bits<'_>, r_o: &[E], r_j: &[E], y: E, eq: Vec<E>, tx: &mut Tx<'_, E>)
        -> Result<(BinaryRouterProof<E>, Vec<Claim<E>>), RouterError> {
        let words = table.segment(self.host.seg);
        let output = tx.send(LABEL_OUT, &[y])[0];
        let mut tables = [self.routed_table(words, &eq), self.routing.table(r_o)];
        let (mut route_rounds, mut point) = (Vec::new(), Vec::new());
        for _ in 0..self.route_vars() {
            route_rounds.push(tx.send_pair(LABEL_ROUTE, quadratic_message(&tables[0], &tables[1])));
            let r = tx.draw_challenge();
            bind(&mut tables, r);
            point.push(r);
        }
        let routed = tx.send(LABEL_ROUTE, &[tables[0][0]])[0];

        let coins = self.lane_coins(&point, |n| tx.draw_challenges(n))?;
        let mut lane = self.lane_tables(words, &coins);
        lane.push(eq);
        let k = lane.len() - 1;
        let mut lane_rounds = Vec::with_capacity(self.host.lane_vars);
        let summand = |v: &[E]| v[k] * self.summand(&mut Plain, &coins, &v[..k]);
        let (z, finals) = prove_multivariate_with(lane, self.lane_degree(), summand, tx.rounds(LABEL_LANE, &mut lane_rounds));
        let evals = tx.send(LABEL_EVALS, &finals[..k]);
        let claims = self.claims(table.layout, r_o, r_j, y, &coins, &z, &finals[..k]);
        Ok((BinaryRouterProof { output, route_rounds, routed, lane_rounds, evals }, claims))
    }

    fn verify_rounds<A: Algebra<E>>(&self, layout: &Layout, proof: &BinaryRouterProof<E>, r_o: &[E], r_j: &[E], output: A::V, a: &mut A, t: &mut BinTranscript)
        -> Result<Vec<(Vec<E>, A::V)>, RouterError> {
        let (point, last) = verify_quad_rounds(a, t, LABEL_ROUTE, output.clone(), &proof.route_rounds, self.route_vars()).ok_or(RouterError::Shape)?;
        let routed = a.recv(t, LABEL_ROUTE, &[proof.routed]).remove(0);
        let (source, index) = point.split_at(self.source_bit_vars());
        if !a.zero(last + routed.clone() * self.routing.eval(r_o, source, index)) {
            return Err(RouterError::Route);
        }
        let coins = self.lane_coins(&point, |n| t.challenge_fields(n))?;
        let (z, last) = verify_rounds(a, t, LABEL_LANE, routed, &proof.lane_rounds, self.host.lane_vars, self.lane_degree()).ok_or(RouterError::Shape)?;
        let evals = a.recv(t, LABEL_EVALS, &proof.evals);
        let bracket = self.summand(a, &coins, &evals);
        if !a.zero(last + bracket * eq_points(r_j, &z)) {
            return Err(RouterError::Lane);
        }
        Ok(self.claims(layout, r_o, r_j, output, &coins, &z, &evals))
    }
}

impl<E: ChallengeField> CoProver<E> for BinaryRouterCo<E> {
    type Proof = BinaryRouterProof<E>;
    type Error = RouterError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(Self::Proof, Vec<Claim<E>>), RouterError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl<E: ChallengeField> CoVerifier<E> for BinaryRouterCo<E> {
    type Proof = BinaryRouterProof<E>;
    type Error = RouterError;

    fn verify(&self, layout: &Layout, proof: &Self::Proof, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, RouterError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

#[cfg(test)]
mod tests;
