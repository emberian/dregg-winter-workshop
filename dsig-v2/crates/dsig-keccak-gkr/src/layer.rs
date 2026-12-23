//! One GKR layer: a claim on the states after a round becomes a claim on the states before it.
//!
//! # Claims
//!
//! Halves (instances; for the checkpointed variant both 12-round halves of every instance) are
//! grouped in packs of `P = 2^p` consecutive ones (`p = min(4, log2 instances)`), and a half's
//! index is `y P + i` with `y` the pack and `i` its place in the pack. A [`Claim`] is
//!
//! ```text
//!     value = sum over packs y, places i, positions j < 1600 of
//!                 eq(point, y) * mu[i] * weights[j] * A[y P + i][j]
//! ```
//!
//! on the bit table `A` of one layer. The first claim is a multilinear evaluation of the output
//! (`mu`, `weights` are `eq` tables); every later one has `mu` the RMFE weights of a point `s`
//! and `weights` the transpose of the round's linear map applied to shifted `eq` tables.
//!
//! The compact checkpointed protocol instead takes one instance per pack. Then the
//! embedding is the identity, `mu = [1]`, and the claim after iota removal already
//! equals the starting value of the pack sum-check. No projection, product message
//! or generator challenge is needed. This adds two coefficients per formerly packed
//! variable and removes 47 product coefficients from every layer.
//!
//! # A layer
//!
//! A round is `A' = chi(u) + iota` with `u = L(A)` (theta, rho, pi) and, on the pack's sixteen
//! bits at once, `chi(u)[j] = u[j] + (1 + u[j1]) u[j2]` (`j1`, `j2` one and two columns along).
//! With the embedding of [`crate::rmfe`]:
//!
//! 1. **iota** is a known flip: the claim on `chi(u)` is `value + kappa_mu * sum_{z in RC} w[z]`.
//! 2. **Product polynomial.** `P_{y,j} = e(1) e(u[j]) + e(!u[j1]) e(u[j2])` (`e` the embedding)
//!    projects to `chi(u)[j]` on every place. The prover sends
//!    `U = sum_{y,j} eq(point, y) w[j] P_{y,j}` (47 coefficients) and the verifier checks
//!    `sum_c pi_c U_c` against the claim, `pi_c = sum_{i : c in PROJECT[i]} mu[i]`.
//! 3. **Evaluation.** The verifier draws `s` (a generator of the field, see [`crate::power`]);
//!    `U(s)` is a sum over packs of `eq(point, y) G_y`, with
//!    `G_y = sum_j w[j] (kappa T_y[j] + (kappa + T_y[j1]) T_y[j2])`, `T_y[j] = e(u_y[j])(s)` and
//!    `kappa = e(1)(s)`: `T_y[j]` is the multilinear-in-`i` value of the pack at the RMFE weights
//!    `mu'[i] = e(unit_i)(s)`.
//! 4. **Packs.** A sum-check over the pack variables, `eq` factored out (Gruen), each round
//!    sending `(c1, c2)` of its quadratic `q(t) = c0 + c1 t + c2 t^2` with
//!    `c0 = claim + r (c1 + c2)`. The first `skip <= 4` rounds come from the summand's values on
//!    `{0, 1, inf}^skip` over each group of `2^skip` packs, the rest from a table of one field
//!    element per group and position.
//! 5. **Positions.** A sum-check over the 11 position variables of
//!    `w(j) (kappa T(j) + (kappa + T1(j)) T2(j))`, cubic, each round sending `(c0, c2, c3)` with
//!    `c1 = claim + c2 + c3`, then `t = (T, T1, T2)` at the point `rho_x`; the verifier computes
//!    `w(rho_x)` itself.
//! 6. **Batching and the linear map.** With `beta`, the claim `t0 + beta t1 + beta^2 t2` is one
//!    on `u` with weights `eq(rho_x) + beta eq(rho_x)∘prev1 + beta^2 eq(rho_x)∘prev2`, and on `A`
//!    with their image under `L^T` ([`ChiGate::wiring_vector`]).
//!
//! Soundness per layer: `46` (step 2) plus `3` per pack round, `3` per position round and `2`
//! (step 6), over `|E| = 2^320`.

use dsig_binfield::ext::{dot, mul_add_slice};
use dsig_binfield::poly::eq_table;
use dsig_binfield::{BinExt, BinExt192, BinTranscript, ChallengeField};
use dsig_field::keccak::bitsliced::{Block, maps};
use dsig_field::arena::Buf;
use dsig_field::par;

use crate::accel::DeviceTrace;
use crate::field::GkrField;
use crate::layers::ChiGate;
use crate::layout::{ROW_VARS, ROWS, STATE_BITS, Trace};
use crate::power::{Poly5, Poly6, PowerBasis, draw_generator};
use crate::profile::{Phase, time};
use crate::rmfe::{EMBED, PACK, PRODUCT_BITS, PROJECT, clmul32, embed};

pub(crate) const LABEL_PRODUCT: &[u8] = b"keccak-gkr/product";
pub(crate) const LABEL_PACK: &[u8] = b"keccak-gkr/pack";
pub(crate) const LABEL_POSITION: &[u8] = b"keccak-gkr/position";
pub(crate) const LABEL_VALUES: &[u8] = b"keccak-gkr/values";

/// Pack variables bound from the summand's values on `{0, 1, inf}^skip` before the table is formed.
pub(crate) const MAX_SKIP: usize = 4;

/// Pack geometry of a batch of `2^(pack_vars + y_vars)` halves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    pub pack_vars: usize,
    pub y_vars: usize,
    /// Pack variables of a group, bound from the summand's values on `{0, 1, inf}^skip`.
    pub skip: usize,
}

impl Shape {
    pub fn new(log_instances: usize, mixed: bool) -> Self {
        let pack_vars = log_instances.min(4);
        let y_vars = log_instances - pack_vars + mixed as usize;
        Self { pack_vars, y_vars, skip: y_vars.min(MAX_SKIP) }
    }

    // Ordinary one-instance proofs still use the RMFE path. Their only possible
    // shapes with pack_vars = 0 have either no pack variables or a nonzero skip.
    fn identity(self) -> bool {
        self.pack_vars == 0 && self.y_vars != 0 && self.skip == 0
    }

    pub(crate) fn pack(self) -> usize {
        1 << self.pack_vars
    }

    pub(crate) fn ones(self) -> u16 {
        (((1u32 << self.pack()) - 1) & 0xffff) as u16
    }

    fn group(self) -> usize {
        1 << self.skip
    }

    pub(crate) fn groups(self) -> usize {
        1 << (self.y_vars - self.skip)
    }

    fn mask(self) -> u64 {
        if self.pack() == 64 { u64::MAX } else { (1u64 << self.pack()) - 1 }
    }

    /// Blocks of a group, and the block and bit shift of each of its packs.
    fn group_blocks(self) -> usize {
        (self.group() * self.pack()).div_ceil(64)
    }

    fn pack_loc(self, k: usize) -> (usize, u32) {
        let bit = k * self.pack();
        (bit / 64, (bit % 64) as u32)
    }

    fn first_block(self, g: usize) -> usize {
        (g * self.group() * self.pack()) / 64
    }
}

/// A weighted sum of one layer's bits (see the module docs).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim<E: ChallengeField = BinExt> {
    pub value: E,
    pub mu: Vec<E>,
    pub point: Vec<E>,
    pub weights: Vec<E>,
}

/// The messages of one layer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayerProof<E: ChallengeField = BinExt> {
    pub product: Vec<E>,
    pub packs: Vec<E>,
    pub positions: Vec<E>,
    pub values: [E; 3],
}

/// `e(unit_i)(s)` for the `pack` places, and their sum `kappa = e(1)(s)`.
pub(crate) fn place_weights<E: ChallengeField>(s: E, pack: usize) -> (Vec<E>, E) {
    let mut powers = [E::ONE; 24];
    for b in 1..24 {
        powers[b] = powers[b - 1] * s;
    }
    let mu: Vec<E> = EMBED[..pack]
        .iter()
        .map(|&e| (0..24).filter(|b| e >> b & 1 == 1).fold(E::ZERO, |acc, b| acc ^ powers[b]))
        .collect();
    let kappa = mu.iter().fold(E::ZERO, |a, &m| a ^ m);
    (mu, kappa)
}

/// `pi_c = sum_{i : bit c of PROJECT[i]} mu[i]`, the functional the product polynomial meets.
pub(crate) fn projection<E: ChallengeField>(mu: &[E]) -> [E; PRODUCT_BITS] {
    core::array::from_fn(|c| {
        mu.iter().zip(&PROJECT).filter(|(_, p)| *p >> c & 1 == 1).fold(E::ZERO, |a, (&m, _)| a ^ m)
    })
}

/// `kappa_mu * sum over segments of (segment weight) * sum_{z in RC} w[z]`: the claim's part
/// carried by `iota`. The high pack variables select the segment's round constant.
pub fn iota_shift<E: ChallengeField>(claim: &Claim<E>, rcs: &[u64]) -> E {
    let sum = |rc: u64| (0..64).filter(|z| rc >> z & 1 == 1).fold(E::ZERO, |a, z| a ^ claim.weights[z]);
    mix_iota(&claim.mu, &claim.point, rcs, sum)
}

pub(crate) fn mix_iota<E: ChallengeField>(mu: &[E], point: &[E], rcs: &[u64], sum: impl Fn(u64) -> E) -> E {
    let kappa = mu.iter().fold(E::ZERO, |a, &m| a ^ m);
    let per_segment = match rcs {
        [rc] => sum(*rc),
        [lo, hi] => {
            let h = *point.last().expect("a segment variable");
            let (a, b) = (sum(*lo), sum(*hi));
            a ^ (h * (a ^ b))
        }
        [a, b, c, d] => {
            let x = point[point.len() - 2];
            let y = point[point.len() - 1];
            let [a, b, c, d] = [*a, *b, *c, *d].map(sum);
            let lo = a ^ x * (a ^ b);
            let hi = c ^ x * (c ^ d);
            lo ^ y * (lo ^ hi)
        }
        _ => unreachable!("one, two or four round constants"),
    };
    kappa * per_segment
}

/// Horner's evaluation of coefficients (low first) at `x`.
pub(crate) fn poly_eval<E: ChallengeField>(coeffs: &[E], x: E) -> E {
    coeffs.iter().rev().fold(E::ZERO, |acc, &c| acc * x ^ c)
}

/// Evaluation of coefficients (low first) in a linear verifier algebra at public `x`.
pub(crate) fn poly_eval_v<V, E: ChallengeField>(coeffs: &[V], x: E) -> V
where
    V: Clone + From<E> + core::ops::Add<Output = V> + core::ops::Mul<E, Output = V>,
{
    let mut acc = V::from(E::ZERO);
    let mut pow = E::ONE;
    for c in coeffs {
        acc = acc + c.clone() * pow;
        pow *= x;
    }
    acc
}

/// The value at `x` of the quadratic with values `f0`, `f1` at `0`, `1` and leading coefficient `finf`.
#[inline(always)]
fn quad_at<E: ChallengeField>(f0: E, f1: E, finf: E, x: E) -> E {
    f0 ^ x * (f0 ^ f1 ^ finf) ^ x.square() * finf
}

/// `sum_j c[j] x[j]` with `c` the linear coefficients of a pack's value and `x` a table row.
#[inline]
fn linear_coefficients<E: ChallengeField>(weights: &[E], kappa: E) -> Vec<E> {
    let m = maps();
    (0..STATE_BITS).map(|j| kappa * (weights[j] ^ weights[m.prev2[j] as usize])).collect()
}

// ------------------------------------------------------------------------------------------------
// Bit-level kernels
// ------------------------------------------------------------------------------------------------

/// The state before `chi` of the round after trace layer `layer` (`u = L(A_layer)`, kept in the
/// trace), for each block of group `g`.
fn group_u(trace: &Trace, layer: usize, shape: Shape, g: usize) -> Vec<&Block> {
    let first = shape.first_block(g);
    (0..shape.group_blocks()).map(|b| trace.pre_chi(first + b, layer + 1)).collect()
}

/// The groups a layer's kernels visit and each one's weight, from `eq_hi` (`eq` of every group at
/// the claim's point past the skip): the groups up to the last that holds a live block, then, when
/// the trace has groups of pads only ([`Trace::live_blocks`]), one of them weighted by the sum of
/// `eq_hi` over all of them, because each such group's sums are the same. `even` pads the count
/// with a zero-weight group of pads, for kernels that take groups in pairs.
fn group_weights<E: ChallengeField>(trace: &Trace, shape: Shape, eq_hi: &[E], even: bool) -> Vec<E> {
    let Some(live) = live_groups(trace, shape) else {
        return eq_hi.to_vec();
    };
    let mut w = eq_hi[..live].to_vec();
    w.push(eq_hi[live..].iter().fold(E::ZERO, |a, &e| a ^ e));
    if even && w.len() % 2 == 1 {
        w.push(E::ZERO);
    }
    w
}

/// The groups before the first group of pads only, when the trace has one: each later group
/// reads the pad block alone.
fn live_groups(trace: &Trace, shape: Shape) -> Option<usize> {
    let live = (64 * trace.live_blocks()).div_ceil(shape.group() * shape.pack());
    (trace.live_blocks() < trace.blocks() && live < shape.groups()).then_some(live)
}

#[inline(always)]
fn chunk(bs: &[&Block], loc: (usize, u32), mask: u64, j: usize) -> u16 {
    ((bs[loc.0][j] >> loc.1) & mask) as u16
}

/// Positions per chunk, a divisor of 1600, so that `groups * chunks` tasks keep every worker busy.
fn position_chunk(groups: usize) -> usize {
    const DIVISORS: [usize; 9] = [1, 2, 4, 5, 8, 10, 16, 20, 25];
    let want = 4 * par::threads();
    let c = DIVISORS.iter().copied().find(|&c| groups * c >= want).unwrap_or(25);
    STATE_BITS / c
}

/// Payload words of a group's binary products: 48 bits per pack.
const PART: usize = 3 * PACK / 4;
type Part = [u64; PART];

/// Positions sorted by each byte of their weight, over one chunk of positions: byte `d`'s
/// positions with value `v` are `order[d][starts[d][v]..starts[d][v + 1]]`.
struct Digits {
    order: Vec<Vec<u16>>,
    starts: Vec<[u16; 257]>,
}

impl Digits {
    fn new<E: ChallengeField>(weights: &[E], lo: usize, hi: usize) -> Self {
        let mut order = Vec::with_capacity(E::BYTES);
        let mut starts = Vec::with_capacity(E::BYTES);
        for d in 0..E::BYTES {
            let digit = |j: usize| (weights[j].words()[d / 8].0 >> (8 * (d % 8))) as usize & 0xff;
            let mut st = [0u16; 257];
            for j in lo..hi {
                st[digit(j) + 1] += 1;
            }
            for v in 0..256 {
                st[v + 1] += st[v];
            }
            let mut next = st;
            let mut ord = vec![0u16; hi - lo];
            for j in lo..hi {
                let v = digit(j);
                ord[next[v] as usize] = (j - lo) as u16;
                next[v] += 1;
            }
            order.push(ord);
            starts.push(st);
        }
        Self { order, starts }
    }

    /// `rows[t]` = XOR of the payloads whose weight has bit `t` (a row for each bit of the field).
    fn rows(&self, payloads: &[Part], rows: &mut [Part]) {
        debug_assert_eq!(rows.len(), 8 * self.order.len());
        #[inline(always)]
        fn add(a: &mut Part, b: &Part) {
            for k in 0..PART {
                a[k] ^= b[k];
            }
        }
        for (d, row8) in rows.chunks_exact_mut(8).enumerate() {
            let (order, starts) = (&self.order[d], &self.starts[d]);
            let mut low = [[0u64; PART]; 16];
            let mut high = [[0u64; PART]; 16];
            for h in 0..16 {
                let mut nibble = [0u64; PART];
                for (l, low) in low.iter_mut().enumerate() {
                    let v = 16 * h + l;
                    let mut acc = [0u64; PART];
                    for &p in &order[starts[v] as usize..starts[v + 1] as usize] {
                        add(&mut acc, &payloads[p as usize]);
                    }
                    add(&mut nibble, &acc);
                    add(low, &acc);
                }
                high[h] = nibble;
            }
            for (sums, out) in [&mut low, &mut high].into_iter().zip(row8.chunks_exact_mut(4)) {
                for i in (0..4).rev() {
                    let (lo, hi) = sums[..2 << i].split_at_mut(1 << i);
                    let mut acc = [0u64; PART];
                    for (l, h) in lo.iter_mut().zip(hi.iter()) {
                        add(&mut acc, h);
                        add(l, h);
                    }
                    out[i] = acc;
                }
            }
        }
    }
}

/// Transpose a `64 x 64` bit matrix in place (bit `b` of word `r` <-> bit `r` of word `b`).
pub(crate) fn transpose64(a: &mut [u64; 64]) {
    let mut width = 32;
    let mut mask = 0x0000_0000_FFFF_FFFFu64;
    while width != 0 {
        let mut k = 0;
        while k < 64 {
            for i in k..k + width {
                let t = ((a[i] >> width) ^ a[i + width]) & mask;
                a[i] ^= t << width;
                a[i + width] ^= t;
            }
            k += 2 * width;
        }
        width >>= 1;
        mask ^= mask << width;
    }
}

/// The 48-bit payload slots of `rows` as field elements: entry `48 k + c`.
fn columns<E: ChallengeField>(rows: &[Part]) -> Vec<E> {
    debug_assert_eq!(rows.len(), E::BITS);
    let mut out = vec![E::ZERO; 64 * PART];
    let mut block = [0u64; 64];
    for limb in 0..E::WORDS {
        for w in 0..PART {
            for (r, b) in block.iter_mut().enumerate() {
                *b = rows[64 * limb + r][w];
            }
            transpose64(&mut block);
            for (b, &bits) in block.iter().enumerate() {
                out[64 * w + b].words_mut()[limb].0 = bits;
            }
        }
    }
    out
}

/// The ternary grid `{0, 1, inf}^skip`: point `t = sum_v d_v 3^v`, `d_v = 2` at infinity.
pub struct Grid {
    size: usize,
    /// `(t, a, b)`: the value at `t` is the XOR of those at `a` and `b`, in an order that computes
    /// every operand first.
    steps: Vec<(usize, usize, usize)>,
    /// The points with a coordinate at infinity, in `steps` order.
    pub(crate) mixed: Vec<usize>,
}

impl Grid {
    fn new(skip: usize) -> Self {
        let size = 3usize.pow(skip as u32);
        let digit = |t: usize, v: usize| t / 3usize.pow(v as u32) % 3;
        let mut steps = Vec::new();
        for v in 0..skip {
            let p = 3usize.pow(v as u32);
            for t in 0..size {
                if digit(t, v) == 2 && (v + 1..skip).all(|u| digit(t, u) < 2) {
                    steps.push((t, t - 2 * p, t - p));
                }
            }
        }
        let mixed = steps.iter().map(|s| s.0).collect();
        Self { size, steps, mixed }
    }

    fn ternary(b: usize, skip: usize) -> usize {
        (0..skip).fold(0, |acc, k| acc + (b >> k & 1) * 3usize.pow(k as u32))
    }
}

// ------------------------------------------------------------------------------------------------
// The layer prover
// ------------------------------------------------------------------------------------------------

/// Per pack of a group, `sum_g eq(point[skip..], g) sum_j w[j] P_{g,k,j}`: the product
/// polynomials' coefficients, summed over the groups.
fn product_sums<E: GkrField>(trace: &Trace, layer: usize, shape: Shape, claim: &Claim<E>) -> Vec<[E; PRODUCT_BITS]> {
    dsig_field::traffic::stream(trace.layers.len() * core::mem::size_of::<Block>(), 0);
    E::product_sums(trace, layer, shape, claim).unwrap_or_else(|| product_sums_buckets(trace, layer, shape, claim))
}

/// [`product_sums`] by outer products ([`crate::products_gfni`]), a block of two groups a task:
/// the same sums. `B` is `E::BYTES`.
#[cfg(target_arch = "x86_64")]
fn product_sums_gfni<E: ChallengeField, const B: usize>(trace: &Trace, layer: usize, shape: Shape, claim: &Claim<E>) -> Vec<[E; PRODUCT_BITS]> {
    use crate::products_gfni::{ProductSums, VALUE_BITS, coefficients};
    let kernel = ProductSums::<B>::new(&claim.weights);
    let eq_hi = group_weights(trace, shape, &eq_table(&claim.point[shape.skip..]), true);
    let sums = par::fold_range(
        eq_hi.len() / 2,
        1,
        || (kernel.scratch(), vec![E::ZERO; PACK * VALUE_BITS], vec![E::ZERO; PACK * VALUE_BITS]),
        |(mut scratch, mut vals, mut acc), b| {
            let mut bs = group_u(trace, layer, shape, 2 * b);
            bs.extend(group_u(trace, layer, shape, 2 * b + 1));
            kernel.block_sums(&mut scratch, &bs);
            for half in 0..2 {
                for k in 0..PACK {
                    for bit in 0..VALUE_BITS {
                        vals[k * VALUE_BITS + bit] = scratch.sum(PACK * half + k, bit);
                    }
                }
                mul_add_slice(eq_hi[2 * b + half], &vals, &mut acc);
            }
            (scratch, vals, acc)
        },
        |(s, v, mut a), (_, _, b)| {
            for (x, y) in a.iter_mut().zip(&b) {
                *x ^= *y;
            }
            (s, v, a)
        },
    )
    .2;
    let bits: Vec<[E; VALUE_BITS]> = sums.chunks_exact(VALUE_BITS).map(|c| c.try_into().unwrap()).collect();
    coefficients(&bits)
}

/// [`product_sums`] by digit buckets ([`Digits`]), every shape.
fn product_sums_buckets<E: ChallengeField>(trace: &Trace, layer: usize, shape: Shape, claim: &Claim<E>) -> Vec<[E; PRODUCT_BITS]> {
    let m = maps();
    let (group, groups, ones, mask) = (shape.group(), shape.groups(), shape.ones(), shape.mask());
    // `e(1) e(x)` by the bytes of `x`: the product is linear in `x`.
    let e_ones = embed(ones);
    let times_ones: [[u64; 256]; 2] =
        core::array::from_fn(|h| core::array::from_fn(|v| clmul32(e_ones, embed((v << (8 * h)) as u16))));
    let eq_hi = group_weights(trace, shape, &eq_table(&claim.point[shape.skip..]), false);
    let len = position_chunk(groups);
    let chunks = STATE_BITS / len;
    let digits: Vec<Digits> = par::map_range(chunks, 1, |c| Digits::new(&claim.weights, c * len, (c + 1) * len));
    let locs: Vec<(usize, u32)> = (0..group).map(|k| shape.pack_loc(k)).collect();
    let nb = shape.group_blocks();
    par::fold_range(
        eq_hi.len() * chunks,
        1,
        || (Vec::<&Block>::new(), vec![[0u64; PART]; len], vec![[E::ZERO; PRODUCT_BITS]; group]),
        |(_, mut parts, mut acc), task| {
            let (g, c) = (task / chunks, task % chunks);
            let bs = group_u(trace, layer, shape, g);
            // `e(1) e(a) + e(!b) e(c) = e(1) e(a + c) + e(b) e(c)` per pack.
            let product = |a: u16, b: u16, cc: u16| -> u64 {
                let ac = a ^ cc;
                times_ones[0][(ac & 0xff) as usize] ^ times_ones[1][(ac >> 8) as usize] ^ clmul32(embed(b), embed(cc))
            };
            if shape.pack() == PACK && nb * 4 == group {
                // Whole blocks of four packs: block `b`'s products fill words `3 b .. 3 b + 3`.
                for (p, part) in parts.iter_mut().enumerate() {
                    let j = c * len + p;
                    let (j1, j2) = (m.next1[j] as usize, m.next2[j] as usize);
                    for (b, words) in part.chunks_exact_mut(3).take(nb).enumerate() {
                        let (wa, wb, wc) = (bs[b][j], bs[b][j1], bs[b][j2]);
                        let q: [u64; 4] =
                            core::array::from_fn(|i| product((wa >> (16 * i)) as u16, (wb >> (16 * i)) as u16, (wc >> (16 * i)) as u16));
                        words[0] = q[0] | q[1] << 48;
                        words[1] = q[1] >> 16 | q[2] << 32;
                        words[2] = q[2] >> 32 | q[3] << 16;
                    }
                }
            } else {
                for (p, part) in parts.iter_mut().enumerate() {
                    let j = c * len + p;
                    let (j1, j2) = (m.next1[j] as usize, m.next2[j] as usize);
                    *part = [0; PART];
                    for (k, &loc) in locs.iter().enumerate() {
                        let prod = product(chunk(&bs, loc, mask, j), chunk(&bs, loc, mask, j1), chunk(&bs, loc, mask, j2));
                        let bit = 48 * k;
                        part[bit / 64] ^= prod << (bit % 64);
                        if bit % 64 > 16 {
                            part[bit / 64 + 1] ^= prod >> (64 - bit % 64);
                        }
                    }
                }
            }
            let mut rows = [[0u64; PART]; 320];
            let rows = &mut rows[..E::BITS];
            digits[c].rows(&parts, rows);
            let cols: Vec<E> = columns(rows);
            for (k, acc) in acc.iter_mut().enumerate() {
                mul_add_slice(eq_hi[g], &cols[48 * k..48 * k + PRODUCT_BITS], acc);
            }
            (bs, parts, acc)
        },
        |(bs, parts, mut a), (_, _, b)| {
            for (x, y) in a.iter_mut().zip(&b) {
                for (u, v) in x.iter_mut().zip(y) {
                    *u ^= *v;
                }
            }
            (bs, parts, a)
        },
    )
    .2
}

/// The summand's values at the points of `{0, 1, inf}^skip` with a coordinate at infinity:
/// `sum_g eq(point[skip..], g) sum_j w[j] e(D1)(s) e(D2)(s)`, `D1`, `D2` the combinations of
/// the group's packs at `u[j1]`, `u[j2]` the point selects (by rows, [`crate::mixed`]).
fn mixed_sums<E: GkrField>(trace: &Trace, layer: usize, shape: Shape, claim: &Claim<E>, basis: &PowerBasis<E>, grid: &Grid) -> Vec<E> {
    dsig_field::traffic::stream(trace.layers.len() * core::mem::size_of::<Block>(), 0);
    let eq_hi = group_weights(trace, shape, &eq_table(&claim.point[shape.skip..]), false);
    let wpoly: Vec<Poly5> = claim.weights.iter().map(|&w| basis.to_poly(w)).collect();
    E::mixed_sums(trace, layer, shape, &eq_hi, &wpoly, basis, grid)
        .unwrap_or_else(|| mixed_sums_rows(trace, layer, shape, &eq_hi, &wpoly, basis, grid))
}

/// [`mixed_sums`] a row at a time ([`crate::mixed`]), every shape.
fn mixed_sums_rows<E: ChallengeField>(
    trace: &Trace,
    layer: usize,
    shape: Shape,
    eq_hi: &[E],
    wpoly: &[Poly5],
    basis: &PowerBasis<E>,
    grid: &Grid,
) -> Vec<E> {
    let (group, groups, mask) = (shape.group(), shape.groups(), shape.mask());
    // Rows `(y, z)` per task, a divisor of 320.
    const DIVISORS: [usize; 12] = [1, 2, 4, 5, 8, 10, 16, 20, 32, 40, 64, 80];
    let want = 4 * par::threads();
    let chunks = DIVISORS.iter().copied().find(|&c| groups * c >= want).unwrap_or(80);
    let rows = 320 / chunks;
    let locs: Vec<(usize, u32)> = (0..group).map(|k| shape.pack_loc(k)).collect();
    let binary: Vec<usize> = (0..group).map(|b| Grid::ternary(b, shape.skip)).collect();
    let steps = crate::mixed::Steps { steps: &grid.steps, mixed: &grid.mixed, binary: &binary };
    let n_mixed = grid.mixed.len();
    par::fold_range(
        eq_hi.len() * chunks,
        1,
        || (Vec::<&Block>::new(), vec![E::ZERO; n_mixed], crate::mixed::Scratch::new(grid.size)),
        |(_, mut out, mut scratch), task| {
            let (g, c) = (task / chunks, task % chunks);
            let bs = group_u(trace, layer, shape, g);
            let mut acc: Vec<Poly6> = vec![[0u64; 6]; n_mixed];
            for r in c * rows..(c + 1) * rows {
                crate::mixed::add_row(&bs, &locs, mask, &wpoly, r / 64, r % 64, &steps, basis, &mut scratch, &mut acc);
            }
            for (o, a) in out.iter_mut().zip(&acc) {
                *o ^= eq_hi[g] * basis.eval(a);
            }
            (bs, out, scratch)
        },
        |(bs, mut a, s), (_, b, _)| {
            for (x, y) in a.iter_mut().zip(&b) {
                *x ^= *y;
            }
            (bs, a, s)
        },
    )
    .1
}

/// [`mixed_sums`] on residues ([`crate::skip_gfni`]), a group a task: the same sums.
#[cfg(target_arch = "x86_64")]
fn mixed_sums_gfni<E: crate::skip_gfni::Residues>(
    trace: &Trace,
    layer: usize,
    shape: Shape,
    eq_hi: &[E],
    wpoly: &[Poly5],
    basis: &PowerBasis<E>,
    grid: &Grid,
) -> Vec<E> {
    use crate::skip_gfni::{MIXED, Scratch, Weights, eval_group, group_sums, mixed_points};
    let weights = Weights::<E>::new(wpoly);
    let points = mixed_points();
    let order: [usize; MIXED] =
        core::array::from_fn(|i| grid.mixed.iter().position(|&t| t == points[i]).expect("a mixed point of the grid"));
    par::fold_range(
        eq_hi.len(),
        1,
        || (Vec::<&Block>::new(), vec![E::ZERO; MIXED], Scratch::new()),
        |(_, mut out, mut scratch), g| {
            let bs = group_u(trace, layer, shape, g);
            let sums = group_sums(&bs, &weights, &mut scratch);
            eval_group(&sums, basis, eq_hi[g], &order, &mut out);
            (bs, out, scratch)
        },
        |(bs, mut a, s), (_, b, _)| {
            for (x, y) in a.iter_mut().zip(&b) {
                *x ^= *y;
            }
            (bs, a, s)
        },
    )
    .1
}

/// The table the remaining pack rounds fold, in rows of word planes ([`crate::tail::ROW`]): row
/// `g`, position `j` holds `sum_k eq(rho, k) e(u_{g,k}[j])(s)`, the group's packs folded at the
/// skip challenges `rho`. When the trace has groups of pads only ([`live_groups`]), the rows are
/// those of the groups before them and one more, the row every group of pads has.
fn table<E: GkrField>(trace: &Trace, layer: usize, shape: Shape, rho: &[E], mu: &[E]) -> Buf<u64> {
    use crate::tail::set;
    let row_len = crate::tail::row_words::<E>();
    if shape.identity() {
        // Each trace block stores 64 instances, a row each here: their bits, word 0 of each entry.
        return dsig_field::arena::fill_aligned(trace.total_halves * row_len, 0u64, 64 * row_len, 1, |off, chunk| {
            for (i, group) in chunk.chunks_mut(64 * row_len).enumerate() {
                let u = trace.pre_chi(off / (64 * row_len) + i, layer + 1);
                for (b, row) in group.chunks_exact_mut(row_len).enumerate() {
                    for (entry, &bits) in row[..STATE_BITS].iter_mut().zip(u.iter()) {
                        *entry = (bits >> b) & 1;
                    }
                }
            }
        });
    }
    let (group, mask) = (shape.group(), shape.mask());
    let groups = live_groups(trace, shape).map_or(shape.groups(), |live| live + 1);
    let eq_k = eq_table(rho);
    if let Some(rows) = E::table(trace, layer, groups, shape, &eq_k, mu) {
        return rows;
    }
    // `half[h][v] = sum_{t : bit t of v} mu[8 h + t]`, then scaled per pack.
    let mut half = [[E::ZERO; 256]; 2];
    for (h, tab) in half.iter_mut().enumerate() {
        for v in 1usize..256 {
            let t = v.trailing_zeros() as usize;
            let unit = mu.get(8 * h + t).copied().unwrap_or(E::ZERO);
            tab[v] = tab[v & (v - 1)] ^ unit;
        }
    }
    let luts: Vec<[[E; 256]; 2]> = (0..group)
        .map(|k| {
            let mut l = [[E::ZERO; 256]; 2];
            for h in 0..2 {
                dsig_binfield::ext::scale_slice(eq_k[k], &half[h], &mut l[h]);
            }
            l
        })
        .collect();
    let locs: Vec<(usize, u32)> = (0..group).map(|k| shape.pack_loc(k)).collect();
    dsig_field::traffic::stream(trace.layers.len() * core::mem::size_of::<Block>(), 8 * groups * row_len);
    // SAFETY: every row's every position is written below.
    let mut out = unsafe { dsig_field::arena::uninit::<u64>(groups * row_len) };
    par::for_each_aligned_chunk_mut(&mut out, row_len, 1, |off, rows| {
        for (i, row) in rows.chunks_exact_mut(row_len).enumerate() {
            let bs = group_u(trace, layer, shape, off / row_len + i);
            for j in 0..STATE_BITS {
                let mut v = E::ZERO;
                for (lut, &loc) in luts.iter().zip(&locs) {
                    let a = chunk(&bs, loc, mask, j);
                    v ^= lut[0][(a & 0xff) as usize] ^ lut[1][(a >> 8) as usize];
                }
                set(row, j, v);
            }
        }
    });
    out
}

/// [`table`] by byte maps ([`crate::table_gfni`]), a group a task: the same `groups` rows.
#[cfg(target_arch = "x86_64")]
fn table_gfni<E: ChallengeField>(trace: &Trace, layer: usize, groups: usize, shape: Shape, eq_k: &[E], mu: &[E]) -> Buf<u64> {
    let row_len = crate::tail::row_words::<E>();
    let maps = crate::table_gfni::TableMaps::new(eq_k, mu);
    // SAFETY: [`crate::table_gfni::TableMaps::row`] writes every word of a row.
    let mut out = unsafe { dsig_field::arena::uninit::<u64>(groups * row_len) };
    dsig_field::traffic::stream(trace.layers.len() * core::mem::size_of::<Block>(), 8 * out.len());
    par::for_each_aligned_chunk_mut(&mut out, row_len, 1, |off, rows| {
        for (i, row) in rows.chunks_exact_mut(row_len).enumerate() {
            maps.row(&group_u(trace, layer, shape, off / row_len + i), row);
        }
    });
    out
}

/// A position round: the cubic's coefficients over pairs of `(w, t0, t1, t2)`.
fn position_round<E: ChallengeField>(tables: &[[E; 4]], kappa: E) -> [E; 4] {
    par::fold_range(
        tables.len() / 2,
        64,
        || [E::ZERO; 4],
        |mut h, a| {
            let (p, q) = (tables[2 * a], tables[2 * a + 1]);
            let [w, t0, t1, t2]: [(E, E); 4] = core::array::from_fn(|k| (p[k], p[k] ^ q[k]));
            let u = (kappa ^ t1.0, t1.1);
            let a0 = kappa * t0.0 ^ u.0 * t2.0;
            let a1 = kappa * t0.1 ^ u.0 * t2.1 ^ u.1 * t2.0;
            let a2 = u.1 * t2.1;
            h[0] ^= w.0 * a0;
            h[1] ^= w.0 * a1 ^ w.1 * a0;
            h[2] ^= w.0 * a2 ^ w.1 * a1;
            h[3] ^= w.1 * a2;
            h
        },
        |a, b| core::array::from_fn(|k| a[k] ^ b[k]),
    )
}

/// Prover channel for Keccak-GKR (either a plain [`BinTranscript`] or a hiding padded [`Tx`]).
pub trait GkrChannel<E: ChallengeField = BinExt> {
    fn send(&mut self, label: &[u8], vals: &[E]) -> Vec<E>;
    fn draw(&mut self) -> E;
}

impl<E: ChallengeField> GkrChannel<E> for BinTranscript {
    #[inline]
    fn send(&mut self, label: &[u8], vals: &[E]) -> Vec<E> {
        self.absorb_ext(label, vals);
        vals.to_vec()
    }

    #[inline]
    fn draw(&mut self) -> E {
        self.challenge_field()
    }
}

/// Verifier algebra for Keccak-GKR (either transparent `E` or hiding `Recorder`).
pub trait GkrAlgebra<E: ChallengeField = BinExt> {
    type V: Clone + From<E> + core::ops::Add<Output = Self::V> + core::ops::Mul<E, Output = Self::V>;
    fn recv(&mut self, t: &mut BinTranscript, label: &[u8], sent: &[E]) -> Vec<Self::V>;
    fn mul(&mut self, a: Self::V, b: Self::V) -> Self::V;
    fn zero(&mut self, x: Self::V) -> bool;
}

struct PlainGkrAlgebra;

impl<E: ChallengeField> GkrAlgebra<E> for PlainGkrAlgebra {
    type V = E;

    #[inline]
    fn recv(&mut self, t: &mut BinTranscript, label: &[u8], sent: &[E]) -> Vec<E> {
        t.absorb_ext(label, sent);
        sent.to_vec()
    }

    #[inline]
    fn mul(&mut self, a: E, b: E) -> E {
        a * b
    }

    #[inline]
    fn zero(&mut self, x: E) -> bool {
        x == E::ZERO
    }
}

/// Send a pack round `(c1, c2)` from `q(0)`, `q(1)`, `q(inf)`, bind it, and return the challenge.
pub(crate) fn pack_round_with<E: ChallengeField, C: GkrChannel<E>>(
    ch: &mut C,
    out: &mut Vec<E>,
    q0: E,
    q1: E,
    qinf: E,
    value: &mut E,
) -> E {
    let (c1, c2) = (q0 ^ q1 ^ qinf, qinf);
    let sent = ch.send(LABEL_PACK, &[c1, c2]);
    out.extend_from_slice(&sent);
    let x = ch.draw();
    *value = q0 ^ x * (c1 ^ x * c2);
    x
}

fn draw_generator_with<E: ChallengeField, C: GkrChannel<E>>(ch: &mut C) -> E {
    loop {
        let s = ch.draw();
        if crate::power::generates(s) {
            return s;
        }
    }
}

/// Prove the layer whose output is trace layer `layer` (`1..=rounds`), given the claim on it
/// (its `iota` already removed by the caller: `claim.value` is the claim on `chi(u)`).
#[cfg(test)]
pub(crate) fn prove_layer(trace: &Trace, layer: usize, shape: Shape, claim: &Claim, t: &mut BinTranscript) -> (LayerProof, Claim) {
    prove_layer_with(trace, None, layer, shape, claim, t)
}

pub(crate) fn prove_layer_with<E: GkrField, C: GkrChannel<E>>(
    trace: &Trace,
    device: Option<&dyn DeviceTrace<E>>,
    layer: usize,
    shape: Shape,
    claim: &Claim<E>,
    ch: &mut C,
) -> (LayerProof<E>, Claim<E>) {
    let skip = shape.skip;
    let mut packs = Vec::with_capacity(2 * shape.y_vars);
    let mut rho_y = Vec::with_capacity(shape.y_vars);
    let (sent_product, mu, kappa, mut value) = if shape.identity() {
        (Vec::new(), vec![E::ONE], E::ONE, claim.value)
    } else {
        let grid = Grid::new(skip);
        // 2. The product polynomial. On a device trace, one pass gives every point of the skip
        // grid before `s` is drawn ([`crate::accel`]): the binary points are the product sums.
        let device_grid = device.map(|d| {
            debug_assert!(skip == 4 && shape.pack() == PACK, "a device trace has packs of sixteen and a skip of four");
            time(Phase::Products, || d.grid_sums(layer - 1, &claim.weights, &eq_table(&claim.point[skip..])))
        });
        let per_pack = match &device_grid {
            Some(r) => (0..shape.group()).map(|k| r[Grid::ternary(k, skip)]).collect(),
            None => time(Phase::Products, || product_sums(trace, layer - 1, shape, claim)),
        };
        let eq_lo = eq_table(&claim.point[..skip]);
        let product: Vec<E> = (0..PRODUCT_BITS)
            .map(|c| per_pack.iter().zip(&eq_lo).fold(E::ZERO, |a, (v, &e)| a ^ e * v[c]))
            .collect();
        let sent_product = ch.send(LABEL_PRODUCT, &product);
        // 3. The point.
        let s = draw_generator_with(ch);
        let (mu, kappa) = place_weights(s, shape.pack());
        let mut value = poly_eval(&product, s);

        // 4a. The skip rounds, from the summand on `{0, 1, inf}^skip`.
        let mut sums = vec![E::ZERO; grid.size];
        for (k, v) in per_pack.iter().enumerate() {
            sums[Grid::ternary(k, skip)] = poly_eval(v, s);
        }
        if skip > 0 {
            let mixed = time(Phase::Mixed, || match &device_grid {
                Some(r) => grid.mixed.iter().map(|&t| poly_eval(&r[t], s)).collect(),
                None => {
                    let basis = PowerBasis::new(s).expect("a drawn s generates the field");
                    mixed_sums(trace, layer - 1, shape, claim, &basis, &grid)
                }
            });
            for (&tpt, v) in grid.mixed.iter().zip(mixed) {
                sums[tpt] = v;
            }
        }
        for i in 0..skip {
            let later = eq_table(&claim.point[i + 1..skip]);
            let mut h = [E::ZERO; 3];
            for (b, &e) in later.iter().enumerate() {
                let base = 3 * Grid::ternary(b, skip - i - 1);
                for (d, h) in h.iter_mut().enumerate() {
                    *h ^= e * sums[base + d];
                }
            }
            let x = pack_round_with(ch, &mut packs, h[0], h[1], h[2], &mut value);
            rho_y.push(x);
            sums = sums.chunks_exact(3).map(|v| quad_at(v[0], v[1], v[2], x)).collect();
        }

        (sent_product, mu, kappa, value)
    };
    // 4b. The remaining pack rounds, on the table, two rounds a pass ([`crate::tail`]). A device
    // folds at each round's challenge at the start of the next round (or of the last row's
    // download), one submission a round.
    let rows: Vec<E> = match device {
        Some(d) => {
            let lin = linear_coefficients(&claim.weights, kappa);
            time(Phase::Table, || {
                let eq_k = eq_table(&rho_y);
                let coef: Vec<E> = eq_k.iter().flat_map(|&e| mu.iter().map(move |&m| e * m)).collect();
                d.table(layer - 1, &coef, &claim.weights, &lin);
            });
            let mut pending = None;
            for i in skip..shape.y_vars {
                let r = claim.point[i];
                let need_one = r == E::ZERO;
                let (q0, q1, qinf) = time(Phase::Tail, || {
                    let sums = d.pack_round(pending.take(), need_one);
                    let eq = eq_table(&claim.point[i + 1..]);
                    sums.iter().zip(&eq).fold((E::ZERO, E::ZERO, E::ZERO), |(z, o, n), ([a, b, c], &e)| {
                        (z ^ e * *a, o ^ e * *b, n ^ e * *c)
                    })
                });
                // The claim is `(1 + r) q(0) + r q(1)`.
                let q1 = if need_one { q1 } else { (value ^ q0 ^ r * q0) * r.inverse() };
                let x = pack_round_with(ch, &mut packs, q0, q1, qinf, &mut value);
                rho_y.push(x);
                pending = Some(x);
            }
            time(Phase::Fold, || d.rows(pending))
        }
        None => {
            let table = time(Phase::Table, || table(trace, layer - 1, shape, &rho_y, &mu));
            let live = if shape.identity() { None } else { live_groups(trace, shape) };
            let weights = crate::tail::Weights::new(&claim.weights, kappa);
            time(Phase::Tail, || {
                crate::tail::prove_tail(table, live, &weights, &claim.point[skip..shape.y_vars], &mut value, ch, &mut packs, &mut rho_y)
            })
        }
    };
    debug_assert_eq!(rows.len(), STATE_BITS);

    // 5. The positions, and 6. batching and the linear map.
    let (positions, values, next) = time(Phase::Positions, || {
        let m = maps();
        let mut tables: Vec<[E; 4]> = (0..ROWS)
            .map(|j| {
                if j < STATE_BITS {
                    [claim.weights[j], rows[j], rows[m.next1[j] as usize], rows[m.next2[j] as usize]]
                } else {
                    [E::ZERO; 4]
                }
            })
            .collect();
        let mut positions = Vec::with_capacity(3 * ROW_VARS);
        let mut rho_x = Vec::with_capacity(ROW_VARS);
        for _ in 0..ROW_VARS {
            let h = position_round(&tables, kappa);
            let sent = ch.send(LABEL_POSITION, &[h[0], h[2], h[3]]);
            positions.extend_from_slice(&sent);
            let x = ch.draw();
            value = h[0] ^ x * (h[1] ^ x * (h[2] ^ x * h[3]));
            rho_x.push(x);
            tables = tables
                .chunks_exact(2)
                .map(|p| core::array::from_fn(|k| p[0][k] ^ x * (p[0][k] ^ p[1][k])))
                .collect();
        }
        let [w_at, t0, t1, t2] = tables[0];
        debug_assert_eq!(value, w_at * (kappa * t0 ^ (kappa ^ t1) * t2), "the position rounds keep the claim");
        let sent_vals = ch.send(LABEL_VALUES, &[t0, t1, t2]);
        let values = [sent_vals[0], sent_vals[1], sent_vals[2]];

        // 6. Batching and the linear map.
        let beta = ch.draw();
        let mut weights = ChiGate::wiring_vector(&eq_table(&rho_x), beta);
        weights.truncate(STATE_BITS);
        (positions, values, Claim { value: t0 ^ beta * (t1 ^ beta * t2), mu, point: rho_y, weights })
    });
    (LayerProof { product: sent_product, packs, positions, values }, next)
}

/// The verifier's side of [`prove_layer`]: the claim on the layer's input, or which check failed
/// (`true` for the product polynomial's projection, `false` for the sum-checks' end).
pub fn verify_layer<E: ChallengeField>(shape: Shape, claim: &Claim<E>, proof: &LayerProof<E>, t: &mut BinTranscript) -> Result<Claim<E>, bool> {
    // This public API also accepts arbitrary dense weights supplied by a caller.
    let mut eq = Vec::new();
    let (value, mu, point, _, beta) = verify_layer_with(
        shape, claim.value, &claim.mu, &claim.point, proof, &mut PlainGkrAlgebra, t,
        |x| {
            eq = eq_table(x);
            dot(&claim.weights, &eq[..STATE_BITS])
        },
    )?;
    let mut weights = ChiGate::wiring_vector(&eq, beta);
    weights.truncate(STATE_BITS);
    Ok(Claim { value, mu, point, weights })
}

/// Leave the row in challenge form. The next sumcheck only needs one evaluation
/// of its weights, so materializing the whole transpose is unnecessary.
#[allow(clippy::type_complexity, clippy::too_many_arguments)]
pub(crate) fn verify_layer_with<E: ChallengeField, A: GkrAlgebra<E>>(
    shape: Shape,
    claim_val: A::V,
    mu_in: &[E],
    point_in: &[E],
    proof: &LayerProof<E>,
    alg: &mut A,
    t: &mut BinTranscript,
    eval_w_at: impl FnOnce(&[E; ROW_VARS]) -> E,
) -> Result<(A::V, Vec<E>, Vec<E>, [E; ROW_VARS], E), bool> {
    let (mu, kappa, mut value) = if shape.identity() {
        if mu_in != [E::ONE] || !proof.product.is_empty() {
            return Err(true);
        }
        (vec![E::ONE], E::ONE, claim_val)
    } else {
        // 2. The product polynomial meets the claim.
        let pi = projection(mu_in);
        let prod_v = alg.recv(t, LABEL_PRODUCT, &proof.product);
        let projected = pi.iter().zip(&prod_v).fold(A::V::from(E::ZERO), |a, (&p, u)| a + u.clone() * p);
        if !alg.zero(projected + claim_val) {
            return Err(true);
        }
        let s: E = draw_generator(t);
        let (mu, kappa) = place_weights(s, shape.pack());
        (mu, kappa, poly_eval_v(&prod_v, s))
    };
    // 4. The packs.
    let mut rho_y = Vec::with_capacity(shape.y_vars);
    for (c, &r) in proof.packs.chunks_exact(2).zip(point_in) {
        let cv = alg.recv(t, LABEL_PACK, c);
        let x = t.challenge_field::<E>();
        let c0 = value + (cv[0].clone() + cv[1].clone()) * r;
        value = c0 + cv[0].clone() * x + cv[1].clone() * (x * x);
        rho_y.push(x);
    }
    // 5. Draw in transcript order, then expand the recurrence backwards.
    // v' = x v + c0 + (x+x²)c2 + (x+x³)c3. Each hidden linear form is
    // scaled once, instead of multiplying a growing prefix at every step.
    let mut rho_x = [E::ZERO; ROW_VARS];
    let mut messages = Vec::with_capacity(ROW_VARS);
    for (slot, c) in rho_x.iter_mut().zip(proof.positions.chunks_exact(3)) {
        messages.push(alg.recv(t, LABEL_POSITION, c));
        *slot = t.challenge_field::<E>();
    }
    let mut scale = E::ONE;
    let mut acc = A::V::from(E::ZERO);
    for (&x, cv) in rho_x.iter().zip(messages).rev() {
        let sx = scale * x;
        let sx2 = sx * x;
        acc = acc + cv[0].clone() * scale + cv[1].clone() * (sx ^ sx2) + cv[2].clone() * (sx ^ sx2 * x);
        scale = sx;
    }
    value = value * scale + acc;
    let w_at = eval_w_at(&rho_x);
    let tv = alg.recv(t, LABEL_VALUES, &proof.values);
    let prod12 = alg.mul(tv[1].clone() + A::V::from(kappa), tv[2].clone());
    let rhs = (tv[0].clone() * kappa + prod12) * w_at;
    if !alg.zero(value + rhs) {
        return Err(false);
    }
    // 6.
    let beta = t.challenge_field::<E>();
    let next_val = tv[0].clone() + tv[1].clone() * beta + tv[2].clone() * (beta * beta);
    Ok((next_val, mu, rho_y, rho_x, beta))
}

/// Deferred/holographic layer verifier: runs the exact same Fiat-Shamir transcript checks as
/// [`verify_layer`] WITHOUT computing `eq_table(&rho_x)` (2048 entries), `dot(..., 1600)`, or
/// `ChiGate::wiring_vector` (3200 mults). Instead it invokes `eval_w_at(rho_x)` to obtain `w_at`
/// (either analytical `eq_prefix_1600` on the top layer or prover-supplied linear advice deferred
/// to a carried public-matrix claim) and returns `(next_value, next_mu, rho_y, rho_x, beta)`.
#[allow(clippy::type_complexity)]
pub(crate) fn verify_layer_deferred(
    shape: Shape,
    value_in: BinExt,
    mu_in: &[BinExt],
    point_in: &[BinExt],
    proof: &LayerProof,
    t: &mut BinTranscript,
    eval_w_at: impl FnOnce(&[BinExt; ROW_VARS]) -> BinExt,
) -> Result<(BinExt, Vec<BinExt>, Vec<BinExt>, [BinExt; ROW_VARS], BinExt), bool> {
    // 2. The product polynomial meets the claim.
    let pi = projection(mu_in);
    let projected = pi.iter().zip(&proof.product).fold(BinExt::ZERO, |a, (&p, &u)| a ^ p * u);
    if projected != value_in {
        return Err(true);
    }
    t.absorb_ext(LABEL_PRODUCT, &proof.product);
    let s = draw_generator(t);
    let (mu, kappa) = place_weights(s, shape.pack());
    let mut value = poly_eval(&proof.product, s);
    // 4. The packs.
    let mut rho_y = Vec::with_capacity(shape.y_vars);
    for (c, &r) in proof.packs.chunks_exact(2).zip(point_in) {
        let (c1, c2) = (c[0], c[1]);
        let c0 = value ^ r * (c1 ^ c2);
        t.absorb_ext(LABEL_PACK, c);
        let x = t.challenge_ext();
        value = c0 ^ x * (c1 ^ x * c2);
        rho_y.push(x);
    }
    // 5. The positions.
    let mut rho_x = [BinExt::ZERO; ROW_VARS];
    for (slot, c) in rho_x.iter_mut().zip(proof.positions.chunks_exact(3)) {
        let (c0, c2, c3) = (c[0], c[1], c[2]);
        let c1 = value ^ c2 ^ c3;
        t.absorb_ext(LABEL_POSITION, c);
        let x = t.challenge_ext();
        value = c0 ^ x * (c1 ^ x * (c2 ^ x * c3));
        *slot = x;
    }
    let w_at = eval_w_at(&rho_x);
    let [t0, t1, t2] = proof.values;
    if value != w_at * (kappa * t0 ^ (kappa ^ t1) * t2) {
        return Err(false);
    }
    t.absorb_ext(LABEL_VALUES, &proof.values);
    // 6.
    let beta = t.challenge_ext();
    Ok((t0 ^ beta * (t1 ^ beta * t2), mu, rho_y, rho_x, beta))
}

/// Elements of a layer's proof: `(product, packs, positions, values)`.
pub(crate) fn layer_shape(shape: Shape) -> (usize, usize, usize, usize) {
    (if shape.identity() { 0 } else { PRODUCT_BITS }, 2 * shape.y_vars, 3 * ROW_VARS, 3)
}

/// The kernels of both fields: the outer-product sums, the residue kernel and the byte-map table on
/// GFNI, the passes' AVX-512 kernels, and the device trace.
impl crate::field::sealed::Kernels for BinExt {
    fn product_sums(trace: &Trace, layer: usize, shape: Shape, claim: &Claim<Self>) -> Option<Vec<[Self; PRODUCT_BITS]>> {
        #[cfg(target_arch = "x86_64")]
        if shape.pack() == PACK && shape.skip == MAX_SKIP && shape.groups() % 2 == 0 && crate::products_gfni::available() {
            return Some(product_sums_gfni::<Self, { BinExt::BYTES }>(trace, layer, shape, claim));
        }
        let _ = (trace, layer, shape, claim);
        None
    }

    fn mixed_sums(trace: &Trace, layer: usize, shape: Shape, eq_hi: &[Self], wpoly: &[Poly5], basis: &PowerBasis<Self>, grid: &Grid) -> Option<Vec<Self>> {
        #[cfg(target_arch = "x86_64")]
        if shape.pack() == PACK && shape.skip == MAX_SKIP && crate::skip_gfni::available() {
            return Some(mixed_sums_gfni(trace, layer, shape, eq_hi, wpoly, basis, grid));
        }
        let _ = (trace, layer, shape, eq_hi, wpoly, basis, grid);
        None
    }

    fn table(trace: &Trace, layer: usize, groups: usize, shape: Shape, eq_k: &[Self], mu: &[Self]) -> Option<Buf<u64>> {
        #[cfg(target_arch = "x86_64")]
        if shape.pack() == PACK && shape.skip == MAX_SKIP && crate::table_gfni::available() {
            return Some(table_gfni(trace, layer, groups, shape, eq_k, mu));
        }
        let _ = (trace, layer, groups, shape, eq_k, mu);
        None
    }

    fn quad_sums(weights: &crate::tail::Weights<Self>, rows: [&[u64]; 4]) -> Option<crate::tail::Sums<Self>> {
        crate::tail::quad_sums_320(weights, rows)
    }

    fn fold(dst: &mut [u64], src: &[&[u64]], e: &[Self]) -> bool {
        crate::tail::fold_320(dst, src, e)
    }

    fn device_trace(variant: crate::layout::Variant, inputs: &[dsig_field::keccak::State], total: usize) -> Option<Box<dyn DeviceTrace<Self>>> {
        Some(crate::accel::device_trace(variant, inputs, total)?)
    }
}

impl crate::field::sealed::Kernels for BinExt192 {
    fn product_sums(trace: &Trace, layer: usize, shape: Shape, claim: &Claim<Self>) -> Option<Vec<[Self; PRODUCT_BITS]>> {
        #[cfg(target_arch = "x86_64")]
        if shape.pack() == PACK && shape.skip == MAX_SKIP && shape.groups() % 2 == 0 && crate::products_gfni::available() {
            return Some(product_sums_gfni::<Self, { BinExt192::BYTES }>(trace, layer, shape, claim));
        }
        let _ = (trace, layer, shape, claim);
        None
    }

    fn mixed_sums(trace: &Trace, layer: usize, shape: Shape, eq_hi: &[Self], wpoly: &[Poly5], basis: &PowerBasis<Self>, grid: &Grid) -> Option<Vec<Self>> {
        #[cfg(target_arch = "x86_64")]
        if shape.pack() == PACK && shape.skip == MAX_SKIP && crate::skip_gfni::available() {
            return Some(mixed_sums_gfni(trace, layer, shape, eq_hi, wpoly, basis, grid));
        }
        let _ = (trace, layer, shape, eq_hi, wpoly, basis, grid);
        None
    }

    fn table(trace: &Trace, layer: usize, groups: usize, shape: Shape, eq_k: &[Self], mu: &[Self]) -> Option<Buf<u64>> {
        #[cfg(target_arch = "x86_64")]
        if shape.pack() == PACK && shape.skip == MAX_SKIP && crate::table_gfni::available() {
            return Some(table_gfni(trace, layer, groups, shape, eq_k, mu));
        }
        let _ = (trace, layer, groups, shape, eq_k, mu);
        None
    }

    fn quad_sums(weights: &crate::tail::Weights<Self>, rows: [&[u64]; 4]) -> Option<crate::tail::Sums<Self>> {
        crate::tail::quad_sums_192(weights, rows)
    }

    fn fold(dst: &mut [u64], src: &[&[u64]], e: &[Self]) -> bool {
        crate::tail::fold_192(dst, src, e)
    }

    fn device_trace(variant: crate::layout::Variant, inputs: &[dsig_field::keccak::State], total: usize) -> Option<Box<dyn DeviceTrace<Self>>> {
        Some(crate::accel::device_trace(variant, inputs, total)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::layout::Variant;
    use dsig_field::rng::SplitMix64;

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        crate::power::ext(core::array::from_fn(|_| rng.next_u64()))
    }

    /// The pack's bits of `u = L(A)` at position `j`, straight from the trace.
    fn u_bit(trace: &Trace, layer: usize, half: usize, j: usize) -> bool {
        let b = trace.pre_chi(half / 64, layer + 1);
        b[j] >> (half % 64) & 1 == 1
    }

    /// The product sums against their definition, bit by bit, and the transpose against a
    /// direct gather.
    #[test]
    fn product_sums_match_the_definition() {
        let mut rng = SplitMix64::new(5);
        for (count, mixed) in [(512usize, false), (8, false), (16, true), (2, false)] {
            let inputs: Vec<crate::State> = (0..count).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
            let variant = if mixed { Variant::Keccak24Checkpointed } else { Variant::Keccak24 };
            let (trace, _, _) = Trace::build(variant, &inputs);
            let shape = Shape::new(count.trailing_zeros() as usize, mixed);
            let claim = Claim {
                value: BinExt::ZERO,
                mu: (0..shape.pack()).map(|_| rand_ext(&mut rng)).collect(),
                point: (0..shape.y_vars).map(|_| rand_ext(&mut rng)).collect(),
                weights: (0..STATE_BITS).map(|_| rand_ext(&mut rng)).collect(),
            };
            let layer = 3;
            let got = product_sums(&trace, layer, shape, &claim);
            let eq_hi = eq_table(&claim.point[shape.skip..]);
            let m = maps();
            let ones = shape.ones();
            for k in 0..shape.group() {
                let mut want = [BinExt::ZERO; PRODUCT_BITS];
                for g in 0..shape.groups() {
                    let y = g * shape.group() + k;
                    for j in 0..STATE_BITS {
                        let pack = |jj: usize| -> u16 {
                            (0..shape.pack()).fold(0, |acc, i| acc | (u_bit(&trace, layer, y * shape.pack() + i, jj) as u16) << i)
                        };
                        let (a, b, c) = (pack(j), pack(m.next1[j] as usize), pack(m.next2[j] as usize));
                        let p = clmul32(embed(ones), embed(a)) ^ clmul32(embed(b ^ ones), embed(c));
                        for (bit, slot) in want.iter_mut().enumerate() {
                            if p >> bit & 1 == 1 {
                                *slot ^= eq_hi[g] * claim.weights[j];
                            }
                        }
                    }
                }
                assert_eq!(got[k], want, "count {count} mixed {mixed} pack {k}");
            }
        }
    }

    /// The mixed points against their definition: the product of the two pack combinations'
    /// embeddings at `s`, weighted and summed in the field.
    #[test]
    fn mixed_sums_match_the_definition() {
        let mut rng = SplitMix64::new(8);
        for (count, mixed) in [(512usize, false), (64, false), (32, true)] {
            let inputs: Vec<crate::State> = (0..count).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
            let variant = if mixed { Variant::Keccak24Checkpointed } else { Variant::Keccak24 };
            let (trace, _, _) = Trace::build(variant, &inputs);
            let shape = Shape::new(count.trailing_zeros() as usize, mixed);
            let claim = Claim {
                value: BinExt::ZERO,
                mu: (0..shape.pack()).map(|_| rand_ext(&mut rng)).collect(),
                point: (0..shape.y_vars).map(|_| rand_ext(&mut rng)).collect(),
                weights: (0..STATE_BITS).map(|_| rand_ext(&mut rng)).collect(),
            };
            let s = rand_ext(&mut rng);
            let basis = PowerBasis::new(s).unwrap();
            let grid = Grid::new(shape.skip);
            let layer = 5;
            let got = mixed_sums(&trace, layer, shape, &claim, &basis, &grid);
            let (mut sp, mut p) = ([BinExt::ZERO; 64], BinExt::ONE);
            for v in sp.iter_mut() {
                *v = p;
                p *= s;
            }
            let at_s = |e: u64| (0..64).filter(|b| e >> b & 1 == 1).fold(BinExt::ZERO, |a, b| a ^ sp[b]);
            let eq_hi = eq_table(&claim.point[shape.skip..]);
            let m = maps();
            for (mi, &t) in grid.mixed.iter().enumerate() {
                let digits: Vec<usize> = (0..shape.skip).map(|v| t / 3usize.pow(v as u32) % 3).collect();
                let in_box = |k: usize| digits.iter().enumerate().all(|(v, &d)| d == 2 || (k >> v & 1) == d);
                let mut want = BinExt::ZERO;
                for g in 0..shape.groups() {
                    for j in 0..STATE_BITS {
                        let comb = |jj: usize| -> u32 {
                            (0..shape.group()).filter(|&k| in_box(k)).fold(0u32, |acc, k| {
                                let y = g * shape.group() + k;
                                let chunk = (0..shape.pack())
                                    .fold(0u16, |c, i| c | (u_bit(&trace, layer, y * shape.pack() + i, jj) as u16) << i);
                                acc ^ embed(chunk)
                            })
                        };
                        let (d1, d2) = (comb(m.next1[j] as usize), comb(m.next2[j] as usize));
                        want ^= eq_hi[g] * claim.weights[j] * at_s(clmul32(d1, d2));
                    }
                }
                assert_eq!(got[mi], want, "count {count} mixed {mixed} point {t}");
            }
        }
    }

    /// The outer-product kernel's product sums are the digit buckets', on both variants' shapes,
    /// with dense weights and with lane bytes and whole rows of zero weights.
    #[cfg(target_arch = "x86_64")]
    #[test]
    fn outer_product_sums_are_the_buckets() {
        if !crate::products_gfni::available() {
            eprintln!("no GFNI on this CPU: the outer-product kernel is not run");
            return;
        }
        let mut rng = SplitMix64::new(82);
        for (count, mixed) in [(512usize, false), (2048, false), (1024, true)] {
            let inputs: Vec<crate::State> = (0..count).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
            let variant = if mixed { Variant::Keccak24Checkpointed } else { Variant::Keccak24 };
            let (trace, _, _) = Trace::build(variant, &inputs);
            let shape = Shape::new(count.trailing_zeros() as usize, mixed);
            assert!(shape.pack() == PACK && shape.skip == MAX_SKIP && shape.groups() % 2 == 0);
            for (layer, sparse) in [(0, false), (7, true), (11, false)] {
                let mut claim = Claim {
                    value: BinExt::ZERO,
                    mu: (0..shape.pack()).map(|_| rand_ext(&mut rng)).collect(),
                    point: (0..shape.y_vars).map(|_| rand_ext(&mut rng)).collect(),
                    weights: (0..STATE_BITS).map(|_| rand_ext(&mut rng)).collect(),
                };
                if sparse {
                    for (j, w) in claim.weights.iter_mut().enumerate() {
                        // Lane bytes of zeros, a whole row `y = 2` of zeros, and single positions.
                        if (j / 8) % 3 == 1 || (j / 320) == 2 || j % 7 == 0 {
                            *w = BinExt::ZERO;
                        }
                    }
                    claim.weights[3] = BinExt::ONE;
                }
                let buckets = product_sums_buckets(&trace, layer, shape, &claim);
                let outer = product_sums_gfni::<BinExt, { BinExt::BYTES }>(&trace, layer, shape, &claim);
                assert!(outer == buckets, "count {count} mixed {mixed} layer {layer} sparse {sparse}");
            }
        }
    }

    /// The byte-map table is the lookup table, on both variants' shapes.
    #[cfg(target_arch = "x86_64")]
    #[test]
    fn byte_map_table_is_the_lookup_table() {
        if !crate::table_gfni::available() {
            eprintln!("no AVX-512 VBMI with GFNI on this CPU: the byte-map table is not run");
            return;
        }
        let mut rng = SplitMix64::new(83);
        for (count, mixed) in [(256usize, false), (1024, false), (512, true)] {
            let inputs: Vec<crate::State> = (0..count).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
            let variant = if mixed { Variant::Keccak24Checkpointed } else { Variant::Keccak24 };
            let (trace, _, _) = Trace::build(variant, &inputs);
            let shape = Shape::new(count.trailing_zeros() as usize, mixed);
            for layer in [0, 6, 11] {
                let rho: Vec<BinExt> = (0..shape.skip).map(|_| rand_ext(&mut rng)).collect();
                let mut mu: Vec<BinExt> = (0..shape.pack()).map(|_| rand_ext(&mut rng)).collect();
                mu[1] = BinExt::ZERO;
                mu[2] = BinExt::ONE;
                let lookup = {
                    // The lookup path, as `table` runs it without the byte maps.
                    let eq_k = eq_table(&rho);
                    let mut half = [[BinExt::ZERO; 256]; 2];
                    for (h, tab) in half.iter_mut().enumerate() {
                        for v in 1usize..256 {
                            tab[v] = tab[v & (v - 1)] ^ mu[8 * h + v.trailing_zeros() as usize];
                        }
                    }
                    let mut out = vec![0u64; shape.groups() * crate::tail::ROW];
                    for g in 0..shape.groups() {
                        let bs = group_u(&trace, layer, shape, g);
                        for j in 0..STATE_BITS {
                            let mut v = BinExt::ZERO;
                            for k in 0..shape.group() {
                                let a = chunk(&bs, shape.pack_loc(k), shape.mask(), j);
                                v ^= eq_k[k] * (half[0][(a & 0xff) as usize] ^ half[1][(a >> 8) as usize]);
                            }
                            crate::tail::set(&mut out[g * crate::tail::ROW..], j, v);
                        }
                    }
                    out
                };
                let maps = table_gfni(&trace, layer, shape.groups(), shape, &eq_table(&rho), &mu);
                assert!(maps[..] == lookup[..], "count {count} mixed {mixed} layer {layer}");
            }
        }
    }

    /// The residue kernel's mixed sums are the row kernel's, on both variants' shapes.
    #[cfg(target_arch = "x86_64")]
    #[test]
    fn residue_mixed_sums_are_the_row_kernels() {
        if !crate::skip_gfni::available() {
            eprintln!("no GFNI on this CPU: the residue kernel is not run");
            return;
        }
        let mut rng = SplitMix64::new(81);
        for (count, mixed) in [(256usize, false), (1024, false), (512, true)] {
            let inputs: Vec<crate::State> = (0..count).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
            let variant = if mixed { Variant::Keccak24Checkpointed } else { Variant::Keccak24 };
            let (trace, _, _) = Trace::build(variant, &inputs);
            let shape = Shape::new(count.trailing_zeros() as usize, mixed);
            assert_eq!((shape.pack(), shape.skip), (PACK, MAX_SKIP));
            let claim = Claim {
                value: BinExt::ZERO,
                mu: (0..shape.pack()).map(|_| rand_ext(&mut rng)).collect(),
                point: (0..shape.y_vars).map(|_| rand_ext(&mut rng)).collect(),
                weights: (0..STATE_BITS).map(|_| rand_ext(&mut rng)).collect(),
            };
            let s = rand_ext(&mut rng);
            let basis = PowerBasis::new(s).unwrap();
            let grid = Grid::new(shape.skip);
            let eq_hi = eq_table(&claim.point[shape.skip..]);
            for layer in [0, 5, 11] {
                let mut weights = claim.weights.clone();
                // Weights of every degree, and some zero and one.
                weights[layer] = BinExt::ZERO;
                weights[layer + 1] = BinExt::ONE;
                let wpoly: Vec<Poly5> = weights.iter().map(|&w| basis.to_poly(w)).collect();
                let rows = mixed_sums_rows(&trace, layer, shape, &eq_hi, &wpoly, &basis, &grid);
                let residues = mixed_sums_gfni(&trace, layer, shape, &eq_hi, &wpoly, &basis, &grid);
                assert_eq!(residues, rows, "count {count} mixed {mixed} layer {layer}");
            }
        }
    }

    /// Per-pass timing of one layer (run explicitly: `--ignored --nocapture`, `DSIG_THREADS=1`).
    #[test]
    #[ignore]
    fn time_layer_passes() {
        eprintln!("GF(2^320)");
        time_passes::<BinExt>();
        eprintln!("GF(2^192)");
        time_passes::<BinExt192>();
    }

    fn time_passes<E: GkrField>() {
        let log: usize = std::env::var("GKR_TIME_LOG").ok().and_then(|v| v.parse().ok()).unwrap_or(14);
        let count = 1usize << log;
        let mut rng = SplitMix64::new(1);
        let inputs: Vec<crate::State> = (0..count).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
        let mut rand = {
            let mut rng = SplitMix64::new(2);
            move || {
                let mut v = E::ZERO;
                v.words_mut().iter_mut().for_each(|w| w.0 = rng.next_u64());
                v
            }
        };
        let (trace, _, _) = Trace::build(Variant::Keccak24, &inputs);
        let shape = Shape::new(log, false);
        let claim = Claim {
            value: E::ZERO,
            mu: (0..shape.pack()).map(|_| rand()).collect(),
            point: (0..shape.y_vars).map(|_| rand()).collect(),
            weights: (0..STATE_BITS).map(|_| rand()).collect(),
        };
        let s = rand();
        let (mu, kappa) = place_weights(s, shape.pack());
        let grid = Grid::new(shape.skip);
        let per = |label: &str, f: &mut dyn FnMut()| {
            let mut best = f64::MAX;
            for _ in 0..3 {
                let t = std::time::Instant::now();
                f();
                best = best.min(t.elapsed().as_secs_f64());
            }
            eprintln!("{label:<12} {:8.3} ms  {:6.3} us/instance", best * 1e3, best * 1e6 / count as f64);
        };
        per("products", &mut || {
            std::hint::black_box(product_sums(&trace, 3, shape, &claim));
        });
        let digits = Digits::new(&claim.weights, 0, STATE_BITS);
        let payloads: Vec<Part> = (0..STATE_BITS).map(|_| core::array::from_fn(|_| rng.next_u64())).collect();
        let mut rows = vec![[0u64; PART]; E::BITS];
        per("digit rows", &mut || {
            for _ in 0..shape.groups() {
                digits.rows(&payloads, &mut rows);
                std::hint::black_box(&rows);
            }
        });
        per("columns", &mut || {
            for _ in 0..shape.groups() {
                std::hint::black_box(columns::<E>(&rows));
            }
        });
        per("basis", &mut || {
            std::hint::black_box(PowerBasis::new(s).unwrap());
        });
        let basis = PowerBasis::new(s).unwrap();
        per("mixed", &mut || {
            std::hint::black_box(mixed_sums(&trace, 3, shape, &claim, &basis, &grid));
        });
        let rho: Vec<E> = (0..shape.skip).map(|_| rand()).collect();
        per("table", &mut || {
            std::hint::black_box(table(&trace, 3, shape, &rho, &mu));
        });
        let rows = table(&trace, 3, shape, &rho, &mu);
        let weights = crate::tail::Weights::new(&claim.weights, kappa);
        per("tail", &mut || {
            let (mut value, mut packs, mut rho_y) = (E::ZERO, Vec::new(), Vec::new());
            let mut t = BinTranscript::new(b"time");
            std::hint::black_box(crate::tail::prove_tail(rows.clone(), None, &weights, &claim.point[shape.skip..], &mut value, &mut t, &mut packs, &mut rho_y));
        });
        per("whole layer", &mut || {
            let mut t = BinTranscript::new(b"time");
            std::hint::black_box(prove_layer_with(&trace, None, 3, shape, &claim, &mut t));
        });
    }

    /// A pack coordinate at zero makes the table round compute `q(1)` directly instead of
    /// dividing by the coordinate; the layer still proves and verifies, and a wrong claim is
    /// still refused there.
    #[test]
    fn a_zero_pack_coordinate_takes_the_direct_path() {
        let mut rng = SplitMix64::new(21);
        let count = 1024;
        let inputs: Vec<crate::State> = (0..count).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
        let (trace, _, _) = Trace::build(Variant::Keccak24, &inputs);
        let shape = Shape::new(10, false);
        assert!(shape.y_vars > shape.skip + 1, "two table rounds");
        let mut point: Vec<BinExt> = (0..shape.y_vars).map(|_| rand_ext(&mut rng)).collect();
        point[shape.skip] = BinExt::ZERO;
        let mut claim = Claim {
            value: BinExt::ZERO,
            mu: (0..shape.pack()).map(|_| rand_ext(&mut rng)).collect(),
            point,
            weights: (0..STATE_BITS).map(|_| rand_ext(&mut rng)).collect(),
        };
        // The true value of the claim on layer 7's `chi(u)` (iota excluded): the projection of
        // the honest product polynomial.
        let per_pack = product_sums(&trace, 6, shape, &claim);
        let eq_lo = eq_table(&claim.point[..shape.skip]);
        let pi = projection(&claim.mu);
        claim.value = (0..PRODUCT_BITS)
            .map(|c| pi[c] * per_pack.iter().zip(&eq_lo).fold(BinExt::ZERO, |a, (v, &e)| a ^ e * v[c]))
            .fold(BinExt::ZERO, |a, x| a ^ x);
        let (proof, next) = prove_layer(&trace, 7, shape, &claim, &mut BinTranscript::new(b"zero"));
        assert_eq!(verify_layer(shape, &claim, &proof, &mut BinTranscript::new(b"zero")), Ok(next));
        let mut bad = claim.clone();
        bad.value ^= BinExt::ONE;
        let (proof, _) = prove_layer(&trace, 7, shape, &bad, &mut BinTranscript::new(b"zero"));
        assert_eq!(verify_layer(shape, &bad, &proof, &mut BinTranscript::new(b"zero")), Err(true));
    }

    /// Every pass of a layer over `E` as the field's kernels answer it and as the common pass does,
    /// at the shapes the kernels take, dense and with zero weights: the same sums, word for word.
    fn passes_agree<E: GkrField>(seed: u64) {
        use crate::field::portable::both;
        let mut rng = SplitMix64::new(seed);
        let mut rand = |n: usize| -> Vec<E> {
            (0..n)
                .map(|_| {
                    let mut v = E::ZERO;
                    v.words_mut().iter_mut().for_each(|w| w.0 = rng.next_u64());
                    v
                })
                .collect()
        };
        let mut inputs_rng = SplitMix64::new(seed ^ 1);
        for (count, mixed) in [(256usize, false), (512, false), (2048, false), (1024, true)] {
            let inputs: Vec<crate::State> = (0..count).map(|_| [(); 25].map(|_| inputs_rng.next_u64())).collect();
            let variant = if mixed { Variant::Keccak24Checkpointed } else { Variant::Keccak24 };
            let (trace, _, _) = Trace::build(variant, &inputs);
            let shape = Shape::new(count.trailing_zeros() as usize, mixed);
            let grid = Grid::new(shape.skip);
            // Where the CPU has a kernel's features, the first of `both`'s runs is the kernel's.
            #[cfg(target_arch = "x86_64")]
            if dsig_binfield::clmul::clmul_tier() != "portable" && dsig_binfield::clmul::has_avx512_gfni_vbmi() {
                let used = || {
                    [crate::products_gfni::available(), crate::skip_gfni::available(), crate::table_gfni::available()]
                };
                assert_eq!(both(used), ([true; 3], [false; 3]));
                assert!(shape.pack() == PACK && shape.skip == MAX_SKIP);
            }
            for (layer, sparse) in [(0, false), (7, true), (11, false)] {
                let at = format!("count {count} mixed {mixed} layer {layer} sparse {sparse}");
                let mut claim = Claim { value: E::ZERO, mu: rand(shape.pack()), point: rand(shape.y_vars), weights: rand(STATE_BITS) };
                if sparse {
                    for (j, w) in claim.weights.iter_mut().enumerate() {
                        if (j / 8) % 3 == 1 || j / 320 == 2 || j % 7 == 0 {
                            *w = E::ZERO;
                        }
                    }
                    claim.weights[3] = E::ONE;
                }
                let (got, per_pack) = both(|| product_sums(&trace, layer, shape, &claim));
                assert!(got == per_pack, "products, {at}");

                let s = rand(1)[0];
                let basis = PowerBasis::new(s).expect("a random element generates");
                let (got, want) = both(|| mixed_sums(&trace, layer, shape, &claim, &basis, &grid));
                assert!(got == want, "mixed points, {at}");

                let (rho, (mu, kappa)) = (rand(shape.skip), place_weights(s, shape.pack()));
                let (got, want) = both(|| table(&trace, layer, shape, &rho, &mu));
                assert!(got[..] == want[..], "table, {at}");

                let row = crate::tail::row_words::<E>();
                let groups: Vec<&[u64]> = want.chunks_exact(row).collect();
                let quad: [&[u64]; 4] = core::array::from_fn(|r| groups[r % groups.len()]);
                let weights = crate::tail::Weights::new(&claim.weights, kappa);
                let (got, want) = both(|| crate::tail::quad_sums(&weights, quad));
                assert!(got == want, "quad sums, {at}");

                for fan in [2usize, 4] {
                    let e = eq_table(&rand(fan.trailing_zeros() as usize));
                    let (got, want) = both(|| {
                        let mut dst = vec![0u64; row];
                        crate::tail::fold(&mut dst, &quad[..fan], &e);
                        dst
                    });
                    assert!(got == want, "fold of {fan}, {at}");
                }

                // The whole layer: every message, and the claim it leaves.
                // Its claim is the true one, as the prover's own checks ask.
                let eq_lo = eq_table(&claim.point[..shape.skip]);
                let pi = projection(&claim.mu);
                claim.value = (0..PRODUCT_BITS).fold(E::ZERO, |a, c| {
                    a ^ pi[c] * per_pack.iter().zip(&eq_lo).fold(E::ZERO, |a, (v, &e)| a ^ e * v[c])
                });
                let (got, want) = both(|| {
                    let mut t = BinTranscript::new(b"passes");
                    let (proof, next) = prove_layer_with(&trace, None, layer + 1, shape, &claim, &mut t);
                    (proof, next, t.challenge_field::<E>())
                });
                assert!(got == want, "the layer, {at}");
            }
        }
    }

    #[test]
    fn the_kernels_at_192_bits_are_the_common_passes() {
        passes_agree::<BinExt192>(192);
    }

    #[test]
    fn the_kernels_at_320_bits_are_the_common_passes() {
        passes_agree::<BinExt>(320);
    }

    #[test]
    fn grid_steps_cover_every_mixed_point() {
        for skip in 0..=4 {
            let g = Grid::new(skip);
            assert_eq!(g.mixed.len(), 3usize.pow(skip as u32) - (1 << skip));
            let mut known: Vec<bool> = (0..g.size).map(|t| (0..skip).all(|v| t / 3usize.pow(v as u32) % 3 < 2)).collect();
            for &(t, a, b) in &g.steps {
                assert!(known[a] && known[b] && !known[t]);
                known[t] = true;
            }
            assert!(known.iter().all(|&k| k));
        }
    }

    #[test]
    fn transpose64_is_an_involution_and_transposes() {
        let mut rng = SplitMix64::new(1);
        let a: [u64; 64] = core::array::from_fn(|_| rng.next_u64());
        let mut b = a;
        transpose64(&mut b);
        for r in 0..64 {
            for c in 0..64 {
                assert_eq!(a[r] >> c & 1, b[c] >> r & 1);
            }
        }
        transpose64(&mut b);
        assert_eq!(a, b);
    }
}
