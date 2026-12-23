// SPDX-License-Identifier: AGPL-3.0-or-later
//! The network: `layers` blocks and a head. A block normalizes its input, routes each request to its top
//! `k` experts by the router's logits (ties to the smaller index), adds the gated output of those experts
//! and of the block's shared expert, if it has one, to the input.
//!
//! Activations are 16-bit integers in units of `2^-8`, products are exact, and every rounding is to the
//! nearest integer with ties to even, then clamped to 16 bits.

use dreggference_qwen_verify::luts::PublicLuts;
use dsig_projection::mxfp4::BIAS;
use dsig_projection::release::{select_top_k, MatrixId, MatrixShape, DENSE};

/// Binary places of an activation.
pub const PLACES: u32 = 8;
/// Binary places of a weight: `MXFP4`'s unit is `2^(BIAS - 128)`.
pub const WEIGHT_PLACES: u32 = 128 - BIAS as u32;
/// Binary places of the sigmoid's table.
const GATE_PLACES: u32 = 10;

/// The matrices of a layer, and of the head (which is in layer `layers`).
pub const GATE: u32 = 0;
pub const UP: u32 = 1;
pub const DOWN: u32 = 2;
pub const ROUTER: u32 = 3;
pub const HEAD: u32 = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    /// Width of the residual stream.
    pub d: usize,
    /// Width of an expert.
    pub h: usize,
    pub layers: usize,
    pub experts: usize,
    /// Experts for each request.
    pub k: usize,
    /// Whether a block also has an expert that every request goes through.
    pub shared: bool,
    pub outputs: usize,
}

impl Shape {
    pub fn check(&self) -> Result<(), String> {
        let width = |n: usize| n != 0 && n % 32 == 0 && n <= 1 << 15;
        let ok = width(self.d) && width(self.h) && (1..=1 << 10).contains(&self.layers) && (1..=1 << 12).contains(&self.experts)
            && (1..=self.experts).contains(&self.k) && (1..=1 << 20).contains(&self.outputs);
        if ok { Ok(()) } else { Err("a network's shape".into()) }
    }

    /// The rows and columns of a matrix of the network.
    pub fn matrix(&self, id: MatrixId) -> Option<(usize, usize)> {
        let layer = (id.layer as usize) < self.layers;
        let expert = if id.expert == DENSE { self.shared } else { (id.expert as usize) < self.experts };
        match id.slot {
            GATE | UP if layer && expert => Some((self.h, self.d)),
            DOWN if layer && expert => Some((self.d, self.h)),
            ROUTER if layer && id.expert == DENSE => Some((self.experts, self.d)),
            HEAD if id.layer as usize == self.layers && id.expert == DENSE => Some((self.outputs, self.d)),
            _ => None,
        }
    }

    /// Every matrix, in the order of the names, in tiles of at most `2^log_cells` cells.
    pub fn matrices(&self, log_cells: usize) -> Vec<MatrixShape> {
        let mut out = Vec::new();
        for layer in 0..=self.layers as u32 {
            for slot in [GATE, UP, DOWN, ROUTER, HEAD] {
                for expert in (0..self.experts as u32).chain([DENSE]) {
                    let id = MatrixId { layer, slot, expert };
                    if let Some((rows, cols)) = self.matrix(id) {
                        out.push(MatrixShape::tiled(id, rows, cols, log_cells));
                    }
                }
            }
        }
        out
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let v = [self.d, self.h, self.layers, self.experts, self.k, self.shared as usize, self.outputs];
        v.iter().flat_map(|v| (*v as u64).to_le_bytes()).collect()
    }
}

/// Where the network takes `x W^T` from: `x` is rows of activations, the result as many rows of exact
/// integers in units of `2^-(PLACES + WEIGHT_PLACES)`.
pub trait Products {
    fn product(&mut self, id: MatrixId, x: &[i16]) -> Result<Vec<i64>, String>;
}

/// SiLU and sigmoid over activations. The verifier of the 24-layer receipt computes the same tables, in integers.
pub struct Tables {
    silu: Vec<i16>,
    sigmoid: Vec<i16>,
}

impl Default for Tables {
    fn default() -> Self {
        const P: i64 = 2_013_265_921;
        let t = PublicLuts::new();
        let signed = |v: &u32| (if i64::from(*v) > P / 2 { i64::from(*v) - P } else { i64::from(*v) }) as i16;
        Tables { silu: t.silu_y_bb.iter().map(signed).collect(), sigmoid: t.sig_y_bb.iter().map(signed).collect() }
    }
}

impl Tables {
    /// The tables run over `[-64, 64)`; beyond it, SiLU is the identity or zero to within a rounding.
    fn silu(&self, v: i16) -> i16 {
        let half = self.silu.len() as i32 / 2;
        match i32::from(v) + half {
            i if i < 0 => 0,
            i => self.silu.get(i as usize).copied().unwrap_or(v),
        }
    }

    fn sigmoid(&self, v: i16) -> i64 {
        let last = self.sigmoid.len() as i32 - 1;
        self.sigmoid[(i32::from(v) + (last + 1) / 2).clamp(0, last) as usize].into()
    }

    pub fn bytes(&self) -> impl Iterator<Item = u8> + '_ {
        self.silu.iter().chain(&self.sigmoid).flat_map(|v| v.to_le_bytes())
    }
}

/// `n / d` to the nearest integer, ties to even.
pub fn divide(n: i128, d: i128) -> i128 {
    let (q, r) = (n.div_euclid(d), n.rem_euclid(d));
    if 2 * r > d || (2 * r == d && q & 1 == 1) { q + 1 } else { q }
}

fn small(v: i128) -> i16 {
    v.clamp(i16::MIN.into(), i16::MAX.into()) as i16
}

fn shift(v: i64, places: u32) -> i16 {
    small(divide(v.into(), 1 << places))
}

/// A row over the root of its mean square. One is added to the mean, so a row of zeros stays zeros.
pub fn normalize(x: &[i16]) -> Vec<i16> {
    let sum: u64 = x.iter().map(|&v| u64::from(v.unsigned_abs()).pow(2)).sum();
    // The root has eight places more than the activations.
    let root = (((sum / x.len() as u64 + 1) << 16).isqrt()).into();
    x.iter().map(|&v| small(divide(i128::from(v) << (PLACES + 8), root))).collect()
}

/// Requests, one row of `d` activations each, to one row of `outputs` exact integers each.
pub fn forward(shape: &Shape, tables: &Tables, x: &[i16], from: &mut impl Products) -> Result<Vec<i64>, String> {
    let d = shape.d;
    let rows = x.len() / d;
    if rows == 0 || rows * d != x.len() {
        return Err("the requests' rows".into());
    }
    let normal = |x: &[i16]| -> Vec<i16> { x.chunks_exact(d).flat_map(normalize).collect() };
    let mut x = x.to_vec();
    for layer in 0..shape.layers as u32 {
        let z = normal(&x);
        let logits = from.product(MatrixId { layer, slot: ROUTER, expert: DENSE }, &z)?;
        // Who goes to each expert, and how much of its output they take.
        let mut to: Vec<Vec<(usize, i64)>> = vec![Vec::new(); shape.experts];
        for (r, l) in logits.chunks_exact(shape.experts).enumerate() {
            for e in select_top_k(l, shape.k).ok_or("the routes")?.experts {
                to[e as usize].push((r, tables.sigmoid(shift(l[e as usize], WEIGHT_PLACES))));
            }
        }
        let shared = shape.shared.then(|| (DENSE, (0..rows).map(|r| (r, 1 << GATE_PLACES)).collect()));
        let mut sum = vec![0i128; rows * d];
        for (expert, takes) in shared.into_iter().chain((0..).zip(to)).filter(|t: &(u32, Vec<_>)| !t.1.is_empty()) {
            let zs: Vec<i16> = takes.iter().flat_map(|&(r, _)| &z[r * d..(r + 1) * d]).copied().collect();
            let mut of = |slot, x: &[i16]| from.product(MatrixId { layer, slot, expert }, x);
            let (gate, up) = (of(GATE, &zs)?, of(UP, &zs)?);
            let hidden: Vec<i16> = gate.iter().zip(&up).map(|(&g, &u)| {
                let (g, u) = (tables.silu(shift(g, WEIGHT_PLACES)), shift(u, WEIGHT_PLACES));
                shift(i64::from(g) * i64::from(u), PLACES)
            }).collect();
            for (y, &(r, take)) in of(DOWN, &hidden)?.chunks_exact(d).zip(&takes) {
                sum[r * d..(r + 1) * d].iter_mut().zip(y).for_each(|(s, &y)| *s += i128::from(y) * i128::from(take));
            }
        }
        for (x, s) in x.iter_mut().zip(sum) {
            *x = small(i128::from(*x) + divide(s, 1 << (WEIGHT_PLACES + GATE_PLACES)));
        }
    }
    from.product(MatrixId { layer: shape.layers as u32, slot: HEAD, expert: DENSE }, &normal(&x))
}

/// The largest output of each request, the smaller index among equals.
pub fn choices(shape: &Shape, outputs: &[i64]) -> Vec<usize> {
    let best = |row: &[i64]| (0..row.len()).max_by_key(|&i| (row[i], std::cmp::Reverse(i))).expect("an output");
    outputs.chunks_exact(shape.outputs).map(best).collect()
}
