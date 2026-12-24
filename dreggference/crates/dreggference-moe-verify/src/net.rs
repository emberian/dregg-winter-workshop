// SPDX-License-Identifier: AGPL-3.0-or-later
//! The network: `layers` blocks and a head. A block normalizes its input, routes each request to its top
//! `k` experts by the router's logits (ties to the smaller index), adds the gated output of those experts
//! and of the block's shared expert, if it has one, to the input. In a hybrid network a block first does the
//! same with the output of its recurrent memory ([`crate::memory`]); its requests are then the tokens of one
//! sequence, in order, and in the others they have nothing to do with each other.
//!
//! Activations are 16-bit integers in units of `2^-8`, products are exact, and every rounding is to the
//! nearest integer with ties to even, then clamped to 16 bits.

use crate::memory::{Head, Token, MAX_WIDTH};
use dreggference_qwen_verify::luts::PublicLuts;
use dsig_projection::mxfp4::BIAS;
use dsig_projection::mxfp4_dot::Rebased;
use dsig_projection::release::{select_top_k, MatrixId, MatrixShape, DENSE};

/// Binary places of an activation.
pub const PLACES: u32 = 8;
/// Binary places of a weight: `MXFP4`'s unit is `2^(BIAS - 128)`.
pub const WEIGHT_PLACES: u32 = 128 - BIAS as u32;
/// Binary places of the sigmoid's table.
pub(crate) const GATE_PLACES: u32 = 10;

/// The matrices of a layer, and of the head (which is in layer `layers`).
pub const GATE: u32 = 0;
pub const UP: u32 = 1;
pub const DOWN: u32 = 2;
pub const ROUTER: u32 = 3;
pub const HEAD: u32 = 4;
/// What a memory takes from a token: the heads' queries, then their keys, their values, their rates and their decays.
pub const MIX: u32 = 5;
/// The heads' outputs to the residual stream.
pub const MERGE: u32 = 6;

/// The recurrent memory of a block: its heads and the width of each.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Memory {
    pub heads: usize,
    pub width: usize,
}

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
    pub memory: Option<Memory>,
}

impl Shape {
    pub fn check(&self) -> Result<(), String> {
        let width = |n: usize| n != 0 && n % 32 == 0 && n <= 1 << 15;
        let ok = width(self.d) && width(self.h) && (1..=1 << 10).contains(&self.layers) && (1..=1 << 12).contains(&self.experts)
            && (1..=self.experts).contains(&self.k) && (1..=1 << 20).contains(&self.outputs)
            && self.memory.is_none_or(|m| (1..=MAX_WIDTH).contains(&m.width) && m.heads <= 1 << 15 && width(m.heads * m.width));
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
            MIX if layer && id.expert == DENSE => self.memory.map(|m| (m.heads * (3 * m.width + 2), self.d)),
            MERGE if layer && id.expert == DENSE => self.memory.map(|m| (self.d, m.heads * m.width)),
            HEAD if id.layer as usize == self.layers && id.expert == DENSE => Some((self.outputs, self.d)),
            _ => None,
        }
    }

    /// Every matrix, in the order of the names, in tiles of at most `2^log_cells` cells.
    pub fn matrices(&self, log_cells: usize) -> Vec<MatrixShape> {
        let mut out = Vec::new();
        for layer in 0..=self.layers as u32 {
            for slot in [GATE, UP, DOWN, ROUTER, HEAD, MIX, MERGE] {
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
        let m = self.memory.unwrap_or(Memory { heads: 0, width: 0 });
        let v = [self.d, self.h, self.layers, self.experts, self.k, self.shared as usize, self.outputs, m.heads, m.width];
        v.iter().flat_map(|v| (*v as u64).to_le_bytes()).collect()
    }
}

/// Where the network takes `x W^T` from: `x` is rows of activations, the result as many rows of exact
/// integers in units of `2^-(PLACES + WEIGHT_PLACES)`.
pub trait Products {
    fn product(&mut self, id: MatrixId, x: &[i16]) -> Result<Vec<i64>, String>;
}

/// Rows of `MXFP4` blocks for one matrix of the network.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockRows {
    pub id: MatrixId,
    pub raw: Vec<u8>,
}

/// `x W^T` in BF16 for rows of blocks, each value rounded once from the exact sum (Lean `Mxfp4Dot.rounded`): the
/// matrix products of a network that runs in `MXFP4`. What such a network does between them is not here.
pub fn block_products(shape: &Shape, calls: &[BlockRows], from: &mut impl Products) -> Result<Vec<Vec<u16>>, String> {
    let one = |c: &BlockRows| {
        let (rows, cols) = shape.matrix(c.id).ok_or("no such matrix")?;
        let x = Rebased::new(cols, &c.raw).map_err(|e| e.to_string())?;
        if x.parts() == 0 {
            return Err("no rows".to_string());
        }
        x.round(&from.product(c.id, &x.x)?, rows).map_err(|e| e.to_string())
    };
    calls.iter().map(one).collect()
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

pub(crate) fn small(v: i128) -> i16 {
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

/// What the memory of a block gives for normalized tokens, before it is brought to the residual stream's units.
fn recall(m: Memory, layer: u32, tables: &Tables, z: &[i16], from: &mut impl Products) -> Result<Vec<i64>, String> {
    let (all, w) = (m.heads * m.width, m.width);
    let mixed: Vec<i16> = from.product(MatrixId { layer, slot: MIX, expert: DENSE }, z)?.iter().map(|&v| shift(v, WEIGHT_PLACES)).collect();
    let mut heads: Vec<Head> = (0..m.heads).map(|_| Head::new(w)).collect();
    let mut out = Vec::with_capacity(mixed.len());
    for token in mixed.chunks_exact(3 * all + 2 * m.heads) {
        let (vectors, gates) = token.split_at(3 * all);
        for (h, head) in heads.iter_mut().enumerate() {
            let of = |part: usize| &vectors[part * all + h * w..][..w];
            let (query, key) = (normalize(of(0)), normalize(of(1)));
            let gate = |i: usize| tables.sigmoid(gates[i * m.heads + h]);
            out.extend(head.step(&Token { query: &query, key: &key, value: of(2), rate: gate(0), decay: gate(1) }));
        }
    }
    from.product(MatrixId { layer, slot: MERGE, expert: DENSE }, &out)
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
        if let Some(m) = shape.memory {
            let y = recall(m, layer, tables, &normal(&x), from)?;
            x.iter_mut().zip(y).for_each(|(x, y)| *x = small(i128::from(*x) + divide(y.into(), 1 << WEIGHT_PLACES)));
        }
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
