// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a receipt holds and what accepts it.
//!
//! A receipt is every product the network asked for, in order, and proofs that they are the products of
//! the release's weights. The verifier runs [`forward`] on the requests with the claimed products. Then it
//! checks the claims, in one of two ways:
//!
//! * [`Root::Groups`]: it holds a 50-byte root over WHIR commitments and no weights. Each group of matrices
//!   that was used is opened once, whatever the number of requests.
//! * [`Root::Tiles`]: it holds a root over the weights' tiles and can read them. It passes once over each
//!   matrix that was used.
//!
//! A receipt can also be for the matrix products alone of a network that runs in `MXFP4`: activations in blocks,
//! outputs in BF16 ([`Run::of_blocks`], [`verify_blocks`]).
//!
//! A sumcheck speaks of residues. They are the integers when both sides are below `p / 2`: products are
//! bounded as they are decoded, and [`exact`] bounds the true ones by the magnitude the release names.

use dreggference_qwen_verify::claim::Word;
use dsig_field::keccak::{digest50_framed, Digest};
use dsig_field::merkle::{root_from_opening, MerkleTree};
use dsig_projection::folded::{FoldedCheckpoint, FoldedProof};
use dsig_projection::mxfp4::{Mxfp4, Mxfp4Tile};
use dsig_projection::release::{
    prove_segment, verify_segment, BlockSource, Manifest, ManifestRoot, MatrixId, MatrixShape, Projection, SegmentProof, TileAuth, DENSE,
};
use dsig_projection::{fp_from_i64, Fp, Transcript, WeightFormat};

use crate::net::{block_products, forward, BlockRows, Products, Shape, Tables};

/// Claimed products are strictly below `P61 / 2` in magnitude, and so are true ones (`Dreggference.Moe.Mxfp4.maxAbs`).
pub const MAX_ABS: u64 = dsig_projection::P61 / 2;
/// Maximum elements in one zero-width (0-byte payload) packed product.
const MAX_ZERO_PRODUCT_ELEMS: usize = 1 << 20;
/// Maximum cumulative zero-width elements across all products in one decoded receipt.
const MAX_ZERO_RECEIPT_ELEMS: usize = 1 << 22;
/// Requests in one window.
pub const MAX_WINDOW: usize = 1 << 12;
const DOMAIN: &[u8] = b"dreggference/moe-receipt/v1";

/// Which matrices share a commitment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Grouping {
    /// The whole network: for one that fits a table.
    Whole = 0,
    /// Each expert, each layer's router with its shared expert, and the head.
    Experts = 1,
}

impl Grouping {
    fn groups(self, s: &Shape) -> usize {
        match self {
            Grouping::Whole => 1,
            Grouping::Experts => s.layers * (s.experts + 1) + 1,
        }
    }

    fn of(self, s: &Shape, id: MatrixId) -> usize {
        match self {
            Grouping::Whole => 0,
            Grouping::Experts => id.layer as usize * (s.experts + 1) + if id.expert == DENSE { 0 } else { 1 + id.expert as usize },
        }
    }
}

/// What a verifier holds of the weights.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Root {
    Groups(Grouping, Digest),
    Tiles(ManifestRoot),
}

/// A network's shape and weights.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Release {
    pub shape: Shape,
    pub root: Root,
}

impl Release {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = self.shape.to_bytes();
        match &self.root {
            Root::Groups(g, r) => {
                b.extend([0, *g as u8]);
                b.extend(r);
            }
            Root::Tiles(r) => {
                b.push(1);
                b.extend(r.tiles.to_le_bytes());
                b.extend(r.root);
            }
        }
        b
    }
}

/// The commitments to a release's groups, kept by the prover.
pub struct Groups {
    grouping: Grouping,
    of: Vec<FoldedCheckpoint>,
    tree: MerkleTree,
}

fn leaf(pin: &[u8; 32]) -> Digest {
    digest50_framed(b"dreggference/moe-group/v1", &[pin])
}

fn nothing() -> Digest {
    digest50_framed(b"dreggference/moe-no-group/v1", &[])
}

fn height(leaves: usize) -> usize {
    leaves.next_power_of_two().trailing_zeros() as usize
}

impl Groups {
    pub fn build<S: BlockSource<Format = Mxfp4>>(shape: &Shape, grouping: Grouping, source: &S, log_cells: usize) -> Result<Self, String> {
        shape.check()?;
        let mut rosters: Vec<Vec<MatrixShape>> = vec![Vec::new(); grouping.groups(shape)];
        for m in shape.matrices(log_cells) {
            rosters[grouping.of(shape, m.id)].push(m);
        }
        let build = |r: &Vec<MatrixShape>| {
            // A block without a shared expert has only its router in the dense group.
            FoldedCheckpoint::build(source, r).map_err(|e| e.to_string())
        };
        let of = rosters.iter().map(build).collect::<Result<Vec<_>, _>>()?;
        let mut leaves: Vec<Digest> = of.iter().map(|c| leaf(&c.digest())).collect();
        leaves.resize(leaves.len().next_power_of_two(), nothing());
        Ok(Groups { grouping, of, tree: MerkleTree::new(leaves) })
    }

    pub fn root(&self) -> Root {
        Root::Groups(self.grouping, self.tree.root())
    }
}

/// One product of the run: rows of activations and rows of exact integers.
struct Step {
    id: MatrixId,
    x: Vec<i16>,
    y: Vec<i64>,
}

/// The network's products from the weights, kept as they are made.
struct Compute<'a, S> {
    shape: &'a Shape,
    source: &'a S,
    log_cells: usize,
    steps: Vec<Step>,
}

/// `x W^T`, one tile of `W` at a time.
pub fn multiply<S: BlockSource<Format = Mxfp4>>(source: &S, m: &MatrixShape, x: &[i16]) -> Result<Vec<i64>, String> {
    let rows = x.len() / m.cols;
    let mut y = vec![0; rows * m.rows];
    for i in 0..m.tiles() {
        let (start, n) = m.tile(i);
        let raw = source.read_rows(m, start, n).map_err(|e| e.to_string())?;
        let tile: Mxfp4Tile = Mxfp4::decode(n, m.cols, &raw).map_err(|e| e.to_string())?;
        for (t, part) in tile.product(x).chunks_exact(n).enumerate() {
            y[t * m.rows + start..][..n].copy_from_slice(part);
        }
    }
    Ok(y)
}

impl<S: BlockSource<Format = Mxfp4>> Products for Compute<'_, S> {
    fn product(&mut self, id: MatrixId, x: &[i16]) -> Result<Vec<i64>, String> {
        let (rows, cols) = self.shape.matrix(id).ok_or("no such matrix")?;
        let y = multiply(self.source, &MatrixShape::tiled(id, rows, cols, self.log_cells), x)?;
        self.steps.push(Step { id, x: x.to_vec(), y: y.clone() });
        Ok(y)
    }
}

/// The network's products as a receipt claims them.
struct Claimed<'a> {
    shape: &'a Shape,
    from: std::slice::Iter<'a, Vec<i64>>,
    steps: Vec<Step>,
}

impl Products for Claimed<'_> {
    fn product(&mut self, id: MatrixId, x: &[i16]) -> Result<Vec<i64>, String> {
        let (rows, cols) = self.shape.matrix(id).ok_or("no such matrix")?;
        let y = self.from.next().ok_or("the receipt has too few products")?;
        if y.len() != x.len() / cols * rows || y.iter().any(|v| v.unsigned_abs() >= MAX_ABS) {
            return Err("a product's shape or size".into());
        }
        self.steps.push(Step { id, x: x.to_vec(), y: y.clone() });
        Ok(y.clone())
    }
}

/// The products of weights below `magnitude` with `x` are strictly below `MAX_ABS` (`P61 / 2`).
fn exact(x: &[i16], cols: usize, magnitude: u64) -> bool {
    let x: u128 = x.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0).into();
    x * cols as u128 * u128::from(magnitude) < u128::from(MAX_ABS)
}

/// A used group's opening.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opened {
    /// One for each group that was used, by number.
    pub groups: Vec<FoldedProof>,
    pub siblings: Vec<Digest>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Proof {
    Opened(Opened),
    Audited(Vec<SegmentProof>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Receipt {
    /// Every product of the run, in the order [`forward`] asks for them.
    pub products: Vec<Vec<i64>>,
    pub proof: Proof,
}

/// A run's rows in the field.
struct Rows(Vec<(MatrixId, usize, Vec<Fp>, Vec<Fp>)>);

impl Rows {
    fn new(shape: &Shape, steps: &[Step]) -> Self {
        let of = |s: &Step| {
            let cols = shape.matrix(s.id).expect("a matrix of the network").1;
            let x = s.x.iter().map(|&v| fp_from_i64(v.into())).collect();
            (s.id, s.x.len() / cols, x, s.y.iter().map(|&v| fp_from_i64(v)).collect())
        };
        Rows(steps.iter().map(of).collect())
    }

    fn projection(&self, i: usize) -> Projection<'_> {
        let (id, t_tok, x, y) = &self.0[i];
        Projection { id: *id, t_tok: *t_tok, x, y }
    }

    /// The groups the run used, by number, each with its projections in the order of the run.
    fn by_group(&self, shape: &Shape, g: Grouping) -> std::collections::BTreeMap<usize, Vec<Projection<'_>>> {
        let mut out = std::collections::BTreeMap::<_, Vec<_>>::new();
        for i in 0..self.0.len() {
            out.entry(g.of(shape, self.0[i].0)).or_default().push(self.projection(i));
        }
        out
    }
}

/// `context` is whatever the receipt is to be good for and nothing else. Everything a proof below depends on
/// but its own rows is absorbed here; each proof absorbs its rows.
fn transcript(release: &Release, tables: &Tables, context: &Word, asked: &Asked<'_>) -> Transcript {
    let mut tr = Transcript::new(DOMAIN);
    tr.absorb_bytes(b"release", &release.to_bytes());
    tr.absorb_bytes(b"tables", &tables.bytes().collect::<Vec<_>>());
    tr.absorb_bytes(b"context", context);
    match asked {
        Asked::Requests(x) => tr.absorb_bytes(b"requests", &x.iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<_>>()),
        Asked::Blocks(calls) => {
            tr.absorb_u64(b"block-products", calls.len() as u64);
            for c in *calls {
                tr.absorb_bytes(b"matrix", &[c.id.layer, c.id.slot, c.id.expert].map(u32::to_le_bytes).concat());
                tr.absorb_bytes(b"blocks", &c.raw);
            }
        }
    }
    tr
}

/// What a receipt answers.
#[derive(Clone, Copy)]
enum Asked<'a> {
    Requests(&'a [i16]),
    Blocks(&'a [BlockRows]),
}

/// How a prover holds the weights' commitment.
#[derive(Clone, Copy)]
pub enum Prover<'a> {
    Groups(&'a Groups),
    Tiles(&'a Manifest),
}

impl Prover<'_> {
    pub fn root(&self) -> Root {
        match self {
            Prover::Groups(g) => g.root(),
            Prover::Tiles(m) => Root::Tiles(m.root()),
        }
    }
}

/// A run of the network, before its proof.
pub struct Run<O = Vec<i64>> {
    pub outputs: O,
    steps: Vec<Step>,
}

impl Run {
    /// Run the network on `x`, one row of `d` activations a request.
    pub fn new<S: BlockSource<Format = Mxfp4>>(shape: &Shape, tables: &Tables, source: &S, x: &[i16], log_cells: usize) -> Result<Self, String> {
        shape.check()?;
        let mut from = Compute { shape, source, log_cells, steps: Vec::new() };
        let outputs = forward(shape, tables, x, &mut from)?;
        Ok(Run { outputs, steps: from.steps })
    }

    /// The run of `x` with products computed elsewhere, on a GPU say. They are not checked here: a proof of wrong ones is refused.
    pub fn of_products(shape: &Shape, tables: &Tables, x: &[i16], products: &[Vec<i64>]) -> Result<Self, String> {
        shape.check()?;
        let mut from = Claimed { shape, from: products.iter(), steps: Vec::new() };
        let outputs = forward(shape, tables, x, &mut from)?;
        if from.from.next().is_some() {
            return Err("more products than the network asks for".into());
        }
        Ok(Run { outputs, steps: from.steps })
    }

    /// Prove the run of `x`.
    pub fn prove<S: BlockSource<Format = Mxfp4>>(
        self, shape: &Shape, tables: &Tables, prover: Prover<'_>, source: &S, context: &Word, x: &[i16],
    ) -> Result<Receipt, String> {
        self.proved(shape, tables, prover, source, context, Asked::Requests(x))
    }
}

impl Run<Vec<Vec<u16>>> {
    /// The products of rows of blocks with the network's matrices, in BF16.
    pub fn of_blocks<S: BlockSource<Format = Mxfp4>>(shape: &Shape, source: &S, calls: &[BlockRows], log_cells: usize) -> Result<Self, String> {
        shape.check()?;
        let mut from = Compute { shape, source, log_cells, steps: Vec::new() };
        let outputs = block_products(shape, calls, &mut from)?;
        Ok(Run { outputs, steps: from.steps })
    }

    /// Prove the products of `calls`.
    pub fn prove_blocks<S: BlockSource<Format = Mxfp4>>(
        self, shape: &Shape, tables: &Tables, prover: Prover<'_>, source: &S, context: &Word, calls: &[BlockRows],
    ) -> Result<Receipt, String> {
        self.proved(shape, tables, prover, source, context, Asked::Blocks(calls))
    }
}

impl<O> Run<O> {
    /// The matrices it used, by name.
    pub fn used(&self) -> Vec<MatrixId> {
        self.steps.iter().map(|s| s.id).collect()
    }

    fn proved<S: BlockSource<Format = Mxfp4>>(
        self, shape: &Shape, tables: &Tables, prover: Prover<'_>, source: &S, context: &Word, asked: Asked<'_>,
    ) -> Result<Receipt, String> {
        let release = Release { shape: *shape, root: prover.root() };
        let mut tr = transcript(&release, tables, context, &asked);
        let rows = Rows::new(shape, &self.steps);
        let proof = match prover {
            Prover::Groups(g) => {
                let used = rows.by_group(shape, g.grouping);
                let prove = |(i, ps): (&usize, &Vec<Projection<'_>>)| g.of[*i].prove(&mut tr, source, ps).map_err(|e| e.to_string());
                let groups = used.iter().map(prove).collect::<Result<_, _>>()?;
                Proof::Opened(Opened { groups, siblings: g.tree.open(&used.into_keys().collect::<Vec<_>>()) })
            }
            Prover::Tiles(m) => {
                let mut prove = |i| prove_segment(&mut tr, m, source, &rows.projection(i), TileAuth::Bytes).map_err(|e| e.to_string());
                Proof::Audited((0..rows.0.len()).map(&mut prove).collect::<Result<_, _>>()?)
            }
        };
        Ok(Receipt { products: self.steps.into_iter().map(|s| s.y).collect(), proof })
    }
}

/// Check a receipt for the requests `x` and return the network's outputs. `source` is read only under [`Root::Tiles`].
pub fn verify<S: BlockSource<Format = Mxfp4>>(
    release: &Release, tables: &Tables, source: Option<&S>, context: &Word, x: &[i16], receipt: &Receipt,
) -> Result<Vec<i64>, String> {
    let shape = &release.shape;
    shape.check()?;
    if x.len() > MAX_WINDOW * shape.d {
        return Err("too many requests for one receipt".into());
    }
    accept(release, tables, source, context, Asked::Requests(x), receipt, |from| forward(shape, tables, x, from))
}

/// Check a receipt of [`Run::prove_blocks`] for `calls`: the products in BF16.
pub fn verify_blocks<S: BlockSource<Format = Mxfp4>>(
    release: &Release, tables: &Tables, source: Option<&S>, context: &Word, calls: &[BlockRows], receipt: &Receipt,
) -> Result<Vec<Vec<u16>>, String> {
    let shape = &release.shape;
    shape.check()?;
    let rows = |c: &BlockRows| shape.matrix(c.id).map_or(0, |(_, cols)| c.raw.len() / Mxfp4::block_bytes(1, cols));
    if calls.iter().any(|c| rows(c) > MAX_WINDOW) {
        return Err("too many rows for one receipt".into());
    }
    accept(release, tables, source, context, Asked::Blocks(calls), receipt, |from| block_products(shape, calls, from))
}

/// Run `network` on the receipt's products, then check them.
fn accept<S: BlockSource<Format = Mxfp4>, O>(
    release: &Release, tables: &Tables, source: Option<&S>, context: &Word, asked: Asked<'_>, receipt: &Receipt,
    network: impl FnOnce(&mut Claimed<'_>) -> Result<O, String>,
) -> Result<O, String> {
    let shape = &release.shape;
    let mut from = Claimed { shape, from: receipt.products.iter(), steps: Vec::new() };
    let outputs = network(&mut from)?;
    if from.from.next().is_some() {
        return Err("the receipt has products the network did not ask for".into());
    }
    let steps = from.steps;
    let rows = Rows::new(shape, &steps);
    let mut tr = transcript(release, tables, context, &asked);
    let bounded = |i: usize, magnitude: Option<u64>| {
        let cols = shape.matrix(steps[i].id).expect("a matrix of the network").1;
        if magnitude.is_some_and(|m| exact(&steps[i].x, cols, m)) { Ok(()) } else { Err("the weights are too large for exact products") }
    };
    match (&release.root, &receipt.proof) {
        (Root::Groups(grouping, root), Proof::Opened(o)) => {
            let used = rows.by_group(shape, *grouping);
            if used.len() != o.groups.len() {
                return Err("the groups that were used".into());
            }
            let leaves: Vec<_> = used.keys().zip(&o.groups).map(|(i, g)| (*i, leaf(&g.digest()))).collect();
            if root_from_opening(height(grouping.groups(shape)), &leaves, &o.siblings) != Some(*root) {
                return Err("the weights are not the release's".into());
            }
            let group_pos: std::collections::BTreeMap<usize, usize> =
                used.keys().enumerate().map(|(pos, &k)| (k, pos)).collect();
            for i in 0..steps.len() {
                let g = group_pos[&grouping.of(shape, steps[i].id)];
                bounded(i, o.groups[g].magnitude(steps[i].id, shape.matrix(steps[i].id).expect("a matrix of the network")))?;
            }
            for (ps, g) in used.values().zip(&o.groups) {
                g.verify(&mut tr, &g.digest(), ps).map_err(|e| e.to_string())?;
            }
        }
        (Root::Tiles(root), Proof::Audited(ps)) => {
            if ps.len() != steps.len() {
                return Err("a proof for each product".into());
            }
            for (i, p) in ps.iter().enumerate() {
                let of = shape.matrix(steps[i].id);
                if p.entries.iter().any(|e| Some((e.matrix.rows, e.matrix.cols)) != of) {
                    return Err("a matrix of another shape".into());
                }
                verify_segment(&mut tr, root, source, &rows.projection(i), TileAuth::Bytes, p).map_err(|e| e.to_string())?;
                bounded(i, p.entries.iter().map(|e| e.magnitude).max())?;
            }
        }
        _ => return Err("the receipt is for another kind of release".into()),
    }
    Ok(outputs)
}

// ---- the encoding ----

/// Integers in the fewest bits that hold the largest: a count, a width, then `v << 1 ^ v >> 63`, low bits first.
fn pack(v: &[i64], out: &mut Vec<u8>) {
    let z = |v: i64| (v << 1 ^ v >> 63) as u64;
    let width = 64 - v.iter().map(|&v| z(v)).fold(0, |a, b| a | b).leading_zeros();
    out.extend((v.len() as u32).to_le_bytes());
    out.push(width as u8);
    let (mut held, mut bits) = (0u128, 0);
    for &v in v {
        held |= u128::from(z(v)) << bits;
        bits += width;
        while bits >= 8 {
            out.push(held as u8);
            held >>= 8;
            bits -= 8;
        }
    }
    if bits != 0 {
        out.push(held as u8);
    }
}

fn take<'a>(b: &mut &'a [u8], n: usize) -> Result<&'a [u8], String> {
    let (a, rest) = b.split_at_checked(n).ok_or("a short receipt")?;
    *b = rest;
    Ok(a)
}

fn number(b: &mut &[u8]) -> Result<usize, String> {
    Ok(u32::from_le_bytes(take(b, 4)?.try_into().expect("four bytes")) as usize)
}

/// Reads what [`pack`] writes and nothing else.
fn unpack(b: &mut &[u8], zero_budget: &mut usize) -> Result<Vec<i64>, String> {
    let all = *b;
    let (n, width) = (number(b)?, u32::from(take(b, 1)?[0]));
    // An array of zeros has no payload bytes to hold its count to.
    if width > 64 {
        return Err("a packed width".into());
    }
    if width == 0 {
        if n > MAX_ZERO_PRODUCT_ELEMS || n > *zero_budget {
            return Err("a packed width".into());
        }
        *zero_budget -= n;
    }
    let bit_len = n.checked_mul(width as usize).ok_or("a packed width")?;
    let mut raw = take(b, bit_len.div_ceil(8))?.iter();
    let (mut held, mut bits) = (0u128, 0);
    let mask = if width == 64 { u128::from(u64::MAX) } else { (1u128 << width) - 1 };
    let v: Vec<i64> = (0..n)
        .map(|_| {
            while bits < width {
                held |= u128::from(*raw.next().expect("counted")) << bits;
                bits += 8;
            }
            let z = (held & mask) as u64;
            held >>= width;
            bits -= width;
            (z >> 1) as i64 ^ -((z & 1) as i64)
        })
        .collect();
    let mut again = Vec::with_capacity(all.len() - b.len());
    pack(&v, &mut again);
    if again != all[..all.len() - b.len()] { Err("a product not in its shortest form".into()) } else { Ok(v) }
}

impl Receipt {
    /// Bytes of the packed products.
    pub fn product_bytes(&self) -> usize {
        let mut b = Vec::new();
        self.products.iter().for_each(|p| pack(p, &mut b));
        b.len()
    }

    /// The encoding of a receipt for a verifier without the weights.
    pub fn to_bytes(&self) -> Option<Vec<u8>> {
        let Proof::Opened(o) = &self.proof else { return None };
        let mut b = (self.products.len() as u32).to_le_bytes().to_vec();
        self.products.iter().for_each(|p| pack(p, &mut b));
        b.extend((o.siblings.len() as u32).to_le_bytes());
        b.extend(o.siblings.as_flattened());
        b.extend((o.groups.len() as u32).to_le_bytes());
        for g in &o.groups {
            let g = g.to_bytes();
            b.extend((g.len() as u32).to_le_bytes());
            b.extend(g);
        }
        Some(b)
    }

    pub fn from_bytes(mut b: &[u8]) -> Result<Self, String> {
        let b = &mut b;
        let n_products = number(b)?;
        if n_products > b.len() / 5 {
            return Err("a short receipt".into());
        }
        let mut zero_budget = MAX_ZERO_RECEIPT_ELEMS;
        let products = (0..n_products).map(|_| unpack(b, &mut zero_budget)).collect::<Result<_, _>>()?;
        let n_siblings = number(b)?;
        if n_siblings > b.len() / 50 {
            return Err("a short receipt".into());
        }
        let siblings = (0..n_siblings).map(|_| Ok(take(b, 50)?.try_into().expect("fifty bytes"))).collect::<Result<_, String>>()?;
        let n_groups = number(b)?;
        if n_groups > b.len() / 4 {
            return Err("a short receipt".into());
        }
        let group = |b: &mut &[u8]| {
            let n = number(b)?;
            FoldedProof::from_bytes(take(b, n)?).map_err(|e| e.to_string())
        };
        let groups = (0..n_groups).map(|_| group(b)).collect::<Result<_, _>>()?;
        if !b.is_empty() {
            return Err("bytes after the receipt".into());
        }
        Ok(Receipt { products, proof: Proof::Opened(Opened { groups, siblings }) })
    }
}
