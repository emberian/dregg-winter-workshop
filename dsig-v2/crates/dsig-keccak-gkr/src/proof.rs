//! The fixed-shape GKR proof object: the top values, one [`LayerProof`] per round from the top,
//! the input reduction's rounds and the boundary values below it.

use dsig_binfield::{BIN_EXT_BYTES, BinExt};

use crate::layer::{LayerProof, Shape, layer_shape};
use crate::layout::{ROW_VARS, Variant};

const MAX_LOG_INSTANCES: u8 = 40;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GkrProof {
    pub(crate) variant: Variant,
    pub(crate) log_instances: u8,
    pub(crate) top: Vec<BinExt>,
    pub(crate) layers: Vec<LayerProof>,
    /// The input reduction's rounds, two coefficients each.
    pub(crate) bottom: Vec<BinExt>,
    /// The boundary tables below the last layer at the reduction's point: `Input`, then
    /// `Midpoint` when checkpointed.
    pub(crate) below: Vec<BinExt>,
}

/// Values of the top claim and of the claim below: two when checkpointed.
pub(crate) fn boundary_len(variant: Variant) -> usize {
    if variant.mixed() { 2 } else { 1 }
}

/// Rounds of the input reduction: the positions, then the places of a pack.
pub(crate) fn bottom_rounds(shape: Shape) -> usize {
    ROW_VARS + shape.pack_vars
}

fn elements(variant: Variant, log_instances: usize) -> usize {
    let shape = Shape::new(log_instances, variant.mixed());
    let (a, b, c, d) = layer_shape(shape);
    2 * boundary_len(variant) + variant.gkr_rounds() * (a + b + c + d) + 2 * bottom_rounds(shape)
}

impl GkrProof {
    pub fn variant(&self) -> Variant {
        self.variant
    }

    pub fn num_instances(&self) -> usize {
        1 << self.log_instances
    }

    /// The top values: the `Output` claim's, then the `Midpoint`'s when checkpointed.
    pub fn top(&self) -> &[BinExt] {
        &self.top
    }

    /// One [`LayerProof`] per round, from the top.
    pub fn layers(&self) -> &[LayerProof] {
        &self.layers
    }

    /// The input reduction's rounds, `(c0, c2)` each.
    pub fn bottom(&self) -> &[BinExt] {
        &self.bottom
    }

    /// The boundary values below the last layer: `Input`, then `Midpoint` when checkpointed.
    pub fn below(&self) -> &[BinExt] {
        &self.below
    }

    /// Bytes of the proof of `instances` (a power of two) permutations of `variant`.
    pub fn encoded_len(variant: Variant, instances: usize) -> usize {
        2 + BIN_EXT_BYTES * elements(variant, instances.trailing_zeros() as usize)
    }

    fn all(&self) -> impl Iterator<Item = &BinExt> {
        self.top
            .iter()
            .chain(self.layers.iter().flat_map(|l| l.product.iter().chain(&l.packs).chain(&l.positions).chain(&l.values)))
            .chain(&self.bottom)
            .chain(&self.below)
    }

    pub fn proof_size_bytes(&self) -> usize {
        2 + BIN_EXT_BYTES * self.all().count()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.proof_size_bytes());
        out.push(self.variant.tag());
        out.push(self.log_instances);
        for e in self.all() {
            out.extend_from_slice(&e.to_bytes());
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let (&tag, rest) = bytes.split_first()?;
        let (&log_instances, mut rest) = rest.split_first()?;
        let variant = Variant::from_tag(tag)?;
        if log_instances > MAX_LOG_INSTANCES {
            return None;
        }
        let log = log_instances as usize;
        if rest.len() != elements(variant, log).checked_mul(BIN_EXT_BYTES)? {
            return None;
        }
        let mut take = |count: usize| -> Vec<BinExt> {
            let (head, tail) = rest.split_at(count * BIN_EXT_BYTES);
            rest = tail;
            head.chunks_exact(BIN_EXT_BYTES).map(|c| BinExt::from_bytes(c.try_into().unwrap())).collect()
        };
        let shape = Shape::new(log, variant.mixed());
        let (a, b, c, _) = layer_shape(shape);
        let top = take(boundary_len(variant));
        let layers = (0..variant.gkr_rounds())
            .map(|_| {
                let product = take(a);
                let packs = take(b);
                let positions = take(c);
                let v = take(3);
                LayerProof { product, packs, positions, values: [v[0], v[1], v[2]] }
            })
            .collect();
        let bottom = take(2 * bottom_rounds(shape));
        let below = take(boundary_len(variant));
        Some(Self { variant, log_instances, top, layers, bottom, below })
    }
}
