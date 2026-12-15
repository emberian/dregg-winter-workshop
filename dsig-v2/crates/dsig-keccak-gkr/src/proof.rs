//! The fixed-shape GKR proof object: the top values, one [`LayerProof`] per round from the top,
//! the input reduction's rounds and the boundary values below it.

use dsig_binfield::wire::{COUNT_BYTES, Reader, Writer};
use dsig_binfield::{BIN_EXT_BYTES, BinExt};

use crate::layer::{LayerProof, Shape, layer_shape};
use crate::layout::{ROW_VARS, Variant};

/// Reserved wire and transcript tag for direct-bit checkpointed proofs.
pub const COMPACT_TAG: u8 = 4;
/// Four six-round segments with direct-bit layers.
pub const QUARTER_TAG: u8 = 5;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mode {
    Packed,
    Compact,
    Quarter,
}

impl Mode {
    pub(crate) fn tag(self, variant: Variant) -> u8 {
        match self {
            Self::Packed => variant.tag(),
            Self::Compact => COMPACT_TAG,
            Self::Quarter => QUARTER_TAG,
        }
    }

    pub(crate) fn segment_vars(self, variant: Variant) -> usize {
        if self == Self::Quarter { 2 } else { variant.mixed() as usize }
    }

    pub(crate) fn rounds(self, variant: Variant) -> usize {
        if self == Self::Quarter { 6 } else { variant.gkr_rounds() }
    }

    pub(crate) fn shape(self, log: usize, variant: Variant) -> Shape {
        if self == Self::Packed {
            Shape::new(log, variant.mixed())
        } else {
            debug_assert!(variant.mixed());
            Shape { pack_vars: 0, y_vars: log + self.segment_vars(variant), skip: 0 }
        }
    }
}

const MAX_LOG_INSTANCES: u8 = 40;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GkrProof {
    pub(crate) variant: Variant,
    pub(crate) mode: Mode,
    pub(crate) log_instances: u8,
    pub(crate) top: Vec<BinExt>,
    pub(crate) layers: Vec<LayerProof>,
    /// The input reduction's rounds, two coefficients each.
    pub(crate) bottom: Vec<BinExt>,
    /// The boundary tables below the last layer at the reduction's point: `Input`, then
    /// `Midpoint` when checkpointed.
    pub(crate) below: Vec<BinExt>,
}

/// Rounds of the input reduction: the positions, then the places of a pack.
pub(crate) fn bottom_rounds(shape: Shape) -> usize {
    ROW_VARS + shape.pack_vars
}

pub fn gkr_element_count(variant: Variant, log_instances: usize) -> usize {
    elements(variant, log_instances, Mode::Packed)
}

/// Number of messages for the direct-bit checkpointed shape.
pub fn compact_gkr_element_count(variant: Variant, log_instances: usize) -> usize {
    assert!(variant.mixed(), "compact GKR requires a checkpointed variant");
    elements(variant, log_instances, Mode::Compact)
}

/// Number of messages for the four-segment direct-bit protocol.
pub fn quarter_gkr_element_count(variant: Variant, log_instances: usize) -> usize {
    assert!(variant.mixed(), "quarter GKR requires a checkpointed variant");
    elements(variant, log_instances, Mode::Quarter)
}

fn elements(variant: Variant, log_instances: usize, mode: Mode) -> usize {
    let shape = mode.shape(log_instances, variant);
    let (a, b, c, d) = layer_shape(shape);
    (2 << mode.segment_vars(variant)) + mode.rounds(variant) * (a + b + c + d) + 2 * bottom_rounds(shape)
}

impl GkrProof {
    pub fn variant(&self) -> Variant {
        self.variant
    }

    /// Number of layers for this wire profile, including the six-round case.
    pub fn rounds(&self) -> usize {
        self.mode.rounds(self.variant)
    }

    /// One input and one output claim per segment.
    pub fn boundary_count(&self) -> usize {
        2 << self.mode.segment_vars(self.variant)
    }

    pub fn log_instances(&self) -> u8 {
        self.log_instances
    }

    pub fn num_instances(&self) -> usize {
        1 << self.log_instances
    }

    pub fn element_count(&self) -> usize {
        self.all().count()
    }

    pub fn has_valid_shape(&self) -> bool {
        if self.log_instances > MAX_LOG_INSTANCES || (self.mode != Mode::Packed && !self.variant.mixed()) {
            return false;
        }
        let log = self.log_instances as usize;
        let shape = self.mode.shape(log, self.variant);
        let (a, b, c, _) = layer_shape(shape);
        self.top.len() == self.boundary_count() / 2
            && self.layers.len() == self.rounds()
            && self.layers.iter().all(|lp| (lp.product.len(), lp.packs.len(), lp.positions.len()) == (a, b, c))
            && self.bottom.len() == 2 * bottom_rounds(shape)
            && self.below.len() == self.boundary_count() / 2
    }

    /// The output values in increasing segment order (last is the final output).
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
        2 * COUNT_BYTES + BIN_EXT_BYTES * elements(variant, instances.trailing_zeros() as usize, Mode::Packed)
    }

    fn all(&self) -> impl Iterator<Item = &BinExt> {
        self.top
            .iter()
            .chain(self.layers.iter().flat_map(|l| l.product.iter().chain(&l.packs).chain(&l.positions).chain(&l.values)))
            .chain(&self.bottom)
            .chain(&self.below)
    }

    pub fn proof_size_bytes(&self) -> usize {
        2 * COUNT_BYTES + BIN_EXT_BYTES * self.all().count()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::with_capacity(self.proof_size_bytes());
        w.flag(self.mode.tag(self.variant));
        w.flag(self.log_instances);
        self.all().for_each(|&e| w.ext(e));
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let tag = r.flag()?;
        let (variant, mode) = match tag {
            COMPACT_TAG => (Variant::Keccak24Checkpointed, Mode::Compact),
            QUARTER_TAG => (Variant::Keccak24Checkpointed, Mode::Quarter),
            _ => (Variant::from_tag(tag)?, Mode::Packed),
        };
        let log_instances = r.flag()?;
        if log_instances > MAX_LOG_INSTANCES {
            return None;
        }
        let log = log_instances as usize;
        if r.remaining() != elements(variant, log, mode).checked_mul(BIN_EXT_BYTES)? {
            return None;
        }
        let mut take = |count: usize| r.exts(count).expect("length checked above");
        let shape = mode.shape(log, variant);
        let (a, b, c, _) = layer_shape(shape);
        let top = take(1 << mode.segment_vars(variant));
        let layers = (0..mode.rounds(variant))
            .map(|_| {
                let product = take(a);
                let packs = take(b);
                let positions = take(c);
                let v = take(3);
                LayerProof { product, packs, positions, values: [v[0], v[1], v[2]] }
            })
            .collect();
        let bottom = take(2 * bottom_rounds(shape));
        let below = take(1 << mode.segment_vars(variant));
        Some(Self { variant, mode, log_instances, top, layers, bottom, below })
    }
}
