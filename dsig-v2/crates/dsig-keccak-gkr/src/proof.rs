//! Compact fixed-shape binary-field GKR proof object (`78.8 KiB` for 24-round `Keccak-f[1600]`
//! at `B = 262,144` instances).

use dsig_binfield::{BIN_EXT_BYTES, BinExt};

use crate::layout::{ROW_VARS, Variant};

const MAX_LOG_INSTANCES: u8 = 40;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LayerProof {
    pub main: Vec<BinExt>,
    pub finals: [BinExt; 3],
    pub wiring: Vec<BinExt>,
    pub below: Vec<BinExt>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GkrProof {
    pub(crate) variant: Variant,
    pub(crate) log_instances: u8,
    pub(crate) top: Vec<BinExt>,
    pub(crate) layers: Vec<LayerProof>,
}

pub(crate) fn top_len(variant: Variant) -> usize {
    if variant.mixed() { 2 } else { 1 }
}

pub(crate) fn layer_shape(variant: Variant, log_instances: usize, layer: usize) -> (usize, usize, usize, usize) {
    let n = ROW_VARS + variant.log_halves(log_instances);
    let below = if layer == 1 && variant.mixed() { 2 } else { 1 };
    (2 * n, 3, 2 * ROW_VARS, below)
}

impl GkrProof {
    pub fn variant(&self) -> Variant {
        self.variant
    }

    pub fn num_instances(&self) -> usize {
        1 << self.log_instances
    }

    fn elements(&self) -> impl Iterator<Item = &BinExt> {
        self.top.iter().chain(
            self.layers
                .iter()
                .flat_map(|l| l.main.iter().chain(&l.finals).chain(&l.wiring).chain(&l.below)),
        )
    }

    pub fn proof_size_bytes(&self) -> usize {
        2 + BIN_EXT_BYTES * self.elements().count()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.proof_size_bytes());
        out.push(self.variant.tag());
        out.push(self.log_instances);
        for e in self.elements() {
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
        let rounds = variant.gkr_rounds();
        let total = top_len(variant)
            + (1..=rounds)
                .map(|l| {
                    let (a, b, c, d) = layer_shape(variant, log, l);
                    a + b + c + d
                })
                .sum::<usize>();
        if rest.len() != total.checked_mul(BIN_EXT_BYTES)? {
            return None;
        }
        let mut take = |count: usize| -> Option<Vec<BinExt>> {
            let (head, tail) = rest.split_at(count * BIN_EXT_BYTES);
            rest = tail;
            Some(
                head.chunks_exact(BIN_EXT_BYTES)
                    .map(|c| BinExt::from_bytes(c.try_into().unwrap()))
                    .collect(),
            )
        };
        let top = take(top_len(variant))?;
        let mut layers = Vec::with_capacity(rounds);
        for l in (1..=rounds).rev() {
            let (main, _, wiring, below) = layer_shape(variant, log, l);
            let main_v = take(main)?;
            let fin_v = take(3)?;
            let finals = [fin_v[0], fin_v[1], fin_v[2]];
            let wiring_v = take(wiring)?;
            let below_v = take(below)?;
            layers.push(LayerProof { main: main_v, finals, wiring: wiring_v, below: below_v });
        }
        Some(Self { variant, log_instances, top, layers })
    }
}
