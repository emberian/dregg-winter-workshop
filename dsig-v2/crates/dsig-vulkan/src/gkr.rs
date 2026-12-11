//! The first instance-variable round of a `chi` sum-check on the GPU: the `k = 0` round of the
//! binary-field Keccak GKR's main sum-check as its layer protocol was before the RMFE packing
//! (dsig-keccak-gkr, 2026-12-11), over the full bitsliced layer table: `chi_inputs` (theta, rho,
//! pi and the two `chi` neighbour shifts) on every 64-instance block, the even/odd pair masks,
//! and the `GF(2^320)` accumulation `XOR_g eq_blk[g] * XOR_j eq_x[j] * L(mask)` with
//! `eq_x[j] = eq_lo[j mod 32] * eq_hi[j / 32]` so that the inner sum is XOR-only. The prover no
//! longer runs this round; [`crate::cpu::gkr_chi_round`] is its reference.

use dsig_binfield::poly::eq_table;
use dsig_binfield::{BinExt, GF2_64};

use crate::cpu::{RoundSums, STATE_BITS, check_round_shape};
use crate::keccak::GpuTrace;
use crate::{Device, Error, Kernel, Step, words_as_bytes};

#[inline(always)]
fn push_ext(out: &mut Vec<u64>, e: BinExt) {
    out.extend_from_slice(&e.0.map(|c| c.0));
}

#[inline]
fn ext_at_bytes(bytes: &[u8], k: usize) -> BinExt {
    let base = 40 * k;
    BinExt(core::array::from_fn(|c| {
        let off = base + 8 * c;
        GF2_64(u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap()))
    }))
}

impl Device {
    /// The `k = 0` main-sumcheck round over layer `layer` of a resident trace at `(rx, rb)`.
    pub fn gkr_chi_round(&self, trace: &GpuTrace, layer: usize, rx: &[BinExt], rb: &[BinExt]) -> Result<RoundSums, Error> {
        let layers = trace.rounds + 1;
        let blocks = check_round_shape(trace.blocks * layers * STATE_BITS, trace.count, layers, layer, rx, rb)?;
        let eq_lo = eq_table(&rx[..5]);
        let eq_hi = eq_table(&rx[5..]);
        let eq_sub = eq_table(&rb[1..6]);
        let eq_blk = eq_table(&rb[6..]);
        let mut params = Vec::with_capacity(5 * (1024 + 64 + blocks));
        for &lo in &eq_lo {
            for &s in &eq_sub {
                push_ext(&mut params, lo * s);
            }
        }
        for &h in &eq_hi {
            push_ext(&mut params, h);
        }
        for &w in &eq_blk {
            push_ext(&mut params, w);
        }
        let pbytes = words_as_bytes(&params);
        let pbuf = self.buffer(pbytes.len() as u64)?;
        let out = self.buffer(120)?;
        let groups = crate::to_u32(blocks.min(1024), "workgroups")?;
        let push = [crate::to_u32(blocks, "blocks")?, layers as u32, layer as u32, 0];
        let steps = [
            Step::Upload(&pbuf, pbytes),
            Step::Zero(&out, 120),
            Step::TimerStart,
            Step::Dispatch(Kernel::GkrChiRound, vec![&trace.buffer, &pbuf, &out], push, groups),
            Step::TimerStop,
            Step::Download(&out, 0, 120),
        ];
        self.run_with(&steps, |slices| {
            let b = slices[0];
            RoundSums {
                c0: ext_at_bytes(b, 0),
                c1: ext_at_bytes(b, 1),
                c2: ext_at_bytes(b, 2),
            }
        })
    }
}
