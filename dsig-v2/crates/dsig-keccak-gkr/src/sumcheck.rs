//! Bitsliced evaluation of a trace layer at a point of its instance variables.

use dsig_binfield::BinExt;
use dsig_binfield::poly::eq_table;
use dsig_field::par;

use crate::layout::{ROWS, STATE_BITS, Trace};

/// Evaluate `V(u) = A^{(layer_idx)}(u, rb)` for all `u in 0..2048` over bitsliced `blocks[start_blk..end_blk]`, the pad
/// blocks ([`Trace::live_blocks`]) once.
pub(crate) fn fold_instances_bitsliced(
    trace: &Trace,
    layer_idx: usize,
    start_half: usize,
    count: usize,
    rb: &[BinExt],
) -> Vec<BinExt> {
    assert_eq!(count, 1 << rb.len());
    if count < 64 {
        let eqb = eq_table(rb);
        let blk = trace.state(start_half / 64, layer_idx);
        let base_sh = start_half % 64;
        let mut out = vec![BinExt::ZERO; ROWS];
        for j in 0..STATE_BITS {
            let mut w = (blk[j] >> base_sh) & ((1u64 << count) - 1);
            let mut s = BinExt::ZERO;
            while w != 0 {
                let i = w.trailing_zeros() as usize;
                s ^= eqb[i];
                w &= w - 1;
            }
            out[j] = s;
        }
        return out;
    }

    let eq_lo = eq_table(&rb[..6]);
    let eq_hi = eq_table(&rb[6..]);
    let mut lut = [[BinExt::ZERO; 256]; 8];
    for b in 0..8 {
        for m in 1usize..256 {
            let bit = m.trailing_zeros() as usize;
            lut[b][m] = lut[b][m & (m - 1)] ^ eq_lo[8 * b + bit];
        }
    }
    let start_blk = start_half / 64;
    let n_blks = count / 64;
    // The blocks past the trace's live ones are one pad block: it is visited once, weighted by
    // the sum of their `eq`.
    let live = trace.live_blocks().saturating_sub(start_blk).min(n_blks);
    let mut eq_hi = eq_hi;
    if live < n_blks {
        let pad = eq_hi[live..].iter().fold(BinExt::ZERO, |a, &e| a ^ e);
        eq_hi.truncate(live);
        eq_hi.push(pad);
    }
    par::fold_range(
        eq_hi.len(),
        4,
        || vec![BinExt::ZERO; ROWS],
        |mut acc, k| {
            let blk = trace.state(start_blk + k, layer_idx);
            let wh = eq_hi[k];
            for j in 0..STATE_BITS {
                let w = blk[j];
                if w == 0 {
                    continue;
                }
                let bytes = w.to_le_bytes();
                let s = lut[0][bytes[0] as usize]
                    ^ lut[1][bytes[1] as usize]
                    ^ lut[2][bytes[2] as usize]
                    ^ lut[3][bytes[3] as usize]
                    ^ lut[4][bytes[4] as usize]
                    ^ lut[5][bytes[5] as usize]
                    ^ lut[6][bytes[6] as usize]
                    ^ lut[7][bytes[7] as usize];
                acc[j] ^= s * wh;
            }
            acc
        },
        |mut a, b| {
            for j in 0..STATE_BITS {
                a[j] ^= b[j];
            }
            a
        },
    )
}
