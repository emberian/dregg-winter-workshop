//! Dealer-free spline correlations for [`Party::spline`] (`--dealer-free`).
//!
//! The call's dealer `d` becomes the helper of `dark_nonlin::dpf_dkg3`: evaluators `a` and `b` generate the mask
//! `r` (as additive shares mod `2^R`), the `DPF` point and payload and the `VdpfKey` pair jointly, from their pair
//! seed with `d` and their own seeds. `d` sends input-independent commodity randomness and never learns `r`. The keys
//! are byte-identical to what `vspline_deal` would give for the same `r` and roots, so the masked opening,
//! evaluation and one-hot check that follow in `spline_core` run unchanged.
//!
//! `d` still deals the one-hot check tuples `(x, x^2, y, xy)` exactly as before: it knows `x, y` and never sees
//! the openings `A_0 - x`, `C - y`.

use super::*;
use dark_nonlin::dpf_dkg3::{run_evaluator, run_helper, Chan3, Seeds, Shape};
use std::time::Instant;

/// Roles `A`, `B`, `H` of `dpf_dkg3` mapped onto the custodian mesh; all traffic is input-independent.
struct MeshChan<'a> {
    net: &'a mut Mesh,
    ids: [usize; 3],
}

impl Chan3 for MeshChan<'_> {
    fn send(&mut self, to: usize, msg: Vec<u8>) {
        self.net.send_to(self.ids[to], msg, Traffic::Offline);
    }
    fn recv(&mut self, from: usize) -> Vec<u8> {
        self.net.recv_from(self.ids[from], Traffic::Offline)
    }
    fn swap(&mut self, peer: usize, msg: Vec<u8>) -> Vec<u8> {
        let j = self.ids[peer];
        self.net.exchange(vec![(j, msg)], &[j], Traffic::Offline).pop().unwrap()
    }
}

/// Gates per `dpf_dkg3` run: bounds the evaluators' full-tree state (`2^(k-3)` seeds per gate).
const DKG_CHUNK: usize = 4096;

impl Party {
    /// For `a` and `b`: the correction words in the dealer's per-gate layout (`b` with its 32-byte check tuple
    /// appended) and `(mask share, root seed, check tuple)` per gate. `None` for `d`.
    #[allow(clippy::type_complexity, clippy::too_many_arguments)]
    pub(super) fn spline_corr_dealer_free(&mut self, t0: &VecSplineTable, n: usize, c: u64, d: usize, a: usize, b: usize, kb_cw: usize) -> Option<(Vec<u8>, Vec<(u128, [u8; 16], CheckTupleShare)>)> {
        let t_start = Instant::now();
        let sh = Shape::of(t0);
        let me = self.id;
        let ids = [a, b, d];
        let mut shares = Vec::with_capacity(if me == d { 0 } else { n });
        for lo in (0..n).step_by(DKG_CHUNK) {
            let m = DKG_CHUNK.min(n - lo);
            let base = (c << 32) | lo as u64;
            let (pair, own) = (self.pair, self.own);
            let mut ch = MeshChan { net: &mut self.net, ids };
            if me == d {
                run_helper(&mut ch, sh, base, m, &pair[a], &pair[b]);
            } else {
                let seeds = if me == a { Seeds::A { own, with_h: pair[d] } } else { Seeds::B { own, with_h: pair[d] } };
                shares.extend(run_evaluator(&mut ch, &self.ggm, sh, base, m, seeds));
            }
        }
        // One-hot check tuples: `a`'s from the pair stream, `b`'s completed and sent by `d`.
        if me == d {
            let mut so = Stream::new(&self.own, "spline-df/own", c);
            let mut sa = Stream::new(&self.pair[a], "spline-df/a", c);
            let mut to_b = Vec::with_capacity(32 * n);
            for _ in 0..n {
                let (xx, yy) = (so.fp(), so.fp());
                let ta = [sa.fp(), sa.fp(), sa.fp(), sa.fp()];
                let full = check_tuple_shares(xx, yy, ta);
                for v in [full[1].x, full[1].xx, full[1].y, full[1].xy] {
                    to_b.extend_from_slice(&v.to_le_bytes());
                }
            }
            self.net.exchange(vec![(b, to_b)], &[], Traffic::Offline);
            self.dkg_ms += t_start.elapsed().as_secs_f64() * 1e3;
            return None;
        }
        let tuples: Vec<CheckTupleShare> = if me == a {
            let mut s = Stream::new(&self.pair[d], "spline-df/a", c);
            (0..n).map(|_| CheckTupleShare { x: s.fp(), xx: s.fp(), y: s.fp(), xy: s.fp() }).collect()
        } else {
            let m = self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
            assert_eq!(m.len(), 32 * n);
            (0..n)
                .map(|i| {
                    let v = dec_u64(&m[32 * i..32 * i + 32]);
                    CheckTupleShare { x: v[0], xx: v[1], y: v[2], xy: v[3] }
                })
                .collect()
        };
        let mut cws = Vec::with_capacity(n * (kb_cw + 32));
        let mut corr = Vec::with_capacity(n);
        for (s, tu) in shares.iter().zip(tuples) {
            let cw = s.key.cw_bytes();
            assert_eq!(cw.len(), kb_cw);
            cws.extend_from_slice(&cw);
            if me == b {
                for v in [tu.x, tu.xx, tu.y, tu.xy] {
                    cws.extend_from_slice(&v.to_le_bytes());
                }
            }
            corr.push((s.r_share as u128, s.key.root_seed, tu));
        }
        self.dkg_ms += t_start.elapsed().as_secs_f64() * 1e3;
        Some((cws, corr))
    }
}
