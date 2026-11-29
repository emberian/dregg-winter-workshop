//! Dealer-free spline correlations for [`Party::spline`] (`--dealer-free`), generated in a preprocessing phase.
//!
//! [`Party::preprocess_splines`] runs before the client's input arrives. For every entry of
//! `layer::spline_schedule` (table shape, gate count) it fixes the helper `d = index mod 3` and generates the
//! correlations of that call. Online, every spline call takes the next entry ([`Party::next_preprocessed_spline`]),
//! uses its helper as the call's dealer, and aborts if the call's shape or size differs from the schedule.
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
use dark_nonlin::dpf_dkg3::{helper_layout_b, helper_offset_b_bit_product, run_evaluator, run_helper, run_helper_with, Chan3, Seeds, Shape};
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

/// One preprocessed spline call.
pub struct PreSpline {
    pub shape: Shape,
    pub n: usize,
    /// Helper (the call's dealer).
    pub d: usize,
    /// For an evaluator: the correction words in the dealer path's per-gate layout (`b` with its 32-byte check
    /// tuple appended) and `(mask share, root seed, check tuple)` per gate. `None` for the helper.
    #[allow(clippy::type_complexity)]
    pub data: Option<(Vec<u8>, Vec<(u128, [u8; 16], CheckTupleShare)>)>,
}

impl Party {
    /// Offline phase: generate every spline correlation of `schedule` (all traffic offline, input-independent).
    pub fn preprocess_splines(&mut self, schedule: &[(Shape, usize)]) {
        let t_start = Instant::now();
        for (slot, &(sh, n)) in schedule.iter().enumerate() {
            let d = slot % 3;
            let (a, b) = ((d + 1) % 3, (d + 2) % 3);
            let data = self.gen_slot(slot as u64, sh, n, d, a, b);
            self.pre_spline.push_back(PreSpline { shape: sh, n, d, data });
        }
        self.dkg_ms += t_start.elapsed().as_secs_f64() * 1e3;
    }

    /// Online: the next preprocessed call, which must be for `shape` and `n` gates.
    pub(super) fn next_preprocessed_spline(&mut self, shape: Shape, n: usize) -> PreSpline {
        let pre = self.pre_spline.pop_front().unwrap_or_else(|| panic!("custodian {}: spline call beyond the preprocessed schedule", self.id));
        assert_eq!((pre.shape, pre.n), (shape, n), "custodian {}: spline call does not match the preprocessed schedule", self.id);
        pre
    }

    #[allow(clippy::type_complexity)]
    fn gen_slot(&mut self, slot: u64, sh: Shape, n: usize, d: usize, a: usize, b: usize) -> Option<(Vec<u8>, Vec<(u128, [u8; 16], CheckTupleShare)>)> {
        let me = self.id;
        let ids = [a, b, d];
        let mut shares = Vec::with_capacity(if me == d { 0 } else { n });
        for lo in (0..n).step_by(DKG_CHUNK) {
            let m = DKG_CHUNK.min(n - lo);
            let base = (slot << 32) | lo as u64;
            let (pair, own) = (self.pair, self.own);
            if me == d {
                // Malicious-helper tests: one wrong product share (caught by the DKG sacrifice) or one wrong OT pad
                // (caught by the one-hot check), on the first gate of the first chunk this custodian helps.
                let cheat = if lo == 0 { [("dkg_product", 0usize), ("dkg_pad", 1)].into_iter().find(|(cl, _)| self.tamper.as_deref() == Some(*cl)) } else { None };
                match cheat.filter(|(cl, _)| self.fire(cl)) {
                    Some((_, kind)) => {
                        let mut f = |_: &mut Vec<u8>, to_b: &mut Vec<u8>| {
                            if kind == 0 {
                                let o = helper_offset_b_bit_product(&sh, sh.frac_bits);
                                to_b[o] ^= 1;
                            } else {
                                to_b[helper_layout_b(&sh, 0).1] ^= 0x40;
                            }
                        };
                        let mut ch = MeshChan { net: &mut self.net, ids };
                        run_helper_with(&mut ch, sh, base, m, &pair[a], &pair[b], Some(&mut f));
                    }
                    None => run_helper(&mut MeshChan { net: &mut self.net, ids }, sh, base, m, &pair[a], &pair[b]),
                }
            } else {
                let other = if me == a { b } else { a };
                let seeds = if me == a { Seeds::A { own, with_h: pair[d], with_peer: pair[other], mac_key_share: 0 } } else { Seeds::B { own, with_h: pair[d], with_peer: pair[other], mac_key_share: 0 } };
                let mut ch = MeshChan { net: &mut self.net, ids };
                match run_evaluator(&mut ch, &self.ggm, sh, base, m, seeds, self.checks.sacrifice) {
                    Ok(v) => shares.extend(v),
                    Err(_) => panic!("custodian {me}: the DKG sacrifice rejected helper {d}'s correlations (schedule slot {slot})"),
                }
            }
        }
        // One-hot check tuples: `a`'s from the pair stream, `b`'s completed and sent by `d`.
        if me == d {
            let mut so = Stream::new(&self.own, "spline-df/own", slot);
            let mut sa = Stream::new(&self.pair[a], "spline-df/a", slot);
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
            return None;
        }
        let mut tuples: Vec<CheckTupleShare> = if me == a {
            let mut s = Stream::new(&self.pair[d], "spline-df/a", slot);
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
        self.rerandomise_check_tuples(slot, if me == a { b } else { a }, a, &mut tuples);
        let kb_cw = VdpfKey::key_bytes(sh.k_bits, sh.payload_len) - 16;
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
        Some((cws, corr))
    }
}
