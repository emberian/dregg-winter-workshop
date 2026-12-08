//! Dealer-free correlations for the verified spline [`Party::spline_v`] (`--dealer-free`), generated in a
//! preprocessing phase.
//!
//! The verified spline evaluates every gate twice, under helpers `h` and `h + 1`, and checks that the two outputs
//! agree. [`Party::preprocess_splines`] runs before the client's input arrives: for spline call `i` of
//! `layer::spline_schedule` it generates two slots with helpers `i mod 3` and `i + 1 mod 3`. In each slot the two
//! evaluators run `dark_nonlin::dpf_dkg3` with a MAC-carrying payload `(beta, k beta)`, `k = Delta_a + Delta_b`
//! (shares `Delta_b` at `a`, `Delta_a` at `b`), and get the field pad `u` (low `R` bits = the `DPF` mask, high bits
//! random) with the base `k u` of its MAC, every bit of `u` with the base of its own MAC, and a mask `rho` for the
//! MAC-half opening. The helper sends commodity randomness and one digest, every product and OLE it completes is
//! sacrificed, and none of `u`, the mask, the point or the payload is known to any single custodian.
//! Online, [`Party::spline_v`] takes the next call's two slots ([`Party::next_preprocessed_spline`]), aborts if the
//! call's shape or size differs from the schedule, and binds each slot's mask to its key ([`Party::spline_pre`]):
//! the generation itself lets an evaluator feed any bits it likes.
//!
//! Gate indices are session-wide: every run takes the next value of `Party::dkg_slots`, so a second
//! [`Party::preprocess_splines`] call (the next block) never repeats a mask.

use super::*;
use dark_nonlin::dpf_dkg3::{helper_layout_b, helper_offset_b_bit_product, run_evaluator_with, run_helper, run_helper_with, Chan3, EvalCheat, Seeds, Shape};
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

/// One preprocessed `spline_lin` run.
pub struct PreSpline {
    pub shape: Shape,
    pub n: usize,
    /// Helper (the run's dealer).
    pub d: usize,
    /// For an evaluator; `None` for the helper.
    pub data: Option<PreData>,
}

/// An evaluator's correlations for one run: correction words (`n * kb_cw` bytes), root seeds, shares of `u` and of
/// the MAC base `k u`, of the `total_bits` mask bits per gate (gate-major) and of their MAC bases, and of the
/// MAC-half mask `rho` and its MAC base.
pub struct PreData {
    pub cws: Vec<u8>,
    pub roots: Vec<[u8; 16]>,
    pub u: Vec<u64>,
    pub u_mac_base: Vec<u64>,
    pub bits: Vec<u64>,
    pub bit_mac_base: Vec<u64>,
    pub rho: Vec<u64>,
    pub rho_mac_base: Vec<u64>,
}

/// The slot shape of a spline table: MAC-carrying payload, `u` up to `2^60`.
pub fn verified_shape(base: Shape) -> Shape {
    Shape { mac_payload: true, u_hi_bits: 60 - base.ring_bits(), ..base }
}

impl Party {
    /// Offline phase: two runs (helpers `i mod 3`, `i + 1 mod 3`) for every spline call `i` of `schedule`.
    pub fn preprocess_splines(&mut self, schedule: &[(Shape, usize)]) {
        let t_start = Instant::now();
        dark_nonlin::dpf_dkg3::set_threads(crate::par::num_threads());
        for (i, &(sh, n)) in schedule.iter().enumerate() {
            for k in 0..2 {
                let d = (i + k) % 3;
                let (a, b) = ((d + 1) % 3, (d + 2) % 3);
                let vs = verified_shape(sh);
                let slot = self.dkg_slots;
                assert!(slot < 1 << 32, "custodian {}: dkg slot counter exhausted", self.id);
                self.dkg_slots += 1;
                // This custodian evaluates both runs of call `i` exactly when it helps in neither.
                let twice = self.id == (i + 2) % 3;
                let data = self.gen_slot(slot, vs, n, d, a, b, twice);
                self.pre_spline.push_back(PreSpline { shape: vs, n, d, data });
            }
        }
        self.dkg_ms += t_start.elapsed().as_secs_f64() * 1e3;
    }

    /// Online: the next run's correlations, which must be for `base` (as a verified shape) and `n` gates.
    pub(super) fn next_preprocessed_spline(&mut self, base: Shape, n: usize) -> PreSpline {
        let pre = self.pre_spline.pop_front().unwrap_or_else(|| panic!("custodian {}: spline run beyond the preprocessed schedule", self.id));
        assert_eq!((pre.shape, pre.n), (verified_shape(base), n), "custodian {}: spline run does not match the preprocessed schedule", self.id);
        pre
    }

    #[allow(clippy::too_many_arguments)]
    fn gen_slot(&mut self, slot: u64, sh: Shape, n: usize, d: usize, a: usize, b: usize, twice: bool) -> Option<PreData> {
        let me = self.id;
        let ids = [a, b, d];
        let mut shares = Vec::with_capacity(if me == d { 0 } else { n });
        for lo in (0..n).step_by(DKG_CHUNK) {
            let m = DKG_CHUNK.min(n - lo);
            let base = (slot << 32) | lo as u64;
            let (pair, own) = (self.pair, self.own);
            if me == d {
                // Malicious-helper tests, on the first chunk this custodian helps: one wrong mask-bit product share
                // or one wrong payload-OLE share (both caught by the DKG sacrifice), or one wrong OT pad (non-one-hot
                // keys, caught by the dual-execution check).
                let cheat = if lo == 0 { [("dkg_product", 0usize), ("dkg_ole", 1), ("dkg_pad", 2)].into_iter().find(|(cl, _)| self.tamper.as_deref() == Some(*cl)) } else { None };
                match cheat.filter(|(cl, _)| self.fire(cl)) {
                    Some((_, kind)) => {
                        let mut f = |_: &mut Vec<u8>, to_b: &mut Vec<u8>| match kind {
                            0 => to_b[helper_offset_b_bit_product(&sh, sh.frac_bits)] ^= 1,
                            1 => to_b[helper_offset_b_bit_product(&sh, sh.total_bits())] ^= 1,
                            _ => to_b[helper_layout_b(&sh, 0).1] ^= 0x40,
                        };
                        run_helper_with(&mut MeshChan { net: &mut self.net, ids }, sh, base, m, &pair[a], &pair[b], self.checks.sacrifice, Some(&mut f));
                    }
                    None => run_helper(&mut MeshChan { net: &mut self.net, ids }, sh, base, m, &pair[a], &pair[b], self.checks.sacrifice),
                }
            } else {
                let other = if me == a { b } else { a };
                // k = Delta_a + Delta_b: a holds Delta_b, b holds Delta_a.
                let kshare = if me == a { self.dk[b] } else { self.dk[a] };
                let seeds = if me == a { Seeds::A { own, with_h: pair[d], with_peer: pair[other], mac_key_share: kshare } } else { Seeds::B { own, with_h: pair[d], with_peer: pair[other], mac_key_share: kshare } };
                // Corrupt-evaluator tests, in both runs of a call this custodian evaluates twice: `dkg_point` feeds the
                // top point bit of the first gate flipped (both masks move by `K / 2`, neither key does);
                // `dkg_bit_share` shifts its share of that bit with a consistent MAC instead.
                let cheat = if cfg!(any(test, feature = "fault-injection")) && lo == 0 && twice {
                    let top = sh.k_bits - 1 - dark_nonlin::aes_ggm::VDPF_LEAF_BITS;
                    match self.tamper.as_deref() {
                        Some("dkg_point") => Some(EvalCheat::FlipPointBit { gate: 0, bit: top }),
                        Some("dkg_bit_share") => Some(EvalCheat::ShiftBitShare { gate: 0, bit: sh.ring_bits() - 1, delta: 1 }),
                        _ => None,
                    }
                } else {
                    None
                };
                if cheat.is_some() {
                    let class = self.tamper.clone().unwrap();
                    self.fire(&class);
                }
                match run_evaluator_with(&mut MeshChan { net: &mut self.net, ids }, &self.ggm, sh, base, m, seeds, self.checks.sacrifice, cheat) {
                    Ok(v) => shares.extend(v),
                    Err(_) => panic!("custodian {me}: the DKG sacrifice rejected helper {d}'s correlations (slot {slot})"),
                }
            }
        }
        if me == d {
            return None;
        }
        let kb_cw = VdpfKey::key_bytes(sh.k_bits, sh.key_payload_len()) - 16 + 4;
        let mut cws = Vec::with_capacity(n * kb_cw);
        for s in &shares {
            let cw = s.key.cw_bytes();
            assert_eq!(cw.len(), kb_cw);
            cws.extend_from_slice(&cw);
        }
        Some(PreData {
            cws,
            roots: shares.iter().map(|s| s.key.root_seed).collect(),
            u: shares.iter().map(|s| s.u_fp).collect(),
            u_mac_base: shares.iter().map(|s| s.u_mac_base).collect(),
            bits: shares.iter().flat_map(|s| s.bit_fp.iter().copied()).collect(),
            bit_mac_base: shares.iter().flat_map(|s| s.bit_mac_base.iter().copied()).collect(),
            rho: shares.iter().map(|s| s.rho_fp).collect(),
            rho_mac_base: shares.iter().map(|s| s.rho_mac_base).collect(),
        })
    }
}
