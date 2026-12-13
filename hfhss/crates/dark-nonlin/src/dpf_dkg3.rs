//! Dealer-free generation of vector-payload `DPF` spline correlations among three custodians.
//!
//! [`crate::vec_spline3pc`] has a rotating dealer `d` pick the mask `r`, the point `alpha = -r_top mod K` and
//! the payload `beta = (1, r_low, ..., r_low^deg)`, and send both evaluators the correction words. `d` therefore
//! knows every mask it deals. Here the two evaluators `A`, `B` generate the same correlation jointly and the third
//! custodian `H` supplies commodity randomness and checks both OT candidates on a blinded tree prefix.
//! The evaluators share a private XOR translation. The helper knows the blinded prefix and tree corrections,
//! while the actual point, leaf slot, payload and leaf correction remain private.
//!
//! ## Construction
//! - **Mask.** `A` samples `x`, `B` samples `y` (`R = k + F` bits each). `alpha = x_top xor y_top` and
//!   `r_low = x_low xor y_low`; the mask is `r = r_low - 2^F alpha mod 2^R`, so `r_top = -alpha mod K` exactly as
//!   in [`crate::vec_spline3pc::vspline_deal`]. Arithmetic shares of every bit (`Z_{2^64}` for the mask, `Fp61` for
//!   `r_low` and the leaf-slot bits) come from one commodity bit product per bit (Beaver 1997): `H` deals
//!   `(u, [uv])` to `A` and `(v, [uv])` to `B`, the evaluators exchange `x xor u`, `y xor v`.
//! - **Payload.** `r_low^m = sum_j binom(m, j) l_A^j l_B^(m-j)`; every cross term is one commodity `OLE`.
//! - **GGM levels** (Doerner and shelat, CCS 2017). Each evaluator expands *all* `2^lvl` nodes of its tree and
//!   XORs the left and the right children. Off-path nodes are equal in both trees, so the XORs differ exactly by
//!   the on-path children, and the correction word is the XOR of the two parties' aggregates on the side
//!   `not alpha_lvl`. That one-of-two selection by the XOR-shared bit runs as two commodity `OT`s whose outputs are
//!   re-masked by each sender's private mask before the shares are opened. The control-bit corrections need only
//!   the XOR shares of `alpha_lvl`.
//! - **Levels in one pass.** `H` recomputes the blinded tree and sends each evaluator every level's correction
//!   word and control bits (`18` bytes per gate and level), so an evaluator expands its whole tree under `H`'s
//!   words before any level exchange. The OT candidates of all levels and gates then travel in one message, which
//!   the receiver checks against one digest from `H` per batch; the shares of the correction words that the OTs
//!   yield are compared with `H`'s words through one digest each way (an evaluator's share xor `H`'s word is the
//!   share the other must hold). The level phase is four exchanges whatever the depth, and it accepts exactly when
//!   the level-by-level run did: the same equations are checked, on the same values, before any key is output.
//!   Costs: [`batch_cost`] against [`level_by_level_cost`].
//! - **Leaf.** With `C_p = sum_j c_{p,j}` over all leaf words and `tau_p = sum_j t_{p,j}`, off-path leaves cancel
//!   again: `C_B - C_A = c_1 - c_0` and `tau_A - tau_B = t_0 - t_1 = +-1`. The leaf correction is
//!   `(tau_A - tau_B) (e_slot (x) beta - C_A + C_B)`, where the one-hot `e_slot` over the `8` leaf slots is a fixed
//!   linear map of the monomials of the three low bits of `alpha`. Products of shared values are two `OLE`s each.
//!
//! The keys encode the ordinary DPF on the blinded prefix plus a private evaluator-side prefix translation, so [`crate::vec_spline3pc::vspline_eval_share`] and the one-hot check apply unchanged.
//!
//! ## What `H` is still trusted for
//! Semi-honest `H` learns nothing: its view is its own two pair seeds and, per batch, the sacrifice challenges it
//! gets after its messages are delivered. A *malicious* `H` can deal inconsistent commodity correlations, which the
//! evaluators' sacrifice ([`sacrifice`]) rejects. The evaluators' joint choice of `r` makes the mask unknown to every
//! single custodian, which the dealer construction cannot provide.
//!
//! ## What an evaluator is not trusted for
//! Every value an evaluator feeds in (its mask bits, the point bits among them, its shares of the payload and of
//! the leaf one-hot vector) is an input it can replace, and nothing in this module compares the mask with the key's
//! point. The binding is the consumer's: with `Shape::mac_payload` each mask bit leaves the run authenticated under
//! the payload key ([`GateShare::bit_mac_base`]), and the consumer checks that they are bits and tests the key's
//! one-hot vector, point and payload against them under challenges tossed after the run. A run whose mask and key
//! disagree therefore completes here and aborts there ([`EvalCheat`], test
//! `authenticated_bits_expose_a_mask_that_left_the_key`).

use crate::aes_ggm::{Aes128, AesGgm, VdpfKey, VDPF_LEAF_BITS, VDPF_LEAF_SLOTS};
use crate::field61::{fp61_add, fp61_mul, fp61_reduce128, fp61_sub, P61};
use crate::turboshake::turboshake256;
use crate::vec_spline3pc::VecSplineTable;

pub const ROLE_A: usize = 0;
pub const ROLE_B: usize = 1;
pub const ROLE_H: usize = 2;
const S: usize = VDPF_LEAF_SLOTS;

thread_local! {
    static DKG_THREADS: std::cell::Cell<usize> = const { std::cell::Cell::new(1) };
}

/// Worker threads for the per-gate local work of the helper or evaluator running on **this** thread (default
/// `1`). Per calling thread, so concurrent runs (tests, the three roles of [`run_local`]) do not share it.
pub fn set_threads(n: usize) {
    DKG_THREADS.with(|c| c.set(n.max(1)));
}

/// The value [`set_threads`] gave this thread.
pub fn threads() -> usize {
    DKG_THREADS.with(|c| c.get())
}

/// `(0..n).map(f)` on [`set_threads`] scoped threads, results in order.
fn par_map<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let th = threads().min(n.max(1));
    if th <= 1 {
        return (0..n).map(f).collect();
    }
    let ch = n.div_ceil(th);
    std::thread::scope(|sc| {
        let f = &f;
        let hs: Vec<_> = (0..th).map(|t| sc.spawn(move || (t * ch..((t + 1) * ch).min(n)).map(f).collect::<Vec<T>>())).collect();
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    })
}

/// Point-to-point channel among the three roles (`ROLE_A`, `ROLE_B`, `ROLE_H`).
pub trait Chan3 {
    fn send(&mut self, to: usize, msg: Vec<u8>);
    fn recv(&mut self, from: usize) -> Vec<u8>;
    /// Simultaneous exchange with `peer`. Transports whose writes block until the peer reads (sockets) must
    /// override this so both directions progress at once.
    fn swap(&mut self, peer: usize, msg: Vec<u8>) -> Vec<u8> {
        self.send(peer, msg);
        self.recv(peer)
    }
}

/// Table shape the correlation is generated for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    pub k_bits: usize,
    pub frac_bits: usize,
    /// Payload `(1, r_low, ..., r_low^d)` length `d + 1`.
    pub payload_len: usize,
    /// Append `k (1, r_low, ..., r_low^d)` to the payload, `k` additively shared by the evaluators
    /// (`Seeds::*::mac_key_share`): a MAC-carrying payload of length `2 (d + 1)`.
    pub mac_payload: bool,
    /// Extra random bits above the mask: [`GateShare::u_fp`] is `u0 + 2^R (1 + U)` with `U` on these bits.
    pub u_hi_bits: usize,
}

impl Shape {
    pub fn of(t: &VecSplineTable) -> Self {
        Self { k_bits: t.k_bits, frac_bits: t.frac_bits, payload_len: t.payload_len(), mac_payload: false, u_hi_bits: 0 }
    }
    /// Payload length of the generated keys.
    pub fn key_payload_len(&self) -> usize {
        if self.mac_payload { 2 * self.payload_len } else { self.payload_len }
    }
    pub fn ring_bits(&self) -> usize {
        self.k_bits + self.frac_bits
    }
    /// Mask bits plus the extra high bits of `u`.
    pub fn total_bits(&self) -> usize {
        self.ring_bits() + self.u_hi_bits
    }
    fn depth(&self) -> usize {
        self.k_bits - VDPF_LEAF_BITS
    }
    fn degree(&self) -> usize {
        self.payload_len - 1
    }
    /// Bits that need `Fp61` arithmetic shares: all of them (`r_low`, the leaf-slot bits, and the `Fp61` share of
    /// `u0 = r_low - 2^F alpha` in [`GateShare::r_fp`]).
    fn fp_bits(&self) -> usize {
        self.total_bits()
    }
    fn check(&self) {
        assert!(self.k_bits >= VDPF_LEAF_BITS && self.k_bits <= 20 && self.ring_bits() <= 32);
        // u = u0 + 2^R (1 + U) must stay below p61: 2^R + 2^(R + H) <= 2^60.
        assert!(self.ring_bits() + self.u_hi_bits <= 60);
        assert!((2..=4).contains(&self.payload_len));
    }
    /// `OLE` dimensions per gate, in protocol order.
    fn ole_dims(&self) -> Vec<(usize, usize)> {
        let (l, d, le) = (self.payload_len, self.degree(), self.key_payload_len());
        let mut v = Vec::new();
        for m in 2..=d {
            for _ in 1..m {
                v.push((1, 1));
            }
        }
        v.extend(std::iter::repeat((1, 1)).take(6)); // b0 b1, b0 b2, b1 b2
        v.extend(std::iter::repeat((1, 1)).take(2)); // (b0 b1) b2
        if self.mac_payload {
            v.push((1, l)); // k_A (x) beta_B
            v.push((l, 1)); // beta_A (x) k_B
            // k (x) w for w = (every mask bit, rho): the MAC bases of [`GateShare::bit_fp`] and [`GateShare::rho_fp`].
            v.push((1, self.total_bits() + 1)); // k_A (x) w_B
            v.push((self.total_bits() + 1, 1)); // w_A (x) k_B
        }
        v.push((S, le));
        v.push((le, S));
        v.push((1, S * le));
        v.push((S * le, 1));
        v
    }
}

/// Seeds one role holds. `A` and `B` hold an own seed, their seed with `H` and their common seed (which `H` does not
/// hold; it fixes the sacrifice challenges); `H` holds its two pair seeds.
#[derive(Clone, Copy)]
pub enum Seeds {
    A { own: [u8; 32], with_h: [u8; 32], with_peer: [u8; 32], mac_key_share: u64 },
    B { own: [u8; 32], with_h: [u8; 32], with_peer: [u8; 32], mac_key_share: u64 },
    H { with_a: [u8; 32], with_b: [u8; 32] },
}

/// One evaluator's output for a gate: its key and its additive share of the mask mod `2^R`.
#[derive(Clone, Debug)]
pub struct GateShare {
    pub key: VdpfKey,
    pub r_share: u32,
    /// `Fp61` share of the signed integer `u0 = r_low - 2^F alpha` (`|u0| < 2^R`, `u0 = r mod 2^R`).
    pub r_fp: u64,
    /// `Fp61` share of `u = u0 + 2^R (1 + U)`, `U` on `u_hi_bits` fresh bits: an integer in `[1, 2^(R+H) + 2^R)`
    /// whose low `R` bits are the mask.
    pub u_fp: u64,
    /// With `mac_payload`: share of `k u` (`k` the payload MAC key); the holder adds its `Delta_d` share times `u`.
    /// It is the same linear combination of [`GateShare::bit_mac_base`] that `u_fp` is of [`GateShare::bit_fp`].
    pub u_mac_base: u64,
    /// `Fp61` shares of the `total_bits` mask bits: `frac_bits` bits of `r_low`, `k_bits` bits of the key's point
    /// `alpha` (leaf slot, then prefix), `u_hi_bits` high bits of `u`.
    pub bit_fp: Vec<u64>,
    /// With `mac_payload`: shares of `k b` per mask bit. The consumer binds the mask to the key with them: the bits
    /// are checked to be bits, and the key's point and payload are tested against `alpha` and `r_low` read off them
    /// (`dark-3pc-core`, `Party::spline_pre`). Empty otherwise.
    pub bit_mac_base: Vec<u64>,
    /// Share of a uniform `rho` neither evaluator knows, and (with `mac_payload`) of `k rho`: the mask of the
    /// consumer's MAC-half opening.
    pub rho_fp: u64,
    pub rho_mac_base: u64,
}

/// Deviations of a corrupt evaluator, for the negative tests (what [`run_helper_with`]'s `tamper` is for the helper).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvalCheat {
    /// Feed prefix point bit `bit` of gate `gate` flipped into the mask-bit products: the mask moves, the key's
    /// point does not.
    FlipPointBit { gate: usize, bit: usize },
    /// Add `delta` to this evaluator's `Fp61` share of mask bit `bit` of gate `gate`, consistently in everything
    /// derived from it (`u`, the payload, the MAC OLEs): a mask shift with a valid MAC.
    ShiftBitShare { gate: usize, bit: usize, delta: u64 },
    /// Evaluator `A` in the sacrifice: with `bad_rho`, open a wrong `rho` for the first ring item; then wait for the
    /// peer's residual message and send it back.
    RushSacrifice { bad_rho: bool },
}

// ------------------------------------------------------------------------------------------------------
// AES-CTR streams
// ------------------------------------------------------------------------------------------------------

pub(crate) fn derive_key(seed: &[u8; 32], label: &str) -> Aes128 {
    let mut inp = b"hfhss/dpf-dkg3/v1/".to_vec();
    inp.extend_from_slice(label.as_bytes());
    inp.extend_from_slice(seed);
    let mut k = [0u8; 16];
    turboshake256(&inp, 0x1F, &mut k);
    Aes128::new(&k)
}

/// AES-CTR keystream, `XOF_BLOCKS` blocks per refill.
const XOF_BLOCKS: usize = 8;

pub(crate) struct Xof<'a> {
    aes: &'a Aes128,
    nonce: u64,
    ctr: u64,
    buf: [[u8; 16]; XOF_BLOCKS],
    pos: usize,
}

impl<'a> Xof<'a> {
    pub(crate) fn new(aes: &'a Aes128, nonce: u64) -> Self {
        Self { aes, nonce, ctr: 0, buf: [[0; 16]; XOF_BLOCKS], pos: 16 * XOF_BLOCKS }
    }
    fn refill(&mut self) {
        for b in self.buf.iter_mut() {
            b[..8].copy_from_slice(&self.nonce.to_le_bytes());
            b[8..].copy_from_slice(&self.ctr.to_le_bytes());
            self.ctr += 1;
        }
        self.aes.encrypt_blocks(&mut self.buf);
        self.pos = 0;
    }
    fn bytes<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0u8; N];
        for o in out.iter_mut() {
            if self.pos == 16 * XOF_BLOCKS {
                self.refill();
            }
            *o = self.buf[self.pos / 16][self.pos % 16];
            self.pos += 1;
        }
        out
    }
    pub(crate) fn bit(&mut self) -> bool {
        self.bytes::<1>()[0] & 1 == 1
    }
    pub(crate) fn u128(&mut self) -> u128 {
        u128::from_le_bytes(self.bytes::<16>())
    }
    pub(crate) fn fp(&mut self) -> u64 {
        fp61_reduce128(u128::from_le_bytes(self.bytes::<16>()))
    }
    fn block(&mut self) -> [u8; 16] {
        self.bytes::<16>()
    }
}

// ------------------------------------------------------------------------------------------------------
// Commodity correlations: the A-side draws from the A-H seed, the B-side from the B-H seed
// ------------------------------------------------------------------------------------------------------

struct PairKeys {
    bits: Aes128,
    ole: Aes128,
    ot: Aes128,
    prefix: Aes128,
}

impl PairKeys {
    fn new(pair: &[u8; 32]) -> Self {
        Self { bits: derive_key(pair, "bits"), ole: derive_key(pair, "ole"), ot: derive_key(pair, "ot"), prefix: derive_key(pair, "blinded-prefix/v1") }
    }
}

/// A's commodity material for one gate.
#[derive(Default)]
struct CorrA {
    bit_u: Vec<bool>,
    bit_z: Vec<u128>,
    bit_zfp: Vec<u64>,
    ole_u: Vec<Vec<u64>>,
    ole_z: Vec<Vec<u64>>,
    /// Shadow correlations, sacrificed against the main ones: `(u', [u' v])` in `Z_{2^128}` and `Fp61` per bit
    /// product, `(u', [u' (x) v])` per OLE, all sharing B's `v`.
    bit_su: Vec<u128>,
    bit_sz: Vec<u128>,
    bit_sufp: Vec<u64>,
    bit_szfp: Vec<u64>,
    ole_su: Vec<Vec<u64>>,
    ole_sz: Vec<Vec<u64>>,
    /// OT A -> B: A's two pads per level.
    ot1_r: Vec<[[u8; 16]; 2]>,
    /// OT B -> A: A's choice pad bit and (from H) the matching pad.
    ot2_delta: Vec<bool>,
    ot2_rd: Vec<[u8; 16]>,
}

#[derive(Default)]
struct CorrB {
    bit_v: Vec<bool>,
    bit_z: Vec<u128>,
    bit_zfp: Vec<u64>,
    ole_v: Vec<Vec<u64>>,
    ole_z: Vec<Vec<u64>>,
    bit_sz: Vec<u128>,
    bit_szfp: Vec<u64>,
    ole_sz: Vec<Vec<u64>>,
    ot1_delta: Vec<bool>,
    ot1_rd: Vec<[u8; 16]>,
    ot2_r: Vec<[[u8; 16]; 2]>,
}

fn corr_a_local(pk: &PairKeys, sh: &Shape, gate: u64) -> CorrA {
    let mut c = CorrA::default();
    let mut xb = Xof::new(&pk.bits, gate);
    for i in 0..sh.total_bits() {
        c.bit_u.push(xb.bit());
        // Z_{2^128} products only for the mask bits; the high bits of `u` need only `Fp61` shares.
        if i < sh.ring_bits() {
            c.bit_z.push(xb.u128());
            c.bit_su.push(xb.u128());
            c.bit_sz.push(xb.u128());
        }
        if i < sh.fp_bits() {
            c.bit_zfp.push(xb.fp());
            c.bit_sufp.push(xb.fp());
            c.bit_szfp.push(xb.fp());
        }
    }
    let mut xo = Xof::new(&pk.ole, gate);
    for (p, q) in sh.ole_dims() {
        c.ole_u.push((0..p).map(|_| xo.fp()).collect());
        c.ole_z.push((0..p * q).map(|_| xo.fp()).collect());
        c.ole_su.push((0..p).map(|_| xo.fp()).collect());
        c.ole_sz.push((0..p * q).map(|_| xo.fp()).collect());
    }
    let mut xt = Xof::new(&pk.ot, gate);
    for _ in 0..sh.depth() {
        c.ot1_r.push([xt.block(), xt.block()]);
        c.ot2_delta.push(xt.bit());
    }
    c
}

fn corr_b_local(pk: &PairKeys, sh: &Shape, gate: u64) -> CorrB {
    let mut c = CorrB::default();
    let mut xb = Xof::new(&pk.bits, gate);
    for _ in 0..sh.total_bits() {
        c.bit_v.push(xb.bit());
    }
    let mut xo = Xof::new(&pk.ole, gate);
    for (_, q) in sh.ole_dims() {
        c.ole_v.push((0..q).map(|_| xo.fp()).collect());
    }
    let mut xt = Xof::new(&pk.ot, gate);
    for _ in 0..sh.depth() {
        c.ot1_delta.push(xt.bit());
        c.ot2_r.push([xt.block(), xt.block()]);
    }
    c
}

// H can recompute the GGM on a random prefix. The evaluators privately translate
// that prefix by an independent XOR mask before using the key. H never obtains the
// translation, the three leaf-slot bits, the arithmetic payload, or the leaf correction.
struct PrefixInput {
    root: [u8; 16],
    bits: usize,
    masks: Vec<[u8; 16]>,
}

fn prefix_input(pk: &PairKeys, gate: u64, depth: usize) -> PrefixInput {
    let mut x = Xof::new(&pk.prefix, gate);
    PrefixInput {
        root: split_t(x.block()).0,
        bits: x.u128() as usize & ((1 << depth) - 1),
        masks: (0..depth).map(|_| x.block()).collect(),
    }
}

fn candidates(agg: ([u8; 16], [u8; 16], bool, bool), bit: usize, mask: &[u8; 16], pads: &[[u8; 16]; 2], e: usize) -> [[u8; 16]; 2] {
    std::array::from_fn(|j| {
        let side = if (j ^ 1 ^ bit) == 0 { &agg.0 } else { &agg.1 };
        xor16(&xor16(side, mask), &pads[j ^ e])
    })
}

type Children = (Vec<([u8; 16], bool)>, Vec<([u8; 16], bool)>);
type Aggregate = ([u8; 16], [u8; 16], bool, bool);

fn expand_level(g: &AesGgm, seeds: &[[u8; 16]]) -> (Children, Aggregate) {
    let (mut left, mut right, mut tmp) = (Vec::new(), Vec::new(), Vec::new());
    g.expand(seeds, &mut left, &mut right, &mut tmp);
    let branch = |v: Vec<[u8; 16]>| {
        let nodes: Vec<_> = v.into_iter().map(split_t).collect();
        let sum = nodes.iter().fold(([0; 16], false), |(s,t), (x,b)| (xor16(&s, x), t ^ b));
        (nodes, sum)
    };
    let (ls, (al, tl)) = branch(left);
    let (rs, (ar, tr)) = branch(right);
    ((ls, rs), (al, ar, tl, tr))
}

fn advance_level(kids: &Children, ts: &[bool], cw: &[u8; 16], cwl: bool, cwr: bool) -> (Vec<[u8; 16]>, Vec<bool>) {
    (0..ts.len()).flat_map(|i| [(kids.0[i], cwl), (kids.1[i], cwr)].map(|((s,t), ct)| {
        if ts[i] { (xor16(&s, cw), t ^ ct) } else { (s,t) }
    })).unzip()
}

// The two 32-byte ciphertexts per level (one pair per direction) are exactly the strings the
// recipients will already see on their evaluator link. H does not send them again: they go to
// `cand_a` (what `B` sends `A`) and `cand_b` (what `A` sends `B`), and each evaluator gets one
// digest of its whole batch ([`batch_digest`]), which authenticates both candidates of every
// level, including the unchosen one, without revealing a pad. `to_a` and `to_b` get the
// correction word and its two control bits per level.
#[allow(clippy::too_many_arguments)]
fn prefix_receipts(g: &AesGgm, depth: usize, inputs: [PrefixInput; 2], a: &CorrA, b: &CorrB, to_a: &mut Vec<u8>, to_b: &mut Vec<u8>, cand_a: &mut Vec<u8>, cand_b: &mut Vec<u8>) {
    let mut seeds = inputs.each_ref().map(|p| vec![p.root]);
    let mut ts = [vec![false], vec![true]];
    for lvl in 0..depth {
        let [(ka, ga), (kb, gb)] = seeds.each_ref().map(|s| expand_level(g, s));
        let [ba, bb] = inputs.each_ref().map(|p| (p.bits >> (depth - 1 - lvl)) & 1);
        let ca = candidates(ga, ba, &inputs[0].masks[lvl], &a.ot1_r[lvl], bb ^ b.ot1_delta[lvl] as usize);
        let cb = candidates(gb, bb, &inputs[1].masks[lvl], &b.ot2_r[lvl], ba ^ a.ot2_delta[lvl] as usize);
        for x in cb { cand_a.extend_from_slice(&x); }
        for x in ca { cand_b.extend_from_slice(&x); }
        let bit = ba ^ bb != 0;
        let cw = if bit { xor16(&ga.0, &gb.0) } else { xor16(&ga.1, &gb.1) };
        let (tl,tr) = (ga.2 ^ gb.2 ^ bit ^ true, ga.3 ^ gb.3 ^ bit);
        for dst in [&mut *to_a, &mut *to_b] {
            dst.extend_from_slice(&cw);
            dst.extend_from_slice(&[tl as u8, tr as u8]);
        }
        (seeds[0], ts[0]) = advance_level(&ka, &ts[0], &cw, tl, tr);
        (seeds[1], ts[1]) = advance_level(&kb, &ts[1], &cw, tl, tr);
    }
}

/// Per level in H's message to an evaluator: the correction word (16) and its two control bits.
const PREFIX_RECEIPT: usize = 18;
/// One digest per batch closes H's message to an evaluator (none for a depth-0 shape).
const DIGEST: usize = 32;
const TAG_CAND_TO_A: &str = "cand/to-a";
const TAG_CAND_TO_B: &str = "cand/to-b";
const TAG_SHARES_A: &str = "level-shares/a";
const TAG_SHARES_B: &str = "level-shares/b";
const TAG_SAC_RHO: &str = "sacrifice/rho";
const TAG_SAC_A: &str = "sacrifice/residual/a";
const TAG_SAC_B: &str = "sacrifice/residual/b";

/// Collision-resistant digest of one batch's level material, bound to the batch (`sh`, `base`, `n`) and to its
/// direction by `tag`. `body` is gate-major: gate, then level.
fn batch_digest(tag: &str, sh: &Shape, base: u64, n: usize, body: &[u8]) -> [u8; DIGEST] {
    let mut inp = b"hfhss/dpf-dkg3/v1/".to_vec();
    inp.extend_from_slice(tag.as_bytes());
    inp.push(0);
    for w in [sh.k_bits as u64, sh.frac_bits as u64, sh.key_payload_len() as u64, base, n as u64] {
        inp.extend_from_slice(&w.to_le_bytes());
    }
    inp.extend_from_slice(body);
    let mut d = [0u8; DIGEST];
    turboshake256(&inp, 0x1F, &mut d);
    d
}

/// Exact traffic of one batch: bytes of H's two messages, bytes each evaluator sends the other, and the number
/// of simultaneous exchanges on the evaluator link.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DkgCost {
    pub helper_to_a: usize,
    pub helper_to_b: usize,
    pub a_to_b: usize,
    pub b_to_a: usize,
    pub rounds: usize,
}

fn cost(sh: &Shape, n: usize, check: bool, batched: bool) -> DkgCost {
    let (d, l, le) = (sh.depth(), sh.payload_len, sh.key_payload_len());
    let nw = S * le;
    let n_pow = sh.degree() * sh.degree().saturating_sub(1) / 2;
    let receipt = if batched { PREFIX_RECEIPT } else { 32 + PREFIX_RECEIPT };
    let trailer = if batched && d > 0 { DIGEST } else { 0 };
    let helper_to_a = n * (16 + receipt) * d + trailer;
    // With the sacrifice, the digest of `A`'s opening follows in a second message to `B`.
    let helper_to_b = n * (helper_bytes_b(sh) - PREFIX_RECEIPT * d + receipt * d) + trailer + if check { DIGEST } else { 0 };
    // Field words one evaluator sends in the four OLE rounds. Every product runs in both orientations, so the
    // two directions carry the same count.
    let mac_words = if sh.mac_payload { l + 1 + sh.total_bits() + 2 } else { 0 };
    let ole_words = (n_pow + 6) + (2 + mac_words) + (S + le) + (1 + nw);
    let level_bytes = match (d, batched) {
        (0, _) => 0,
        // All candidates, an accept byte, the digest of the correction-word shares, an accept byte.
        (_, true) => 32 * n * d + 1 + DIGEST + 1,
        // Per level: candidates, an accept byte, the correction-word shares, an accept byte.
        (_, false) => d * (32 * n + 1 + PREFIX_RECEIPT * n + 1),
    };
    let level_rounds = if batched { 4 * d.min(1) } else { 4 * d };
    let sacrifice_rounds = if check { 2 } else { 0 };
    let residual = if check { DIGEST } else { 0 };
    let rho = if check { n * rho_bytes(sh) } else { 0 };
    // Frame agreement, masked bits, OT choices, OLE openings, the leaf correction shares.
    let link = 1 + (n * sh.total_bits()).div_ceil(8) + (n * d).div_ceil(8) + 8 * n * ole_words + 8 * n * nw + residual + level_bytes;
    DkgCost { helper_to_a, helper_to_b, a_to_b: link + rho, b_to_a: link, rounds: 8 + sacrifice_rounds + level_rounds }
}

/// Traffic of [`run_helper`] and [`run_evaluator`] for `n` gates of shape `sh`.
pub fn batch_cost(sh: &Shape, n: usize, check: bool) -> DkgCost {
    cost(sh, n, check, true)
}

/// Traffic of the level-by-level protocol this module ran before the levels were batched: H repeated both OT
/// ciphertext pairs per level (`32` bytes per gate and level to each evaluator), and the evaluators exchanged
/// candidates and correction-word shares once per level. Same keys; kept as the reference [`batch_cost`] is
/// measured against.
pub fn level_by_level_cost(sh: &Shape, n: usize, check: bool) -> DkgCost {
    cost(sh, n, check, false)
}

pub use crate::rss_direct_fss::{
    run_stitched_6round_dpf_keygen, stitched_dpf_eval, DinurLpnPrg, StitchedDpfKey,
    StitchedDpfPublic, StitchedKeygenStats,
};

/// Constant-depth stitched-tree dealer-free DPF keygen cost (`ePrint 2026/3170`, `nu = 2`):
/// strictly **7 rounds total** (`2 prep + 5 online = 7 rounds`) for any domain depth `domain_bits <= 64`,
/// with full 128-bit PRG seeds, separate 1-bit active tags, and Online Round 0 real `F_BitMul` openings.
pub fn stitched_6round_cost(domain_bits: usize, n: usize) -> DkgCost {
    let nu = 2usize.min(domain_bits).max(1);
    let n_bot = domain_bits.saturating_sub(nu);
    let n_bm0 = nu + 3 * n_bot + 1;
    // Online bytes per evaluator per gate across the 5 online rounds:
    // R0: Real Beaver `F_BitMul` openings (`ceil(n_bm0 / 8)` B + `17 * n_bm0` B)
    // R1: Top CW_0 (34 B) + LPN-PRG Z2->Z3 (32*n_bot B) + Leaf B2A (257 bits = 33 B)
    // R2: Top CW_1 (34 B if nu >= 2) + LPN-PRG Z3->Z2 (1024*n_bot B) + Leaf Beaver (16 B)
    // R3: Glue BitMul (18 B) + Bottom CW^{L,R}, f (51*n_bot B)
    // R4: Shifts M_{nu..=n} (17*(n_bot + 1) B) + W_CW (8 B)
    let r0_bytes = n_bm0.div_ceil(8) + 17 * n_bm0;
    let top_r2 = if nu >= 2 { 34 } else { 0 };
    let per_eval = r0_bytes + 126 + top_r2 + n_bot * (32 + 1024 + 51 + 17);
    // Helper commodity randomness per gate per evaluator (`deltas`, 129-bit `u0`/`rho`/`F_BitMul`, `Z2/Z3` trits, 257 `B2A`).
    let per_helper =
        domain_bits * 16 + (n_bot + 1) * 34 + (nu + 3 * n_bot + 2) * 35 + 2 * n_bot * 640 + 257 * 9 + 24;
    DkgCost {
        helper_to_a: n * per_helper,
        helper_to_b: n * per_helper,
        a_to_b: n * per_eval,
        b_to_a: n * per_eval,
        rounds: 7,
    }
}

/// H completes both sides: B's product shares and OT pad, A's OT pad. Returns the bytes for A and for B.
fn helper_gate(a: &CorrA, b: &CorrB, sh: &Shape, to_a: &mut Vec<u8>, to_b: &mut Vec<u8>) {
    for i in 0..sh.total_bits() {
        let v = b.bit_v[i] as u128;
        let uv = (a.bit_u[i] as u128) * v;
        if i < sh.ring_bits() {
            to_b.extend_from_slice(&uv.wrapping_sub(a.bit_z[i]).to_le_bytes());
            to_b.extend_from_slice(&a.bit_su[i].wrapping_mul(v).wrapping_sub(a.bit_sz[i]).to_le_bytes());
        }
        if i < sh.fp_bits() {
            to_b.extend_from_slice(&fp61_sub(uv as u64, a.bit_zfp[i]).to_le_bytes());
            to_b.extend_from_slice(&fp61_sub(fp61_mul(a.bit_sufp[i], v as u64), a.bit_szfp[i]).to_le_bytes());
        }
    }
    for (o, (p, q)) in sh.ole_dims().into_iter().enumerate() {
        for (u, z) in [(&a.ole_u[o], &a.ole_z[o]), (&a.ole_su[o], &a.ole_sz[o])] {
            for ii in 0..p {
                for jj in 0..q {
                    to_b.extend_from_slice(&fp61_sub(fp61_mul(u[ii], b.ole_v[o][jj]), z[ii * q + jj]).to_le_bytes());
                }
            }
        }
    }
    for lvl in 0..sh.depth() {
        to_b.extend_from_slice(&a.ot1_r[lvl][b.ot1_delta[lvl] as usize]);
        to_a.extend_from_slice(&b.ot2_r[lvl][a.ot2_delta[lvl] as usize]);
    }
}

fn helper_bytes_b(sh: &Shape) -> usize {
    32 * sh.ring_bits() + 16 * sh.fp_bits() + 16 * sh.ole_dims().iter().map(|(p, q)| p * q).sum::<usize>() + (16 + PREFIX_RECEIPT) * sh.depth()
}

pub(crate) fn read_u128(b: &[u8], off: &mut usize) -> u128 {
    let v = u128::from_le_bytes(b[*off..*off + 16].try_into().unwrap());
    *off += 16;
    v
}

pub(crate) fn read_fp(b: &[u8], off: &mut usize) -> Result<u64, DkgAbort> {
    let bytes = b.get(*off..).and_then(|tail| tail.get(..8)).ok_or(DkgAbort::InvalidFrame)?;
    let v = u64::from_le_bytes(bytes.try_into().unwrap());
    if v >= P61 { return Err(DkgAbort::UnreducedElement); }
    *off += 8;
    Ok(v)
}

fn read16(b: &[u8], off: &mut usize) -> [u8; 16] {
    let v: [u8; 16] = b[*off..*off + 16].try_into().unwrap();
    *off += 16;
    v
}

fn put_fps(out: &mut Vec<u8>, v: &[u64]) {
    for x in v {
        out.extend_from_slice(&x.to_le_bytes());
    }
}

fn get_fps(b: &[u8], off: &mut usize, n: usize) -> Result<Vec<u64>, DkgAbort> {
    (0..n).map(|_| read_fp(b, off)).collect()
}

pub(crate) fn pack_bits(bits: &[bool]) -> Vec<u8> {
    let mut out = vec![0u8; bits.len().div_ceil(8)];
    for (i, &b) in bits.iter().enumerate() {
        out[i / 8] |= (b as u8) << (i % 8);
    }
    out
}

pub(crate) fn unpack_bits(b: &[u8], n: usize) -> Result<Vec<bool>, DkgAbort> {
    if b.len() != n.div_ceil(8) || (n % 8 != 0 && b.last().is_some_and(|x| x >> (n % 8) != 0)) {
        return Err(DkgAbort::InvalidFrame);
    }
    Ok((0..n).map(|i| (b[i / 8] >> (i % 8)) & 1 == 1).collect())
}

// ------------------------------------------------------------------------------------------------------
// Helper role
// ------------------------------------------------------------------------------------------------------

/// `H`: derive both sides' commodity material for `n` gates starting at gate index `base` and send A's and B's
/// completions. With `check` (the evaluators' sacrifice), `H` then receives the batch's challenge seed from `B` and
/// answers with the digest of the opening `A` owes `B` ([`sacrifice`]); it receives nothing else.
pub fn run_helper(chan: &mut impl Chan3, sh: Shape, base: u64, n: usize, with_a: &[u8; 32], with_b: &[u8; 32], check: bool) {
    run_helper_with(chan, sh, base, n, with_a, with_b, check, None);
}

/// Bytes of the helper's message to `B` per gate, and the offset inside it of B's pad for OT level `lvl`.
pub fn helper_layout_b(sh: &Shape, lvl: usize) -> (usize, usize) {
    let per = helper_bytes_b(sh);
    (per, per - (16 + PREFIX_RECEIPT) * sh.depth() + 16 * lvl)
}

/// Offset, inside one gate's helper message to `B`, of B's `Z_{2^128}` share of the product for mask bit `bit`.
pub fn helper_offset_b_bit_product(sh: &Shape, bit: usize) -> usize {
    (0..bit).map(|i| (if i < sh.ring_bits() { 32 } else { 0 }) + if i < sh.fp_bits() { 16 } else { 0 }).sum()
}

/// [`run_helper`] with an optional hook that may rewrite the two messages before they are sent (a cheating helper,
/// for the malicious-helper tests).
#[allow(clippy::type_complexity)]
pub fn run_helper_with(chan: &mut impl Chan3, sh: Shape, base: u64, n: usize, with_a: &[u8; 32], with_b: &[u8; 32], check: bool, tamper: Option<&mut dyn FnMut(&mut Vec<u8>, &mut Vec<u8>)>) {
    sh.check();
    let (pka, pkb) = (PairKeys::new(with_a), PairKeys::new(with_b));
    let ggm = AesGgm::new();
    let depth = sh.depth();
    let per = par_map(n, |g| {
        let (mut ta, mut tb) = (Vec::with_capacity((16 + PREFIX_RECEIPT) * depth), Vec::with_capacity(helper_bytes_b(&sh)));
        let (mut ca, mut cb) = (Vec::with_capacity(32 * depth), Vec::with_capacity(32 * depth));
        let gate = base + g as u64;
        let (a, b) = (corr_a_local(&pka, &sh, gate), corr_b_local(&pkb, &sh, gate));
        helper_gate(&a, &b, &sh, &mut ta, &mut tb);
        prefix_receipts(&ggm, depth, [&pka, &pkb].map(|pk| prefix_input(pk, gate, depth)), &a, &b, &mut ta, &mut tb, &mut ca, &mut cb);
        (ta, tb, ca, cb)
    });
    let (mut to_a, mut to_b) = (Vec::with_capacity((16 + PREFIX_RECEIPT) * depth * n + DIGEST), Vec::with_capacity(helper_bytes_b(&sh) * n + DIGEST));
    let (mut cand_a, mut cand_b) = (Vec::with_capacity(32 * depth * n), Vec::with_capacity(32 * depth * n));
    for (ta, tb, ca, cb) in per {
        to_a.extend_from_slice(&ta);
        to_b.extend_from_slice(&tb);
        cand_a.extend_from_slice(&ca);
        cand_b.extend_from_slice(&cb);
    }
    if depth > 0 {
        to_a.extend_from_slice(&batch_digest(TAG_CAND_TO_A, &sh, base, n, &cand_a));
        to_b.extend_from_slice(&batch_digest(TAG_CAND_TO_B, &sh, base, n, &cand_b));
    }
    if let Some(f) = tamper {
        f(&mut to_a, &mut to_b);
    }
    chan.send(ROLE_A, to_a);
    chan.send(ROLE_B, to_b);
    if check {
        // `B` releases the seed only after both evaluators hold the two messages above (they have agreed on the
        // frames), so the challenges come too late to shape a share. The digest fixes the one opening `A` may send.
        let seed = chan.recv(ROLE_B);
        let reply = match <[u8; 32]>::try_from(seed.as_slice()) {
            Ok(seed) => {
                let key = derive_key(&seed, "sacrifice");
                let rho = par_map(n, |g| {
                    let gate = base + g as u64;
                    let a = corr_a_local(&pka, &sh, gate);
                    let mut out = Vec::with_capacity(rho_bytes(&sh));
                    sacrifice_rho(&sh, &sacrifice_chal(&key, &sh, gate), &a.bit_u, &a.bit_su, &a.bit_sufp, &a.ole_u, &a.ole_su, &mut out);
                    out
                })
                .concat();
                batch_digest(TAG_SAC_RHO, &sh, base, n, &rho).to_vec()
            }
            Err(_) => Vec::new(),
        };
        chan.send(ROLE_B, reply);
    }
}

// ------------------------------------------------------------------------------------------------------
// Evaluator roles
// ------------------------------------------------------------------------------------------------------

#[inline]
fn xor16(a: &[u8; 16], b: &[u8; 16]) -> [u8; 16] {
    std::array::from_fn(|i| a[i] ^ b[i])
}

#[inline]
fn split_t(mut s: [u8; 16]) -> ([u8; 16], bool) {
    let t = (s[0] & 1) != 0;
    s[0] &= 0xfe;
    (s, t)
}

fn binom(n: usize, k: usize) -> u64 {
    let mut r = 1u64;
    for i in 0..k {
        r = r * (n - i) as u64 / (i + 1) as u64;
    }
    r
}

/// Unified view of one evaluator's commodity material.
struct Corr {
    bit_mask: Vec<bool>,
    bit_z: Vec<u128>,
    bit_zfp: Vec<u64>,
    /// Shadow material: `u'` (A only; empty for B) and this party's shares of `u' v`.
    bit_smask: Vec<u128>,
    bit_sz: Vec<u128>,
    bit_smaskfp: Vec<u64>,
    bit_szfp: Vec<u64>,
    ole_smask: Vec<Vec<u64>>,
    ole_sz: Vec<Vec<u64>>,
    /// `u` (A) or `v` (B) per OLE.
    ole_mask: Vec<Vec<u64>>,
    ole_z: Vec<Vec<u64>>,
    /// Pads where this party sends an OT, and (choice pad bit, pad) where it receives one.
    ot_send_r: Vec<[[u8; 16]; 2]>,
    ot_recv: Vec<(bool, [u8; 16])>,
}

struct Ev {
    is_a: bool,
    sh: Shape,
    n: usize,
    corr: Vec<Corr>,
}

impl Ev {
    fn peer(&self) -> usize {
        if self.is_a { ROLE_B } else { ROLE_A }
    }

    /// One simultaneous exchange with the other evaluator.
    fn swap(&self, chan: &mut impl Chan3, msg: Vec<u8>) -> Vec<u8> {
        chan.swap(self.peer(), msg)
    }

    /// Commodity bit products: `x_i y_i` shares in `Z_{2^128}` (all bits) and `Fp61` (first `fp_bits`).
    #[allow(clippy::type_complexity)]
    fn bit_products(&self, chan: &mut impl Chan3, mine: &[Vec<bool>]) -> Result<(Vec<Vec<u128>>, Vec<Vec<u64>>), DkgAbort> {
        let r = self.sh.total_bits();
        let masked: Vec<bool> = (0..self.n).flat_map(|g| (0..r).map(move |i| (g, i))).map(|(g, i)| mine[g][i] ^ self.corr[g].bit_mask[i]).collect();
        let other = unpack_bits(&self.swap(chan, pack_bits(&masked)), self.n * r)?;
        let per: Vec<(Vec<u128>, Vec<u64>)> = par_map(self.n, |g| {
            let c = &self.corr[g];
            let (mut v64, mut vfp) = (Vec::with_capacity(r), Vec::with_capacity(self.sh.fp_bits()));
            for i in 0..r {
                let (me, ot) = (masked[g * r + i], other[g * r + i]);
                // A holds x' = x ^ u and u; B holds y' = y ^ v and v. x = x' + (1 - 2x') u.
                let (xp, yp) = if self.is_a { (me, ot) } else { (ot, me) };
                let sx: i64 = if xp { -1 } else { 1 };
                let sy: i64 = if yp { -1 } else { 1 };
                let mask = c.bit_mask[i] as i64;
                let sign_uv = sx * sy;
                let lin = if self.is_a { (yp as i64) * sx * mask + (xp & yp) as i64 } else { (xp as i64) * sy * mask };
                if i < self.sh.ring_bits() {
                    v64.push((lin as i128 as u128).wrapping_add((sign_uv as i128 as u128).wrapping_mul(c.bit_z[i])));
                }
                if i < self.sh.fp_bits() {
                    let lf = if lin < 0 { fp61_sub(0, (-lin) as u64) } else { lin as u64 };
                    let z = if sign_uv < 0 { fp61_sub(0, c.bit_zfp[i]) } else { c.bit_zfp[i] };
                    vfp.push(fp61_add(lf, z));
                }
            }
            (v64, vfp)
        });
        let (s64, sfp): (Vec<Vec<u128>>, Vec<Vec<u64>>) = per.into_iter().unzip();
        Ok((s64, sfp))
    }

    /// One round of OLEs: `items[(gate, ole_index)] = my vector`. Returns my shares of each outer product.
    fn oles(&self, chan: &mut impl Chan3, items: &[(usize, usize, Vec<u64>)]) -> Result<Vec<Vec<u64>>, DkgAbort> {
        let dims = self.sh.ole_dims();
        let mut msg = Vec::new();
        for (g, o, x) in items {
            let m = &self.corr[*g].ole_mask[*o];
            assert_eq!(x.len(), m.len());
            put_fps(&mut msg, &x.iter().zip(m).map(|(&a, &b)| fp61_sub(a, b)).collect::<Vec<_>>());
        }
        let other = self.swap(chan, msg);
        // Offset of each item's peer half: B sends `q` words per item to A, A sends `p` words to B.
        let mut starts = Vec::with_capacity(items.len());
        let mut off = 0;
        for (_, o, _) in items {
            starts.push(off);
            off += 8 * if self.is_a { dims[*o].1 } else { dims[*o].0 };
        }
        if off != other.len() { return Err(DkgAbort::InvalidFrame); }
        par_map(items.len(), |it| {
            let (g, o, x) = &items[it];
            let (p, q) = dims[*o];
            let c = &self.corr[*g];
            let mut off = starts[it];
            Ok(if self.is_a {
                // A: x_i e_j + z_A.
                let e = get_fps(&other, &mut off, q)?;
                (0..p * q).map(|ij| fp61_add(fp61_mul(x[ij / q], e[ij % q]), c.ole_z[*o][ij])).collect()
            } else {
                // B: d_i v_j + z_B.
                let d = get_fps(&other, &mut off, p)?;
                (0..p * q).map(|ij| fp61_add(fp61_mul(d[ij / q], c.ole_mask[*o][ij % q]), c.ole_z[*o][ij])).collect()
            })
        }).into_iter().collect()
    }
}

/// The sacrifice of the helper's commodity correlations failed: some product or OLE share it sent is wrong.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DkgAbort {
    InvalidFrame,
    UnreducedElement,
    SacrificeFailed,
    CandidateMismatch,
}

/// Seed of one batch's sacrifice challenges, from the evaluators' pair seed. `B` hands it to the helper once both
/// evaluators hold the helper's messages for the batch; seeds of other batches stay unknown to it.
fn sacrifice_seed(with_peer: &[u8; 32], sh: &Shape, base: u64, n: usize) -> [u8; 32] {
    let mut inp = b"hfhss/dpf-dkg3/v1/sacrifice-seed".to_vec();
    inp.push(0);
    inp.extend_from_slice(with_peer);
    for w in [sh.k_bits as u64, sh.frac_bits as u64, sh.key_payload_len() as u64, sh.total_bits() as u64, base, n as u64] {
        inp.extend_from_slice(&w.to_le_bytes());
    }
    let mut s = [0u8; 32];
    turboshake256(&inp, 0x1F, &mut s);
    s
}

/// One gate's sacrifice challenges: `(t, w)` per bit product in each ring, `t` per OLE and `w` per OLE entry. The
/// whole residual `t z - z' - rho v` of every item, shadow included, carries its own weight `w`, so errors in different
/// items (shadows too) cannot cancel.
struct SacChal {
    t_ring: Vec<(u128, u128)>,
    t_fp: Vec<(u64, u64)>,
    t_ole: Vec<u64>,
    w_ole: Vec<Vec<u64>>,
}

fn sacrifice_chal(key: &Aes128, sh: &Shape, gate: u64) -> SacChal {
    let mut x = Xof::new(key, gate);
    let dims = sh.ole_dims();
    let t_ring = (0..sh.ring_bits()).map(|_| (x.u128(), x.u128())).collect();
    let t_fp = (0..sh.fp_bits()).map(|_| (x.fp(), x.fp())).collect();
    let t_ole = dims.iter().map(|_| x.fp()).collect();
    let w_ole = dims.iter().map(|&(p, q)| (0..p * q).map(|_| x.fp()).collect()).collect();
    SacChal { t_ring, t_fp, t_ole, w_ole }
}

/// Bytes of `A`'s sacrifice opening per gate.
fn rho_bytes(sh: &Shape) -> usize {
    16 * sh.ring_bits() + 8 * (sh.fp_bits() + sh.ole_dims().iter().map(|d| d.0).sum::<usize>())
}

/// `A`'s sacrifice opening `rho = t u - u'` for one gate: per ring bit product (16 bytes), per `Fp61` bit product (8),
/// per OLE row (8). `A` computes it from its commodity half; the helper, which dealt that half, computes the same
/// bytes once it has the challenges.
#[allow(clippy::too_many_arguments)]
fn sacrifice_rho(sh: &Shape, ch: &SacChal, bit_u: &[bool], bit_su: &[u128], bit_sufp: &[u64], ole_u: &[Vec<u64>], ole_su: &[Vec<u64>], out: &mut Vec<u8>) {
    for i in 0..sh.ring_bits() {
        out.extend_from_slice(&ch.t_ring[i].0.wrapping_mul(bit_u[i] as u128).wrapping_sub(bit_su[i]).to_le_bytes());
    }
    for i in 0..sh.fp_bits() {
        out.extend_from_slice(&fp61_sub(fp61_mul(ch.t_fp[i].0, bit_u[i] as u64), bit_sufp[i]).to_le_bytes());
    }
    for (o, &(p, _)) in sh.ole_dims().iter().enumerate() {
        for ii in 0..p {
            out.extend_from_slice(&fp61_sub(fp61_mul(ch.t_ole[o], ole_u[o][ii]), ole_su[o][ii]).to_le_bytes());
        }
    }
}

/// Sacrifice every commodity correlation the helper completed against its shadow (Beaver-style, as in SPDZ):
/// for a correlation `(u, v, z = u v + delta)` and its shadow `(u', v, z' = u' v + delta')` the pair draws `t` from
/// its own seed, `A` opens `rho = t u - u'`, and `t z - z' - rho v = t delta - delta'` must vanish. Each item (each
/// bit product, each OLE entry) has its own `t` and its whole residual its own weight `w`, so errors in different
/// items, shadows included, cannot cancel. In `Fp61` any nonzero error in a main or shadow share passes with
/// probability at most `2 / p61` per batch. In `Z_{2^128}` an error `delta` in a main share with `v_2(delta) < R` (one
/// that changes the mask mod `2^R`) passes with probability at most `2^-(128 - R)`; an error confined to a shadow
/// share or to bits `>= R` does not affect any output and is caught with probability `1 - 2^-(128 - v_2)`.
///
/// `B`'s residual is `t z_B - z'_B - rho v`: for an opening `rho + eps` it moves by `eps v`, so anything `B` reveals
/// about it, the accept bit included, would tell `A` about `B`'s pads `v` (with `eps_i = 2^(k_i) / w_i` the old
/// cleartext residual carried one pad bit per targeted item). Two rules close that:
/// - **`rho` is bound by the helper.** `B` releases the batch's challenge seed to `H` ([`sacrifice_seed`]), `H`
///   recomputes `rho` from the commodity half it dealt `A` and sends `B` its digest, and `B` computes a residual only
///   for an opening with that digest. If `A` is the corrupt custodian, `H` is honest and `rho` is the honest opening,
///   for which `B`'s residual is minus `A`'s own. If `H` is corrupt, `A` is honest and a wrong digest is an abort that
///   depends on nothing private. `H` gets the challenges after both of its messages are delivered and sees no
///   residual.
/// - **No residual travels.** Each side sends a digest of its residual labelled with its role and the batch and
///   compares the peer's with the digest of the negated own residual, so a peer that waits for the other digest and
///   sends it back fails the comparison.
fn sacrifice(chan: &mut impl Chan3, ev: &Ev, with_peer: &[u8; 32], base: u64, cheat: Option<EvalCheat>) -> Result<(), DkgAbort> {
    let sh = ev.sh;
    let (r, fpb, dims) = (sh.ring_bits(), sh.fp_bits(), sh.ole_dims());
    let seed = sacrifice_seed(with_peer, &sh, base, ev.n);
    let key = derive_key(&seed, "sacrifice");
    let chs: Vec<SacChal> = (0..ev.n).map(|gi| sacrifice_chal(&key, &sh, base + gi as u64)).collect();
    let (mut res_ring, mut res_fp) = (0u128, 0u64);
    if ev.is_a {
        let mut msg = Vec::with_capacity(ev.n * rho_bytes(&sh));
        for (gi, c) in ev.corr.iter().enumerate() {
            let ch = &chs[gi];
            sacrifice_rho(&sh, ch, &c.bit_mask, &c.bit_smask, &c.bit_smaskfp, &c.ole_mask, &c.ole_smask, &mut msg);
            for i in 0..r {
                let (t, w) = ch.t_ring[i];
                res_ring = res_ring.wrapping_add(w.wrapping_mul(t.wrapping_mul(c.bit_z[i]).wrapping_sub(c.bit_sz[i])));
            }
            for i in 0..fpb {
                let (t, w) = ch.t_fp[i];
                res_fp = fp61_add(res_fp, fp61_mul(w, fp61_sub(fp61_mul(t, c.bit_zfp[i]), c.bit_szfp[i])));
            }
            for (o, &(p, q)) in dims.iter().enumerate() {
                for e in 0..p * q {
                    res_fp = fp61_add(res_fp, fp61_mul(ch.w_ole[o][e], fp61_sub(fp61_mul(ch.t_ole[o], c.ole_z[o][e]), c.ole_sz[o][e])));
                }
            }
        }
        if cheat == Some(EvalCheat::RushSacrifice { bad_rho: true }) {
            msg[0] ^= 1;
        }
        ev.swap(chan, msg);
    } else {
        chan.send(ROLE_H, seed.to_vec());
        let rho = ev.swap(chan, Vec::new());
        let bound = chan.recv(ROLE_H);
        if rho.len() != ev.n * rho_bytes(&sh) || bound[..] != batch_digest(TAG_SAC_RHO, &sh, base, ev.n, &rho)[..] {
            // Not the opening the commodity defines: no residual is computed. The empty message ends the peer's wait.
            let _ = ev.swap(chan, Vec::new());
            return Err(DkgAbort::SacrificeFailed);
        }
        let mut off = 0;
        for (gi, c) in ev.corr.iter().enumerate() {
            let ch = &chs[gi];
            for i in 0..r {
                let (t, w) = ch.t_ring[i];
                let rh = read_u128(&rho, &mut off);
                let v = c.bit_mask[i] as u128;
                res_ring = res_ring.wrapping_add(w.wrapping_mul(t.wrapping_mul(c.bit_z[i]).wrapping_sub(c.bit_sz[i]).wrapping_sub(rh.wrapping_mul(v))));
            }
            for i in 0..fpb {
                let (t, w) = ch.t_fp[i];
                let rh = read_fp(&rho, &mut off)?;
                let v = c.bit_mask[i] as u64;
                res_fp = fp61_add(res_fp, fp61_mul(w, fp61_sub(fp61_sub(fp61_mul(t, c.bit_zfp[i]), c.bit_szfp[i]), fp61_mul(rh, v))));
            }
            for (o, &(p, q)) in dims.iter().enumerate() {
                let rh = get_fps(&rho, &mut off, p)?;
                for e in 0..p * q {
                    let term = fp61_sub(fp61_sub(fp61_mul(ch.t_ole[o], c.ole_z[o][e]), c.ole_sz[o][e]), fp61_mul(rh[e / q], c.ole_mask[o][e % q]));
                    res_fp = fp61_add(res_fp, fp61_mul(ch.w_ole[o][e], term));
                }
            }
        }
        assert_eq!(off, rho.len(), "sacrifice message length");
    }
    let body = |ring: u128, fp: u64| {
        let mut b = ring.to_le_bytes().to_vec();
        b.extend_from_slice(&fp.to_le_bytes());
        b
    };
    let (my_tag, peer_tag) = if ev.is_a { (TAG_SAC_A, TAG_SAC_B) } else { (TAG_SAC_B, TAG_SAC_A) };
    let mine = batch_digest(my_tag, &sh, base, ev.n, &body(res_ring, res_fp)).to_vec();
    let want = batch_digest(peer_tag, &sh, base, ev.n, &body(res_ring.wrapping_neg(), fp61_sub(0, res_fp)));
    let theirs = if matches!(cheat, Some(EvalCheat::RushSacrifice { .. })) {
        let got = chan.recv(ev.peer());
        chan.send(ev.peer(), got.clone());
        got
    } else {
        ev.swap(chan, mine)
    };
    if theirs[..] == want[..] {
        Ok(())
    } else {
        Err(DkgAbort::SacrificeFailed)
    }
}

pub(crate) fn agree_on_frame<T>(chan: &mut impl Chan3, peer: usize, result: Result<T, DkgAbort>) -> Result<T, DkgAbort> {
    let code = match &result { Ok(_) => 0, Err(DkgAbort::UnreducedElement) => 1, Err(_) => 2 };
    let other = chan.swap(peer, vec![code]);
    match other.as_slice() {
        [0] => result,
        [1] => Err(DkgAbort::UnreducedElement),
        _ => Err(DkgAbort::InvalidFrame),
    }
}

/// `A` or `B`: generate `n` spline correlations of shape `sh`, gate indices `base..base + n`. With `check`, every
/// commodity product and OLE the helper completed is sacrificed against its shadow under challenges from the
/// `A`-`B` seed, and a wrong one aborts ([`DkgAbort`]). `check = false` is the weakened protocol the tests compare
/// against.
/// Test only: evaluator `A`, in the run with gate base `.0`, flips a bit of its OT candidate `.2` at GGM level `.1`
/// so both receiver choices exercise the same rejection path.
#[cfg(test)]
static OT_CHEAT: std::sync::Mutex<Option<(u64, usize, usize)>> = std::sync::Mutex::new(None);


pub fn run_evaluator(chan: &mut impl Chan3, g: &AesGgm, sh: Shape, base: u64, n: usize, seeds: Seeds, check: bool) -> Result<Vec<GateShare>, DkgAbort> {
    run_evaluator_with(chan, g, sh, base, n, seeds, check, None)
}

/// [`run_evaluator`] with an optional deviation of this evaluator ([`EvalCheat`], for the corrupt-evaluator tests).
#[allow(clippy::too_many_arguments)]
pub fn run_evaluator_with(chan: &mut impl Chan3, g: &AesGgm, sh: Shape, base: u64, n: usize, seeds: Seeds, check: bool, cheat: Option<EvalCheat>) -> Result<Vec<GateShare>, DkgAbort> {
    sh.check();
    let (is_a, own, with_h, with_peer, kshare) = match seeds {
        Seeds::A { own, with_h, with_peer, mac_key_share } => (true, own, with_h, with_peer, mac_key_share),
        Seeds::B { own, with_h, with_peer, mac_key_share } => (false, own, with_h, with_peer, mac_key_share),
        Seeds::H { .. } => panic!("run_helper serves the helper role"),
    };
    let pk = PairKeys::new(&with_h);
    let own_key = derive_key(&own, "own");
    let (r, f, l, depth, deg) = (sh.ring_bits(), sh.frac_bits, sh.payload_len, sh.depth(), sh.degree());
    let le = sh.key_payload_len();

    // Commodity material: local half from the pair seed, the rest from H.
    let from_h = chan.recv(ROLE_H);
    let per_msg = if is_a { (16 + PREFIX_RECEIPT) * depth } else { helper_bytes_b(&sh) };
    let trailer = if depth > 0 { DIGEST } else { 0 };
    let parsed = (|| {
        if from_h.len() != n * per_msg + trailer { return Err(DkgAbort::InvalidFrame); }
        par_map(n, |gi| {
            let gate = base + gi as u64;
            let mut off = gi * per_msg;
            if is_a {
                let mut c = corr_a_local(&pk, &sh, gate);
                c.ot2_rd = (0..depth).map(|_| read16(&from_h, &mut off)).collect();
                Ok(Corr {
                    bit_mask: c.bit_u,
                    bit_z: c.bit_z,
                    bit_zfp: c.bit_zfp,
                    bit_smask: c.bit_su,
                    bit_sz: c.bit_sz,
                    bit_smaskfp: c.bit_sufp,
                    bit_szfp: c.bit_szfp,
                    ole_smask: c.ole_su,
                    ole_sz: c.ole_sz,
                    ole_mask: c.ole_u,
                    ole_z: c.ole_z,
                    ot_send_r: c.ot1_r,
                    ot_recv: c.ot2_delta.into_iter().zip(c.ot2_rd).collect(),
                })
            } else {
                let mut c = corr_b_local(&pk, &sh, gate);
                for i in 0..sh.total_bits() {
                    if i < sh.ring_bits() {
                        c.bit_z.push(read_u128(&from_h, &mut off));
                        c.bit_sz.push(read_u128(&from_h, &mut off));
                    }
                    if i < sh.fp_bits() {
                        c.bit_zfp.push(read_fp(&from_h, &mut off)?);
                        c.bit_szfp.push(read_fp(&from_h, &mut off)?);
                    }
                }
                for (p, q) in sh.ole_dims() {
                    c.ole_z.push(get_fps(&from_h, &mut off, p * q)?);
                    c.ole_sz.push(get_fps(&from_h, &mut off, p * q)?);
                }
                c.ot1_rd = (0..depth).map(|_| read16(&from_h, &mut off)).collect();
                Ok(Corr {
                    bit_mask: c.bit_v,
                    bit_z: c.bit_z,
                    bit_zfp: c.bit_zfp,
                    bit_smask: Vec::new(),
                    bit_sz: c.bit_sz,
                    bit_smaskfp: Vec::new(),
                    bit_szfp: c.bit_szfp,
                    ole_smask: Vec::new(),
                    ole_sz: c.ole_sz,
                    ole_mask: c.ole_v,
                    ole_z: c.ole_z,
                    ot_send_r: c.ot2_r,
                    ot_recv: c.ot1_delta.into_iter().zip(c.ot1_rd).collect(),
                })
            }
        }).into_iter().collect::<Result<Vec<_>, DkgAbort>>()
    })();
    let peer = if is_a { ROLE_B } else { ROLE_A };
    let corr = agree_on_frame(chan, peer, parsed)?;
    let ev = Ev { is_a, sh, n, corr };
    if check {
        sacrifice(chan, &ev, &with_peer, base, cheat)?;
    }

    // Private inputs: mask bits, root seed, selection masks.
    let mut bits = Vec::with_capacity(n);
    let mut roots = Vec::with_capacity(n);
    let translation_key = derive_key(&with_peer, "private-prefix-translation/v1");
    let mut translations = Vec::with_capacity(n);
    let mut prefix = Vec::with_capacity(n);
    let mut rho_fp = Vec::with_capacity(n);
    for gi in 0..n as u64 {
        let gate = base + gi;
        let mut xo = Xof::new(&own_key, gate);
        let mut local_bits: Vec<_> = (0..sh.total_bits()).map(|_| xo.bit()).collect();
        let tree = prefix_input(&pk, gate, depth);
        let mut blind = Xof::new(&translation_key, gate);
        let [ma, mb] = std::array::from_fn(|_| blind.u128() as usize & ((1 << depth) - 1));
        let mut actual = tree.bits ^ if is_a { ma } else { mb };
        if let Some(EvalCheat::FlipPointBit { gate: cg, bit }) = cheat {
            if cg as u64 == gi {
                actual ^= 1 << bit;
            }
        }
        for j in 0..depth { local_bits[f + VDPF_LEAF_BITS + j] = (actual >> j) & 1 != 0; }
        rho_fp.push(xo.fp());
        bits.push(local_bits);
        roots.push(tree.root);
        translations.push((ma ^ mb) as u32);
        prefix.push(tree);
    }

    let (b64, bfp) = ev.bit_products(chan, &bits)?;
    let lvl_bit = |gate: usize, lvl: usize| (prefix[gate].bits >> (depth - 1 - lvl)) & 1 != 0;
    let choices: Vec<bool> = (0..n).flat_map(|gi| (0..depth).map(move |lvl| (gi, lvl))).map(|(gi, lvl)| lvl_bit(gi, lvl) ^ ev.corr[gi].ot_recv[lvl].0).collect();
    let their_choices = unpack_bits(&ev.swap(chan, pack_bits(&choices)), n * depth)?;
    let arith128 = |gi: usize, i: usize| (bits[gi][i] as u128).wrapping_sub(b64[gi][i].wrapping_mul(2));
    let arithfp = |gi: usize, i: usize| {
        let b = fp61_sub(bits[gi][i] as u64, fp61_add(bfp[gi][i], bfp[gi][i]));
        match cheat {
            Some(EvalCheat::ShiftBitShare { gate, bit, delta }) if (gate, bit) == (gi, i) => fp61_add(b, delta),
            _ => b,
        }
    };
    let rmask: u128 = (1u128 << r) - 1;
    let mut r_share = Vec::with_capacity(n);
    let mut r_fp = Vec::with_capacity(n);
    let mut u_fp: Vec<u64> = Vec::with_capacity(n);
    let mut lpow: Vec<Vec<u64>> = Vec::with_capacity(n);
    let mut slot_bits: Vec<[u64; 3]> = Vec::with_capacity(n);
    // With a MAC-carrying payload: `w = (every mask bit, rho)`, authenticated under `k` by the two `k (x) w` OLEs.
    let tb = sh.total_bits();
    let mut wv: Vec<Vec<u64>> = Vec::with_capacity(n);
    for gi in 0..n {
        let mut acc = 0u128;
        for i in 0..f {
            acc = acc.wrapping_add(arith128(gi, i) << i);
        }
        for j in 0..sh.k_bits {
            acc = acc.wrapping_sub(arith128(gi, f + j) << (f + j));
        }
        r_share.push((acc & rmask) as u32);
        let mut lv = 0u64;
        for i in 0..f {
            lv = fp61_add(lv, fp61_mul(arithfp(gi, i), 1u64 << i));
        }
        let mut u0 = lv;
        for j in 0..sh.k_bits {
            u0 = fp61_sub(u0, fp61_mul(arithfp(gi, f + j), 1u64 << (f + j)));
        }
        r_fp.push(u0);
        let mut uu = u0;
        let mut hi = is_a as u64;
        for j in 0..sh.u_hi_bits {
            hi = fp61_add(hi, fp61_mul(arithfp(gi, r + j), 1u64 << j));
        }
        uu = fp61_add(uu, fp61_mul(hi, 1u64 << r));
        u_fp.push(uu);
        let mut pw = vec![1u64; deg + 1];
        for m in 1..=deg {
            pw[m] = fp61_mul(pw[m - 1], lv);
        }
        lpow.push(pw);
        slot_bits.push([arithfp(gi, f), arithfp(gi, f + 1), arithfp(gi, f + 2)]);
        wv.push((0..tb).map(|i| arithfp(gi, i)).chain([rho_fp[gi]]).collect());
    }

    // 2. Payload powers and pairwise slot-bit products (one OLE round).
    let n_pow = deg * deg.saturating_sub(1) / 2;
    let mut items = Vec::new();
    for gi in 0..n {
        let mut o = 0;
        for m in 2..=deg {
            for j in 1..m {
                let v = if is_a { lpow[gi][j] } else { lpow[gi][m - j] };
                items.push((gi, o, vec![v]));
                o += 1;
            }
        }
        let b = slot_bits[gi];
        for (x, y) in [(0, 1), (0, 2), (1, 2)] {
            // x*y = x_A y_A + x_B y_B + OLE(x_A, y_B) + OLE(y_A, x_B).
            items.push((gi, o, vec![if is_a { b[x] } else { b[y] }]));
            items.push((gi, o + 1, vec![if is_a { b[y] } else { b[x] }]));
            o += 2;
        }
    }
    let res = ev.oles(chan, &items)?;
    let per = n_pow + 6;
    let mut beta: Vec<Vec<u64>> = Vec::with_capacity(n);
    let mut mono: Vec<[u64; 8]> = Vec::with_capacity(n);
    for gi in 0..n {
        let rr = &res[gi * per..(gi + 1) * per];
        let mut bt = vec![0u64; l];
        bt[0] = is_a as u64;
        bt[1] = lpow[gi][1];
        let mut o = 0;
        for m in 2..=deg {
            // Local terms: A's l_A^m, B's l_B^m.
            let mut v = lpow[gi][m];
            for j in 1..m {
                v = fp61_add(v, fp61_mul(binom(m, j) % P61, rr[o][0]));
                o += 1;
            }
            bt[m] = v;
        }
        beta.push(bt);
        let b = slot_bits[gi];
        let local = |x: usize, y: usize| fp61_mul(b[x], b[y]);
        let p01 = fp61_add(local(0, 1), fp61_add(rr[o][0], rr[o + 1][0]));
        let p02 = fp61_add(local(0, 2), fp61_add(rr[o + 2][0], rr[o + 3][0]));
        let p12 = fp61_add(local(1, 2), fp61_add(rr[o + 4][0], rr[o + 5][0]));
        mono.push([is_a as u64, b[0], b[1], p01, b[2], p02, p12, 0]);
    }

    // 3. Triple product b0 b1 b2 = p01 * b2.
    // (and, for a MAC-carrying payload, k beta = k_A beta_A + k_B beta_B + OLE(k_A, beta_B) + OLE(beta_A, k_B)).
    let per3 = if sh.mac_payload { 6 } else { 2 };
    let mut items = Vec::new();
    for gi in 0..n {
        let (p01, b2) = (mono[gi][3], mono[gi][4]);
        items.push((gi, n_pow + 6, vec![if is_a { p01 } else { b2 }]));
        items.push((gi, n_pow + 7, vec![if is_a { b2 } else { p01 }]));
        if sh.mac_payload {
            items.push((gi, n_pow + 8, if is_a { vec![kshare] } else { beta[gi].clone() }));
            items.push((gi, n_pow + 9, if is_a { beta[gi].clone() } else { vec![kshare] }));
            items.push((gi, n_pow + 10, if is_a { vec![kshare] } else { wv[gi].clone() }));
            items.push((gi, n_pow + 11, if is_a { wv[gi].clone() } else { vec![kshare] }));
        }
    }
    let res = ev.oles(chan, &items)?;
    let mut u_mac: Vec<u64> = Vec::with_capacity(n);
    let mut bit_mac: Vec<Vec<u64>> = Vec::with_capacity(n);
    let mut rho_mac: Vec<u64> = Vec::with_capacity(n);
    for gi in 0..n {
        let rr = &res[per3 * gi..per3 * (gi + 1)];
        let (p01, b2) = (mono[gi][3], mono[gi][4]);
        mono[gi][7] = fp61_add(fp61_mul(p01, b2), fp61_add(rr[0][0], rr[1][0]));
        if sh.mac_payload {
            let kb: Vec<u64> = (0..l).map(|m| fp61_add(fp61_mul(kshare, beta[gi][m]), fp61_add(rr[2][m], rr[3][m]))).collect();
            beta[gi].extend(kb);
            // Shares of `k w`; `k u` is the combination of them that `u` is of the bits, plus `k 2^R` for the constant.
            let mut wm: Vec<u64> = (0..=tb).map(|i| fp61_add(fp61_mul(kshare, wv[gi][i]), fp61_add(rr[4][i], rr[5][i]))).collect();
            let mut um = fp61_mul(kshare, 1u64 << r);
            for (i, &m) in wm[..tb].iter().enumerate() {
                let t = fp61_mul(m, 1u64 << i);
                um = if (f..r).contains(&i) { fp61_sub(um, t) } else { fp61_add(um, t) };
            }
            u_mac.push(um);
            rho_mac.push(wm.pop().unwrap());
            bit_mac.push(wm);
        } else {
            u_mac.push(0);
            rho_mac.push(0);
            bit_mac.push(Vec::new());
        }
    }
    // One-hot over the leaf slots: e[s] = prod_i (s_i ? b_i : 1 - b_i), expanded over the monomials.
    let onehot: Vec<[u64; S]> = (0..n)
        .map(|gi| {
            std::array::from_fn(|s| {
                let mut acc = 0u64;
                for sub in 0..8usize {
                    // coefficient: prod_{i in sub} (s_i ? 1 : -1) * prod_{i not in sub} (s_i ? 0 : 1)
                    let mut coef: i64 = 1;
                    for i in 0..3 {
                        let si = (s >> i) & 1 == 1;
                        if (sub >> i) & 1 == 1 {
                            coef *= if si { 1 } else { -1 };
                        } else if si {
                            coef = 0;
                        }
                    }
                    let t = mono[gi][sub];
                    acc = match coef {
                        1 => fp61_add(acc, t),
                        -1 => fp61_sub(acc, t),
                        _ => acc,
                    };
                }
                acc
            })
        })
        .collect();

    // 4. T0 = onehot (x) beta.
    let o_t0 = n_pow + 8 + if sh.mac_payload { 4 } else { 0 };
    let mut items = Vec::new();
    for gi in 0..n {
        if is_a {
            items.push((gi, o_t0, onehot[gi].to_vec()));
            items.push((gi, o_t0 + 1, beta[gi].clone()));
        } else {
            items.push((gi, o_t0, beta[gi].clone()));
            items.push((gi, o_t0 + 1, onehot[gi].to_vec()));
        }
    }
    let res = ev.oles(chan, &items)?;
    let t0: Vec<Vec<u64>> = (0..n)
        .map(|gi| {
            let (r1, r2) = (&res[2 * gi], &res[2 * gi + 1]);
            (0..S * le)
                .map(|idx| {
                    let (s, m) = (idx / le, idx % le);
                    // r1: (S x L) outer product e_A (x) beta_B; r2: (L x S) beta_A (x) e_B.
                    let local = fp61_mul(onehot[gi][s], beta[gi][m]);
                    fp61_add(local, fp61_add(r1[s * le + m], r2[m * S + s]))
                })
                .collect()
        })
        .collect();

    // 5. GGM levels over the full trees. H's message carries the correction word of every level, so each evaluator
    // expands its whole tree before any level exchange. The OT candidates of all levels then go out in one message
    // (checked against H's digest), and the shares of the correction words that the OTs produce are compared with
    // H's words through one digest: an evaluator knows what the other's shares must be, H's word xor its own.
    let h_cw = |gi: usize, lvl: usize| {
        let start = (gi + 1) * per_msg - (depth - lvl) * PREFIX_RECEIPT;
        &from_h[start..start + PREFIX_RECEIPT]
    };
    let mut seeds_v: Vec<Vec<[u8; 16]>> = roots.iter().map(|&s| vec![s]).collect();
    let mut ts_v: Vec<Vec<bool>> = (0..n).map(|_| vec![!is_a]).collect();
    let mut s_cw: Vec<Vec<[u8; 16]>> = vec![Vec::with_capacity(depth); n];
    let mut t_packed = vec![0u64; n];
    let mut cand_msg = vec![0u8; 32 * n * depth];
    let mut t_shares = vec![0u8; 2 * n * depth];
    for lvl in 0..depth {
        // Children of every node, this party's XOR aggregates, and the next level under H's correction word.
        let step: Vec<(Aggregate, Vec<[u8; 16]>, Vec<bool>)> = par_map(n, |gi| {
            let (kids, agg) = expand_level(g, &seeds_v[gi]);
            let r = h_cw(gi, lvl);
            let cw: [u8; 16] = r[..16].try_into().unwrap();
            let (ns, nt) = advance_level(&kids, &ts_v[gi], &cw, r[16] & 1 == 1, r[17] & 1 == 1);
            (agg, ns, nt)
        });
        for (gi, (agg, ns, nt)) in step.into_iter().enumerate() {
            let mb = lvl_bit(gi, lvl);
            let e = their_choices[gi * depth + lvl] as usize;
            let at = gi * depth + lvl;
            let pair = candidates(agg, mb as usize, &prefix[gi].masks[lvl], &ev.corr[gi].ot_send_r[lvl], e);
            #[allow(unused_mut)]
            for (j, mut cand) in pair.into_iter().enumerate() {
                #[cfg(test)]
                if is_a {
                    if let Some((b, l, c)) = *OT_CHEAT.lock().unwrap() {
                        if b == base && l == lvl && c == j {
                            cand[0] ^= 1;
                        }
                    }
                }
                cand_msg[32 * at + 16 * j..32 * at + 16 * (j + 1)].copy_from_slice(&cand);
            }
            t_shares[2 * at] = (agg.2 ^ mb ^ is_a) as u8;
            t_shares[2 * at + 1] = (agg.3 ^ mb) as u8;
            let r = h_cw(gi, lvl);
            t_packed[gi] |= (((r[16] & 1) as u64) << (2 * lvl)) | (((r[17] & 1) as u64) << (2 * lvl + 1));
            s_cw[gi].push(r[..16].try_into().unwrap());
            seeds_v[gi] = ns;
            ts_v[gi] = nt;
        }
    }
    if depth > 0 {
        let (cand_tag, my_tag, peer_tag) = if is_a { (TAG_CAND_TO_A, TAG_SHARES_A, TAG_SHARES_B) } else { (TAG_CAND_TO_B, TAG_SHARES_B, TAG_SHARES_A) };
        let other = ev.swap(chan, cand_msg);
        let ok = other.len() == 32 * n * depth && batch_digest(cand_tag, &sh, base, n, &other)[..] == from_h[n * per_msg..];
        let peer_ok = ev.swap(chan, vec![ok as u8]);
        if !ok || peer_ok != [1] { return Err(DkgAbort::CandidateMismatch); }
        // Receive: M_{my_bit} xor r_delta = peer's aggregate on side not-alpha, under the peer's mask. My share of
        // the level's correction word and control bits, and the share the peer must hold if H's word is the true one.
        let mut shares = Vec::with_capacity(PREFIX_RECEIPT * n * depth);
        let mut peer_shares = Vec::with_capacity(PREFIX_RECEIPT * n * depth);
        for gi in 0..n {
            for lvl in 0..depth {
                let at = gi * depth + lvl;
                let mut o = 32 * at + 16 * lvl_bit(gi, lvl) as usize;
                let got = xor16(&read16(&other, &mut o), &ev.corr[gi].ot_recv[lvl].1);
                let start = shares.len();
                shares.extend_from_slice(&xor16(&got, &prefix[gi].masks[lvl]));
                shares.extend_from_slice(&t_shares[2 * at..2 * at + 2]);
                let r = h_cw(gi, lvl);
                peer_shares.extend((0..PREFIX_RECEIPT).map(|i| shares[start + i] ^ r[i]));
            }
        }
        let theirs = ev.swap(chan, batch_digest(my_tag, &sh, base, n, &shares).to_vec());
        let ok = theirs == batch_digest(peer_tag, &sh, base, n, &peer_shares);
        let peer_ok = ev.swap(chan, vec![ok as u8]);
        if !ok || peer_ok != [1] { return Err(DkgAbort::CandidateMismatch); }
    }

    // 6. Leaf: aggregates of leaf words and control bits, then cw = sigma * (T0 -+ C).
    let nw = S * le;
    let leaf: Vec<(Vec<u64>, u64)> = par_map(n, |gi| {
        let (mut blk, mut tmp) = (Vec::new(), Vec::new());
        let mut c = vec![0u64; nw];
        let mut tau = 0u64;
        for seed in &seeds_v[gi] {
            for i in 0..nw {
                let mut b = *seed;
                let ctr = (i as u32).to_le_bytes();
                for j in 0..4 {
                    b[12 + j] ^= ctr[j];
                }
                blk.push(b);
            }
        }
        g.leaf.mmo_blocks(&mut blk, &mut tmp);
        for (li, &t) in ts_v[gi].iter().enumerate() {
            for i in 0..nw {
                c[i] = fp61_add(c[i], fp61_reduce128(u128::from_le_bytes(blk[li * nw + i])));
            }
            tau += t as u64;
        }
        let w: Vec<u64> = (0..nw).map(|i| if is_a { fp61_sub(t0[gi][i], c[i]) } else { fp61_add(t0[gi][i], c[i]) }).collect();
        (w, if is_a { tau } else { fp61_sub(0, tau) })
    });
    let (w_share, sigma): (Vec<Vec<u64>>, Vec<u64>) = leaf.into_iter().unzip();
    let o_sw = o_t0 + 2;
    let mut items = Vec::new();
    for gi in 0..n {
        if is_a {
            items.push((gi, o_sw, vec![sigma[gi]]));
            items.push((gi, o_sw + 1, w_share[gi].clone()));
        } else {
            items.push((gi, o_sw, w_share[gi].clone()));
            items.push((gi, o_sw + 1, vec![sigma[gi]]));
        }
    }
    let res = ev.oles(chan, &items)?;
    let mut cw_share = Vec::with_capacity(8 * nw * n);
    for gi in 0..n {
        for i in 0..nw {
            let local = fp61_mul(sigma[gi], w_share[gi][i]);
            cw_share.push(fp61_add(local, fp61_add(res[2 * gi][i], res[2 * gi + 1][i])));
        }
    }
    let mut msg = Vec::with_capacity(8 * cw_share.len());
    put_fps(&mut msg, &cw_share);
    let other = ev.swap(chan, msg);
    let mut off = 0;
    if other.len() != 8 * cw_share.len() { return Err(DkgAbort::InvalidFrame); }
    let theirs = get_fps(&other, &mut off, cw_share.len())?;
    Ok((0..n)
        .map(|gi| {
            let leaf_cw: Vec<u64> = (0..nw).map(|i| fp61_add(cw_share[gi * nw + i], theirs[gi * nw + i])).collect();
            GateShare {
                key: VdpfKey {
                    domain_bits: sh.k_bits,
                    payload_len: le,
                    party: if is_a { 0 } else { 1 },
                    prefix_xor: Some(translations[gi]),
                    root_seed: roots[gi],
                    s_cw: s_cw[gi].clone(),
                    t_cw_packed: t_packed[gi],
                    leaf_cw,
                },
                r_share: r_share[gi],
                r_fp: r_fp[gi],
                u_fp: u_fp[gi],
                u_mac_base: u_mac[gi],
                bit_fp: wv[gi][..tb].to_vec(),
                bit_mac_base: bit_mac[gi].clone(),
                rho_fp: rho_fp[gi],
                rho_mac_base: rho_mac[gi],
            }
        })
        .collect())
}

// ------------------------------------------------------------------------------------------------------
// In-process transport (threads + channels) with byte and message counters
// ------------------------------------------------------------------------------------------------------

/// Per-role traffic: bytes and messages sent to each role.
#[derive(Clone, Debug, Default)]
pub struct Traffic {
    pub sent_bytes: [u64; 3],
    pub sent_msgs: [u64; 3],
    pub recv_bytes: u64,
}

pub struct MemChan {
    me: usize,
    tx: [Option<std::sync::mpsc::Sender<Vec<u8>>>; 3],
    rx: [Option<std::sync::mpsc::Receiver<Vec<u8>>>; 3],
    pub traffic: Traffic,
}

impl Chan3 for MemChan {
    fn send(&mut self, to: usize, msg: Vec<u8>) {
        self.traffic.sent_bytes[to] += msg.len() as u64;
        self.traffic.sent_msgs[to] += 1;
        self.tx[to].as_ref().expect("no self channel").send(msg).expect("peer hung up");
    }
    fn recv(&mut self, from: usize) -> Vec<u8> {
        let m = self.rx[from].as_ref().expect("no self channel").recv().expect("peer hung up");
        self.traffic.recv_bytes += m.len() as u64;
        m
    }
}

/// Fully connected in-process mesh for the three roles.
pub fn mem_mesh() -> [MemChan; 3] {
    let mut tx: [[Option<std::sync::mpsc::Sender<Vec<u8>>>; 3]; 3] = Default::default();
    let mut rx: [[Option<std::sync::mpsc::Receiver<Vec<u8>>>; 3]; 3] = Default::default();
    for i in 0..3 {
        for j in 0..3 {
            if i != j {
                let (t, r) = std::sync::mpsc::channel();
                tx[i][j] = Some(t);
                rx[j][i] = Some(r);
            }
        }
    }
    let mut tx = tx.into_iter();
    let mut rx = rx.into_iter();
    std::array::from_fn(|me| MemChan { me, tx: tx.next().unwrap(), rx: rx.next().unwrap(), traffic: Traffic::default() })
}

impl MemChan {
    pub fn role(&self) -> usize {
        self.me
    }
}

/// Seeds of one in-process run: own seeds of `A`, `B`, pair seeds `A`-`H`, `B`-`H`, `A`-`B`.
#[derive(Clone, Copy)]
pub struct LocalSeeds {
    pub a: [u8; 32],
    pub b: [u8; 32],
    pub ah: [u8; 32],
    pub bh: [u8; 32],
    pub ab: [u8; 32],
    /// Evaluators' shares of the payload MAC key (used only with `Shape::mac_payload`).
    pub ka: u64,
    pub kb: u64,
}

/// Run all three roles on threads. Returns `(A's result, B's result, traffic per role)`. `check` enables the
/// sacrifice; `tamper` lets the helper rewrite its two messages.
#[allow(clippy::type_complexity)]
pub fn run_local_with(sh: Shape, base: u64, n: usize, sd: LocalSeeds, check: bool, tamper: Option<&mut (dyn FnMut(&mut Vec<u8>, &mut Vec<u8>) + Send)>) -> (Result<Vec<GateShare>, DkgAbort>, Result<Vec<GateShare>, DkgAbort>, [Traffic; 3]) {
    let [mut ca, mut cb, mut chh] = mem_mesh();
    let th = threads();
    std::thread::scope(|s| {
        let ta = s.spawn(move || {
            set_threads(th);
            let out = run_evaluator(&mut ca, &AesGgm::new(), sh, base, n, Seeds::A { own: sd.a, with_h: sd.ah, with_peer: sd.ab, mac_key_share: sd.ka }, check);
            (out, ca.traffic)
        });
        let tb = s.spawn(move || {
            set_threads(th);
            let out = run_evaluator(&mut cb, &AesGgm::new(), sh, base, n, Seeds::B { own: sd.b, with_h: sd.bh, with_peer: sd.ab, mac_key_share: sd.kb }, check);
            (out, cb.traffic)
        });
        let thh = s.spawn(move || {
            set_threads(th);
            match tamper {
                Some(f) => run_helper_with(&mut chh, sh, base, n, &sd.ah, &sd.bh, check, Some(f)),
                None => run_helper(&mut chh, sh, base, n, &sd.ah, &sd.bh, check),
            }
            chh.traffic
        });
        let (oa, tra) = ta.join().unwrap();
        let (ob, trb) = tb.join().unwrap();
        let trh = thh.join().unwrap();
        (oa, ob, [tra, trb, trh])
    })
}

/// Honest run with the sacrifice on.
pub fn run_local(sh: Shape, base: u64, n: usize, sd: LocalSeeds) -> (Vec<GateShare>, Vec<GateShare>, [Traffic; 3]) {
    let (a, b, t) = run_local_with(sh, base, n, sd, true, None);
    (a.expect("honest helper rejected"), b.expect("honest helper rejected"), t)
}

/// Bytes the rotating dealer sends per gate in [`crate::vec_spline3pc`] (correction words to both evaluators).
pub fn dealer_cw_bytes_per_gate(sh: &Shape) -> usize {
    2 * (VdpfKey::key_bytes(sh.k_bits, sh.payload_len) - 16)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aes_ggm::vdpf_eval_full;
    use crate::vec_spline3pc::vspline_deal;

    #[test]
    fn rejects_unreduced_field_word() {
        for a in [1u64, P61 - 1] {
            assert_eq!(read_fp(&a.wrapping_neg().to_le_bytes(), &mut 0), Err(DkgAbort::UnreducedElement));
        }
    }

    fn table(sh: Shape) -> VecSplineTable {
        let out_bits = (sh.degree() * sh.frac_bits) as u32 + 4;
        VecSplineTable::from_fn(sh.k_bits, sh.frac_bits, sh.degree(), out_bits.max(20), -1.0, 2.0, |x| x)
    }

    fn seeds(tag: u8) -> LocalSeeds {
        let mk = |i: u8| {
            let mut s = [0u8; 32];
            turboshake256(&[tag, i], 0x1F, &mut s);
            s
        };
        LocalSeeds { a: mk(1), b: mk(2), ah: mk(3), bh: mk(4), ab: mk(5), ka: 0x1234_5678_9abc, kb: 0x0fed_cba9_8765 }
    }

    const SHAPES: [Shape; 4] = [
        Shape { k_bits: 8, frac_bits: 14, payload_len: 3, mac_payload: false, u_hi_bits: 0 },  // quad256 (every 3-proc table but exp)
        Shape { k_bits: 12, frac_bits: 10, payload_len: 3, mac_payload: false, u_hi_bits: 0 }, // the 3-proc exp table
        Shape { k_bits: 6, frac_bits: 12, payload_len: 4, mac_payload: false, u_hi_bits: 0 },  // cubic64
        Shape { k_bits: 3, frac_bits: 4, payload_len: 2, mac_payload: false, u_hi_bits: 0 },   // depth 0: the leaf alone
    ];

    #[test]
    fn dkg_keys_equal_dealer_keys() {
        // The parallel per-gate path must give the same bytes as the dealer (results are thread-count independent).
        set_threads(3);
        let g = AesGgm::new();
        for (si, &sh) in SHAPES.iter().enumerate() {
            let sd = seeds(si as u8);
            let n = 48;
            let (oa, ob, _) = run_local(sh, 1000, n, sd);
            for gi in 0..n {
                let (k0, k1) = dealer_ref(&g, sh, &oa[gi], &ob[gi]);
                assert_eq!(oa[gi].key, k0, "shape {sh:?} gate {gi}: A's key");
                assert_eq!(ob[gi].key, k1, "shape {sh:?} gate {gi}: B's key");
            }
        }
    }

    /// End to end through the real gate: shares of `x` mod `2^R`, the masked opening `hat = x + r_A + r_B`, then
    /// [`crate::vec_spline3pc::vspline_eval_share`] on each key; the outputs sum to the table at `x`'s bucket and
    /// signed offset. Also for a degree-3 table.
    #[test]
    fn dkg_correlation_drives_the_spline_gate() {
        use crate::vec_spline3pc::{vspline_eval_share, VecSplineScratch};
        let g = AesGgm::new();
        let silu = |x: f64| x / (1.0 + (-x).exp());
        for (ti, t) in [VecSplineTable::quad256(-16.0, 32.0, silu), VecSplineTable::cubic64(-8.0, 16.0, silu)].into_iter().enumerate() {
            let sh = Shape::of(&t);
            let sd = seeds(20 + ti as u8);
            let n = 64;
            let (oa, ob, _) = run_local(sh, 77, n, sd);
            let (rbits, f, k) = (sh.ring_bits(), sh.frac_bits, 1usize << sh.k_bits);
            let rmask = (1u64 << rbits) - 1;
            let mut sc = VecSplineScratch::new();
            for gi in 0..n {
                let mut xb = [0u8; 16];
                turboshake256(&[ti as u8, gi as u8, 0x55], 0x1F, &mut xb);
                let x = u64::from_le_bytes(xb[..8].try_into().unwrap()) & rmask;
                let x_a = u64::from_le_bytes(xb[8..].try_into().unwrap()) & rmask;
                let x_b = x.wrapping_sub(x_a) & rmask;
                // The evaluators open hat from their masked shares; neither sees r.
                let hat = ((x_a + oa[gi].r_share as u64) + (x_b + ob[gi].r_share as u64)) & rmask;
                let (ya, _) = vspline_eval_share(&g, &t, &oa[gi].key, hat as u32, None, &mut sc);
                let (yb, _) = vspline_eval_share(&g, &t, &ob[gi].key, hat as u32, None, &mut sc);
                let r = (oa[gi].r_share as u64 + ob[gi].r_share as u64) & rmask;
                let b = ((hat >> f) as usize).wrapping_sub((r >> f) as usize) & (k - 1);
                let dx = (hat & ((1 << f) - 1)) as i64 - (r & ((1 << f) - 1)) as i64;
                assert_eq!(((b as i64) * (1 << f) + dx).rem_euclid(1 << rbits) as u64, x);
                assert_eq!(fp61_add(ya, yb), t.eval_bucket_fp61(b, dx), "table {ti} gate {gi}");
            }
        }
    }

    /// `r_fp` reconstructs the signed integer `u0 = r_low - 2^F alpha`, which is the mask mod `2^R` and below
    /// `2^R` in absolute value, so `u0 + 2^R u_hi` has low `R` bits equal to the mask.
    #[test]
    fn r_fp_is_the_mask_as_a_signed_integer() {
        for (si, &sh) in SHAPES.iter().enumerate() {
            let (oa, ob, _) = run_local(sh, 5, 32, seeds(40 + si as u8));
            let rmask = (1i128 << sh.ring_bits()) - 1;
            for gi in 0..32 {
                let u = fp61_add(oa[gi].r_fp, ob[gi].r_fp);
                let u0: i128 = if u > P61 / 2 { u as i128 - P61 as i128 } else { u as i128 };
                assert!(u0.abs() < 1i128 << sh.ring_bits(), "shape {sh:?} gate {gi}");
                let r = (oa[gi].r_share as i128 + ob[gi].r_share as i128) & rmask;
                assert_eq!(u0 & rmask, r, "shape {sh:?} gate {gi}");
            }
        }
    }

    /// MAC-carrying payload: the keys equal the dealer's keys for payload `(beta, k beta)` with `k = k_A + k_B`.
    /// Control: a helper that corrupts B's share of one `k beta` cross term is rejected by the sacrifice; with the
    /// sacrifice off the keys still pass the one-hot test but the second payload half is no longer `k beta`.
    #[test]
    fn mac_payload_keys_and_rejects_corrupted_cross_term() {
        use crate::aes_ggm::vdpf_gen;
        let g = AesGgm::new();
        for &base_sh in &SHAPES[..3] {
            let sh = Shape { mac_payload: true, ..base_sh };
            let sd = seeds(50);
            let k = fp61_add(sd.ka, sd.kb);
            let (oa, ob, _) = run_local(sh, 9, 16, sd);
            let rmask = (1u64 << sh.ring_bits()) - 1;
            let kk = 1usize << sh.k_bits;
            for gi in 0..16 {
                let r = (oa[gi].r_share as u64 + ob[gi].r_share as u64) & rmask;
                let alpha = (kk - (r >> sh.frac_bits) as usize) & (kk - 1);
                let r_low = r & ((1 << sh.frac_bits) - 1);
                let mut beta = vec![1u64; sh.payload_len];
                for m in 1..beta.len() {
                    beta[m] = fp61_mul(beta[m - 1], r_low);
                }
                let kb: Vec<u64> = beta.iter().map(|&b| fp61_mul(k, b)).collect();
                beta.extend(kb);
                let (mut k0, mut k1) = vdpf_gen(&g, sh.k_bits, alpha ^ ((oa[gi].key.prefix_xor.unwrap() as usize) << VDPF_LEAF_BITS), &beta, oa[gi].key.root_seed, ob[gi].key.root_seed);
                k0.prefix_xor = oa[gi].key.prefix_xor; k1.prefix_xor = k0.prefix_xor;
                assert_eq!((&oa[gi].key, &ob[gi].key), (&k0, &k1), "shape {sh:?} gate {gi}");
            }
        }
        let sh = Shape { mac_payload: true, ..SHAPES[0] };
        let n = 3;
        let cheat = |to_b: &mut Vec<u8>| {
            let (per, _) = helper_layout_b(&sh, 0);
            let n_pow = sh.degree() * (sh.degree() - 1) / 2;
            // 1 x 1 OLEs before the k (x) beta block, each followed by its shadow.
            let o = per + helper_offset_b_bit_product(&sh, sh.total_bits()) + 16 * (n_pow + 8) + 8;
            let v = fp61_add(u64::from_le_bytes(to_b[o..o + 8].try_into().unwrap()), 1);
            to_b[o..o + 8].copy_from_slice(&v.to_le_bytes());
        };
        let (ra, rb, _) = run_local_with(sh, 0, n, seeds(51), true, Some(&mut |_: &mut Vec<u8>, b: &mut Vec<u8>| cheat(b)));
        assert_eq!((ra.err(), rb.err()), (Some(DkgAbort::SacrificeFailed), Some(DkgAbort::SacrificeFailed)));
        let sd = seeds(51);
        let k = fp61_add(sd.ka, sd.kb);
        let (wa, wb, _) = run_local_with(sh, 0, n, sd, false, Some(&mut |_: &mut Vec<u8>, b: &mut Vec<u8>| cheat(b)));
        let (wa, wb) = (wa.unwrap(), wb.unwrap());
        let kk = 1usize << sh.k_bits;
        let l = sh.payload_len;
        for gi in 0..n {
            let full = sum_full(&g, &wa[gi], &wb[gi]);
            let alpha = (0..kk).find(|&x| full[x] != 0).unwrap();
            assert_eq!(full[..kk].iter().filter(|&&v| v != 0).count(), 1);
            let ok = (0..l).all(|m| full[(l + m) * kk + alpha] == fp61_mul(k, full[m * kk + alpha]));
            assert_eq!(ok, gi != 1, "gate {gi}");
        }
    }

    /// `u_fp` is an integer in `[1, 2^(R+H) + 2^R)` with low `R` bits equal to the mask, its high part is random,
    /// and `u_mac_base` reconstructs `k u`.
    #[test]
    fn u_pad_and_its_mac_base() {
        for &base_sh in &SHAPES[..3] {
            let sh = Shape { mac_payload: true, u_hi_bits: 60 - base_sh.ring_bits(), ..base_sh };
            let sd = seeds(60);
            let k = fp61_add(sd.ka, sd.kb);
            let n = 32;
            let (oa, ob, _) = run_local(sh, 3, n, sd);
            let rmask = (1u64 << sh.ring_bits()) - 1;
            let mut highs = std::collections::BTreeSet::new();
            for gi in 0..n {
                let u = fp61_add(oa[gi].u_fp, ob[gi].u_fp);
                assert!(u >= 1 && u < (1u64 << 60) + (1u64 << sh.ring_bits()), "shape {sh:?} gate {gi}: u = {u}");
                let r = (oa[gi].r_share as u64 + ob[gi].r_share as u64) & rmask;
                assert_eq!(u & rmask, r, "shape {sh:?} gate {gi}");
                assert_eq!(fp61_add(oa[gi].u_mac_base, ob[gi].u_mac_base), fp61_mul(k, u), "shape {sh:?} gate {gi}");
                highs.insert(u >> sh.ring_bits());
            }
            assert!(highs.len() >= n - 1, "high parts repeat");
        }
    }

    fn same_shares(x: &[GateShare], y: &[GateShare]) -> bool {
        x.len() == y.len() && x.iter().zip(y).all(|(p, q)| (&p.key, p.r_share, p.r_fp, p.u_fp, p.u_mac_base) == (&q.key, q.r_share, q.r_fp, q.u_fp, q.u_mac_base))
    }

    /// Serial and parallel generation agree byte for byte (keys, mask shares, `u`, MAC base, every role's
    /// traffic), for the verified-spline shape the 3-process preprocessing uses, with the sacrifice on; and the result
    /// is a correct correlation (the dealer's keys for the same mask and payload). Control: another own seed for A gives
    /// different material, so the equality is not vacuous.
    #[test]
    fn parallel_and_serial_preprocessing_agree() {
        use crate::aes_ggm::vdpf_gen;
        let g = AesGgm::new();
        for &base_sh in &SHAPES[..2] {
            let sh = Shape { mac_payload: true, u_hi_bits: 60 - base_sh.ring_bits(), ..base_sh };
            let sd = seeds(70);
            let n = 300;
            set_threads(1);
            let (sa, sb, st) = run_local(sh, 11, n, sd);
            set_threads(5);
            let (pa, pb, pt) = run_local(sh, 11, n, sd);
            assert_eq!(threads(), 5);
            assert!(same_shares(&sa, &pa) && same_shares(&sb, &pb), "shape {sh:?}: parallel differs from serial");
            for r in 0..3 {
                assert_eq!((st[r].sent_bytes, st[r].sent_msgs), (pt[r].sent_bytes, pt[r].sent_msgs), "role {r} traffic");
            }
            let k = fp61_add(sd.ka, sd.kb);
            let rmask = (1u64 << sh.ring_bits()) - 1;
            let kk = 1usize << sh.k_bits;
            for gi in 0..n {
                let r = (pa[gi].r_share as u64 + pb[gi].r_share as u64) & rmask;
                let alpha = (kk - (r >> sh.frac_bits) as usize) & (kk - 1);
                let r_low = r & ((1 << sh.frac_bits) - 1);
                let mut beta = vec![1u64; sh.payload_len];
                for m in 1..beta.len() {
                    beta[m] = fp61_mul(beta[m - 1], r_low);
                }
                let kb: Vec<u64> = beta.iter().map(|&b| fp61_mul(k, b)).collect();
                beta.extend(kb);
                let (mut k0, mut k1) = vdpf_gen(&g, sh.k_bits, alpha ^ ((pa[gi].key.prefix_xor.unwrap() as usize) << VDPF_LEAF_BITS), &beta, pa[gi].key.root_seed, pb[gi].key.root_seed);
                k0.prefix_xor = pa[gi].key.prefix_xor; k1.prefix_xor = k0.prefix_xor;
                assert_eq!((&pa[gi].key, &pb[gi].key), (&k0, &k1));
                assert_eq!(fp61_add(pa[gi].u_mac_base, pb[gi].u_mac_base), fp61_mul(k, fp61_add(pa[gi].u_fp, pb[gi].u_fp)));
            }
            // Control: another own seed for A gives other material, so the equality above is not vacuous.
            let (oa, _, _) = run_local(sh, 11, n, LocalSeeds { a: seeds(71).a, ..sd });
            assert!(!same_shares(&oa, &pa), "control: a different own seed must change the material");
            // The evaluator pair seed also hides the tree prefix from the helper.
            let (ca, _, _) = run_local(sh, 11, n, LocalSeeds { ab: seeds(71).ab, ..sd });
            assert!(!same_shares(&ca, &pa));
            set_threads(1);
        }
    }

    /// Review finding: with one challenge per item but an unweighted sum, a helper could put `+e` into one shadow
    /// share and `-e` into another so that the residuals cancel for every challenge. Each item's residual is now
    /// weighted, so this is rejected, in both rings.
    #[test]
    fn rejects_shadow_errors_cannot_cancel() {
        let sh = SHAPES[0];
        let (per, _) = helper_layout_b(&sh, 0);
        for ring in [false, true] {
            let mut cheat = |_: &mut Vec<u8>, to_b: &mut Vec<u8>| {
                // Shadow share of bit i: ring shadow at +16, Fp61 shadow at +32 + 8 within the bit's block.
                let (o0, o1) = (per + helper_offset_b_bit_product(&sh, 0), per + helper_offset_b_bit_product(&sh, 1));
                if ring {
                    let add = |b: &mut Vec<u8>, o: usize, d: u128| {
                        let v = u128::from_le_bytes(b[o..o + 16].try_into().unwrap()).wrapping_add(d);
                        b[o..o + 16].copy_from_slice(&v.to_le_bytes());
                    };
                    add(to_b, o0 + 16, 5);
                    add(to_b, o1 + 16, 5u128.wrapping_neg());
                } else {
                    let add = |b: &mut Vec<u8>, o: usize, d: u64| {
                        let v = fp61_add(u64::from_le_bytes(b[o..o + 8].try_into().unwrap()), d);
                        b[o..o + 8].copy_from_slice(&v.to_le_bytes());
                    };
                    add(to_b, o0 + 40, 5);
                    add(to_b, o1 + 40, P61 - 5);
                }
            };
            let (ra, rb, _) = run_local_with(sh, 0, 2, seeds(80), true, Some(&mut cheat));
            assert_eq!((ra.err(), rb.err()), (Some(DkgAbort::SacrificeFailed), Some(DkgAbort::SacrificeFailed)), "ring = {ring}");
        }
    }

    /// Boundary of the OT-pad claim (review finding): the helper can XOR one block into both evaluators' pads for the
    /// same gate and level; the two changes cancel in the correction word and the keys are identical to the honest run.
    /// A pad deviation either changes the correction word (then the keys are not one-hot, caught by the one-hot or
    /// dual-execution check) or changes no output at all.
    #[test]
    fn coordinated_pad_errors_are_output_neutral() {
        let sh = SHAPES[0];
        let n = 3;
        let (ha, hb, _) = run_local(sh, 0, n, seeds(81));
        let mut cheat = |to_a: &mut Vec<u8>, to_b: &mut Vec<u8>| {
            let (per_b, ob) = helper_layout_b(&sh, 1);
            let oa = (16 + PREFIX_RECEIPT) * sh.depth() + 16; // gate 1, level 1 in A's message (16 bytes per level)
            for k in 0..16 {
                to_a[oa + k] ^= 0x5a;
                to_b[per_b + ob + k] ^= 0x5a;
            }
        };
        let (ca, cb, _) = run_local_with(sh, 0, n, seeds(81), true, Some(&mut cheat));
        let (ca, cb) = (ca.unwrap(), cb.unwrap());
        assert!(same_shares(&ca, &ha) && same_shares(&cb, &hb));
    }

    /// The helper receives one message, `B`'s 32-byte challenge seed, after both of its commodity messages are out;
    /// `A` sends it nothing. Without the sacrifice it only sends.
    #[test]
    fn helper_receives_only_the_challenge_seed() {
        let sh = SHAPES[0];
        let sd = seeds(9);
        let (_, _, tr) = run_local(sh, 0, 16, sd);
        assert_eq!(tr[ROLE_H].recv_bytes, 32);
        assert_eq!((tr[ROLE_A].sent_msgs[ROLE_H], tr[ROLE_B].sent_msgs[ROLE_H]), (0, 1));
        assert_eq!(tr[ROLE_H].sent_msgs, [1, 2, 0]);
        assert_eq!(tr[ROLE_H].sent_bytes[ROLE_B] as usize, 16 * helper_bytes_b(&sh) + DIGEST + DIGEST);
        let (oa, ob, tr) = run_local_with(sh, 0, 16, sd, false, None);
        assert!(oa.is_ok() && ob.is_ok());
        assert_eq!(tr[ROLE_H].recv_bytes, 0);
        assert_eq!(tr[ROLE_H].sent_msgs, [1, 1, 0]);
    }

    /// Both evaluators on threads with a deviation for `A`; `A`'s result is `Err` if its thread died on a closed link.
    #[allow(clippy::type_complexity)]
    fn run_cheating_a(sh: Shape, base: u64, n: usize, sd: LocalSeeds, cheat: EvalCheat) -> (std::thread::Result<Result<Vec<GateShare>, DkgAbort>>, Result<Vec<GateShare>, DkgAbort>, Traffic) {
        let [mut ca, mut cb, mut chh] = mem_mesh();
        let ta = std::thread::spawn(move || run_evaluator_with(&mut ca, &AesGgm::new(), sh, base, n, Seeds::A { own: sd.a, with_h: sd.ah, with_peer: sd.ab, mac_key_share: sd.ka }, true, Some(cheat)));
        let tb = std::thread::spawn(move || {
            let out = run_evaluator(&mut cb, &AesGgm::new(), sh, base, n, Seeds::B { own: sd.b, with_h: sd.bh, with_peer: sd.ab, mac_key_share: sd.kb }, true);
            (out, cb.traffic)
        });
        let th = std::thread::spawn(move || run_helper(&mut chh, sh, base, n, &sd.ah, &sd.bh, true));
        let (ob, trb) = tb.join().unwrap();
        let oa = ta.join();
        th.join().unwrap();
        (oa, ob, trb)
    }

    /// M1-A. `A` opens a wrong `rho` and then answers the residual exchange with whatever `B` sent. The old sacrifice
    /// accepted this and handed `A` the cleartext residual `-res_A + sum_i w_i eps_i v_i`, i.e. `B`'s pad bits. Now `B`
    /// refuses the opening on the helper's digest and sends `A` nothing that depends on a pad: over the whole run `A`
    /// receives one byte from `B`, the frame verdict. With an honest `rho`, sending `B`'s own residual digest back
    /// fails on its role label.
    #[test]
    fn rushing_evaluator_is_rejected_and_sees_no_residual() {
        let sh = Shape { mac_payload: true, u_hi_bits: 60 - SHAPES[0].ring_bits(), ..SHAPES[0] };
        let (oa, ob, trb) = run_cheating_a(sh, 21, 4, seeds(110), EvalCheat::RushSacrifice { bad_rho: true });
        assert_eq!(ob.err(), Some(DkgAbort::SacrificeFailed));
        assert_eq!(oa.ok().and_then(|r| r.err()), Some(DkgAbort::SacrificeFailed));
        assert_eq!((trb.sent_msgs[ROLE_A], trb.sent_bytes[ROLE_A]), (3, 1), "B: frame verdict, empty rho slot, empty abort marker");
        let (_, ob, trb) = run_cheating_a(sh, 21, 4, seeds(110), EvalCheat::RushSacrifice { bad_rho: false });
        assert_eq!(ob.err(), Some(DkgAbort::SacrificeFailed), "an echoed residual digest carries the wrong role");
        assert_eq!(trb.sent_bytes[ROLE_A] as usize, 1 + DIGEST);
    }

    /// The point and the low part the authenticated mask bits of gate `gi` spell, or `None` if one is not a bit or
    /// its MAC base is not `k` times it.
    fn bits_point_and_low(sh: &Shape, k: u64, a: &GateShare, b: &GateShare) -> Option<(usize, u64)> {
        let f = sh.frac_bits;
        let (mut alpha, mut low) = (0usize, 0u64);
        for i in 0..sh.total_bits() {
            let v = fp61_add(a.bit_fp[i], b.bit_fp[i]);
            if v > 1 || fp61_add(a.bit_mac_base[i], b.bit_mac_base[i]) != fp61_mul(k, v) {
                return None;
            }
            if i < f {
                low |= v << i;
            } else if i < sh.ring_bits() {
                alpha |= (v as usize) << (i - f);
            }
        }
        Some((alpha, low))
    }

    /// M1-B. Honest runs: every mask bit leaves authenticated under `k`, and the point and low part they spell are
    /// the key's one-hot point and payload base; `rho` is authenticated too. A corrupt `A` that feeds the top point bit
    /// flipped, or shifts its share of that bit with a consistent MAC, still completes the run (nothing here compares
    /// mask and key), but the authenticated bits no longer spell the key's point (or are no longer bits): exactly the
    /// statement the consumer's bit check and point test reject. Before the bits were authenticated the same runs
    /// were indistinguishable from honest ones and evaluated the bucket `K / 2` away.
    #[test]
    fn authenticated_bits_expose_a_mask_that_left_the_key() {
        let g = AesGgm::new();
        let sh = Shape { mac_payload: true, u_hi_bits: 60 - SHAPES[0].ring_bits(), ..SHAPES[0] };
        let sd = seeds(120);
        let k = fp61_add(sd.ka, sd.kb);
        let (kk, n) = (1usize << sh.k_bits, 6);
        let key_point = |a: &GateShare, b: &GateShare| {
            let full = sum_full(&g, a, b);
            let at: Vec<usize> = (0..kk).filter(|&x| full[x] != 0).collect();
            assert_eq!(at.len(), 1, "one-hot");
            (at[0], full[kk + at[0]])
        };
        let (oa, ob, _) = run_local(sh, 33, n, sd);
        for gi in 0..n {
            assert_eq!(bits_point_and_low(&sh, k, &oa[gi], &ob[gi]), Some(key_point(&oa[gi], &ob[gi])), "gate {gi}");
            assert_eq!(fp61_add(oa[gi].rho_mac_base, ob[gi].rho_mac_base), fp61_mul(k, fp61_add(oa[gi].rho_fp, ob[gi].rho_fp)));
        }
        assert_ne!(fp61_add(oa[0].rho_fp, ob[0].rho_fp), fp61_add(oa[1].rho_fp, ob[1].rho_fp));
        let top = sh.depth() - 1;
        let cheats = [EvalCheat::FlipPointBit { gate: 2, bit: top }, EvalCheat::ShiftBitShare { gate: 2, bit: sh.ring_bits() - 1, delta: 1 }];
        for cheat in cheats {
            let (ca, cb, _) = run_cheating_a(sh, 33, n, sd, cheat);
            let (ca, cb) = (ca.unwrap().expect("the run itself cannot see the deviation"), cb.unwrap());
            for gi in 0..n {
                let (point, low) = key_point(&ca[gi], &cb[gi]);
                let spelled = bits_point_and_low(&sh, k, &ca[gi], &cb[gi]);
                if gi != 2 {
                    assert_eq!(spelled, Some((point, low)), "{cheat:?} gate {gi}");
                    continue;
                }
                match spelled {
                    // Still bits: they spell the point half the table away from the key's.
                    Some((alpha, l)) => assert_eq!((alpha ^ point, l), (kk / 2, low), "{cheat:?}"),
                    // Or the shifted share is no longer a bit.
                    None => assert!(matches!(cheat, EvalCheat::ShiftBitShare { .. })),
                }
                // The opened mask moves with the fed bits: `u`'s ring part is `K / 2` buckets from the key's point.
                let u = fp61_add(ca[gi].u_fp, cb[gi].u_fp);
                assert_eq!(fp61_add(ca[gi].u_mac_base, cb[gi].u_mac_base), fp61_mul(k, u), "the shifted mask carries a valid MAC");
            }
        }
    }

    /// The traffic counters of real runs equal [`batch_cost`], for the 3-process tables, the depth-0 table and the
    /// verified (MAC-carrying, padded) shape, with the sacrifice on and off. Against the level-by-level protocol on
    /// the same batch: every byte count is strictly smaller and the evaluator link takes `4` level exchanges instead
    /// of `4 depth` (unchanged at depth 0, where there is no level). The keys are the dealer's
    /// (`dkg_keys_equal_dealer_keys` runs the same shapes).
    #[test]
    fn batched_levels_cost_matches_the_wire_and_undercuts_level_by_level() {
        let verified = Shape { mac_payload: true, u_hi_bits: 60 - SHAPES[0].ring_bits(), ..SHAPES[0] };
        for (si, sh) in SHAPES.into_iter().chain([verified]).enumerate() {
            for check in [true, false] {
                let n = 48;
                let (oa, ob, tr) = run_local_with(sh, 7, n, seeds(90 + si as u8), check, None);
                assert!(oa.is_ok() && ob.is_ok());
                let got = DkgCost {
                    helper_to_a: tr[ROLE_H].sent_bytes[ROLE_A] as usize,
                    helper_to_b: tr[ROLE_H].sent_bytes[ROLE_B] as usize,
                    a_to_b: tr[ROLE_A].sent_bytes[ROLE_B] as usize,
                    b_to_a: tr[ROLE_B].sent_bytes[ROLE_A] as usize,
                    rounds: tr[ROLE_A].sent_msgs[ROLE_B] as usize,
                };
                assert_eq!(tr[ROLE_B].sent_msgs[ROLE_A] as usize, got.rounds);
                let now = batch_cost(&sh, n, check);
                assert_eq!(got, now, "shape {sh:?} check {check}");
                let was = level_by_level_cost(&sh, n, check);
                let d = sh.k_bits - VDPF_LEAF_BITS;
                if d == 0 {
                    assert_eq!(now, was);
                    continue;
                }
                assert!(now.helper_to_a < was.helper_to_a && now.helper_to_b < was.helper_to_b && now.a_to_b < was.a_to_b && now.b_to_a < was.b_to_a);
                assert_eq!(was.helper_to_a - now.helper_to_a, 32 * n * d - DIGEST);
                assert_eq!(was.a_to_b - now.a_to_b, PREFIX_RECEIPT * n * d + 2 * d - 2 - DIGEST);
                assert_eq!((was.rounds, now.rounds), (8 + 2 * check as usize + 4 * d, 12 + 2 * check as usize));
            }
        }
    }

    /// `H`'s correction words now drive the tree expansion, so a word that is not the one the two trees define must
    /// still be rejected: `H` flips one bit of the last level's word of gate 0, identically for both evaluators.
    /// Every candidate is computed before that word is applied, so the candidate digests pass; the shares the OTs
    /// produce at that level XOR to the true word, so both share digests disagree. Likewise a wrong candidate digest
    /// to `A` alone.
    #[test]
    fn rejects_helper_correction_word_that_the_trees_do_not_define() {
        let sh = SHAPES[0];
        let d = sh.depth();
        let mut bad_word = |to_a: &mut Vec<u8>, to_b: &mut Vec<u8>| {
            let (per_b, pads_b) = helper_layout_b(&sh, 0);
            assert_eq!(per_b - pads_b, (16 + PREFIX_RECEIPT) * d);
            to_a[16 * d + PREFIX_RECEIPT * (d - 1) + 3] ^= 0x10;
            to_b[pads_b + 16 * d + PREFIX_RECEIPT * (d - 1) + 3] ^= 0x10;
        };
        let (ra, rb, _) = run_local_with(sh, 0, 4, seeds(95), true, Some(&mut bad_word));
        assert_eq!((ra.err(), rb.err()), (Some(DkgAbort::CandidateMismatch), Some(DkgAbort::CandidateMismatch)));
        let mut bad_digest = |to_a: &mut Vec<u8>, _: &mut Vec<u8>| {
            let last = to_a.len() - 1;
            to_a[last] ^= 1;
        };
        let (ra, rb, _) = run_local_with(sh, 0, 4, seeds(95), true, Some(&mut bad_digest));
        assert_eq!((ra.err(), rb.err()), (Some(DkgAbort::CandidateMismatch), Some(DkgAbort::CandidateMismatch)));
    }

    /// Masks are fresh per gate and per run: two runs with different own seeds give different `r` for the same
    /// helper seeds, and the reconstructed mask's top and low parts match the key's point and payload.
    #[test]
    fn mask_point_and_payload_agree() {
        let g = AesGgm::new();
        let sh = SHAPES[0];
        let sd = seeds(3);
        let (oa, ob, _) = run_local(sh, 0, 32, sd);
        let (oa2, ob2, _) = run_local(sh, 0, 32, LocalSeeds { a: seeds(4).a, ..sd });
        let rmask = (1u64 << sh.ring_bits()) - 1;
        let k = 1usize << sh.k_bits;
        let mut differ = 0;
        for gi in 0..32 {
            let r = (oa[gi].r_share as u64 + ob[gi].r_share as u64) & rmask;
            let r2 = (oa2[gi].r_share as u64 + ob2[gi].r_share as u64) & rmask;
            differ += (r != r2) as usize;
            let full: Vec<u64> = vdpf_eval_full(&g, &oa[gi].key).iter().zip(vdpf_eval_full(&g, &ob[gi].key)).map(|(&x, y)| fp61_add(x, y)).collect();
            let alpha = (k - (r >> sh.frac_bits) as usize) & (k - 1);
            let r_low = r & ((1 << sh.frac_bits) - 1);
            for x in 0..k {
                let want = if x == alpha { [1, r_low, fp61_mul(r_low, r_low)] } else { [0, 0, 0] };
                for m in 0..3 {
                    assert_eq!(full[m * k + x], want[m], "gate {gi} x {x} m {m}");
                }
            }
        }
        assert!(differ >= 31, "masks repeat across runs");
    }

    fn sum_full(g: &AesGgm, a: &GateShare, b: &GateShare) -> Vec<u64> {
        vdpf_eval_full(g, &a.key).iter().zip(vdpf_eval_full(g, &b.key)).map(|(&x, y)| fp61_add(x, y)).collect()
    }

    /// The dealer's correlation for the mask the evaluators actually hold.
    fn dealer_ref(g: &AesGgm, sh: Shape, a: &GateShare, b: &GateShare) -> (VdpfKey, VdpfKey) {
        let rmask = (1u64 << sh.ring_bits()) - 1;
        let r = ((a.r_share as u64 + b.r_share as u64) & rmask) as u32;
        let mask = (1u32 << sh.k_bits) - 1;
        let alpha = (r >> sh.frac_bits).wrapping_neg() & mask;
        let permuted = alpha ^ (a.key.prefix_xor.unwrap() << VDPF_LEAF_BITS);
        let rr = ((permuted.wrapping_neg() & mask) << sh.frac_bits) | (r & ((1 << sh.frac_bits)-1));
        let (mut x, mut y) = vspline_deal(g, &table(sh), rr, a.key.root_seed, b.key.root_seed);
        x.prefix_xor = a.key.prefix_xor; y.prefix_xor = b.key.prefix_xor;
        (x,y)
    }

    #[test]
    fn rejects_corrupt_helper_pad() {
        let sh = SHAPES[0];
        let n = 8;
        let mut cheat = |_: &mut Vec<u8>, to_b: &mut Vec<u8>| {
            let (per, off) = helper_layout_b(&sh, 2);
            to_b[5 * per + off] ^= 0x40;
        };
        let (oa, ob, _) = run_local_with(sh, 0, n, seeds(5), true, Some(&mut cheat));
        assert_eq!((oa.err(), ob.err()), (Some(DkgAbort::CandidateMismatch), Some(DkgAbort::CandidateMismatch)));
    }

    /// Control for the sacrifice: a helper that adds 1 to B's `Z_{2^128}` share of one mask-bit product (gate 2, the
    /// lowest point bit) is rejected by both evaluators. With the sacrifice off the run completes and the keys pass
    /// the one-hot test, but the mask is two buckets away from the keys' point: the dealer's keys for the mask the
    /// evaluators hold differ from theirs, so the gate evaluates the wrong bucket.
    #[test]
    fn rejects_helper_product_error_caught_by_sacrifice() {
        let g = AesGgm::new();
        let sh = SHAPES[0];
        let n = 4;
        let cheat = |to_b: &mut Vec<u8>| {
            let (per, _) = helper_layout_b(&sh, 0);
            let o = 2 * per + helper_offset_b_bit_product(&sh, sh.frac_bits);
            let v = u128::from_le_bytes(to_b[o..o + 16].try_into().unwrap()).wrapping_add(1);
            to_b[o..o + 16].copy_from_slice(&v.to_le_bytes());
        };
        let (ra, rb, _) = run_local_with(sh, 0, n, seeds(6), true, Some(&mut |_: &mut Vec<u8>, b: &mut Vec<u8>| cheat(b)));
        assert_eq!((ra.err(), rb.err()), (Some(DkgAbort::SacrificeFailed), Some(DkgAbort::SacrificeFailed)));
        let (wa, wb, _) = run_local_with(sh, 0, n, seeds(6), false, Some(&mut |_: &mut Vec<u8>, b: &mut Vec<u8>| cheat(b)));
        let (wa, wb) = (wa.expect("weakened accepts"), wb.expect("weakened accepts"));
        let k = 1usize << sh.k_bits;
        for gi in 0..n {
            let one_hot = sum_full(&g, &wa[gi], &wb[gi])[..k].iter().filter(|&&v| v != 0).count() == 1;
            assert!(one_hot, "gate {gi}: the one-hot check alone would not see this");
            let (k0, _) = dealer_ref(&g, sh, &wa[gi], &wb[gi]);
            assert_eq!(wa[gi].key == k0, gi != 2, "gate {gi}");
        }
    }

    /// Control for the sacrifice on OLEs: a helper that corrupts B's share of the payload cross term `l_A l_B` of gate 1
    /// is rejected. With the sacrifice off, the keys stay one-hot but the `r_low^2` payload is wrong.
    #[test]
    fn rejects_helper_payload_ole_error_caught_by_sacrifice() {
        let g = AesGgm::new();
        let sh = SHAPES[0];
        let n = 3;
        let cheat = |to_b: &mut Vec<u8>| {
            let (per, _) = helper_layout_b(&sh, 0);
            let o = per + helper_offset_b_bit_product(&sh, sh.total_bits());
            let v = fp61_add(u64::from_le_bytes(to_b[o..o + 8].try_into().unwrap()), 1);
            to_b[o..o + 8].copy_from_slice(&v.to_le_bytes());
        };
        let (ra, rb, _) = run_local_with(sh, 0, n, seeds(7), true, Some(&mut |_: &mut Vec<u8>, b: &mut Vec<u8>| cheat(b)));
        assert_eq!((ra.err(), rb.err()), (Some(DkgAbort::SacrificeFailed), Some(DkgAbort::SacrificeFailed)));
        let (wa, wb, _) = run_local_with(sh, 0, n, seeds(7), false, Some(&mut |_: &mut Vec<u8>, b: &mut Vec<u8>| cheat(b)));
        let (wa, wb) = (wa.unwrap(), wb.unwrap());
        let k = 1usize << sh.k_bits;
        let rmask = (1u64 << sh.ring_bits()) - 1;
        for gi in 0..n {
            let full = sum_full(&g, &wa[gi], &wb[gi]);
            assert_eq!(full[..k].iter().filter(|&&v| v != 0).count(), 1);
            let r = (wa[gi].r_share as u64 + wb[gi].r_share as u64) & rmask;
            let r_low = r & ((1 << sh.frac_bits) - 1);
            let alpha = (k - (r >> sh.frac_bits) as usize) & (k - 1);
            assert_eq!(full[2 * k + alpha] == fp61_mul(r_low, r_low), gi != 1, "gate {gi}");
        }
    }
    #[test]
    fn rejects_corrupted_ot_candidate_independently_of_point_bit() {
        let sh = SHAPES[0];
        let sd = seeds(41);
        let pk = PairKeys::new(&sd.bh);
        for index in 0..2 {
            for choice in 0..2 {
                let base = (0x5e1ec7..).find(|&gate| {
                    prefix_input(&pk, gate, sh.depth()).bits >> (sh.depth()-1) == choice
                }).unwrap();
                *OT_CHEAT.lock().unwrap() = Some((base, 0, index));
                let (a, b, _) = run_local_with(sh, base, 1, sd, true, None);
                *OT_CHEAT.lock().unwrap() = None;
                assert_eq!((a.err(), b.err()), (Some(DkgAbort::CandidateMismatch), Some(DkgAbort::CandidateMismatch)));
            }
        }
    }
}
