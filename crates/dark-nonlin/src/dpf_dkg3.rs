//! Dealer-free generation of vector-payload `DPF` spline correlations among three custodians.
//!
//! [`crate::vec_spline3pc`] has a rotating dealer `d` pick the mask `r`, the point `alpha = -r_top mod K` and
//! the payload `beta = (1, r_low, ..., r_low^deg)`, and send both evaluators the correction words. `d` therefore
//! knows every mask it deals. Here the two evaluators `A`, `B` generate the same correlation jointly and the third
//! custodian `H` only supplies input-independent commodity randomness: it sends, never receives, and never sees
//! `r`, `alpha`, `beta` or any correction word.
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
//! - **Leaf.** With `C_p = sum_j c_{p,j}` over all leaf words and `tau_p = sum_j t_{p,j}`, off-path leaves cancel
//!   again: `C_B - C_A = c_1 - c_0` and `tau_A - tau_B = t_0 - t_1 = +-1`. The leaf correction is
//!   `(tau_A - tau_B) (e_slot (x) beta - C_A + C_B)`, where the one-hot `e_slot` over the `8` leaf slots is a fixed
//!   linear map of the monomials of the three low bits of `alpha`. Products of shared values are two `OLE`s each.
//!
//! The keys are byte-identical to `vspline_deal(table, r, seed_A, seed_B)` (`tests::dkg_keys_equal_dealer_keys`),
//! so [`crate::vec_spline3pc::vspline_eval_share`] and the one-hot check apply unchanged.
//!
//! ## What `H` is still trusted for
//! Semi-honest `H` learns nothing: its view is its own two pair seeds. A *malicious* `H` can deal inconsistent
//! commodity correlations, which yields wrong (or non-one-hot) keys; the evaluators' one-hot check catches a
//! non-one-hot leaf vector but not a consistent shift of `alpha`. The evaluators' joint choice of `r` makes the
//! mask unknown to every single custodian, which the dealer construction cannot provide.

use crate::aes_ggm::{Aes128, AesGgm, VdpfKey, VDPF_LEAF_BITS, VDPF_LEAF_SLOTS};
use crate::field61::{fp61_add, fp61_mul, fp61_reduce128, fp61_sub, P61};
use crate::turboshake::turboshake256;
use crate::vec_spline3pc::VecSplineTable;

pub const ROLE_A: usize = 0;
pub const ROLE_B: usize = 1;
pub const ROLE_H: usize = 2;
const S: usize = VDPF_LEAF_SLOTS;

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
    pub payload_len: usize,
}

impl Shape {
    pub fn of(t: &VecSplineTable) -> Self {
        Self { k_bits: t.k_bits, frac_bits: t.frac_bits, payload_len: t.payload_len() }
    }
    pub fn ring_bits(&self) -> usize {
        self.k_bits + self.frac_bits
    }
    fn depth(&self) -> usize {
        self.k_bits - VDPF_LEAF_BITS
    }
    fn degree(&self) -> usize {
        self.payload_len - 1
    }
    /// Bits that need `Fp61` arithmetic shares: `r_low` and the leaf-slot bits of `alpha`.
    fn fp_bits(&self) -> usize {
        self.frac_bits + VDPF_LEAF_BITS
    }
    fn check(&self) {
        assert!(self.k_bits >= VDPF_LEAF_BITS && self.k_bits <= 20 && self.ring_bits() <= 32);
        assert!((2..=4).contains(&self.payload_len));
    }
    /// `OLE` dimensions per gate, in protocol order.
    fn ole_dims(&self) -> Vec<(usize, usize)> {
        let (l, d) = (self.payload_len, self.degree());
        let mut v = Vec::new();
        for m in 2..=d {
            for _ in 1..m {
                v.push((1, 1));
            }
        }
        v.extend(std::iter::repeat((1, 1)).take(6)); // b0 b1, b0 b2, b1 b2
        v.extend(std::iter::repeat((1, 1)).take(2)); // (b0 b1) b2
        v.push((S, l));
        v.push((l, S));
        v.push((1, S * l));
        v.push((S * l, 1));
        v
    }
}

/// Seeds one role holds. `A` and `B` hold an own seed and their seed with `H`; `H` holds both pair seeds.
#[derive(Clone, Copy)]
pub enum Seeds {
    A { own: [u8; 32], with_h: [u8; 32] },
    B { own: [u8; 32], with_h: [u8; 32] },
    H { with_a: [u8; 32], with_b: [u8; 32] },
}

/// One evaluator's output for a gate: its key and its additive share of the mask mod `2^R`.
#[derive(Clone, Debug)]
pub struct GateShare {
    pub key: VdpfKey,
    pub r_share: u32,
}

// ------------------------------------------------------------------------------------------------------
// AES-CTR streams
// ------------------------------------------------------------------------------------------------------

fn derive_key(seed: &[u8; 32], label: &str) -> Aes128 {
    let mut inp = b"hfhss/dpf-dkg3/v1/".to_vec();
    inp.extend_from_slice(label.as_bytes());
    inp.extend_from_slice(seed);
    let mut k = [0u8; 16];
    turboshake256(&inp, 0x1F, &mut k);
    Aes128::new(&k)
}

/// AES-CTR keystream, `XOF_BLOCKS` blocks per refill.
const XOF_BLOCKS: usize = 8;

struct Xof<'a> {
    aes: &'a Aes128,
    nonce: u64,
    ctr: u64,
    buf: [[u8; 16]; XOF_BLOCKS],
    pos: usize,
}

impl<'a> Xof<'a> {
    fn new(aes: &'a Aes128, nonce: u64) -> Self {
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
    fn bit(&mut self) -> bool {
        self.bytes::<1>()[0] & 1 == 1
    }
    fn u64(&mut self) -> u64 {
        u64::from_le_bytes(self.bytes::<8>())
    }
    fn fp(&mut self) -> u64 {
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
}

impl PairKeys {
    fn new(pair: &[u8; 32]) -> Self {
        Self { bits: derive_key(pair, "bits"), ole: derive_key(pair, "ole"), ot: derive_key(pair, "ot") }
    }
}

/// A's commodity material for one gate.
#[derive(Default)]
struct CorrA {
    bit_u: Vec<bool>,
    bit_z64: Vec<u64>,
    bit_zfp: Vec<u64>,
    ole_u: Vec<Vec<u64>>,
    ole_z: Vec<Vec<u64>>,
    /// OT A -> B: A's two pads per level.
    ot1_r: Vec<[[u8; 16]; 2]>,
    /// OT B -> A: A's choice pad bit and (from H) the matching pad.
    ot2_delta: Vec<bool>,
    ot2_rd: Vec<[u8; 16]>,
}

#[derive(Default)]
struct CorrB {
    bit_v: Vec<bool>,
    bit_z64: Vec<u64>,
    bit_zfp: Vec<u64>,
    ole_v: Vec<Vec<u64>>,
    ole_z: Vec<Vec<u64>>,
    ot1_delta: Vec<bool>,
    ot1_rd: Vec<[u8; 16]>,
    ot2_r: Vec<[[u8; 16]; 2]>,
}

fn corr_a_local(pk: &PairKeys, sh: &Shape, gate: u64) -> CorrA {
    let mut c = CorrA::default();
    let mut xb = Xof::new(&pk.bits, gate);
    for i in 0..sh.ring_bits() {
        c.bit_u.push(xb.bit());
        c.bit_z64.push(xb.u64());
        if i < sh.fp_bits() {
            c.bit_zfp.push(xb.fp());
        }
    }
    let mut xo = Xof::new(&pk.ole, gate);
    for (p, q) in sh.ole_dims() {
        c.ole_u.push((0..p).map(|_| xo.fp()).collect());
        c.ole_z.push((0..p * q).map(|_| xo.fp()).collect());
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
    for _ in 0..sh.ring_bits() {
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

/// H completes both sides: B's product shares and OT pad, A's OT pad. Returns the bytes for A and for B.
fn helper_gate(a: &CorrA, b: &CorrB, sh: &Shape, to_a: &mut Vec<u8>, to_b: &mut Vec<u8>) {
    for i in 0..sh.ring_bits() {
        let uv = (a.bit_u[i] & b.bit_v[i]) as u64;
        to_b.extend_from_slice(&uv.wrapping_sub(a.bit_z64[i]).to_le_bytes());
        if i < sh.fp_bits() {
            to_b.extend_from_slice(&fp61_sub(uv, a.bit_zfp[i]).to_le_bytes());
        }
    }
    for (o, (p, q)) in sh.ole_dims().into_iter().enumerate() {
        for ii in 0..p {
            for jj in 0..q {
                let z = fp61_sub(fp61_mul(a.ole_u[o][ii], b.ole_v[o][jj]), a.ole_z[o][ii * q + jj]);
                to_b.extend_from_slice(&z.to_le_bytes());
            }
        }
    }
    for lvl in 0..sh.depth() {
        to_b.extend_from_slice(&a.ot1_r[lvl][b.ot1_delta[lvl] as usize]);
        to_a.extend_from_slice(&b.ot2_r[lvl][a.ot2_delta[lvl] as usize]);
    }
}

fn helper_bytes_b(sh: &Shape) -> usize {
    8 * sh.ring_bits() + 8 * sh.fp_bits() + 8 * sh.ole_dims().iter().map(|(p, q)| p * q).sum::<usize>() + 16 * sh.depth()
}

fn read_u64(b: &[u8], off: &mut usize) -> u64 {
    let v = u64::from_le_bytes(b[*off..*off + 8].try_into().unwrap());
    *off += 8;
    v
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

fn get_fps(b: &[u8], off: &mut usize, n: usize) -> Vec<u64> {
    (0..n).map(|_| read_u64(b, off)).collect()
}

fn pack_bits(bits: &[bool]) -> Vec<u8> {
    let mut out = vec![0u8; bits.len().div_ceil(8)];
    for (i, &b) in bits.iter().enumerate() {
        out[i / 8] |= (b as u8) << (i % 8);
    }
    out
}

fn unpack_bits(b: &[u8], n: usize) -> Vec<bool> {
    assert!(b.len() == n.div_ceil(8), "bit message length");
    (0..n).map(|i| (b[i / 8] >> (i % 8)) & 1 == 1).collect()
}

// ------------------------------------------------------------------------------------------------------
// Helper role
// ------------------------------------------------------------------------------------------------------

/// `H`: derive both sides' commodity material for `n` gates starting at gate index `base`, send A's and B's
/// completions, receive nothing.
pub fn run_helper(chan: &mut impl Chan3, sh: Shape, base: u64, n: usize, with_a: &[u8; 32], with_b: &[u8; 32]) {
    sh.check();
    let (pka, pkb) = (PairKeys::new(with_a), PairKeys::new(with_b));
    let (mut to_a, mut to_b) = (Vec::with_capacity(16 * sh.depth() * n), Vec::with_capacity(helper_bytes_b(&sh) * n));
    for g in 0..n as u64 {
        let a = corr_a_local(&pka, &sh, base + g);
        let b = corr_b_local(&pkb, &sh, base + g);
        helper_gate(&a, &b, &sh, &mut to_a, &mut to_b);
    }
    chan.send(ROLE_A, to_a);
    chan.send(ROLE_B, to_b);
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
    bit_z64: Vec<u64>,
    bit_zfp: Vec<u64>,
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

    /// Commodity bit products: `x_i y_i` shares in `Z_{2^64}` (all bits) and `Fp61` (first `fp_bits`).
    fn bit_products(&self, chan: &mut impl Chan3, mine: &[Vec<bool>]) -> (Vec<Vec<u64>>, Vec<Vec<u64>>) {
        let r = self.sh.ring_bits();
        let masked: Vec<bool> = (0..self.n).flat_map(|g| (0..r).map(move |i| (g, i))).map(|(g, i)| mine[g][i] ^ self.corr[g].bit_mask[i]).collect();
        let other = unpack_bits(&self.swap(chan, pack_bits(&masked)), self.n * r);
        let mut s64 = Vec::with_capacity(self.n);
        let mut sfp = Vec::with_capacity(self.n);
        for g in 0..self.n {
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
                v64.push((lin as u64).wrapping_add((sign_uv as u64).wrapping_mul(c.bit_z64[i])));
                if i < self.sh.fp_bits() {
                    let lf = if lin < 0 { fp61_sub(0, (-lin) as u64) } else { lin as u64 };
                    let z = if sign_uv < 0 { fp61_sub(0, c.bit_zfp[i]) } else { c.bit_zfp[i] };
                    vfp.push(fp61_add(lf, z));
                }
            }
            s64.push(v64);
            sfp.push(vfp);
        }
        (s64, sfp)
    }

    /// One round of OLEs: `items[(gate, ole_index)] = my vector`. Returns my shares of each outer product.
    fn oles(&self, chan: &mut impl Chan3, items: &[(usize, usize, Vec<u64>)]) -> Vec<Vec<u64>> {
        let dims = self.sh.ole_dims();
        let mut msg = Vec::new();
        for (g, o, x) in items {
            let m = &self.corr[*g].ole_mask[*o];
            assert_eq!(x.len(), m.len());
            put_fps(&mut msg, &x.iter().zip(m).map(|(&a, &b)| fp61_sub(a, b)).collect::<Vec<_>>());
        }
        let other = self.swap(chan, msg);
        let mut off = 0;
        let mut out = Vec::with_capacity(items.len());
        for (g, o, x) in items {
            let (p, q) = dims[*o];
            let c = &self.corr[*g];
            if self.is_a {
                // A: x_i e_j + z_A.
                let e = get_fps(&other, &mut off, q);
                out.push((0..p * q).map(|ij| fp61_add(fp61_mul(x[ij / q], e[ij % q]), c.ole_z[*o][ij])).collect());
            } else {
                // B: d_i v_j + z_B.
                let d = get_fps(&other, &mut off, p);
                out.push((0..p * q).map(|ij| fp61_add(fp61_mul(d[ij / q], c.ole_mask[*o][ij % q]), c.ole_z[*o][ij])).collect());
            }
        }
        assert_eq!(off, other.len(), "OLE message length");
        out
    }
}

/// `A` or `B`: generate `n` spline correlations of shape `sh`, gate indices `base..base + n`.
pub fn run_evaluator(chan: &mut impl Chan3, g: &AesGgm, sh: Shape, base: u64, n: usize, seeds: Seeds) -> Vec<GateShare> {
    sh.check();
    let (is_a, own, with_h) = match seeds {
        Seeds::A { own, with_h } => (true, own, with_h),
        Seeds::B { own, with_h } => (false, own, with_h),
        Seeds::H { .. } => panic!("run_helper serves the helper role"),
    };
    let pk = PairKeys::new(&with_h);
    let own_key = derive_key(&own, "own");
    let (r, f, l, depth, deg) = (sh.ring_bits(), sh.frac_bits, sh.payload_len, sh.depth(), sh.degree());

    // Commodity material: local half from the pair seed, the rest from H.
    let from_h = chan.recv(ROLE_H);
    let mut off = 0;
    let mut corr = Vec::with_capacity(n);
    for gi in 0..n as u64 {
        let gate = base + gi;
        if is_a {
            let mut c = corr_a_local(&pk, &sh, gate);
            c.ot2_rd = (0..depth).map(|_| read16(&from_h, &mut off)).collect();
            corr.push(Corr {
                bit_mask: c.bit_u,
                bit_z64: c.bit_z64,
                bit_zfp: c.bit_zfp,
                ole_mask: c.ole_u,
                ole_z: c.ole_z,
                ot_send_r: c.ot1_r,
                ot_recv: c.ot2_delta.into_iter().zip(c.ot2_rd).collect(),
            });
        } else {
            let mut c = corr_b_local(&pk, &sh, gate);
            for i in 0..r {
                c.bit_z64.push(read_u64(&from_h, &mut off));
                if i < sh.fp_bits() {
                    c.bit_zfp.push(read_u64(&from_h, &mut off));
                }
            }
            for (p, q) in sh.ole_dims() {
                c.ole_z.push(get_fps(&from_h, &mut off, p * q));
            }
            c.ot1_rd = (0..depth).map(|_| read16(&from_h, &mut off)).collect();
            corr.push(Corr {
                bit_mask: c.bit_v,
                bit_z64: c.bit_z64,
                bit_zfp: c.bit_zfp,
                ole_mask: c.ole_v,
                ole_z: c.ole_z,
                ot_send_r: c.ot2_r,
                ot_recv: c.ot1_delta.into_iter().zip(c.ot1_rd).collect(),
            });
        }
    }
    assert_eq!(off, from_h.len(), "helper message length");
    let ev = Ev { is_a, sh, n, corr };

    // Private inputs: mask bits, root seed, selection masks.
    let mut bits = Vec::with_capacity(n);
    let mut roots = Vec::with_capacity(n);
    let mut sel_masks: Vec<Vec<[u8; 16]>> = Vec::with_capacity(n);
    for gi in 0..n as u64 {
        let mut xo = Xof::new(&own_key, base + gi);
        bits.push((0..r).map(|_| xo.bit()).collect::<Vec<bool>>());
        roots.push(split_t(xo.block()).0);
        sel_masks.push((0..depth).map(|_| xo.block()).collect());
    }

    // 1. Bit products -> arithmetic shares; OT choices for every level ride along.
    let (b64, bfp) = ev.bit_products(chan, &bits);
    let lvl_bit = |gate: usize, lvl: usize| bits[gate][f + (sh.k_bits - 1 - lvl)];
    let choices: Vec<bool> = (0..n).flat_map(|gi| (0..depth).map(move |lvl| (gi, lvl))).map(|(gi, lvl)| lvl_bit(gi, lvl) ^ ev.corr[gi].ot_recv[lvl].0).collect();
    let their_choices = unpack_bits(&ev.swap(chan, pack_bits(&choices)), n * depth);
    let arith64 = |gi: usize, i: usize| (bits[gi][i] as u64).wrapping_sub(b64[gi][i].wrapping_mul(2));
    let arithfp = |gi: usize, i: usize| fp61_sub(bits[gi][i] as u64, fp61_add(bfp[gi][i], bfp[gi][i]));
    let rmask: u64 = (1u64 << r) - 1;
    let mut r_share = Vec::with_capacity(n);
    let mut lpow: Vec<Vec<u64>> = Vec::with_capacity(n);
    let mut slot_bits: Vec<[u64; 3]> = Vec::with_capacity(n);
    for gi in 0..n {
        let mut acc = 0u64;
        for i in 0..f {
            acc = acc.wrapping_add(arith64(gi, i) << i);
        }
        for j in 0..sh.k_bits {
            acc = acc.wrapping_sub(arith64(gi, f + j) << (f + j));
        }
        r_share.push((acc & rmask) as u32);
        let mut lv = 0u64;
        for i in 0..f {
            lv = fp61_add(lv, fp61_mul(arithfp(gi, i), 1u64 << i));
        }
        let mut pw = vec![1u64; deg + 1];
        for m in 1..=deg {
            pw[m] = fp61_mul(pw[m - 1], lv);
        }
        lpow.push(pw);
        slot_bits.push([arithfp(gi, f), arithfp(gi, f + 1), arithfp(gi, f + 2)]);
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
    let res = ev.oles(chan, &items);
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
    let mut items = Vec::new();
    for gi in 0..n {
        let (p01, b2) = (mono[gi][3], mono[gi][4]);
        items.push((gi, n_pow + 6, vec![if is_a { p01 } else { b2 }]));
        items.push((gi, n_pow + 7, vec![if is_a { b2 } else { p01 }]));
    }
    let res = ev.oles(chan, &items);
    for gi in 0..n {
        let (p01, b2) = (mono[gi][3], mono[gi][4]);
        mono[gi][7] = fp61_add(fp61_mul(p01, b2), fp61_add(res[2 * gi][0], res[2 * gi + 1][0]));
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
    let o_t0 = n_pow + 8;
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
    let res = ev.oles(chan, &items);
    let t0: Vec<Vec<u64>> = (0..n)
        .map(|gi| {
            let (r1, r2) = (&res[2 * gi], &res[2 * gi + 1]);
            (0..S * l)
                .map(|idx| {
                    let (s, m) = (idx / l, idx % l);
                    // r1: (S x L) outer product e_A (x) beta_B; r2: (L x S) beta_A (x) e_B.
                    let local = fp61_mul(onehot[gi][s], beta[gi][m]);
                    fp61_add(local, fp61_add(r1[s * l + m], r2[m * S + s]))
                })
                .collect()
        })
        .collect();

    // 5. GGM levels over the full trees.
    let mut seeds_v: Vec<Vec<[u8; 16]>> = roots.iter().map(|&s| vec![s]).collect();
    let mut ts_v: Vec<Vec<bool>> = (0..n).map(|_| vec![!is_a]).collect();
    let mut s_cw: Vec<Vec<[u8; 16]>> = vec![Vec::with_capacity(depth); n];
    let mut t_packed = vec![0u32; n];
    let (mut nl, mut nr, mut tmp) = (Vec::new(), Vec::new(), Vec::new());
    for lvl in 0..depth {
        // Children of every node, and this party's XOR aggregates.
        let mut kids: Vec<(Vec<([u8; 16], bool)>, Vec<([u8; 16], bool)>)> = Vec::with_capacity(n);
        let mut agg: Vec<([u8; 16], [u8; 16], bool, bool)> = Vec::with_capacity(n);
        for gi in 0..n {
            g.expand(&seeds_v[gi], &mut nl, &mut nr, &mut tmp);
            let lk: Vec<([u8; 16], bool)> = nl.iter().map(|&s| split_t(s)).collect();
            let rk: Vec<([u8; 16], bool)> = nr.iter().map(|&s| split_t(s)).collect();
            let (mut al, mut ar, mut tl, mut tr) = ([0u8; 16], [0u8; 16], false, false);
            for ((sl, xl), (sr, xr)) in lk.iter().zip(&rk) {
                al = xor16(&al, sl);
                ar = xor16(&ar, sr);
                tl ^= xl;
                tr ^= xr;
            }
            kids.push((lk, rk));
            agg.push((al, ar, tl, tr));
        }
        // OT sender messages: candidate j is the aggregate on side j ^ 1 ^ my_bit, re-masked.
        let mut msg = Vec::with_capacity(32 * n);
        for gi in 0..n {
            let mb = lvl_bit(gi, lvl);
            let (al, ar, _, _) = agg[gi];
            let side = |j: usize| if (j ^ 1 ^ mb as usize) == 0 { al } else { ar };
            let e = their_choices[gi * depth + lvl] as usize;
            let pads = ev.corr[gi].ot_send_r[lvl];
            for j in 0..2 {
                msg.extend_from_slice(&xor16(&xor16(&side(j), &sel_masks[gi][lvl]), &pads[j ^ e]));
            }
        }
        let other = ev.swap(chan, msg);
        // Receive: M_{my_bit} xor r_delta = peer's aggregate on side not-alpha, under the peer's mask.
        let mut shares = Vec::with_capacity(18 * n);
        for gi in 0..n {
            let mb = lvl_bit(gi, lvl) as usize;
            let mut o = 32 * gi + 16 * mb;
            let got = xor16(&read16(&other, &mut o), &ev.corr[gi].ot_recv[lvl].1);
            let sh_s = xor16(&got, &sel_masks[gi][lvl]);
            let (_, _, tl, tr) = agg[gi];
            let bit = lvl_bit(gi, lvl);
            shares.extend_from_slice(&sh_s);
            shares.push((tl ^ bit ^ is_a) as u8);
            shares.push((tr ^ bit) as u8);
        }
        let other = ev.swap(chan, shares.clone());
        for gi in 0..n {
            let o = 18 * gi;
            let cws: [u8; 16] = xor16(&shares[o..o + 16].try_into().unwrap(), &other[o..o + 16].try_into().unwrap());
            let cwl = (shares[o + 16] ^ other[o + 16]) & 1 == 1;
            let cwr = (shares[o + 17] ^ other[o + 17]) & 1 == 1;
            t_packed[gi] |= ((cwl as u32) << (2 * lvl)) | ((cwr as u32) << (2 * lvl + 1));
            s_cw[gi].push(cws);
            let (lk, rk) = &kids[gi];
            let len = seeds_v[gi].len();
            let mut ns = Vec::with_capacity(2 * len);
            let mut nt = Vec::with_capacity(2 * len);
            for i in 0..len {
                let tp = ts_v[gi][i];
                let ((mut sl, mut tl), (mut sr, mut tr)) = (lk[i], rk[i]);
                if tp {
                    sl = xor16(&sl, &cws);
                    tl ^= cwl;
                    sr = xor16(&sr, &cws);
                    tr ^= cwr;
                }
                ns.push(sl);
                nt.push(tl);
                ns.push(sr);
                nt.push(tr);
            }
            seeds_v[gi] = ns;
            ts_v[gi] = nt;
        }
    }

    // 6. Leaf: aggregates of leaf words and control bits, then cw = sigma * (T0 -+ C).
    let nw = S * l;
    let mut w_share: Vec<Vec<u64>> = Vec::with_capacity(n);
    let mut sigma: Vec<u64> = Vec::with_capacity(n);
    let mut blk = Vec::new();
    for gi in 0..n {
        let mut c = vec![0u64; nw];
        let mut tau = 0u64;
        blk.clear();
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
        w_share.push((0..nw).map(|i| if is_a { fp61_sub(t0[gi][i], c[i]) } else { fp61_add(t0[gi][i], c[i]) }).collect());
        sigma.push(if is_a { tau } else { fp61_sub(0, tau) });
    }
    let o_sw = n_pow + 10;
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
    let res = ev.oles(chan, &items);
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
    let theirs = get_fps(&other, &mut off, cw_share.len());
    (0..n)
        .map(|gi| {
            let leaf_cw: Vec<u64> = (0..nw).map(|i| fp61_add(cw_share[gi * nw + i], theirs[gi * nw + i])).collect();
            GateShare {
                key: VdpfKey {
                    domain_bits: sh.k_bits,
                    payload_len: l,
                    party: if is_a { 0 } else { 1 },
                    root_seed: roots[gi],
                    s_cw: s_cw[gi].clone(),
                    t_cw_packed: t_packed[gi],
                    leaf_cw,
                },
                r_share: r_share[gi],
            }
        })
        .collect()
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

/// Run all three roles on threads. Returns `(A's shares, B's shares, traffic per role)`.
pub fn run_local(sh: Shape, base: u64, n: usize, seed_a: [u8; 32], seed_b: [u8; 32], ah: [u8; 32], bh: [u8; 32]) -> (Vec<GateShare>, Vec<GateShare>, [Traffic; 3]) {
    let [mut ca, mut cb, mut chh] = mem_mesh();
    std::thread::scope(|s| {
        let ta = s.spawn(move || {
            let g = AesGgm::new();
            let out = run_evaluator(&mut ca, &g, sh, base, n, Seeds::A { own: seed_a, with_h: ah });
            (out, ca.traffic)
        });
        let tb = s.spawn(move || {
            let g = AesGgm::new();
            let out = run_evaluator(&mut cb, &g, sh, base, n, Seeds::B { own: seed_b, with_h: bh });
            (out, cb.traffic)
        });
        let th = s.spawn(move || {
            run_helper(&mut chh, sh, base, n, &ah, &bh);
            chh.traffic
        });
        let (oa, tra) = ta.join().unwrap();
        let (ob, trb) = tb.join().unwrap();
        let trh = th.join().unwrap();
        (oa, ob, [tra, trb, trh])
    })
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

    fn table(sh: Shape) -> VecSplineTable {
        let out_bits = (sh.degree() * sh.frac_bits) as u32 + 4;
        VecSplineTable::from_fn(sh.k_bits, sh.frac_bits, sh.degree(), out_bits.max(20), -1.0, 2.0, |x| x)
    }

    fn seeds(tag: u8) -> ([u8; 32], [u8; 32], [u8; 32], [u8; 32]) {
        let mk = |i: u8| {
            let mut s = [0u8; 32];
            turboshake256(&[tag, i], 0x1F, &mut s);
            s
        };
        (mk(1), mk(2), mk(3), mk(4))
    }

    const SHAPES: [Shape; 4] = [
        Shape { k_bits: 8, frac_bits: 14, payload_len: 3 },  // quad256 (every 3-proc table but exp)
        Shape { k_bits: 12, frac_bits: 10, payload_len: 3 }, // the 3-proc exp table
        Shape { k_bits: 6, frac_bits: 12, payload_len: 4 },  // cubic64
        Shape { k_bits: 3, frac_bits: 4, payload_len: 2 },   // depth 0: the leaf alone
    ];

    #[test]
    fn dkg_keys_equal_dealer_keys() {
        let g = AesGgm::new();
        for (si, &sh) in SHAPES.iter().enumerate() {
            let (sa, sb, ah, bh) = seeds(si as u8);
            let n = 48;
            let (oa, ob, _) = run_local(sh, 1000, n, sa, sb, ah, bh);
            let t = table(sh);
            let rmask = (1u64 << sh.ring_bits()) - 1;
            for gi in 0..n {
                let r = ((oa[gi].r_share as u64 + ob[gi].r_share as u64) & rmask) as u32;
                let (k0, k1) = vspline_deal(&g, &t, r, oa[gi].key.root_seed, ob[gi].key.root_seed);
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
            let (sa, sb, ah, bh) = seeds(20 + ti as u8);
            let n = 64;
            let (oa, ob, _) = run_local(sh, 77, n, sa, sb, ah, bh);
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

    /// The helper only sends; each evaluator receives exactly one message from it.
    #[test]
    fn helper_sends_only() {
        let sh = SHAPES[0];
        let (sa, sb, ah, bh) = seeds(9);
        let (_, _, tr) = run_local(sh, 0, 16, sa, sb, ah, bh);
        assert_eq!(tr[ROLE_H].recv_bytes, 0);
        assert_eq!(tr[ROLE_A].sent_msgs[ROLE_H] + tr[ROLE_B].sent_msgs[ROLE_H], 0);
        assert_eq!(tr[ROLE_H].sent_msgs, [1, 1, 0]);
        assert_eq!(tr[ROLE_H].sent_bytes[ROLE_B] as usize, 16 * helper_bytes_b(&sh));
    }

    /// Masks are fresh per gate and per run: two runs with different own seeds give different `r` for the same
    /// helper seeds, and the reconstructed mask's top and low parts match the key's point and payload.
    #[test]
    fn mask_point_and_payload_agree() {
        let g = AesGgm::new();
        let sh = SHAPES[0];
        let (sa, sb, ah, bh) = seeds(3);
        let (oa, ob, _) = run_local(sh, 0, 32, sa, sb, ah, bh);
        let (sa2, _, _, _) = seeds(4);
        let (oa2, ob2, _) = run_local(sh, 0, 32, sa2, sb, ah, bh);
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

    /// Tooth: a helper that corrupts one OT pad (B's pad for gate 5, level 2) makes gate 5's keys differ from the
    /// dealer keys and its reconstructed vector stop being one-hot, while every other gate still matches.
    #[test]
    fn tooth_corrupt_helper_pad_breaks_only_that_gate() {
        let g = AesGgm::new();
        let sh = SHAPES[0];
        let (sa, sb, ah, bh) = seeds(5);
        let n = 8;
        let [mut ca, mut cb, mut chh] = mem_mesh();
        let (oa, ob) = std::thread::scope(|s| {
            let ta = s.spawn(move || run_evaluator(&mut ca, &AesGgm::new(), sh, 0, n, Seeds::A { own: sa, with_h: ah }));
            let tb = s.spawn(move || run_evaluator(&mut cb, &AesGgm::new(), sh, 0, n, Seeds::B { own: sb, with_h: bh }));
            // Honest helper computation, then flip one byte of B's OT pad for gate 5, level 2.
            let (pka, pkb) = (PairKeys::new(&ah), PairKeys::new(&bh));
            let (mut to_a, mut to_b) = (Vec::new(), Vec::new());
            for gi in 0..n as u64 {
                helper_gate(&corr_a_local(&pka, &sh, gi), &corr_b_local(&pkb, &sh, gi), &sh, &mut to_a, &mut to_b);
            }
            let per_b = helper_bytes_b(&sh);
            let off = 5 * per_b + per_b - 16 * sh.depth() + 16 * 2;
            to_b[off] ^= 0x40;
            chh.send(ROLE_A, to_a);
            chh.send(ROLE_B, to_b);
            (ta.join().unwrap(), tb.join().unwrap())
        });
        let t = table(sh);
        let rmask = (1u64 << sh.ring_bits()) - 1;
        let k = 1usize << sh.k_bits;
        for gi in 0..n {
            let r = ((oa[gi].r_share as u64 + ob[gi].r_share as u64) & rmask) as u32;
            let (k0, k1) = vspline_deal(&g, &t, r, oa[gi].key.root_seed, ob[gi].key.root_seed);
            let full: Vec<u64> = vdpf_eval_full(&g, &oa[gi].key).iter().zip(vdpf_eval_full(&g, &ob[gi].key)).map(|(&x, y)| fp61_add(x, y)).collect();
            let nonzero = full[..k].iter().filter(|&&v| v != 0).count();
            if gi == 5 {
                assert_ne!(oa[gi].key, k0);
                assert!(nonzero > 1, "corrupted gate still one-hot");
            } else {
                assert_eq!((oa[gi].key.clone(), ob[gi].key.clone()), (k0, k1), "gate {gi}");
                assert_eq!(nonzero, 1);
            }
        }
    }
}
