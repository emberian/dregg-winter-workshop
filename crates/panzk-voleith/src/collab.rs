//! Pair-Seeded 3-Custodian Collaborative VOLE-in-the-Head (`3PC` RSS with active 1-of-3 security).
//!
//! Three custodians `(P_0, P_1, P_2)` hold a 2-of-3 replicated secret sharing (RSS) of the witness
//! `w = w^{(0)} ^ w^{(1)} ^ w^{(2)}` and three pair-seeds `(s_0, s_1, s_2)`:
//!
//! * Pair `0 = (0, 1)`: held by `P_0` and `P_1`; `P_2` knows 0 bits.
//! * Pair `1 = (1, 2)`: held by `P_1` and `P_2`; `P_0` knows 0 bits.
//! * Pair `2 = (2, 0)`: held by `P_2` and `P_0`; `P_1` knows 0 bits.
//!
//! Each pair `p` deterministically expands a full `tau`-tree GGM forest `(u_p, V_p, com_p)` from
//! `s_p`. Because every share `(w^{(p)}, u_p, V_p)` is held by **two** custodians (at least one
//! honest under 1-of-3 corruption):
//!
//! 1. **Witness-independent commitment & consistency (`Msg1`, `Msg2`):** Both holders of pair `p`
//!    independently compute `(h_com_p, corrections_p)` and `(u_hash_p, vh_p, d_p)` and compare
//!    hashes before any message is revealed. Any discrepancy triggers an immediate
//!    [`CollabError::IdentifiableAbort`] with `0` punctured leaves opened and `0` witness bits
//!    leaked.
//! 2. **Malicious-secure 3PC QuickSilver (`Msg3`) with zero selective-failure leakage:** Every
//!    diagonal/linear/mask share `diag_p` is computed independently by both holders of pair `p`.
//!    Each off-diagonal cross-term `cross_c` (connecting pair `p_u = c` and pair `p_w = (c+2)%3`,
//!    both held by `P_c`) is blinded into additive shares `(m_{z,c}, c_{z,c})` and verified via a
//!    witness-independent `GF(2^320)` inner-product sacrifice where partner `P_u` confirms
//!    `H(U' || m')` before `P_w` ever multiplies `W`. Any shift `V^{(p)}_i <- V^{(p)}_i + eta` is
//!    caught with probability `>= 1 - 2 / 2^320` and [`CollabError::IdentifiableAbort`] *before*
//!    `Msg3` is revealed, independent of the secret witness `w`.
//! 3. **Public verifier ([`verify_collab`]):** Reconstructs the three punctured pair-forests at the
//!    same Fiat-Shamir challenge `Delta`, sums their verifier VOLE columns, applies the summed
//!    corrections, and discharges the exact same [`crate::View`] consistency and QuickSilver checks
//!    as single-prover VOLEitH.

use dsig_binfield::ext::dot;
use panzk_xorand::Lin;
use zeroize::Zeroize;

use crate::field::{FIELD_BITS, FIELD_WORDS, Gf, and_bit, at_bit, from_bytes_many, pack};
use crate::ro::{DIGEST_BYTES, Digest, Ro};
use crate::vole::{self, Com, Seed, VoleHash, words};
use crate::{
    Chall3, Instance, Msg2, Msg3, Opening, Params, Shape, Slot, View, VoleError, chall2, chall3,
    chall3_at, chall3_prefix, chis, decode_delta, get_bit, grinding_ok,
};

/// The three custodian pairs: pair `0 = (0, 1)`, pair `1 = (1, 2)`, pair `2 = (2, 0)`.
pub const PAIRS: [(usize, usize); 3] = [(0, 1), (1, 2), (2, 0)];

/// The two pair indices held by custodian `c in 0..3`: `[p_u, p_w]` where `p_u = c` and
/// `p_w = (c + 2) % 3`. The missing pair (0 bits known to `c`) is `(c + 1) % 3`.
pub const fn custodian_pairs(custodian: usize) -> [usize; 2] {
    [custodian, (custodian + 2) % 3]
}

/// The pair index missing from custodian `c in 0..3`.
pub const fn missing_pair(custodian: usize) -> usize {
    (custodian + 1) % 3
}

/// Stage at which an actively malicious custodian was caught.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CollabStage {
    /// Pair holders disagreed on `h_com_p` or `corrections_p` before `Msg1`.
    Commit,
    /// Pair holders disagreed on `(u_hash_p, vh_p, d_p)` before `Msg2`.
    Consistency,
    /// Cross-term inner-product hash or sacrifice failed before `Msg3`.
    QuicksilverVerify,
    /// Pair holders disagreed on their combined `Msg3` share `S_p` before `Msg3` release.
    QuicksilverOpen,
    /// Pair holders disagreed on the punctured GGM tree openings in Round 4.
    Open,
}

/// Error returned by collaborative proving or verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CollabError {
    /// Underlying VOLEitH parameter, witness, shape, or verification error.
    Vole(VoleError),
    /// Active cheating caught before leaking the witness; identifies the conflicting pair `(a, b)`
    /// (at least one of `a`, `b` is corrupt; the third party is guaranteed honest under 1-of-3
    /// corruption) and the stage where it was caught.
    IdentifiableAbort { pair: (usize, usize), stage: CollabStage },
}

impl From<VoleError> for CollabError {
    fn from(e: VoleError) -> Self {
        CollabError::Vole(e)
    }
}

/// Adversarial deviation injected into a single custodian for negative/security testing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum CorruptAction {
    #[default]
    None,
    /// Flip a bit in one pair's `h_com` during `Msg1`.
    CorruptCom,
    /// Flip a bit in one pair's masked witness share `d_p` during `Msg2`.
    CorruptD,
    /// Selective-failure attack (`gemini-13` §Q1): shift `V^{(p)}_wire <- V^{(p)}_wire + delta`
    /// in the corrupt custodian's `Msg3` QuickSilver computation.
    ShiftVInMsg3 { wire: usize, delta: Gf },
    /// Corrupt the cross-term share `(c_{z,A}, c_{z,B})` sent to `P_w` while keeping `U'` honest.
    CorruptCrossC { delta_a: Gf, delta_b: Gf },
    /// Corrupt `U'` during another custodian's cross-term verification (`P_u` role).
    CorruptCrossU { index: usize, delta: Gf },
    /// Flip a bit in one pair's punctured opening during Round 4.
    CorruptOpen,
}

/// Inputs held jointly by the two custodians of pair `p`.
#[derive(Clone, Debug)]
pub struct PairInput {
    pub seed: [u8; 32],
    /// Pair `p`'s RSS share of all circuit wires (`w[i] = w0[i] ^ w1[i] ^ w2[i]`).
    pub witness_share: Vec<bool>,
}

/// Round-1 commitment message of collaborative VOLEitH.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CollabMsg1 {
    pub iv: [u8; 16],
    /// One tree-commitment digest per pair `(0,1), (1,2), (2,0)`.
    pub h_coms: [Digest; 3],
    /// Summed corrections `c_i = sum_p (u_{p, 0} ^ u_{p, i})` for trees `1 .. tau`, `lhat` bits each.
    pub corrections: Vec<Vec<u64>>,
}

/// Complete non-interactive proof produced by the 3 custodians and checked by [`verify_collab`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CollabProof {
    pub msg1: CollabMsg1,
    pub msg2: Msg2,
    pub msg3: Msg3,
    pub ctr: u32,
    /// Punctured GGM openings for each of the 3 pair-forests `(0,1), (1,2), (2,0)`.
    pub openings: [Vec<Opening>; 3],
}

/// Everything received by a single custodian during [`prove_collab_with_views`], for 1-of-3 privacy
/// analysis and simulator tests. Notice it contains ZERO data derived solely from the missing
/// pair's witness or seed before blinding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CustodianView {
    pub custodian: usize,
    pub iv: [u8; 16],
    /// Pair `p_u` and `p_w` inputs held by this custodian.
    pub own_pairs: [usize; 2],
    pub missing_pair: usize,
    /// The missing pair's public commitment and masked messages received during the run.
    pub missing_h_com: Digest,
    pub missing_corrections: Vec<Vec<u64>>,
    pub missing_u_hash: Vec<u64>,
    pub missing_vh_flat: Vec<u64>,
    pub missing_d: Vec<u64>,
    /// The cross-term verification message received when this custodian plays `P_w` (for prover
    /// `c = (custodian + 1) % 3`, whose `U` lives in the missing pair!).
    pub cross_c_z: [Gf; 2],
    pub cross_c_r: [Gf; 2],
    pub cross_rho: Gf,
    pub cross_alpha: Gf,
    pub cross_u_prime: Vec<Gf>,
    pub cross_m_prime: Gf,
    /// The missing pair's opened `Msg3` share `S_{missing}`.
    pub missing_s_share: [Gf; 2],
    /// The public proof messages seen by all parties.
    pub msg1: CollabMsg1,
    pub msg2: Msg2,
    pub msg3: Msg3,
    pub ctr: u32,
    pub missing_openings: Vec<Opening>,
}

/// Derive the pair-specific 16-byte IV from the shared session `iv` and pair index `p`.
fn pair_iv(iv: &[u8; 16], pair: usize) -> [u8; 16] {
    let mut ro = Ro::new(b"panzk-voleith/collab-iv");
    ro.absorb(iv).absorb(&[pair as u8]);
    let mut out = [0u8; 16];
    ro.squeeze(&mut out);
    out
}

/// Derive a uniform `GF(2^320)` element from an RO domain, seed, and tag bytes.
fn squeeze_gf(ro: &Ro) -> Gf {
    let mut buf = [0u8; 40];
    ro.squeeze(&mut buf);
    Gf::from_bytes(&buf)
}

/// Derive a vector of `len` uniform `GF(2^320)` elements from an RO state.
fn squeeze_gf_vec(ro: &Ro, len: usize) -> Vec<Gf> {
    if len == 0 {
        return Vec::new();
    }
    let mut buf = vec![0u8; 40 * len];
    ro.squeeze(&mut buf);
    from_bytes_many(&buf)
}

/// Derive the 2-of-3 RSS wire shares `(w^{(0)}, w^{(1)}, w^{(2)})` for a valid witness `w`.
///
/// Fixed inputs live on pair `0` (and `false` on pairs `1, 2`); committed wires are split into
/// uniform 2-of-3 XOR shares; every derived wire is computed locally per pair so
/// `w^{(0)}[i] ^ w^{(1)}[i] ^ w^{(2)}[i] == w[i]` for every wire `i`.
pub fn share_witness(inst: &Instance<'_>, params: &Params, w: &[bool], rng_seed: [u8; 32]) -> Result<[Vec<bool>; 3], VoleError> {
    let shape = Shape::new(inst, params)?;
    let c = inst.circuit;
    let ok = w.len() == c.wires()
        && inst.fixed.iter().all(|&(i, b)| w[i as usize] == b)
        && c.sat(w)
        && inst.claims.iter().all(|(l, b)| l.eval(w) == *b);
    if !ok {
        return Err(VoleError::Witness);
    }
    let mut ro = Ro::new(b"panzk-voleith/collab-share");
    ro.absorb(&rng_seed);
    let mut rand_bytes = vec![0u8; (2 * shape.ell).div_ceil(8).max(1)];
    ro.squeeze(&mut rand_bytes);
    let rand_bit = |idx: usize| (rand_bytes[idx / 8] >> (idx % 8)) & 1 == 1;

    let mut shares = [vec![false; c.wires()], vec![false; c.wires()], vec![false; c.wires()]];
    for (wire, s) in shape.slots.iter().enumerate() {
        match *s {
            Slot::Fixed(b) => {
                shares[0][wire] = b;
            }
            Slot::Committed(t) => {
                let t = t as usize;
                let s0 = rand_bit(2 * t);
                let s1 = rand_bit(2 * t + 1);
                shares[0][wire] = s0;
                shares[1][wire] = s1;
                shares[2][wire] = w[wire] ^ s0 ^ s1;
            }
            Slot::Derived => {}
        }
    }
    // Derive every linear wire locally per pair (pair 0 carries public constants).
    for p in 0..3 {
        derive_pair_wires(inst, &shape, p, &mut shares[p]);
    }
    debug_assert!((0..c.wires()).all(|i| (shares[0][i] ^ shares[1][i] ^ shares[2][i]) == w[i]));
    Ok(shares)
}

/// Fill derived wires of pair `p`'s wire share from its fixed and committed wires.
fn derive_pair_wires(inst: &Instance<'_>, shape: &Shape, pair: usize, ws: &mut [bool]) {
    let c = inst.circuit;
    let carry_const = pair == 0;
    let eval_form = |l: &Lin, ws: &[bool]| -> bool {
        let mut acc = carry_const && l.c;
        for &i in &l.ws {
            acc ^= ws[i as usize];
        }
        acc
    };
    for r in c.rows() {
        let o = r.out as usize;
        if matches!(shape.slots[o], Slot::Derived) {
            ws[o] = if r.a.ws.is_empty() {
                (r.a.c & eval_form(&r.b, ws)) ^ eval_form(&r.c, ws)
            } else {
                (r.b.c & eval_form(&r.a, ws)) ^ eval_form(&r.c, ws)
            };
        }
    }
}

/// Evaluate a linear form on pair `p`'s witness share (pair `0` includes the public constant `l.c`).
#[inline]
fn eval_form_pair(l: &Lin, ws: &[bool], pair: usize) -> bool {
    let mut acc = (pair == 0) && l.c;
    for &i in &l.ws {
        acc ^= ws[i as usize];
    }
    acc
}

/// Evaluate a linear form on pair `p`'s tags.
#[inline]
fn eval_tag_form(l: &Lin, tag: &[Gf]) -> Gf {
    l.ws.iter().fold(Gf::ZERO, |acc, &i| acc + tag[i as usize])
}

/// Secret state of one pair-forest held identically by both custodians in `PAIRS[pair]`.
struct PairForest {
    pair: usize,
    seed: [u8; 32],
    heaps: Vec<Vec<Seed>>,
    coms: Vec<Vec<Com>>,
    h_com: Digest,
    u0: Vec<u64>,
    corrections: Vec<Vec<u64>>,
    cols: Vec<Vec<u64>>,
    tags: Vec<Gf>,
    witness_share: Vec<bool>,
}

impl PairForest {
    fn expand(
        pair: usize,
        input: &PairInput,
        iv: &[u8; 16],
        shape: &Shape,
        params: &Params,
    ) -> Self {
        let piv = pair_iv(iv, pair);
        let mut ro = Ro::new(b"panzk-voleith/collab-root");
        ro.absorb(&input.seed).absorb(&[pair as u8]).absorb(&piv);
        let mut hc = Ro::new(b"panzk-voleith/h_com");
        hc.absorb(&piv);
        let len = params.seed;
        let tree_parts = dsig_field::par::map_range(params.k.len(), 1, |i| {
            let k = params.k[i];
            let mut root = [0u8; 32];
            ro.clone().absorb(b"root").absorb(&(i as u32).to_le_bytes()).squeeze(&mut root[..len.bytes()]);
            let heap = vole::expand_heap(&root, len, &piv, i as u32, k);
            root.zeroize();
            let leaves = &heap[1 << k..];
            let leaf_pairs = dsig_field::par::map_range(leaves.len(), 512, |j| {
                vole::leaf_commit(&leaves[j], len, &piv, i as u32, j as u32)
            });
            let (mut sds, cs): (Vec<Seed>, Vec<Com>) = leaf_pairs.into_iter().unzip();
            let (u, v) = vole::small_vole_prover(&sds, len, &piv, i as u32, shape.lhat, k);
            for sd in &mut sds {
                sd.zeroize();
            }
            (heap, cs, u, v)
        });
        let mut heaps = Vec::with_capacity(params.tau());
        let mut coms = Vec::with_capacity(params.tau());
        let mut us = Vec::with_capacity(params.tau());
        let mut cols = Vec::with_capacity(params.n_delta());
        for (heap, cs, u, v) in tree_parts {
            hc.absorb(cs.as_flattened());
            heaps.push(heap);
            coms.push(cs);
            us.push(u);
            cols.extend(v);
        }
        let u0 = us[0].clone();
        let corrections = us[1..].iter().map(|u| u.iter().zip(&u0).map(|(a, b)| a ^ b).collect()).collect();
        for u in &mut us {
            u.zeroize();
        }
        let tags = vole::transpose(&cols.iter().map(Vec::as_slice).collect::<Vec<_>>(), shape.lhat);
        Self {
            pair,
            seed: input.seed,
            heaps,
            coms,
            h_com: hc.digest(),
            u0,
            corrections,
            cols,
            tags,
            witness_share: input.witness_share.clone(),
        }
    }

    fn consistency_share(&self, shape: &Shape, h: &VoleHash) -> (Vec<u64>, Vec<u64>, Vec<u64>) {
        let u_hash = h.hash(&self.u0);
        let hw = FIELD_WORDS * h.rows();
        let mut vh_flat = vec![0u64; self.cols.len() * hw];
        dsig_field::par::for_each_aligned_chunk_mut(&mut vh_flat, hw, 8, |off, part| {
            let mut y_buf = vec![Gf::ZERO; h.blocks()];
            let c0 = off / hw;
            for (idx, dst) in part.chunks_exact_mut(hw).enumerate() {
                h.hash_into(&self.cols[c0 + idx], &mut y_buf, dst);
            }
        });
        let mut d = vec![0u64; words(shape.ell)];
        for (wire, s) in shape.slots.iter().enumerate() {
            if let Slot::Committed(t) = *s {
                let t = t as usize;
                if self.witness_share[wire] ^ get_bit(&self.u0, t) {
                    d[t / 64] |= 1 << (t % 64);
                }
            }
        }
        (u_hash, vh_flat, d)
    }

    fn wire_tags(&self, inst: &Instance<'_>, shape: &Shape, shift: Option<(usize, Gf)>) -> Vec<Gf> {
        let c = inst.circuit;
        let mut tag = vec![Gf::ZERO; c.wires()];
        let mut comm_tags = self.tags.clone();
        if let Some((w, delta)) = shift
            && w < c.wires()
            && let Slot::Committed(t) = shape.slots[w]
        {
            comm_tags[t as usize] += delta;
        }
        for (wire, s) in shape.slots.iter().enumerate().take(c.inputs()) {
            if let Slot::Committed(t) = *s {
                tag[wire] = comm_tags[t as usize];
            }
        }
        for r in c.rows() {
            let o = r.out as usize;
            tag[o] = match shape.slots[o] {
                Slot::Committed(t) => comm_tags[t as usize],
                _ if r.a.ws.is_empty() => and_bit(eval_tag_form(&r.b, &tag), r.a.c) + eval_tag_form(&r.c, &tag),
                _ => and_bit(eval_tag_form(&r.a, &tag), r.b.c) + eval_tag_form(&r.c, &tag),
            };
        }
        if let Some((w, delta)) = shift
            && w < c.wires()
            && matches!(shape.slots[w], Slot::Derived)
        {
            tag[w] += delta;
        }
        tag
    }

    /// Pair `p`'s diagonal QuickSilver contribution `(diag_A, diag_B)`, including linear terms and
    /// pair `p`'s `(u*_p, v*_p)` mask.
    fn diag_qs(&self, inst: &Instance<'_>, shape: &Shape, chi: &[Gf], tag: &[Gf]) -> [Gf; 2] {
        let c = inst.circuit;
        let ws = &self.witness_share;
        let (mut sa0, mut sa1) = (Gf::ZERO, Gf::ZERO);
        for (&k, &x) in shape.nonlinear.iter().zip(chi) {
            let r = &c.rows()[k];
            let a = eval_form_pair(&r.a, ws, self.pair);
            let b = eval_form_pair(&r.b, ws, self.pair);
            let va = eval_tag_form(&r.a, tag);
            let vb = eval_tag_form(&r.b, tag);
            let vc = eval_tag_form(&r.c, tag) + tag[r.out as usize];
            sa0 += x * (va * vb);
            sa1 += x * (and_bit(vb, a) + and_bit(va, b) + vc);
        }
        for ((l, _), &x) in inst.claims.iter().zip(&chi[shape.nonlinear.len()..]) {
            sa1 += x * eval_tag_form(l, tag);
        }
        let u_star = at_bit(&self.u0, shape.ell1);
        let v_star = pack(&self.tags[shape.ell1..shape.ell1 + FIELD_BITS]);
        [sa1 + u_star, sa0 + v_star]
    }

    /// Build the `4 M`-element `U` vector for pair `p` (used when pair `p = p_u` of cross-term `c`).
    fn build_u_vec(&self, inst: &Instance<'_>, shape: &Shape, chi: &[Gf], tag: &[Gf]) -> Vec<Gf> {
        let c = inst.circuit;
        let ws = &self.witness_share;
        let mut out = Vec::with_capacity(4 * shape.nonlinear.len());
        for (&k, &x) in shape.nonlinear.iter().zip(chi) {
            let r = &c.rows()[k];
            let a = eval_form_pair(&r.a, ws, self.pair);
            let b = eval_form_pair(&r.b, ws, self.pair);
            let va = eval_tag_form(&r.a, tag);
            let vb = eval_tag_form(&r.b, tag);
            out.push(x * va);
            out.push(x * vb);
            out.push(and_bit(x, a));
            out.push(and_bit(x, b));
        }
        out
    }

    /// Build the `(W_A, W_B)` vectors (`4 M` elements each) for pair `p` (used when pair `p = p_w`
    /// of cross-term `c`). Notice `<U, W_B> = cross_B` and `<U, W_A> = cross_A`.
    fn build_w_vecs(&self, inst: &Instance<'_>, shape: &Shape, tag: &[Gf]) -> (Vec<Gf>, Vec<Gf>) {
        let c = inst.circuit;
        let ws = &self.witness_share;
        let n = 4 * shape.nonlinear.len();
        let mut wa = Vec::with_capacity(n);
        let mut wb = Vec::with_capacity(n);
        for &k in &shape.nonlinear {
            let r = &c.rows()[k];
            let a = eval_form_pair(&r.a, ws, self.pair);
            let b = eval_form_pair(&r.b, ws, self.pair);
            let va = eval_tag_form(&r.a, tag);
            let vb = eval_tag_form(&r.b, tag);
            // W_B: [v_B, v_A, 0, 0]
            wb.push(vb);
            wb.push(va);
            wb.push(Gf::ZERO);
            wb.push(Gf::ZERO);
            // W_A: [b, a, v_B, v_A]
            wa.push(and_bit(Gf::ONE, b));
            wa.push(and_bit(Gf::ONE, a));
            wa.push(vb);
            wa.push(va);
        }
        (wa, wb)
    }

    fn open(&self, params: &Params, hidden: &[usize]) -> Vec<Opening> {
        params
            .k
            .iter()
            .enumerate()
            .map(|(i, &k)| Opening { siblings: vole::open(&self.heaps[i], k, hidden[i]), com: self.coms[i][hidden[i]] })
            .collect()
    }
}

impl Drop for PairForest {
    fn drop(&mut self) {
        self.seed.zeroize();
        for heap in &mut self.heaps {
            for s in heap {
                s.zeroize();
            }
        }
        self.u0.zeroize();
        for col in &mut self.cols {
            col.zeroize();
        }
        for t in &mut self.tags {
            for limb in &mut t.0 {
                limb.0.zeroize();
            }
        }
        for b in &mut self.witness_share {
            b.zeroize();
        }
    }
}

/// Per-cross-term masks `(R_U, m_z_A, m_z_B, m_r_A, m_r_B)` derived deterministically from pair
/// `p_u = c`'s seed and `chall2` (known to both `P_c` and `P_u`, unknown to `P_w`).
struct CrossMasks {
    r_u: Vec<Gf>,
    m_z: [Gf; 2],
    m_r: [Gf; 2],
}

impl CrossMasks {
    fn derive(seed_pu: &[u8; 32], chall2: &Digest, c: usize, vec_len: usize) -> Self {
        let mut base = Ro::new(b"panzk-voleith/collab-cross-mask");
        base.absorb(seed_pu).absorb(chall2).absorb(&[c as u8]);
        let scalars = squeeze_gf_vec(&base.clone().absorb(b"scalars").clone(), 4);
        let r_u = squeeze_gf_vec(&base.clone().absorb(b"ru").clone(), vec_len);
        Self { r_u, m_z: [scalars[0], scalars[1]], m_r: [scalars[2], scalars[3]] }
    }
}

fn digest_u_prime(u_prime: &[Gf], m_prime: Gf) -> Digest {
    let mut ro = Ro::new(b"panzk-voleith/collab-uprime");
    for x in u_prime {
        ro.absorb(&x.to_bytes());
    }
    ro.absorb(&m_prime.to_bytes());
    ro.digest()
}

fn digest_commit(h_com: &Digest, corrections: &[Vec<u64>]) -> Digest {
    let mut ro = Ro::new(b"panzk-voleith/collab-check-commit");
    ro.absorb(h_com);
    for c in corrections {
        ro.absorb_words(c);
    }
    ro.digest()
}

fn digest_consistency(u_hash: &[u64], vh_flat: &[u64], d: &[u64]) -> Digest {
    let mut ro = Ro::new(b"panzk-voleith/collab-check-cons");
    ro.absorb_words(u_hash).absorb_words(vh_flat).absorb_words(d);
    ro.digest()
}

fn digest_openings(openings: &[Opening], seed_bytes: usize) -> Digest {
    let mut ro = Ro::new(b"panzk-voleith/collab-check-open");
    for o in openings {
        for s in &o.siblings {
            ro.absorb(&s[..seed_bytes]);
        }
        ro.absorb(&o.com);
    }
    ro.digest()
}

/// Collaborative `chall1`: domain-separated from single-prover `chall1` and absorbs all three
/// pair commitments `h_coms[0..3]`.
pub(crate) fn collab_chall1(shape: &Shape, msg1: &CollabMsg1) -> Digest {
    let mut ro = Ro::new(b"panzk-voleith/collab-chall1");
    ro.absorb(&shape.digest).absorb(&msg1.iv);
    for h in &msg1.h_coms {
        ro.absorb(h);
    }
    for c in &msg1.corrections {
        ro.absorb_words(c);
    }
    ro.digest()
}

fn check_collab_shapes(
    shape: &Shape,
    params: &Params,
    msg1: &CollabMsg1,
    msg2: &Msg2,
    openings: &[Vec<Opening>; 3],
) -> Result<(), VoleError> {
    let nw = words(shape.lhat);
    let pad_ok = |x: &[u64], bits: usize| {
        let tail = if bits % 64 == 0 { 0 } else { x.get(bits / 64).map_or(0, |w| w >> (bits % 64)) };
        tail == 0 && x.iter().skip(bits.div_ceil(64)).all(|&w| w == 0)
    };
    if msg1.corrections.len() + 1 != params.tau()
        || msg1.corrections.iter().any(|c| c.len() != nw || !pad_ok(c, shape.lhat))
    {
        return Err(VoleError::Shape("corrections"));
    }
    if msg2.d.len() != words(shape.ell)
        || !pad_ok(&msg2.d, shape.ell)
        || msg2.u_hash.len() != FIELD_WORDS * params.hash_rows
    {
        return Err(VoleError::Shape("d or u_hash"));
    }
    let b = params.seed.bytes();
    for ops in openings {
        if ops.len() != params.tau()
            || ops.iter().zip(&params.k).any(|(o, &k)| {
                o.siblings.len() != k || o.siblings.iter().any(|s| s[b..].iter().any(|&x| x != 0))
            })
        {
            return Err(VoleError::Shape("openings"));
        }
    }
    Ok(())
}

impl CollabProof {
    /// Canonical serialized size in bytes.
    pub fn byte_len(&self, shape: &Shape, params: &Params) -> usize {
        let corr = self.msg1.corrections.len() * shape.lhat.div_ceil(8);
        let open: usize = self
            .openings
            .iter()
            .flat_map(|ops| ops.iter())
            .map(|o| params.seed.bytes() * o.siblings.len() + DIGEST_BYTES)
            .sum();
        16 + 3 * DIGEST_BYTES
            + corr
            + 8 * self.msg2.u_hash.len()
            + DIGEST_BYTES
            + shape.ell.div_ceil(8)
            + 2 * 40
            + 4
            + open
    }

    /// Canonical serialization matching [`CollabProof::byte_len`].
    pub fn to_bytes(&self, shape: &Shape, params: &Params) -> Result<Vec<u8>, VoleError> {
        check_collab_shapes(shape, params, &self.msg1, &self.msg2, &self.openings)?;
        let put_bits = |out: &mut Vec<u8>, words_slice: &[u64], bits: usize| {
            let nbytes = bits.div_ceil(8);
            for i in 0..nbytes {
                out.push(((words_slice[i / 8] >> (8 * (i % 8))) & 0xff) as u8);
            }
        };
        let mut out = Vec::with_capacity(self.byte_len(shape, params));
        out.extend_from_slice(&self.msg1.iv);
        for h in &self.msg1.h_coms {
            out.extend_from_slice(h);
        }
        for c in &self.msg1.corrections {
            put_bits(&mut out, c, shape.lhat);
        }
        for &w in &self.msg2.u_hash {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out.extend_from_slice(&self.msg2.h_v);
        put_bits(&mut out, &self.msg2.d, shape.ell);
        out.extend_from_slice(&self.msg3.a_tilde.to_bytes());
        out.extend_from_slice(&self.msg3.b_tilde.to_bytes());
        out.extend_from_slice(&self.ctr.to_le_bytes());
        let sb = params.seed.bytes();
        for ops in &self.openings {
            for o in ops {
                for s in &o.siblings {
                    out.extend_from_slice(&s[..sb]);
                }
                out.extend_from_slice(&o.com);
            }
        }
        debug_assert_eq!(out.len(), self.byte_len(shape, params));
        Ok(out)
    }

    /// Strict canonical deserialization inverse to [`CollabProof::to_bytes`].
    pub fn from_bytes(bytes: &[u8], shape: &Shape, params: &Params) -> Result<Self, VoleError> {
        params.check()?;
        let corr_bytes = shape.lhat.div_ceil(8);
        let u_bytes = 8 * FIELD_WORDS * params.hash_rows;
        let d_bytes = shape.ell.div_ceil(8);
        let sb = params.seed.bytes();
        let one_open_bytes: usize = params.k.iter().map(|&k| sb * k + DIGEST_BYTES).sum();
        let want_len = 16
            + 3 * DIGEST_BYTES
            + (params.tau() - 1) * corr_bytes
            + u_bytes
            + DIGEST_BYTES
            + d_bytes
            + 80
            + 4
            + 3 * one_open_bytes;
        if bytes.len() != want_len {
            return Err(VoleError::Shape("collab proof byte length"));
        }
        let mut off = 0usize;
        let mut take = |n: usize| -> &[u8] {
            let s = &bytes[off..off + n];
            off += n;
            s
        };
        let unpack_bits = |raw: &[u8], bits: usize, label: &'static str| -> Result<Vec<u64>, VoleError> {
            if bits % 8 != 0
                && let Some(&last) = raw.last()
                && (last >> (bits % 8)) != 0
            {
                return Err(VoleError::Shape(label));
            }
            let mut ws = vec![0u64; words(bits)];
            for (i, &b) in raw.iter().enumerate() {
                ws[i / 8] |= (b as u64) << (8 * (i % 8));
            }
            Ok(ws)
        };
        let iv: [u8; 16] = take(16).try_into().unwrap();
        let h_coms: [Digest; 3] = core::array::from_fn(|_| take(DIGEST_BYTES).try_into().unwrap());
        let mut corrections = Vec::with_capacity(params.tau() - 1);
        for _ in 1..params.tau() {
            corrections.push(unpack_bits(take(corr_bytes), shape.lhat, "corrections")?);
        }
        let u_raw = take(u_bytes);
        let u_hash: Vec<u64> = u_raw.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
        let h_v: Digest = take(DIGEST_BYTES).try_into().unwrap();
        let d = unpack_bits(take(d_bytes), shape.ell, "d or u_hash")?;
        let a_tilde = Gf::from_bytes(take(40).try_into().unwrap());
        let b_tilde = Gf::from_bytes(take(40).try_into().unwrap());
        let ctr = u32::from_le_bytes(take(4).try_into().unwrap());
        let openings: [Vec<Opening>; 3] = core::array::from_fn(|_| {
            let mut ops = Vec::with_capacity(params.tau());
            for &k in &params.k {
                let mut siblings = Vec::with_capacity(k);
                for _ in 0..k {
                    let mut sd = [0u8; 32];
                    sd[..sb].copy_from_slice(take(sb));
                    siblings.push(sd);
                }
                let com: Com = take(DIGEST_BYTES).try_into().unwrap();
                ops.push(Opening { siblings, com });
            }
            ops
        });
        debug_assert_eq!(off, bytes.len());
        let proof = Self {
            msg1: CollabMsg1 { iv, h_coms, corrections },
            msg2: Msg2 { u_hash, h_v, d },
            msg3: Msg3 { a_tilde, b_tilde },
            ctr,
            openings,
        };
        check_collab_shapes(shape, params, &proof.msg1, &proof.msg2, &proof.openings)?;
        Ok(proof)
    }
}

/// Honest 3-custodian collaborative proving from the 3 pair inputs `(0,1), (1,2), (2,0)`.
pub fn prove_collab(
    inst: &Instance<'_>,
    params: &Params,
    pairs: &[PairInput; 3],
    iv: [u8; 16],
    verif_seeds: &[[u8; 32]; 3],
) -> Result<CollabProof, CollabError> {
    prove_collab_corrupt(inst, params, pairs, iv, verif_seeds, None).map(|(p, _)| p)
}

/// Collaborative proving returning the proof AND all three custodians' complete protocol views
/// (for 1-of-3 privacy analysis and simulator checks).
pub fn prove_collab_with_views(
    inst: &Instance<'_>,
    params: &Params,
    pairs: &[PairInput; 3],
    iv: [u8; 16],
    verif_seeds: &[[u8; 32]; 3],
) -> Result<(CollabProof, [CustodianView; 3]), CollabError> {
    prove_collab_corrupt(inst, params, pairs, iv, verif_seeds, None)
}

/// Collaborative proving with an optional actively malicious custodian `(corrupt_id, action)`.
///
/// Each custodian executes its own local computation on its two owned pairs, exchanges hashes and
/// messages with the other two custodians, and enforces every identifiable-abort check before
/// advancing to the next round.
pub fn prove_collab_corrupt(
    inst: &Instance<'_>,
    params: &Params,
    pairs: &[PairInput; 3],
    iv: [u8; 16],
    verif_seeds: &[[u8; 32]; 3],
    corrupt: Option<(usize, CorruptAction)>,
) -> Result<(CollabProof, [CustodianView; 3]), CollabError> {
    let shape = Shape::new(inst, params)?;
    let n_wires = inst.circuit.wires();
    if pairs.iter().any(|p| p.witness_share.len() != n_wires) {
        return Err(CollabError::Vole(VoleError::Witness));
    }
    let w_total: Vec<bool> = (0..n_wires)
        .map(|i| pairs[0].witness_share[i] ^ pairs[1].witness_share[i] ^ pairs[2].witness_share[i])
        .collect();
    let ok = inst.fixed.iter().all(|&(i, b)| w_total[i as usize] == b)
        && inst.circuit.sat(&w_total)
        && inst.claims.iter().all(|(l, b)| l.eval(&w_total) == *b);
    if !ok {
        return Err(CollabError::Vole(VoleError::Witness));
    }

    let action_of = |c: usize| -> CorruptAction {
        match corrupt {
            Some((id, act)) if id == c => act,
            _ => CorruptAction::None,
        }
    };

    // Each custodian expands its two pair-forests independently; because honest holders expand from
    // the exact same pair-seed, we expand each pair once as the honest reference and apply any
    // corrupt custodian's deviation explicitly when that custodian speaks.
    let forests: [PairForest; 3] =
        core::array::from_fn(|p| PairForest::expand(p, &pairs[p], &iv, &shape, params));

    // --------------------------------------------------------------------------------------------
    // Stage 1: Commit (Msg1) — duplicate hash check per pair BEFORE forming Msg1
    // --------------------------------------------------------------------------------------------
    let mut h_coms = [[0u8; DIGEST_BYTES]; 3];
    let mut pair_corrs: [Vec<Vec<u64>>; 3] = core::array::from_fn(|_| Vec::new());
    for p in 0..3 {
        let (a, b) = PAIRS[p];
        let mut h_a = forests[p].h_com;
        let mut h_b = forests[p].h_com;
        if matches!(action_of(a), CorruptAction::CorruptCom) && p == a {
            h_a[0] ^= 1;
        }
        if matches!(action_of(b), CorruptAction::CorruptCom) && p == b {
            h_b[0] ^= 1;
        }
        let d_a = digest_commit(&h_a, &forests[p].corrections);
        let d_b = digest_commit(&h_b, &forests[p].corrections);
        if d_a != d_b {
            return Err(CollabError::IdentifiableAbort { pair: (a, b), stage: CollabStage::Commit });
        }
        h_coms[p] = h_a;
        pair_corrs[p] = forests[p].corrections.clone();
    }
    let nw = words(shape.lhat);
    let mut corrections = vec![vec![0u64; nw]; params.tau() - 1];
    for i in 0..params.tau() - 1 {
        for w in 0..nw {
            corrections[i][w] = pair_corrs[0][i][w] ^ pair_corrs[1][i][w] ^ pair_corrs[2][i][w];
        }
    }
    let msg1 = CollabMsg1 { iv, h_coms, corrections };
    let c1 = collab_chall1(&shape, &msg1);

    // --------------------------------------------------------------------------------------------
    // Stage 2: Consistency (Msg2) — duplicate hash check per pair BEFORE forming Msg2
    // --------------------------------------------------------------------------------------------
    let h = VoleHash::new(&c1, shape.lhat, params.hash_rows);
    let hw = FIELD_WORDS * h.rows();
    let mut pair_u_hash: [Vec<u64>; 3] = core::array::from_fn(|_| Vec::new());
    let mut pair_vh: [Vec<u64>; 3] = core::array::from_fn(|_| Vec::new());
    let mut pair_d: [Vec<u64>; 3] = core::array::from_fn(|_| Vec::new());
    for p in 0..3 {
        let (a, b) = PAIRS[p];
        let (u_h, vh, d) = forests[p].consistency_share(&shape, &h);
        let mut d_a = d.clone();
        let mut d_b = d.clone();
        if matches!(action_of(a), CorruptAction::CorruptD) && p == a && !d_a.is_empty() {
            d_a[0] ^= 1;
        }
        if matches!(action_of(b), CorruptAction::CorruptD) && p == b && !d_b.is_empty() {
            d_b[0] ^= 1;
        }
        if digest_consistency(&u_h, &vh, &d_a) != digest_consistency(&u_h, &vh, &d_b) {
            return Err(CollabError::IdentifiableAbort { pair: (a, b), stage: CollabStage::Consistency });
        }
        pair_u_hash[p] = u_h;
        pair_vh[p] = vh;
        pair_d[p] = d;
    }
    let u_hash: Vec<u64> = (0..hw).map(|i| pair_u_hash[0][i] ^ pair_u_hash[1][i] ^ pair_u_hash[2][i]).collect();
    let vh_total: Vec<u64> = (0..pair_vh[0].len()).map(|i| pair_vh[0][i] ^ pair_vh[1][i] ^ pair_vh[2][i]).collect();
    let mut ro_hv = Ro::new(b"panzk-voleith/h_v");
    for chunk in vh_total.chunks_exact(hw) {
        ro_hv.absorb_words(chunk);
    }
    let d_len = words(shape.ell);
    let d_total: Vec<u64> = (0..d_len).map(|i| pair_d[0][i] ^ pair_d[1][i] ^ pair_d[2][i]).collect();
    let msg2 = Msg2 { u_hash, h_v: ro_hv.digest(), d: d_total };
    let c2 = chall2(&c1, &msg2);

    // --------------------------------------------------------------------------------------------
    // Stage 3: Malicious-secure 3PC RSS QuickSilver (Msg3)
    // --------------------------------------------------------------------------------------------
    let chi = chis(&c2, shape.constraints(inst));
    let vec_len = 4 * shape.nonlinear.len();

    // Honest wire tags, U vectors, W vectors, and diagonal shares for all 3 pairs.
    let honest_tags: [Vec<Gf>; 3] = core::array::from_fn(|p| forests[p].wire_tags(inst, &shape, None));
    let honest_u: [Vec<Gf>; 3] = core::array::from_fn(|p| forests[p].build_u_vec(inst, &shape, &chi, &honest_tags[p]));
    let honest_w: [(Vec<Gf>, Vec<Gf>); 3] = core::array::from_fn(|p| forests[p].build_w_vecs(inst, &shape, &honest_tags[p]));
    let honest_diag: [[Gf; 2]; 3] = core::array::from_fn(|p| forests[p].diag_qs(inst, &shape, &chi, &honest_tags[p]));
    let masks: [CrossMasks; 3] = core::array::from_fn(|c| CrossMasks::derive(&forests[c].seed, &c2, c, vec_len));

    // Verify all 3 cross-terms `c in 0..3` BEFORE opening ANY `S_p` share or `Msg3`!
    // For cross-term `c`:
    //   prover = P_c (holds p_u = c and p_w = (c+2)%3)
    //   U-partner = P_u = (c+1)%3 (holds p_u = c)
    //   W-verifier = P_w = (c+2)%3 (holds p_w = (c+2)%3)
    let mut c_z_all = [[Gf::ZERO; 2]; 3];
    let mut view_cross_c_z = [[Gf::ZERO; 2]; 3];
    let mut view_cross_c_r = [[Gf::ZERO; 2]; 3];
    let mut view_cross_rho = [Gf::ZERO; 3];
    let mut view_cross_alpha = [Gf::ZERO; 3];
    let mut view_cross_u_prime: [Vec<Gf>; 3] = core::array::from_fn(|_| Vec::new());
    let mut view_cross_m_prime = [Gf::ZERO; 3];

    for c in 0..3 {
        let p_u = c;
        let p_w = (c + 2) % 3;
        let partner_u = (c + 1) % 3;
        let verifier_w = (c + 2) % 3;

        // Prover P_c's local U vector (may be shifted if P_c executes ShiftVInMsg3!).
        let pc_u = match action_of(c) {
            CorruptAction::ShiftVInMsg3 { wire, delta } => {
                let shifted_tags = forests[p_u].wire_tags(inst, &shape, Some((wire, delta)));
                forests[p_u].build_u_vec(inst, &shape, &chi, &shifted_tags)
            }
            _ => honest_u[p_u].clone(),
        };
        let (ref w_a, ref w_b) = honest_w[p_w];
        let cross_a = dot(&pc_u, w_a);
        let cross_b = dot(&pc_u, w_b);
        let r_a = dot(&masks[c].r_u, w_a);
        let r_b = dot(&masks[c].r_u, w_b);

        let mut c_z = [cross_a + masks[c].m_z[0], cross_b + masks[c].m_z[1]];
        let c_r = [r_a + masks[c].m_r[0], r_b + masks[c].m_r[1]];
        if let CorruptAction::CorruptCrossC { delta_a, delta_b } = action_of(c) {
            c_z[0] += delta_a;
            c_z[1] += delta_b;
        }

        // Step 2: W-verifier `P_w` draws fresh `(rho, alpha)` AFTER receiving `(c_z, c_r)`.
        let mut v_ro = Ro::new(b"panzk-voleith/collab-sacrifice");
        v_ro.absorb(&verif_seeds[verifier_w])
            .absorb(&c2)
            .absorb(&[c as u8])
            .absorb(&c_z[0].to_bytes())
            .absorb(&c_z[1].to_bytes())
            .absorb(&c_r[0].to_bytes())
            .absorb(&c_r[1].to_bytes());
        let rho = squeeze_gf(&v_ro.clone().absorb(b"rho").clone());
        let mut alpha = squeeze_gf(&v_ro.clone().absorb(b"alpha").clone());
        if alpha == Gf::ZERO {
            alpha = Gf::ONE;
        }

        // Step 3: Prover `P_c` computes `(U', m')` and partner `P_u` computes `H(U'_u || m'_u)`.
        let u_prime_pc: Vec<Gf> = pc_u.iter().zip(&masks[c].r_u).map(|(&u, &r)| u + alpha * r).collect();
        let m_prime_pc = (masks[c].m_z[1] + rho * masks[c].m_z[0])
            + alpha * (masks[c].m_r[1] + rho * masks[c].m_r[0]);

        let mut u_prime_pu: Vec<Gf> = honest_u[p_u].iter().zip(&masks[c].r_u).map(|(&u, &r)| u + alpha * r).collect();
        if let CorruptAction::CorruptCrossU { index, delta } = action_of(partner_u)
            && !u_prime_pu.is_empty()
        {
            let idx = index % u_prime_pu.len();
            u_prime_pu[idx] += delta;
        }
        let m_prime_pu = m_prime_pc;

        // Step 4a (Witness-Independent Hash Check BEFORE touching `W`!):
        if digest_u_prime(&u_prime_pc, m_prime_pc) != digest_u_prime(&u_prime_pu, m_prime_pu) {
            return Err(CollabError::IdentifiableAbort {
                pair: PAIRS[p_u],
                stage: CollabStage::QuicksilverVerify,
            });
        }

        // Step 4b (Inner-Product Sacrifice Check by `P_w`):
        let w_rho: Vec<Gf> = w_b.iter().zip(w_a).map(|(&wb, &wa)| wb + rho * wa).collect();
        let lhs = dot(&u_prime_pc, &w_rho) + m_prime_pc;
        let rhs = (c_z[1] + rho * c_z[0]) + alpha * (c_r[1] + rho * c_r[0]);
        if lhs != rhs {
            return Err(CollabError::IdentifiableAbort {
                pair: PAIRS[p_w],
                stage: CollabStage::QuicksilverVerify,
            });
        }

        c_z_all[c] = c_z;
        // Record what `verifier_w` saw during this cross-term check.
        view_cross_c_z[verifier_w] = c_z;
        view_cross_c_r[verifier_w] = c_r;
        view_cross_rho[verifier_w] = rho;
        view_cross_alpha[verifier_w] = alpha;
        view_cross_u_prime[verifier_w] = u_prime_pc;
        view_cross_m_prime[verifier_w] = m_prime_pc;
    }

    // --------------------------------------------------------------------------------------------
    // Stage 3b: Open `Msg3` via pair-duplicated additive shares `S_p = diag_p + m_{z,p} + c_{z,(p+1)%3}`
    // --------------------------------------------------------------------------------------------
    let mut s_shares = [[Gf::ZERO; 2]; 3];
    for p in 0..3 {
        let (a, b) = PAIRS[p];
        let diag_for = |cust: usize| -> [Gf; 2] {
            match action_of(cust) {
                CorruptAction::ShiftVInMsg3 { wire, delta } if cust == p => {
                    let shifted_tags = forests[p].wire_tags(inst, &shape, Some((wire, delta)));
                    forests[p].diag_qs(inst, &shape, &chi, &shifted_tags)
                }
                _ => honest_diag[p],
            }
        };
        let da = diag_for(a);
        let db = diag_for(b);
        let cz = c_z_all[(p + 1) % 3];
        let mz = masks[p].m_z;
        let s_a = [da[0] + mz[0] + cz[0], da[1] + mz[1] + cz[1]];
        let s_b = [db[0] + mz[0] + cz[0], db[1] + mz[1] + cz[1]];
        if s_a != s_b {
            return Err(CollabError::IdentifiableAbort {
                pair: (a, b),
                stage: CollabStage::QuicksilverOpen,
            });
        }
        s_shares[p] = s_a;
    }

    let msg3 = Msg3 {
        a_tilde: s_shares[0][0] + s_shares[1][0] + s_shares[2][0],
        b_tilde: s_shares[0][1] + s_shares[1][1] + s_shares[2][1],
    };

    // --------------------------------------------------------------------------------------------
    // Stage 4: Grinding (`chall3`) and duplicate-verified punctured openings
    // --------------------------------------------------------------------------------------------
    let (ctr, hidden) = grind_collab(&c2, &msg3, params)?;
    let sb = params.seed.bytes();
    let mut openings_vec: Vec<Vec<Opening>> = Vec::with_capacity(3);
    for p in 0..3 {
        let (a, b) = PAIRS[p];
        let op_honest = forests[p].open(params, &hidden);
        let mut op_a = op_honest.clone();
        let mut op_b = op_honest;
        if matches!(action_of(a), CorruptAction::CorruptOpen) && p == a {
            op_a[0].com[0] ^= 1;
        }
        if matches!(action_of(b), CorruptAction::CorruptOpen) && p == b {
            op_b[0].com[0] ^= 1;
        }
        if digest_openings(&op_a, sb) != digest_openings(&op_b, sb) {
            return Err(CollabError::IdentifiableAbort { pair: (a, b), stage: CollabStage::Open });
        }
        openings_vec.push(op_a);
    }
    let openings: [Vec<Opening>; 3] = openings_vec.try_into().unwrap();
    let proof = CollabProof { msg1: msg1.clone(), msg2: msg2.clone(), msg3, ctr, openings: openings.clone() };

    let views: [CustodianView; 3] = core::array::from_fn(|cust| {
        let miss = missing_pair(cust);
        CustodianView {
            custodian: cust,
            iv,
            own_pairs: custodian_pairs(cust),
            missing_pair: miss,
            missing_h_com: h_coms[miss],
            missing_corrections: pair_corrs[miss].clone(),
            missing_u_hash: pair_u_hash[miss].clone(),
            missing_vh_flat: pair_vh[miss].clone(),
            missing_d: pair_d[miss].clone(),
            cross_c_z: view_cross_c_z[cust],
            cross_c_r: view_cross_c_r[cust],
            cross_rho: view_cross_rho[cust],
            cross_alpha: view_cross_alpha[cust],
            cross_u_prime: view_cross_u_prime[cust].clone(),
            cross_m_prime: view_cross_m_prime[cust],
            missing_s_share: s_shares[miss],
            msg1: msg1.clone(),
            msg2: msg2.clone(),
            msg3,
            ctr,
            missing_openings: openings[miss].clone(),
        }
    });

    Ok((proof, views))
}

/// Grind `chall3` counter identically to single-prover VOLEitH.
fn grind_collab(c2: &Digest, msg3: &Msg3, params: &Params) -> Result<(u32, Vec<usize>), VoleError> {
    let pre = chall3_prefix(c2, msg3);
    if params.w_grind == 0 {
        let (hidden, _) = decode_delta(params, &chall3_at(&pre, 0));
        return Ok((0, hidden));
    }
    let workers = dsig_field::par::threads();
    let per_worker = 256u64;
    let batch = (workers as u64) * per_worker;
    let mut base = 0u64;
    let mut found: Option<u32> = None;
    while base <= u32::MAX as u64 {
        let hits = dsig_field::par::map_range(workers, 1, |w| {
            let lo = base + (w as u64) * per_worker;
            let hi = (lo + per_worker).min(u32::MAX as u64 + 1);
            (lo..hi).find_map(|c| {
                let ctr = c as u32;
                grinding_ok(params, &chall3_at(&pre, ctr)).then_some(ctr)
            })
        });
        if let Some(ctr) = hits.into_iter().flatten().min() {
            found = Some(ctr);
            break;
        }
        base += batch;
    }
    let ctr = found.ok_or(VoleError::Grinding)?;
    let (hidden, _) = decode_delta(params, &chall3_at(&pre, ctr));
    Ok((ctr, hidden))
}

/// Verify a collaborative proof with explicit challenges (interactive decision).
#[allow(clippy::too_many_arguments)]
pub fn verify_collab_core(
    inst: &Instance<'_>,
    params: &Params,
    msg1: &CollabMsg1,
    msg2: &Msg2,
    msg3: &Msg3,
    openings: &[Vec<Opening>; 3],
    chall1: &Digest,
    chall2: &Digest,
    chall3: &Chall3,
) -> Result<(), VoleError> {
    let shape = Shape::new(inst, params)?;
    check_collab_shapes(&shape, params, msg1, msg2, openings)?;
    let (hidden, delta) = decode_delta(params, chall3);
    let len = params.seed;
    let nw = words(shape.lhat);
    let mut total_cols = vec![vec![0u64; nw]; params.n_delta()];
    let mut delta_bits = Vec::with_capacity(params.n_delta());

    for p in 0..3 {
        let piv = pair_iv(&msg1.iv, p);
        let mut hc = Ro::new(b"panzk-voleith/h_com");
        hc.absorb(&piv);
        let tree_views = dsig_field::par::map_range(params.k.len(), 1, |i| {
            let k = params.k[i];
            let o = &openings[p][i];
            let h = hidden[i];
            let keys = vole::reconstruct(&o.siblings, len, &piv, i as u32, k, h);
            let pairs = dsig_field::par::map_range(keys.len(), 512, |j| match &keys[j] {
                Some(key) => {
                    let (sd, com) = vole::leaf_commit(key, len, &piv, i as u32, j as u32);
                    (Some(sd), com)
                }
                None => (None, o.com),
            });
            let (sds, coms): (Vec<Option<Seed>>, Vec<Com>) = pairs.into_iter().unzip();
            let q = vole::small_vole_verifier(&sds, len, &piv, i as u32, shape.lhat, k, h);
            (coms, q)
        });
        let mut col_idx = 0usize;
        for (i, (coms, q)) in tree_views.into_iter().enumerate() {
            hc.absorb(coms.as_flattened());
            let h = hidden[i];
            for (b, col) in q.into_iter().enumerate() {
                for (dst, src) in total_cols[col_idx].iter_mut().zip(&col) {
                    *dst ^= src;
                }
                if p == 0 {
                    delta_bits.push((h >> b) & 1 == 1);
                }
                col_idx += 1;
            }
        }
        if hc.digest() != msg1.h_coms[p] {
            return Err(VoleError::Commitment);
        }
    }

    // Apply summed corrections `c_i = sum_p (u_{p, 0} ^ u_{p, i})` once to the summed columns.
    let mut col_idx = 0usize;
    for (i, &k) in params.k.iter().enumerate() {
        for _ in 0..k {
            if i > 0 && delta_bits[col_idx] {
                for (dst, src) in total_cols[col_idx].iter_mut().zip(&msg1.corrections[i - 1]) {
                    *dst ^= src;
                }
            }
            col_idx += 1;
        }
    }

    let v = View { cols: total_cols, delta, delta_bits };
    let h = VoleHash::new(chall1, shape.lhat, params.hash_rows);
    if v.h_v(&h, &msg2.u_hash) != msg2.h_v {
        return Err(VoleError::Consistency);
    }
    let (key, raw) = v.wire_keys(inst, &shape, &msg2.d);
    let (s, q_star) = v.qs_sum(inst, &shape, &key, &raw, chall2);
    (s + q_star == msg3.b_tilde + msg3.a_tilde * delta)
        .then_some(())
        .ok_or(VoleError::Quicksilver)
}

/// Public verifier for a non-interactive collaborative VOLEitH proof.
pub fn verify_collab(inst: &Instance<'_>, params: &Params, proof: &CollabProof) -> Result<(), VoleError> {
    let shape = Shape::new(inst, params)?;
    check_collab_shapes(&shape, params, &proof.msg1, &proof.msg2, &proof.openings)?;
    let c1 = collab_chall1(&shape, &proof.msg1);
    let c2 = chall2(&c1, &proof.msg2);
    let c3 = chall3(&c2, &proof.msg3, proof.ctr);
    if !grinding_ok(params, &c3) {
        return Err(VoleError::Grinding);
    }
    verify_collab_core(inst, params, &proof.msg1, &proof.msg2, &proof.msg3, &proof.openings, &c1, &c2, &c3)
}

/// Interactive honest-verifier simulator for Custodian `cust`'s complete view of the missing pair
/// `miss = (cust + 1) % 3`, given ONLY `cust`'s own pair inputs, public challenges `(c1, c2, c3)`,
/// and the public statement (ZERO knowledge of the secret witness `w` or missing pair's share!).
///
/// Used to verify 1-of-3 single-custodian privacy: the missing pair's messages (`corrections`,
/// `u_hash`, `d`, `c_z`, `c_r`, `U'`, `S_miss`) are uniformly distributed and satisfy every
/// verifier and MPC sacrifice check identically to a real run.
#[allow(clippy::too_many_arguments)]
pub fn simulate_custodian_missing_view(
    inst: &Instance<'_>,
    params: &Params,
    custodian: usize,
    own_pair_u: &PairInput,
    own_pair_w: &PairInput,
    iv: [u8; 16],
    chall1: &Digest,
    chall2: &Digest,
    chall3: &Chall3,
    sim_seed: [u8; 32],
) -> Result<(CollabMsg1, Msg2, Msg3, [Gf; 2], [Gf; 2], Vec<Gf>, Gf, [Vec<Opening>; 3]), VoleError> {
    let shape = Shape::new(inst, params)?;
    let p_u = custodian;
    let p_w = (custodian + 2) % 3;
    let miss = missing_pair(custodian);

    // Custodian honestly expands its own two pairs.
    let f_u = PairForest::expand(p_u, own_pair_u, &iv, &shape, params);
    let f_w = PairForest::expand(p_w, own_pair_w, &iv, &shape, params);

    let mut ro = Ro::new(b"panzk-voleith/collab-sim");
    ro.absorb(&sim_seed);
    let uniform_bits = |label: &[u8], bits: usize| -> Vec<u64> {
        let mut buf = vec![0u8; 8 * words(bits)];
        ro.clone().absorb(label).squeeze(&mut buf);
        let mut x: Vec<u64> = buf.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
        vole::mask_tail(&mut x, bits);
        x
    };

    let (hidden, delta) = decode_delta(params, chall3);
    // Simulate honest GGM trees for the missing pair `miss` (punctured at `hidden`).
    let piv_miss = pair_iv(&iv, miss);
    let mut hc_miss = Ro::new(b"panzk-voleith/h_com");
    hc_miss.absorb(&piv_miss);
    let len = params.seed;
    let mut miss_openings = Vec::with_capacity(params.tau());
    for (i, &k) in params.k.iter().enumerate() {
        let mut root = [0u8; 32];
        ro.clone().absorb(b"root").absorb(&(i as u32).to_le_bytes()).squeeze(&mut root[..len.bytes()]);
        let heap = vole::expand_heap(&root, len, &piv_miss, i as u32, k);
        let coms: Vec<Com> = heap[1 << k..]
            .iter()
            .enumerate()
            .map(|(j, key)| vole::leaf_commit(key, len, &piv_miss, i as u32, j as u32).1)
            .collect();
        for c in &coms {
            hc_miss.absorb(c);
        }
        miss_openings.push(Opening { siblings: vole::open(&heap, k, hidden[i]), com: coms[hidden[i]] });
    }

    let mut h_coms = [[0u8; DIGEST_BYTES]; 3];
    h_coms[p_u] = f_u.h_com;
    h_coms[p_w] = f_w.h_com;
    h_coms[miss] = hc_miss.digest();

    let miss_corrs: Vec<Vec<u64>> = (1..params.tau()).map(|i| uniform_bits(&[b'c', i as u8], shape.lhat)).collect();
    let nw = words(shape.lhat);
    let mut corrections = vec![vec![0u64; nw]; params.tau() - 1];
    for i in 0..params.tau() - 1 {
        for w in 0..nw {
            corrections[i][w] = f_u.corrections[i][w] ^ f_w.corrections[i][w] ^ miss_corrs[i][w];
        }
    }
    let msg1 = CollabMsg1 { iv, h_coms, corrections };

    // Simulate uniform `u_hash`, `d` for missing pair, and solve `h_v` via verifier view.
    let h = VoleHash::new(chall1, shape.lhat, params.hash_rows);
    let (u_h_u, _, d_u) = f_u.consistency_share(&shape, &h);
    let (u_h_w, _, d_w) = f_w.consistency_share(&shape, &h);
    let miss_u_hash = uniform_bits(b"u_hash", params.hash_bits());
    let miss_d = uniform_bits(b"d", shape.ell);
    let u_hash: Vec<u64> = (0..u_h_u.len()).map(|i| u_h_u[i] ^ u_h_w[i] ^ miss_u_hash[i]).collect();
    let d: Vec<u64> = (0..d_u.len()).map(|i| d_u[i] ^ d_w[i] ^ miss_d[i]).collect();

    let mut openings_arr: [Vec<Opening>; 3] = core::array::from_fn(|_| Vec::new());
    openings_arr[p_u] = f_u.open(params, &hidden);
    openings_arr[p_w] = f_w.open(params, &hidden);
    openings_arr[miss] = miss_openings;

    // Reconstruct total verifier view to solve `h_v` and `b_tilde` cleanly.
    let mut total_cols = vec![vec![0u64; nw]; params.n_delta()];
    let mut delta_bits = Vec::with_capacity(params.n_delta());
    for p in 0..3 {
        let piv = pair_iv(&iv, p);
        let mut col_idx = 0usize;
        for (i, &k) in params.k.iter().enumerate() {
            let o = &openings_arr[p][i];
            let hi = hidden[i];
            let keys = vole::reconstruct(&o.siblings, len, &piv, i as u32, k, hi);
            let sds: Vec<Option<Seed>> = keys
                .iter()
                .enumerate()
                .map(|(j, key)| key.as_ref().map(|ky| vole::leaf_commit(ky, len, &piv, i as u32, j as u32).0))
                .collect();
            let q = vole::small_vole_verifier(&sds, len, &piv, i as u32, shape.lhat, k, hi);
            for (b, col) in q.into_iter().enumerate() {
                for (dst, src) in total_cols[col_idx].iter_mut().zip(&col) {
                    *dst ^= src;
                }
                if p == 0 {
                    delta_bits.push((hi >> b) & 1 == 1);
                }
                col_idx += 1;
            }
        }
    }
    let mut col_idx = 0usize;
    for (i, &k) in params.k.iter().enumerate() {
        for _ in 0..k {
            if i > 0 && delta_bits[col_idx] {
                for (dst, src) in total_cols[col_idx].iter_mut().zip(&msg1.corrections[i - 1]) {
                    *dst ^= src;
                }
            }
            col_idx += 1;
        }
    }
    let v = View { cols: total_cols, delta, delta_bits };
    let h_v = v.h_v(&h, &u_hash);
    let msg2 = Msg2 { u_hash, h_v, d };
    let (key, raw) = v.wire_keys(inst, &shape, &msg2.d);
    let (s, q_star) = v.qs_sum(inst, &shape, &key, &raw, chall2);
    let a_tilde = squeeze_gf(&ro.clone().absorb(b"a_tilde").clone());
    let msg3 = Msg3 { a_tilde, b_tilde: s + q_star + a_tilde * delta };

    // Simulate the cross-term verification view received by `custodian` (playing `P_w` for `c = miss`):
    // `(c_z, c_r, U')` are completely uniform, and `m'` is solved from `<U', W(rho)> + m' = c_z(rho) + alpha c_r(rho)`.
    let c_z = [squeeze_gf(&ro.clone().absorb(b"cz0").clone()), squeeze_gf(&ro.clone().absorb(b"cz1").clone())];
    let c_r = [squeeze_gf(&ro.clone().absorb(b"cr0").clone()), squeeze_gf(&ro.clone().absorb(b"cr1").clone())];
    let rho = squeeze_gf(&ro.clone().absorb(b"rho").clone());
    let mut alpha = squeeze_gf(&ro.clone().absorb(b"alpha").clone());
    if alpha == Gf::ZERO {
        alpha = Gf::ONE;
    }
    let u_prime = squeeze_gf_vec(&ro.clone().absorb(b"uprime").clone(), 4 * shape.nonlinear.len());
    // Notice `custodian` plays `P_w` for `c = (custodian + 1) % 3 = miss`, where `p_w = (c+2)%3 = custodian = p_u`!
    let own_tags_pu = f_u.wire_tags(inst, &shape, None);
    let (w_a, w_b) = f_u.build_w_vecs(inst, &shape, &own_tags_pu);
    let w_rho: Vec<Gf> = w_b.iter().zip(&w_a).map(|(&wb, &wa)| wb + rho * wa).collect();
    let m_prime = (c_z[1] + rho * c_z[0]) + alpha * (c_r[1] + rho * c_r[0]) + dot(&u_prime, &w_rho);

    Ok((msg1, msg2, msg3, c_z, c_r, u_prime, m_prime, openings_arr))
}
