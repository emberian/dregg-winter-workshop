//! Aggregation: many leaf circuits under one VOLE commitment, with the bulky messages committed
//! by the spine's binary PCS instead of sent.
//!
//! A plain proof ([`crate::prove`]) sends the corrections `c_1 .. c_{tau-1}` (`lhat` bits each)
//! and `d` (`ell` bits): about `tau` bits per committed wire. Both are one-time pads of PRG
//! output from the hidden GGM leaves, so they are uniform to the verifier. Here the prover
//! commits them as one table on the spine (`dsig-spine`, BinPcs at `BinTarget::Qrom128`), and
//! the verifier never reads them. It needs them only through:
//!
//! * the consistency hash of each `c_i`, `H(c_i)`, and the 320-bit mask block of each `c_i`:
//!   linear functionals of the table;
//! * the Quicksilver sum `S = sum_k chi_k (q_A q_B + Delta q_C')`, where every key is
//!   `q_t = K_t + sum_i D_i c_i[t] + Delta d_t`. `K_t` is the key the verifier reconstructs from
//!   the opened GGM leaves alone, and `D_i` is tree `i`'s part of `Delta`. So `S` is a degree-2
//!   function of the table over `E`.
//!
//! The coprocessor ([`QsProver`] / [`QsVerifier`]) proves `S` by an outer sumcheck over the
//! constraints. It then batches the outer finals, the hashes and the mask blocks into one
//! weighted sum over the table: `sum_t P(t) y1(t) + W2(t) y2(t)`, where
//! `y1(t) = sum_i D_i c_i[t] + Delta d_t` and `y2(t) = sum_i beta_i c_i[t]` combine the table's
//! columns at position `t`. An inner sumcheck over `t` reduces that sum to the columns' values
//! at one point, which merge into one table claim. Every other check is the plain verifier's:
//! the GGM openings against `h_com`, the consistency hash `h_V`, the grinding, and
//! `S + q* = B~ + A~ Delta`.
//!
//! **Leaves.** `M` leaf circuits form one [`Instance`] (their rows side by side), so they share
//! the GGM trees, `Delta`, one table and one opening, and their Quicksilver checks are one random
//! combination. This is aggregation by one prover who holds every leaf's witness. Leaf proofs
//! from independent provers, folded by an aggregator without their witnesses, are not built
//! (`docs/VOLEITH.md` section 8).
//!
//! **Zero knowledge.** Every message here is a function of the plain proof's transcript (which
//! contains `c` and `d`) and of the verifier's coins: `H(c_i)`, the mask blocks, every sumcheck
//! message, the column values and the PCS opening are computed from `c`, `d` and keys that the
//! plain verifier holds. [`crate::simulate`] followed by this prover on its output is therefore a
//! simulator, and zero knowledge reduces to the plain protocol's.
//!
//! **Soundness.** The PCS binds the table before `chall1`. Given the committed `(c, d)`, the
//! verifier's checks are the plain verifier's on that `(c, d)`, evaluated by three sumcheck
//! stages and one random linear combination. Lean: `PanZk.Zkvm.VoleAggRbr` bounds each of
//! these rounds from the parameters, beside the plain rounds (`VoleQsRbr`). The link from this
//! file's tables to those bounds is named there, not proved.

use dsig_binfield::poly::eq_table;
use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{prove_multivariate_with, transcript_channel, verify_rounds};
use dsig_spine::{Bits, Claim, CoProver, CoVerifier, Layout, SegId, SpineOpening, SpineProver, SpineVerifier};
use panzk_xorand::Lin;

use crate::field::{FIELD_BITS, FIELD_WORDS, Gf, and_bit, at_bit, from_words, pack};
use crate::ro::{DIGEST_BYTES, Digest, Ro};
use crate::vole::{self, VoleHash, words};
use crate::{
    Chall3, Instance, Masking, Msg1, Msg3, Opening, Params, ProverState, Shape, Slot, VoleError, chall3_at, chall3_prefix, chis,
    commit, commit_unchecked, decode_delta, grinding_ok, h_v_digest, view,
};

const LABEL_SEED: &[u8] = b"panzk-voleith/agg/seed";
const LABEL_MSG: &[u8] = b"panzk-voleith/agg/msg";
const LABEL_OUTER: &[u8] = b"panzk-voleith/agg/outer";
const LABEL_FINALS: &[u8] = b"panzk-voleith/agg/finals";
const LABEL_INNER: &[u8] = b"panzk-voleith/agg/inner";
const LABEL_COLS: &[u8] = b"panzk-voleith/agg/cols";
const SEGMENT: &str = "vole";

/// The table: column `0` is `d`, column `i` is `c_i`, each in a sub-cube of `2^col_vars` bits;
/// `2^sel_vars >= tau` columns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TableShape {
    pub col_vars: usize,
    pub sel_vars: usize,
}

impl TableShape {
    pub fn new(shape: &Shape, params: &Params) -> Self {
        let col_vars = shape.lhat.next_power_of_two().trailing_zeros().max(6) as usize;
        let sel_vars = params.tau().next_power_of_two().trailing_zeros() as usize;
        Self { col_vars, sel_vars }
    }

    pub fn layout(&self) -> Layout {
        Layout::new(&[(SEGMENT, self.col_vars + self.sel_vars)]).expect("one segment")
    }
}

/// The coprocessor's messages.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QsProof {
    pub outer: Vec<Vec<Gf>>,
    /// `qa~(rho), qb~(rho), qc~(rho)` over the constraints.
    pub finals: [Gf; 3],
    pub inner: Vec<Vec<Gf>>,
    /// Each column's extension at the inner point, columns `0 .. tau`.
    pub cols: Vec<Gf>,
}

/// An aggregate proof: the plain proof with the corrections and `d` replaced by a commitment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AggProof {
    pub iv: [u8; 16],
    pub h_com: Digest,
    pub u_hash: Vec<u64>,
    pub h_v: Digest,
    /// `H(c_i)` for `i = 1 .. tau`, `5 r` words each.
    pub hc: Vec<Vec<u64>>,
    /// The Quicksilver-mask block of each `c_i` as a field element.
    pub cstar: Vec<Gf>,
    pub msg3: Msg3,
    pub ctr: u32,
    pub openings: Vec<Opening>,
    pub qs: QsProof,
    pub opening: SpineOpening,
}

impl AggProof {
    /// Encoded size: field elements in 40 bytes, keys in `lambda / 8`, digests in 50.
    pub fn byte_len(&self, params: &Params) -> usize {
        let open: usize = self.openings.iter().map(|o| params.seed.bytes() * o.siblings.len() + DIGEST_BYTES).sum();
        let hc: usize = self.hc.iter().map(|h| 8 * h.len()).sum();
        let qs = self.qs.outer.iter().chain(&self.qs.inner).map(Vec::len).sum::<usize>() + 3 + self.qs.cols.len();
        16 + 2 * DIGEST_BYTES + 8 * self.u_hash.len() + hc + 40 * self.cstar.len() + 80 + 4 + open + 40 * qs + self.opening.byte_len()
    }
}

/// A 50-byte seed from the transcript, for the derivations the plain protocol makes from a digest.
fn seed(t: &mut BinTranscript) -> Digest {
    let mut ro = Ro::new(LABEL_SEED);
    for x in t.challenge_exts(2) {
        ro.absorb(&x.to_bytes());
    }
    ro.digest()
}

fn absorb_words(t: &mut BinTranscript, w: &[u64]) {
    let bytes: Vec<u8> = w.iter().flat_map(|x| x.to_le_bytes()).collect();
    t.absorb(LABEL_MSG, &bytes);
}

fn statement(shape: &Shape, iv: &[u8; 16], h_com: &Digest) -> Vec<u8> {
    let mut s = shape.digest.to_vec();
    s.extend_from_slice(iv);
    s.extend_from_slice(h_com);
    s
}

/// `D_i`: the part of `Delta` in tree `i`'s columns, for every tree.
fn tree_deltas(params: &Params, delta: Gf) -> Vec<Gf> {
    let mut out = Vec::with_capacity(params.tau());
    let d: Vec<u64> = delta.0.iter().map(|c| c.0).collect();
    for (&o, &k) in params.offsets().iter().zip(&params.k) {
        let mut w = [0u64; FIELD_WORDS];
        for c in o..o + k {
            if (d[c / 64] >> (c % 64)) & 1 == 1 {
                w[c / 64] |= 1 << (c % 64);
            }
        }
        out.push(from_words(&w));
    }
    out
}

/// Add `coef` to the weight of every wire of `l`, and to `cst` if `l` has a constant.
fn add_form(l: &Lin, coef: Gf, w: &mut [Gf], cst: &mut Gf) {
    for &i in &l.ws {
        w[i as usize] += coef;
    }
    if l.c {
        *cst += coef;
    }
}

/// For `e` the batching weights of the constraints (in the order of [`Shape::constraints`])
/// and `g = (g_A, g_B, g_C)`: `sum_k e_k (g_A key(A_k) + g_B key(B_k) + g_C key(C'_k))` as
/// `cst Delta + sum_t p[t] q_t` over the committed slots `t`. The weights reach the slots by the
/// adjoint of the derived rows' linear maps, in reverse row order.
fn slot_weights(inst: &Instance<'_>, shape: &Shape, e: &[Gf], g: [Gf; 3]) -> (Vec<Gf>, Gf) {
    let c = inst.circuit;
    let mut w = vec![Gf::ZERO; c.wires()];
    let mut cst = Gf::ZERO;
    for (kk, &ri) in shape.nonlinear.iter().enumerate() {
        let r = &c.rows()[ri];
        let ek = e[kk];
        add_form(&r.a, g[0] * ek, &mut w, &mut cst);
        add_form(&r.b, g[1] * ek, &mut w, &mut cst);
        add_form(&r.c, g[2] * ek, &mut w, &mut cst);
        w[r.out as usize] += g[2] * ek;
    }
    for (j, (l, b)) in inst.claims.iter().enumerate() {
        let ek = g[2] * e[shape.nonlinear.len() + j];
        add_form(l, ek, &mut w, &mut cst);
        if *b {
            cst += ek;
        }
    }
    for r in c.rows().iter().rev() {
        let o = r.out as usize;
        if shape.slots[o] != Slot::Derived {
            continue;
        }
        let wo = core::mem::replace(&mut w[o], Gf::ZERO);
        if wo == Gf::ZERO {
            continue;
        }
        if r.a.ws.is_empty() {
            if r.a.c {
                add_form(&r.b, wo, &mut w, &mut cst);
            }
        } else if r.b.c {
            add_form(&r.a, wo, &mut w, &mut cst);
        }
        add_form(&r.c, wo, &mut w, &mut cst);
    }
    let mut p = vec![Gf::ZERO; shape.ell];
    for (i, s) in shape.slots.iter().enumerate() {
        match *s {
            Slot::Committed(t) => p[t as usize] += w[i],
            Slot::Fixed(true) => cst += w[i],
            Slot::Fixed(false) | Slot::Derived => {}
        }
    }
    (p, cst)
}

/// The weights of the batched hash and mask claims over the `lhat` positions of a correction:
/// `sum_rho delta_rho H_rho(x) + eps * mask(x) = sum_t x[t] W(t)`.
fn hash_weights(h: &VoleHash, shape: &Shape, delta_r: &[Gf], eps: Gf, size: usize) -> Vec<Gf> {
    let basis: Vec<Gf> = (0..FIELD_BITS).map(Gf::basis).collect();
    let rows = h.rows();
    let x0_bits = shape.lhat - FIELD_BITS * rows;
    let blocks = x0_bits / FIELD_BITS;
    let mut w = vec![Gf::ZERO; size];
    for blk in 0..blocks {
        let a = (0..rows).fold(Gf::ZERO, |acc, r| acc + delta_r[r] * h.alpha()[r][blk]);
        for p in 0..FIELD_BITS {
            w[FIELD_BITS * blk + p] = a * basis[p];
        }
    }
    for (r, &dr) in delta_r.iter().enumerate() {
        for p in 0..FIELD_BITS {
            w[x0_bits + FIELD_BITS * r + p] += dr * basis[p];
        }
    }
    for p in 0..FIELD_BITS {
        w[shape.ell1 + p] += eps * basis[p];
    }
    w
}

fn bit(x: &[u64], i: usize) -> bool {
    x.get(i / 64).is_some_and(|w| (w >> (i % 64)) & 1 == 1)
}

/// `sum_t eq[t] x[t]` over the bits of `x`.
fn bits_dot(eq: &[Gf], x: &[u64], len: usize) -> Gf {
    let mut acc = Gf::ZERO;
    for (wi, &word) in x.iter().enumerate() {
        let mut v = word;
        while v != 0 {
            let b = v.trailing_zeros() as usize;
            let t = 64 * wi + b;
            if t < len {
                acc += eq[t];
            }
            v &= v - 1;
        }
    }
    acc
}

/// The challenges drawn after the outer finals: `g` for the three finals, `beta` per correction,
/// `delta_r` per hash row, `eps` for the mask blocks.
struct Batch {
    g: [Gf; 3],
    beta: Vec<Gf>,
    delta_r: Vec<Gf>,
    eps: Gf,
}

fn batch(t: &mut BinTranscript, tau: usize, rows: usize) -> Batch {
    let g = t.challenge_exts(3);
    Batch { g: [g[0], g[1], g[2]], beta: t.challenge_exts(tau - 1), delta_r: t.challenge_exts(rows), eps: t.challenge_ext() }
}

fn pad(mut v: Vec<Gf>, size: usize) -> Vec<Gf> {
    v.resize(size, Gf::ZERO);
    v
}

/// The proving half of the coprocessor.
pub struct QsProver<'a> {
    inst: &'a Instance<'a>,
    shape: &'a Shape,
    params: &'a Params,
    ts: TableShape,
    seg: SegId,
    delta: Gf,
    deltas: Vec<Gf>,
    keys: Vec<Gf>,
    chi: Vec<Gf>,
    hash: &'a VoleHash,
    d: &'a [u64],
    cs: &'a [Vec<u64>],
}

/// The verifying half of the coprocessor.
pub struct QsVerifier<'a> {
    inst: &'a Instance<'a>,
    shape: &'a Shape,
    params: &'a Params,
    ts: TableShape,
    seg: SegId,
    delta: Gf,
    deltas: Vec<Gf>,
    /// The keys from the GGM leaves alone, `lhat` of them.
    kvals: Vec<Gf>,
    chi: Vec<Gf>,
    /// `S`, from `S + q* = B~ + A~ Delta`.
    s: Gf,
    hash: &'a VoleHash,
    hc: &'a [Vec<u64>],
    cstar: &'a [Gf],
}

fn constraint_vars(m: usize) -> usize {
    m.next_power_of_two().trailing_zeros().max(1) as usize
}

impl CoProver for QsProver<'_> {
    type Proof = QsProof;
    type Error = VoleError;

    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(QsProof, Vec<Claim>), VoleError> {
        let (inst, shape, delta) = (self.inst, self.shape, self.delta);
        let m = shape.constraints(inst);
        let size = 1usize << constraint_vars(m);
        let fkey = |l: &Lin| l.ws.iter().fold(and_bit(delta, l.c), |acc, &i| acc + self.keys[i as usize]);
        let (mut qa, mut qb, mut qc) = (vec![Gf::ZERO; size], vec![Gf::ZERO; size], vec![Gf::ZERO; size]);
        for (kk, &ri) in shape.nonlinear.iter().enumerate() {
            let r = &inst.circuit.rows()[ri];
            qa[kk] = fkey(&r.a);
            qb[kk] = fkey(&r.b);
            qc[kk] = fkey(&r.c) + self.keys[r.out as usize];
        }
        for (j, (l, b)) in inst.claims.iter().enumerate() {
            qc[shape.nonlinear.len() + j] = fkey(l) + and_bit(delta, *b);
        }
        let mut outer = Vec::new();
        let (rho, fin) = prove_multivariate_with(
            vec![pad(self.chi.clone(), size), qa, qb, qc],
            3,
            |v: &[Gf]| v[0] * (v[1] * v[2] + delta * v[3]),
            transcript_channel(t.inner_mut(), LABEL_OUTER, &mut outer),
        );
        let finals = [fin[1], fin[2], fin[3]];
        t.absorb_ext(LABEL_FINALS, &finals);
        let b = batch(t, self.params.tau(), self.params.hash_rows);
        let (p, _) = slot_weights(inst, shape, &eq_table(&rho)[..m], b.g);
        let n = 1usize << self.ts.col_vars;
        let w2: Vec<Gf> = hash_weights(self.hash, shape, &b.delta_r, b.eps, n);
        let (mut y1, mut y2) = (vec![Gf::ZERO; n], vec![Gf::ZERO; n]);
        for (pos, y) in y1.iter_mut().enumerate().take(shape.ell) {
            *y = and_bit(delta, bit(self.d, pos));
        }
        for (i, c) in self.cs.iter().enumerate() {
            let (di, bi) = (self.deltas[i + 1], b.beta[i]);
            for (wi, &word) in c.iter().enumerate() {
                let mut v = word;
                while v != 0 {
                    let pos = 64 * wi + v.trailing_zeros() as usize;
                    y1[pos] += di;
                    y2[pos] += bi;
                    v &= v - 1;
                }
            }
        }
        let mut inner = Vec::new();
        let (rho2, _) = prove_multivariate_with(
            vec![pad(p, n), y1, w2, y2],
            2,
            |v: &[Gf]| v[0] * v[1] + v[2] * v[3],
            transcript_channel(t.inner_mut(), LABEL_INNER, &mut inner),
        );
        let eq = eq_table(&rho2);
        let mut cols = vec![bits_dot(&eq, self.d, shape.ell)];
        cols.extend(self.cs.iter().map(|c| bits_dot(&eq, c, shape.lhat)));
        t.absorb_ext(LABEL_COLS, &cols);
        let rc = t.challenge_exts(self.ts.sel_vars);
        let eqc = eq_table(&rc);
        let value = cols.iter().zip(&eqc).fold(Gf::ZERO, |acc, (&u, &e)| acc + u * e);
        let mut z = rho2;
        z.extend(rc);
        let claim = (table.layout.lift(self.seg, &z), value);
        Ok((QsProof { outer, finals, inner, cols }, vec![claim]))
    }
}

impl CoVerifier for QsVerifier<'_> {
    type Proof = QsProof;
    type Error = VoleError;

    fn verify(&self, layout: &Layout, proof: &QsProof, t: &mut BinTranscript) -> Result<Vec<Claim>, VoleError> {
        let (inst, shape, delta) = (self.inst, self.shape, self.delta);
        let m = shape.constraints(inst);
        let lm = constraint_vars(m);
        let (rho, reduced) =
            verify_rounds(t.inner_mut(), LABEL_OUTER, self.s, &proof.outer, lm, 3).ok_or(VoleError::Shape("outer"))?;
        let e = eq_table(&rho);
        let chi_r = self.chi.iter().zip(&e).fold(Gf::ZERO, |acc, (&x, &y)| acc + x * y);
        let [fa, fb, fc] = proof.finals;
        if reduced != chi_r * (fa * fb + delta * fc) {
            return Err(VoleError::Quicksilver);
        }
        t.absorb_ext(LABEL_FINALS, &proof.finals);
        let b = batch(t, self.params.tau(), self.params.hash_rows);
        let (p, cst) = slot_weights(inst, shape, &e[..m], b.g);
        // The known part of the finals' combination: cst Delta + sum_t p[t] K_t.
        let known = p.iter().zip(&self.kvals).fold(cst * delta, |acc, (&x, &k)| acc + x * k);
        let mut target = b.g[0] * fa + b.g[1] * fb + b.g[2] * fc + known;
        for (i, h) in self.hc.iter().enumerate() {
            let hsum = b.delta_r.iter().enumerate().fold(Gf::ZERO, |acc, (r, &dr)| acc + dr * from_words(&h[FIELD_WORDS * r..]));
            target += b.beta[i] * (hsum + b.eps * self.cstar[i]);
        }
        let (rho2, reduced2) = verify_rounds(t.inner_mut(), LABEL_INNER, target, &proof.inner, self.ts.col_vars, 2)
            .ok_or(VoleError::Shape("inner"))?;
        if proof.cols.len() != self.params.tau() {
            return Err(VoleError::Shape("cols"));
        }
        let eq = eq_table(&rho2);
        let p_r = p.iter().zip(&eq).fold(Gf::ZERO, |acc, (&x, &y)| acc + x * y);
        let w2 = hash_weights(self.hash, shape, &b.delta_r, b.eps, shape.lhat);
        let w_r = w2.iter().zip(&eq).fold(Gf::ZERO, |acc, (&x, &y)| acc + x * y);
        let y1 = (1..self.params.tau()).fold(delta * proof.cols[0], |acc, i| acc + self.deltas[i] * proof.cols[i]);
        let y2 = (1..self.params.tau()).fold(Gf::ZERO, |acc, i| acc + b.beta[i - 1] * proof.cols[i]);
        if reduced2 != p_r * y1 + w_r * y2 {
            return Err(VoleError::Linear);
        }
        t.absorb_ext(LABEL_COLS, &proof.cols);
        let rc = t.challenge_exts(self.ts.sel_vars);
        let eqc = eq_table(&rc);
        let value = proof.cols.iter().zip(&eqc).fold(Gf::ZERO, |acc, (&u, &e)| acc + u * e);
        let mut z = rho2;
        z.extend(rc);
        Ok(vec![(layout.lift(self.seg, &z), value)])
    }
}

/// A lie the soundness tests make inside Fiat-Shamir, so that the check it targets, not the
/// grinding, is what has to catch it.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lie {
    None,
    /// Send `H(c_{i+1})` with one bit flipped.
    Hash(usize),
    /// Send the mask block of `c_{i+1}` plus one.
    Mask(usize),
    /// Commit `d` with bit `t` flipped, while the coprocessor uses the true `d`.
    TableBit(usize),
}

/// Prove `inst` with the wires `w`: commit the VOLE, commit `d` and the corrections on the
/// spine, and run the coprocessor.
pub fn prove_agg(inst: Instance<'_>, params: &Params, w: Vec<bool>, seed_bytes: [u8; 32]) -> Result<AggProof, VoleError> {
    let (msg1, st) = commit(inst, params, w, seed_bytes, Masking::Full)?;
    Ok(finish_agg(msg1, st, params, Lie::None, None)?.0)
}

/// [`prove_agg`] with late claims, as [`crate::prove_linked`]: after the table root (which fixes
/// `d`) and the consistency messages, `ext` (the other proof's commitment) is absorbed and the
/// link challenge drawn; `late` maps it to claims, which join the instance's claims in the
/// Quicksilver check and are absorbed before `chi`. Returns the proof and the late claims.
pub fn prove_agg_linked(
    inst: Instance<'_>,
    params: &Params,
    w: Vec<bool>,
    seed_bytes: [u8; 32],
    ext: &[u8],
    late: impl FnOnce(&Digest) -> crate::LateClaims,
) -> Result<(AggProof, crate::LateClaims), VoleError> {
    let (msg1, st) = commit(inst, params, w, seed_bytes, Masking::Full)?;
    let mut late = Some(late);
    let mut f = |d: &Digest| (late.take().expect("drawn once"))(d);
    finish_agg(msg1, st, params, Lie::None, Some((ext, &mut f)))
}

/// [`prove_agg`] without the witness check, and with a `lie`: a prover that lies (soundness
/// tests only).
#[doc(hidden)]
pub fn prove_agg_lying(inst: Instance<'_>, params: &Params, w: Vec<bool>, seed_bytes: [u8; 32], lie: Lie) -> Result<AggProof, VoleError> {
    let (msg1, st) = commit_unchecked(inst, params, w, seed_bytes, Masking::Full)?;
    Ok(finish_agg(msg1, st, params, lie, None)?.0)
}

const LABEL_LINK: &[u8] = b"panzk-voleith/agg/link";

/// The link challenge: `ext`, length-prefixed, then a seed.
fn link(t: &mut BinTranscript, ext: &[u8]) -> Digest {
    t.absorb(LABEL_LINK, &(ext.len() as u64).to_le_bytes());
    t.absorb(LABEL_LINK, ext);
    seed(t)
}

/// Absorb late claims: count, then per claim its constant, wires and value.
fn absorb_late(t: &mut BinTranscript, late: &[(Lin, bool)]) {
    let mut buf = (late.len() as u32).to_le_bytes().to_vec();
    for (l, b) in late {
        buf.extend_from_slice(&(l.c as u32).to_le_bytes());
        buf.extend_from_slice(&(l.ws.len() as u32).to_le_bytes());
        l.ws.iter().for_each(|w| buf.extend_from_slice(&w.to_le_bytes()));
        buf.extend_from_slice(&(*b as u32).to_le_bytes());
    }
    t.absorb(LABEL_LINK, &buf);
}

type Link<'b> = Option<(&'b [u8], &'b mut dyn FnMut(&Digest) -> crate::LateClaims)>;

fn finish_agg(msg1: Msg1, mut st: ProverState<'_>, params: &Params, lie: Lie, link_to: Link<'_>) -> Result<(AggProof, crate::LateClaims), VoleError> {
    let shape = &st.shape.clone();
    let ts = TableShape::new(shape, params);
    let layout = ts.layout();
    let seg = layout.id(SEGMENT).expect("the segment");
    let mut t = BinTranscript::new(b"panzk-voleith/agg");
    // d is fixed by u_0 and the witness, before any challenge.
    let d = st.masked_witness();
    let mut table = vec![0u64; layout.words()];
    let put = |table: &mut Vec<u64>, j: usize, x: &[u64]| {
        let base = layout.position(seg, j << ts.col_vars) / 64;
        table[base..base + x.len()].copy_from_slice(x);
    };
    if let Lie::TableBit(pos) = lie {
        let mut bad = d.clone();
        bad[pos / 64] ^= 1 << (pos % 64);
        put(&mut table, 0, &bad);
    } else {
        put(&mut table, 0, &d);
    }
    for (i, c) in msg1.corrections.iter().enumerate() {
        put(&mut table, i + 1, c);
    }
    let stmt = statement(shape, &msg1.iv, &msg1.h_com);
    let mut sp = SpineProver::commit(layout.clone(), table, BinTarget::Qrom128, &stmt, &mut t).map_err(|_| VoleError::Shape("table"))?;
    let c1 = seed(&mut t);
    let msg2 = st.respond1(&c1);
    let h = VoleHash::new(&c1, shape.lhat, params.hash_rows);
    let mut hc: Vec<Vec<u64>> = msg1.corrections.iter().map(|c| h.hash(c)).collect();
    let mut cstar: Vec<Gf> = msg1.corrections.iter().map(|c| at_bit(c, shape.ell1)).collect();
    match lie {
        Lie::Hash(i) => hc[i][2] ^= 1 << 7,
        Lie::Mask(i) => cstar[i] += Gf::ONE,
        Lie::None | Lie::TableBit(_) => {}
    }
    absorb_words(&mut t, &msg2.u_hash);
    t.absorb(LABEL_MSG, &msg2.h_v);
    hc.iter().for_each(|x| absorb_words(&mut t, x));
    t.absorb_ext(LABEL_MSG, &cstar);
    let mut extra = Vec::new();
    if let Some((ext, late)) = link_to {
        let cl = link(&mut t, ext);
        extra = late(&cl);
        let wires = st.inst.circuit.wires();
        if extra.iter().any(|(l, _)| l.ws.iter().any(|&i| i as usize >= wires)) {
            return Err(VoleError::Claim);
        }
        if !extra.iter().all(|(l, b)| l.eval(&st.w) == *b) {
            return Err(VoleError::Witness);
        }
        absorb_late(&mut t, &extra);
        st.inst.claims.extend(extra.iter().cloned());
    }
    let c2 = seed(&mut t);
    let msg3 = st.respond2(&c2);
    t.absorb_ext(LABEL_MSG, &[msg3.a_tilde, msg3.b_tilde]);
    let c3seed = seed(&mut t);
    let pre = chall3_prefix(&c3seed, &msg3);
    let ctr = (0u32..=u32::MAX).find(|&ctr| grinding_ok(params, &chall3_at(&pre, ctr))).ok_or(VoleError::Grinding)?;
    t.absorb(LABEL_MSG, &ctr.to_le_bytes());
    let (hidden, delta) = decode_delta(params, &chall3_at(&pre, ctr));
    let openings = st.open(&hidden);
    let keys: Vec<Gf> = st.wire_tags().iter().zip(&st.w).map(|(&tg, &b)| tg + and_bit(delta, b)).collect();
    let co = QsProver {
        inst: &st.inst,
        shape,
        params,
        ts,
        seg,
        delta,
        deltas: tree_deltas(params, delta),
        keys,
        chi: chis(&c2, shape.constraints(&st.inst)),
        hash: &h,
        d: &d,
        cs: &msg1.corrections,
    };
    // BinPcs at Qrom128 does not hide, and the coprocessor draws nothing from `rng`.
    let mut rng = XofRng::from_seed([0; 32]);
    let qs = sp.run(&co, &mut rng, &mut t).map_err(|_| VoleError::Quicksilver)?;
    let opening = sp.open(&mut t).map_err(|_| VoleError::Commitment)?;
    Ok((AggProof {
        iv: msg1.iv,
        h_com: msg1.h_com,
        u_hash: msg2.u_hash,
        h_v: msg2.h_v,
        hc,
        cstar,
        msg3,
        ctr,
        openings,
        qs,
        opening,
    }, extra))
}

/// The hidden leaves a proof was made under (soundness tests, to aim a lie at a tree whose
/// hidden index leaves it out of the consistency hash).
#[doc(hidden)]
pub fn hidden_of(inst: &Instance<'_>, params: &Params, proof: &AggProof) -> Result<Vec<usize>, VoleError> {
    let shape = Shape::new(inst, params)?;
    let ts = TableShape::new(&shape, params);
    let mut t = BinTranscript::new(b"panzk-voleith/agg");
    let stmt = statement(&shape, &proof.iv, &proof.h_com);
    SpineVerifier::new(ts.layout(), &proof.opening.commitment, BinTarget::Qrom128, &stmt, &mut t).map_err(|_| VoleError::Shape("table"))?;
    let _c1 = seed(&mut t);
    absorb_words(&mut t, &proof.u_hash);
    t.absorb(LABEL_MSG, &proof.h_v);
    proof.hc.iter().for_each(|x| absorb_words(&mut t, x));
    t.absorb_ext(LABEL_MSG, &proof.cstar);
    let _c2 = seed(&mut t);
    t.absorb_ext(LABEL_MSG, &[proof.msg3.a_tilde, proof.msg3.b_tilde]);
    let c3seed = seed(&mut t);
    Ok(decode_delta(params, &chall3_at(&chall3_prefix(&c3seed, &proof.msg3), proof.ctr)).0)
}

/// Verify an aggregate proof of `inst`.
pub fn verify_agg(inst: &Instance<'_>, params: &Params, proof: &AggProof) -> Result<(), VoleError> {
    verify_agg_inner(inst, params, proof, None)
}

/// The link challenge a linked aggregate was made under, from which the verifier computes the
/// late claims it expects (as [`crate::link_challenge`]).
pub fn agg_link_challenge(inst: &Instance<'_>, params: &Params, proof: &AggProof, ext: &[u8]) -> Result<Digest, VoleError> {
    let shape = Shape::new(inst, params)?;
    let ts = TableShape::new(&shape, params);
    let mut t = BinTranscript::new(b"panzk-voleith/agg");
    let stmt = statement(&shape, &proof.iv, &proof.h_com);
    SpineVerifier::new(ts.layout(), &proof.opening.commitment, BinTarget::Qrom128, &stmt, &mut t).map_err(|_| VoleError::Shape("table"))?;
    let _c1 = seed(&mut t);
    absorb_words(&mut t, &proof.u_hash);
    t.absorb(LABEL_MSG, &proof.h_v);
    proof.hc.iter().for_each(|x| absorb_words(&mut t, x));
    t.absorb_ext(LABEL_MSG, &proof.cstar);
    Ok(link(&mut t, ext))
}

/// Verify a linked aggregate against `ext` and the late claims the caller computed from
/// [`agg_link_challenge`]. A caller that takes the late claims' forms from the prover has no link.
pub fn verify_agg_linked(inst: &Instance<'_>, params: &Params, proof: &AggProof, ext: &[u8], late: &[(Lin, bool)]) -> Result<(), VoleError> {
    verify_agg_inner(inst, params, proof, Some((ext, late)))
}

fn verify_agg_inner(inst0: &Instance<'_>, params: &Params, proof: &AggProof, link_to: Option<(&[u8], &[(Lin, bool)])>) -> Result<(), VoleError> {
    let shape = Shape::new(inst0, params)?;
    let mut all = inst0.clone();
    if let Some((_, late)) = link_to {
        all.claims.extend(late.iter().cloned());
        Shape::new(&all, params)?;
    }
    let inst = &all;
    let rows = params.hash_rows;
    let b = params.seed.bytes();
    if proof.openings.len() != params.tau()
        || proof.openings.iter().zip(&params.k).any(|(o, &k)| o.siblings.len() != k || o.siblings.iter().any(|s| s[b..].iter().any(|&x| x != 0)))
    {
        return Err(VoleError::Shape("openings"));
    }
    if proof.u_hash.len() != FIELD_WORDS * rows
        || proof.hc.len() + 1 != params.tau()
        || proof.hc.iter().any(|h| h.len() != FIELD_WORDS * rows)
        || proof.cstar.len() + 1 != params.tau()
    {
        return Err(VoleError::Shape("hashes"));
    }
    let ts = TableShape::new(&shape, params);
    let layout = ts.layout();
    let seg = layout.id(SEGMENT).expect("the segment");
    let mut t = BinTranscript::new(b"panzk-voleith/agg");
    let stmt = statement(&shape, &proof.iv, &proof.h_com);
    let mut sv = SpineVerifier::new(layout, &proof.opening.commitment, BinTarget::Qrom128, &stmt, &mut t).map_err(|_| VoleError::Shape("table"))?;
    let c1 = seed(&mut t);
    absorb_words(&mut t, &proof.u_hash);
    t.absorb(LABEL_MSG, &proof.h_v);
    proof.hc.iter().for_each(|x| absorb_words(&mut t, x));
    t.absorb_ext(LABEL_MSG, &proof.cstar);
    if let Some((ext, late)) = link_to {
        let _cl = link(&mut t, ext);
        absorb_late(&mut t, late);
    }
    let c2 = seed(&mut t);
    t.absorb_ext(LABEL_MSG, &[proof.msg3.a_tilde, proof.msg3.b_tilde]);
    let c3seed = seed(&mut t);
    let c3: Chall3 = chall3_at(&chall3_prefix(&c3seed, &proof.msg3), proof.ctr);
    if !grinding_ok(params, &c3) {
        return Err(VoleError::Grinding);
    }
    t.absorb(LABEL_MSG, &proof.ctr.to_le_bytes());
    let (hidden, delta) = decode_delta(params, &c3);
    // The GGM leaves alone: the plain verifier's columns with every correction zero.
    let zero = Msg1 { iv: proof.iv, h_com: proof.h_com, corrections: vec![vec![0u64; words(shape.lhat)]; params.tau() - 1] };
    let v = view(&shape, params, &zero, &proof.openings, &hidden, delta)?;
    // Consistency: H(Q_c) = H(V*_c) + h_c H(c_i), and h_V is its digest with Delta_c u~ added.
    let h = VoleHash::new(&c1, shape.lhat, rows);
    let tree_of: Vec<usize> = params.k.iter().enumerate().flat_map(|(i, &k)| core::iter::repeat_n(i, k)).collect();
    let hashed: Vec<Vec<u64>> = v
        .cols
        .iter()
        .zip(&v.delta_bits)
        .zip(&tree_of)
        .map(|((col, &bit_c), &i)| {
            let mut x = h.hash(col);
            if i > 0 && bit_c {
                x.iter_mut().zip(&proof.hc[i - 1]).for_each(|(a, b)| *a ^= b);
            }
            x.iter_mut().zip(vole::and_bit_words(&proof.u_hash, bit_c)).for_each(|(a, b)| *a ^= b);
            x
        })
        .collect();
    if h_v_digest(&hashed) != proof.h_v {
        return Err(VoleError::Consistency);
    }
    let kvals = vole::transpose(&v.cols.iter().map(Vec::as_slice).collect::<Vec<_>>(), shape.lhat);
    let deltas = tree_deltas(params, delta);
    let qstar = (1..params.tau()).fold(pack(&kvals[shape.ell1..shape.ell1 + FIELD_BITS]), |acc, i| acc + deltas[i] * proof.cstar[i - 1]);
    let s = proof.msg3.b_tilde + proof.msg3.a_tilde * delta + qstar;
    let co = QsVerifier {
        inst,
        shape: &shape,
        params,
        ts,
        seg,
        delta,
        deltas,
        kvals,
        chi: chis(&c2, shape.constraints(inst)),
        s,
        hash: &h,
        hc: &proof.hc,
        cstar: &proof.cstar,
    };
    sv.run(&co, &proof.qs, &mut t).map_err(|e| match e {
        dsig_spine::SpineError::Coprocessor(e) => e,
        _ => VoleError::Shape("claims"),
    })?;
    sv.finish(&proof.opening.pcs, &mut t).map_err(|_| VoleError::Commitment)
}
