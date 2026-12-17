//! The parity link: `n` copies' linked bits tied to a binary-field proof by `R` MACs over
//! `GF(2^128)` with tensor challenges, the MAC's bits proved over `F_p` as parities
//! (`Dsig.Sidecar.ParityLink`). For batches of public data (an EVM block's signatures, an epoch's
//! keys); the passkey's single hidden signature keeps the product link ([`crate::mac_link`]).
//!
//! **The string.** Copy `c`'s slot `s` is position `p = c · 2^lb + s` (`lb` the circuit's block
//! bits), for `c < n` and `s` in the circuit's `linkRange`; every other position of the
//! `2^(7 + k)` (`k = lb + log_copies - 7`) is zero. Block `j` is `X_j = Σ_ℓ x(128 j + ℓ) z^ℓ`.
//!
//! **The MAC.** After both proofs' roots the link challenge gives, per repetition `r`, `β_0 .. β_k`
//! ([`challenges`]), and `MAC_r = Σ_j a_j X_j` with `a_j = β_0 Π_{t < k} (bit t of j ? β_{t+1} : 1)`.
//! Two strings that differ give equal MACs for at most `(k + 1) / 2^128` of the challenges per
//! repetition (`ParityLink.mac_count`, `mac_reps_count`); [`reps`] is 1 at `Everyday80` and 3 at
//! `Standard128`. There is no mask: the MACs and one combination of the parities below are
//! revealed, so the link does not hide the linked bits.
//!
//! **The parity.** Bit `c` of `MAC_r` is the parity of the integer
//! `S_c = Σ_p x_p Ã(p)[c]`, where `Ã(p) = M_{β_0} M_{β_k}^{j_{k-1}} ⋯ M_{β_1}^{j_0} e_ℓ` is the
//! product of the 0/1 multiplication matrices taken over the integers (`lift_mod_two`), and
//! `S_c ≤ 2^7 · 129^k` (`lift_sum_le`). After the MACs the prover commits a second vector
//! (`V_aux`) holding the bits of `q_c = (S_c - μ_c) / 2`, [`q_bits`] bits each; then for `γ`
//! drawn after it, `Σ_c γ_c (S_c - 2 q_c - μ_c) = 0` is one linear claim split across the two
//! vectors: `u = ⟨W, V_D⟩` with `W` the [`ChainTerm`] of the `γ`-combined lift, whose fold the
//! verifier computes per digit (`O(log n)` 128-entry vectors), and `⟨A, V_aux⟩ = u - Σ γ μ`. A
//! zero check makes every committed `q` bit a bit, so `2 q_c + μ_c < p` and `S_c < p`, and the
//! equation modulo `p` is the equation over the integers (`parity_of_eq`): `μ_c` is the parity of
//! `S_c`, the MAC bit of the committed string (`parity_mac`).

use dsig_field::Transcript;
use dsig_field::keccak::{DOMAIN_IDEAL_ORACLE, turboshake256};
use dsig_field::rng::XofRng;

use crate::basefold::{self, BatchRate, CircleBaseFoldParams, CircleBaseFoldProof, CircleCommitment, CircleP256Profile, CircleProverState};
use crate::domain::{eq_eval, eq_table};
use crate::field::{PrimeField, Scalar};
use crate::linear_form::{ChainBlock, ChainTerm, Digit, LiftOp, LinearForm, gf128_mul_z};
use crate::mac_link::{
    DegMask, MacLinkError, MacLinkProof, ProductLayerProof, SparseLinearEq, SparseWeights, add_rand_weights_sparse,
    batch_sparse_linear_eqs, gf128_mul, prove_prod_sumcheck_signs, verify_prod_sumcheck,
};
use crate::sidecar::{InputLayout, SidecarError};

/// MAC repetitions at `profile`.
pub const fn reps(profile: CircleP256Profile) -> usize {
    match profile {
        CircleP256Profile::Everyday80 => 1,
        CircleP256Profile::Standard128 => 3,
    }
}

/// The bit length of `2^6 · 129^k` (`ParityLink.Qw`): every `S_c ≤ 2^7 · 129^k`
/// (`lift_sum_le`), so each `q_c ≤ S_c / 2` is below `2^q_bits(k)`.
pub fn q_bits(k: usize) -> usize {
    assert!(k <= 14, "at most 2^21 positions");
    let b = (0..k).fold(1u128 << 6, |b, _| b * 129);
    (128 - b.leading_zeros()) as usize
}

/// The link's shape for `n` copies of a circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParityShape {
    pub reps: usize,
    pub k: usize,
    pub log_block: usize,
    pub n: usize,
    pub link_start: usize,
    pub link_end: usize,
    pub qw: usize,
}

impl ParityShape {
    pub fn new(profile: CircleP256Profile, log_block: usize, log_copies: usize, n: usize, link_start: usize, link_count: usize) -> Option<Self> {
        let d = log_block + log_copies;
        if !(7..=21).contains(&d) || link_count == 0 || link_start + link_count > 1usize << log_block || n > 1usize << log_copies {
            return None;
        }
        let k = d - 7;
        Some(Self { reps: reps(profile), k, log_block, n, link_start, link_end: link_start + link_count, qw: q_bits(k) })
    }

    pub fn mac_bits(&self) -> usize {
        128 * self.reps
    }

    /// Committed `q` bits: `q_m`'s bit `b` at `m · qw + b`.
    pub fn aux_len(&self) -> usize {
        self.mac_bits() * self.qw
    }

    /// Variables of the zero check over the `q` bits.
    pub fn bits_vars(&self) -> usize {
        self.aux_len().next_power_of_two().trailing_zeros() as usize
    }

    /// The string's `2^k` blocks; `bit(c, s)` is copy `c`'s slot `s`.
    pub fn blocks(&self, bit: impl Fn(usize, usize) -> bool) -> Vec<u128> {
        let mut out = vec![0u128; 1usize << self.k];
        for c in 0..self.n {
            for s in self.link_start..self.link_end {
                if bit(c, s) {
                    let p = (c << self.log_block) + s;
                    out[p >> 7] |= 1u128 << (p & 127);
                }
            }
        }
        out
    }

    /// Mask scalars of the zero check, in base slots.
    fn mask_slots<S: Scalar>(&self) -> usize {
        (DegMask::<S>::scalar_count(self.bits_vars(), 3, 5) + 2) * S::BASE_SLOTS
    }

    /// The opening of `V_aux` at `profile` and `rate`: the smallest size that holds the pads, the
    /// `q` bits and the zero check's masks.
    pub fn aux_params<S: Scalar>(&self, profile: CircleP256Profile, rate: BatchRate) -> Result<CircleBaseFoldParams, SidecarError> {
        for log_deg in 12..=26 {
            let params = CircleBaseFoldParams::batch_at(profile, log_deg, rate);
            if params.pad_slots() + self.aux_len() + self.mask_slots::<S>() <= 1usize << log_deg {
                params.validate()?;
                if <S::Base as PrimeField>::fold_depth(params.log_domain()) < log_deg {
                    return Err(SidecarError::Layout);
                }
                return Ok(params);
            }
        }
        Err(SidecarError::Layout)
    }
}

/// `β_{r,0} .. β_{r,k}` for every repetition from the link challenge (`TurboSHAKE256`,
/// `DOMAIN_IDEAL_ORACLE`: a 50-byte seed, then 16 bytes per `(r, t)`).
pub fn challenges(link: &[u8], reps: usize, k: usize) -> Vec<Vec<u128>> {
    let mut pre = Vec::with_capacity(36 + link.len());
    pre.extend_from_slice(b"dsig-sidecar/parity-link/v1");
    pre.extend_from_slice(&(link.len() as u64).to_le_bytes());
    pre.extend_from_slice(link);
    let mut seed = [0u8; 50];
    turboshake256(&pre, DOMAIN_IDEAL_ORACLE, &mut seed);
    (0..reps)
        .map(|r| {
            (0..=k)
                .map(|t| {
                    let mut buf = [0u8; 53];
                    buf[..50].copy_from_slice(&seed);
                    buf[50] = r as u8;
                    buf[51..53].copy_from_slice(&(t as u16).to_le_bytes());
                    let mut out = [0u8; 16];
                    turboshake256(&buf, DOMAIN_IDEAL_ORACLE, &mut out);
                    u128::from_le_bytes(out)
                })
                .collect()
        })
        .collect()
}

/// `Σ_j a_j X_j` with `a_j = β_0 Π_t (bit t of j ? β_{t+1} : 1)`, by pairing the lowest digit first.
pub fn mac(betas: &[u128], blocks: &[u128]) -> u128 {
    let k = betas.len() - 1;
    assert_eq!(blocks.len(), 1usize << k);
    let mut level = blocks.to_vec();
    for &beta in &betas[1..] {
        level = level.chunks_exact(2).map(|p| p[0] ^ gf128_mul(beta, p[1])).collect();
    }
    gf128_mul(betas[0], level[0])
}

/// One MAC per repetition.
pub fn macs(betas: &[Vec<u128>], blocks: &[u128]) -> Vec<u128> {
    betas.iter().map(|b| mac(b, blocks)).collect()
}

fn columns(g: u128) -> [u128; 128] {
    let mut c = [0u128; 128];
    let mut x = g;
    for col in &mut c {
        *col = x;
        x = gf128_mul_z(x);
    }
    c
}

/// `M_g v` over the integers.
fn lift(cols: &[u128; 128], v: &[u128; 128]) -> [u128; 128] {
    let mut out = [0u128; 128];
    for (a, &va) in v.iter().enumerate() {
        if va == 0 {
            continue;
        }
        let mut m = cols[a];
        while m != 0 {
            out[m.trailing_zeros() as usize] += va;
            m &= m - 1;
        }
    }
    out
}

/// `S_c = Σ_p x_p Ã(p)[c]` for every `c` (`< 2^127` by `q_bits`): the integer lift summed
/// digit by digit from the lowest, as the MAC is.
pub fn parity_sums(betas: &[u128], blocks: &[u128]) -> [u128; 128] {
    let mut level: Vec<Option<Box<[u128; 128]>>> = blocks
        .iter()
        .map(|&x| (x != 0).then(|| Box::new(core::array::from_fn(|l| (x >> l) & 1))))
        .collect();
    for &beta in &betas[1..] {
        let cols = columns(beta);
        level = level
            .chunks_exact(2)
            .map(|p| match (&p[0], &p[1]) {
                (lo, None) => lo.clone(),
                (lo, Some(hi)) => {
                    let mut v = lift(&cols, hi);
                    if let Some(lo) = lo {
                        v.iter_mut().zip(lo.iter()).for_each(|(a, &b)| *a += b);
                    }
                    Some(Box::new(v))
                }
            })
            .collect();
    }
    level[0].as_ref().map_or([0u128; 128], |v| lift(&columns(betas[0]), v))
}

/// Aligned blocks `(start, free bits)` covering `[a, b)`.
fn dyadic(mut a: usize, b: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    while a < b {
        let mut f = if a == 0 { usize::BITS as usize - 1 } else { a.trailing_zeros() as usize };
        while a + (1usize << f) > b {
            f -= 1;
        }
        out.push((a, f));
        a += 1usize << f;
    }
    out
}

/// The digits of a subcube `(val, f)` over `bits` digits with `op(t)` at digit `t`.
fn cube_digits(val: usize, f: usize, bits: usize, op: impl Fn(usize) -> LiftOp) -> Vec<Digit> {
    (0..bits)
        .map(|t| {
            if t < f {
                Digit::Free(vec![], vec![op(t)])
            } else if (val >> t) & 1 == 1 {
                Digit::Fixed(true, vec![op(t)])
            } else {
                Digit::Fixed(false, vec![])
            }
        })
        .collect()
}

/// The weights `W(i) = Σ_c γ_c Ã(p(i))[c]` on `V_D` of one repetition: one block per region of
/// the input layout, its linked slots in subcubes on the low digits, the copies `c < n` in
/// subcubes on the copy digits, the region's index fixed above.
pub fn chain_term<S: Scalar>(shape: &ParityShape, layout: &InputLayout, betas: &[u128], gamma: &[S]) -> ChainTerm<S> {
    let lb = shape.log_block;
    let op = |d: usize| if d < 7 { LiftOp::Shift(d as u32) } else { LiftOp::Mul(betas[d - 6]) };
    let cols0 = columns(betas[0]);
    let row: Vec<S> = (0..128)
        .map(|a| {
            let mut m = cols0[a];
            let mut acc = S::ZERO;
            while m != 0 {
                acc += gamma[m.trailing_zeros() as usize];
                m &= m - 1;
            }
            acc
        })
        .collect();
    let lc = layout.log_copies;
    let mut blocks = Vec::new();
    for r in &layout.regions {
        let e = r.log_size;
        let (a, b) = (shape.link_start.max(r.lo), shape.link_end.min(r.lo + (1usize << e)));
        if a >= b {
            continue;
        }
        let low: Vec<Vec<Digit>> = dyadic(a - r.lo, b - r.lo).into_iter().map(|(v, f)| cube_digits(v, f, e, op)).collect();
        let mid: Vec<LiftOp> = (e..lb).filter(|&d| (r.lo >> d) & 1 == 1).map(op).collect();
        let above = e + lc;
        let base_hi = r.base >> above;
        let high: Vec<Vec<Digit>> = dyadic(0, shape.n)
            .into_iter()
            .map(|(v, f)| {
                let mut ds = cube_digits(v, f, lc, |t| op(lb + t));
                ds.extend((0..layout.log_len - above).map(|t| Digit::Fixed((base_hi >> t) & 1 == 1, vec![])));
                let prefix = |ops: &mut Vec<LiftOp>| {
                    let mut v = mid.clone();
                    v.append(ops);
                    *ops = v;
                };
                match &mut ds[0] {
                    Digit::Free(z, o) => {
                        prefix(z);
                        prefix(o);
                    }
                    Digit::Fixed(_, ops) => prefix(ops),
                }
                ds
            })
            .collect();
        blocks.push(ChainBlock { low, high });
    }
    ChainTerm { row, blocks }
}

/// The zero check's masks, in `V_aux` above the `q` bits.
pub struct ParityMasks<S: Scalar> {
    m: DegMask<S>,
    r: [S; 2],
    m_slot: usize,
    r_slot: usize,
}

/// Phase 2 of the prover: `V_aux` committed.
pub struct ParityCommitted<S: Scalar> {
    pub params: CircleBaseFoldParams,
    pub commitment: CircleCommitment,
    state: CircleProverState<S>,
    v_aux: Vec<S::Base>,
    masks: ParityMasks<S>,
    sums: Vec<[u128; 128]>,
}

/// The parity link's part of a linked proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParityLinkProof<S: Scalar> {
    pub aux_root: CircleCommitment,
    /// `⟨W, V_D⟩`.
    pub u: S,
    pub bits: ProductLayerProof<S, 2>,
    pub aux_opening: CircleBaseFoldProof<S>,
}

impl<S: Scalar> ParityLinkProof<S> {
    pub fn to_bytes(&self, aux: &CircleBaseFoldParams) -> Vec<u8> {
        let mut out = self.aux_root.root.clone();
        self.u.append_bytes(&mut out);
        MacLinkProof::<S>::write_layer(&self.bits, &mut out);
        out.extend_from_slice(&self.aux_opening.to_bytes(aux));
        out
    }

    pub fn read_bytes(input: &[u8], shape: &ParityShape, aux: &CircleBaseFoldParams) -> Option<Self> {
        let root = input.get(..aux.digest_bytes)?.to_vec();
        let mut rest = &input[aux.digest_bytes..];
        let u = S::read_bytes(&mut rest)?;
        let bits = MacLinkProof::<S>::read_layer::<2>(&mut rest, shape.bits_vars(), 3, 5)?;
        let aux_opening = CircleBaseFoldProof::<S>::from_bytes(rest, aux)?;
        Some(Self { aux_root: CircleCommitment { root }, u, bits, aux_opening })
    }
}

fn mac_bit(macs: &[u128], m: usize) -> bool {
    (macs[m / 128] >> (m % 128)) & 1 == 1
}

/// Phase 2: the parities of the string's MACs, their quotients' bits committed in `V_aux`.
pub fn commit_aux<S: Scalar>(
    shape: &ParityShape,
    params: CircleBaseFoldParams,
    betas: &[Vec<u128>],
    blocks: &[u128],
    macs: &[u128],
    rng: &mut XofRng,
) -> Result<ParityCommitted<S>, SidecarError> {
    let pads = params.pad_slots();
    let mut v_aux = vec![<S::Base as PrimeField>::ZERO; 1usize << params.log_deg];
    for p in &mut v_aux[..pads] {
        *p = <S::Base as PrimeField>::sample_rng(rng);
    }
    let sums: Vec<[u128; 128]> = betas.iter().map(|b| parity_sums(b, blocks)).collect();
    for m in 0..shape.mac_bits() {
        let s = sums[m / 128][m % 128];
        let mu = mac_bit(macs, m) as u128;
        if s & 1 != mu {
            return Err(MacLinkError::MacMismatch.into());
        }
        let q = (s - mu) >> 1;
        if q >> shape.qw != 0 {
            return Err(MacLinkError::Shape.into());
        }
        for b in 0..shape.qw {
            if (q >> b) & 1 == 1 {
                v_aux[pads + m * shape.qw + b] = <S::Base as PrimeField>::ONE;
            }
        }
    }
    let vars = shape.bits_vars();
    let m_slot = pads + shape.aux_len();
    let r_slot = m_slot + DegMask::<S>::scalar_count(vars, 3, 5) * S::BASE_SLOTS;
    let m = DegMask::<S>::sample(vars, 3, 5, rng);
    m.write_into(m_slot, &mut v_aux);
    let r: [S; 2] = core::array::from_fn(|_| S::sample_rng(rng));
    for (j, rv) in r.iter().enumerate() {
        rv.write_base_slots(&mut v_aux[r_slot + j * S::BASE_SLOTS..r_slot + (j + 1) * S::BASE_SLOTS]);
    }
    let (commitment, state) = basefold::commit::<S>(&params, v_aux.clone(), rng)?;
    Ok(ParityCommitted { params, commitment, state, v_aux, masks: ParityMasks { m, r, m_slot, r_slot }, sums })
}

/// `σ(bit)` weights of the zero check's last claims: `1 - 2 Σ_{i < N} eq(r, i) V_aux[pads + i]`.
fn bits_child_eqs<S: Scalar>(shape: &ParityShape, pads: usize, r: &[S], children: &[S; 2], r_slot: usize, eqs: &mut Vec<SparseLinearEq<S>>) {
    let vars = shape.bits_vars();
    let z = r[vars - 1] * (S::ONE - r[vars - 1]);
    let eq_r = eq_table(r);
    for (j, coeffs) in [[z, S::ZERO], [S::ZERO, z]].iter().enumerate() {
        let mut w = SparseWeights::with_capacity(shape.aux_len() + 4);
        for (i, &e) in eq_r[..shape.aux_len()].iter().enumerate() {
            w.add(pads + i, -e.double());
        }
        add_rand_weights_sparse(r_slot, coeffs, S::ONE, &mut w);
        eqs.push(SparseLinearEq { weights: w, target: children[j] - S::ONE });
    }
}

/// `Σ_m γ_m 2 q_m` on `V_aux`, and `Σ_m γ_m μ_m`.
fn quotient_eq<S: Scalar>(shape: &ParityShape, pads: usize, gamma: &[S], macs: &[u128]) -> (SparseWeights<S>, S) {
    let mut w = SparseWeights::with_capacity(shape.aux_len());
    let mut mu = S::ZERO;
    for (m, &g) in gamma.iter().enumerate() {
        let mut pw = g.double();
        for b in 0..shape.qw {
            w.add(pads + m * shape.qw + b, pw);
            pw = pw.double();
        }
        if mac_bit(macs, m) {
            mu += g;
        }
    }
    (w, mu)
}

/// `W` on `V_D`: the repetitions' chain terms under `γ`.
fn vd_form<S: Scalar>(shape: &ParityShape, layout: &InputLayout, betas: &[Vec<u128>], gamma: &[S]) -> LinearForm<S> {
    let mut form = LinearForm::new(layout.log_len);
    for (r, b) in betas.iter().enumerate() {
        form.add_chain(chain_term(shape, layout, b, &gamma[128 * r..128 * (r + 1)]));
    }
    form
}

fn rho<S: Scalar>(vars: usize, t: &mut Transcript) -> Vec<S> {
    (0..vars).map(|_| S::sample_transcript(t)).collect()
}

/// Phase 3: `γ`, `u`, the zero check and `V_aux`'s opening; returns the proof and the claim
/// `⟨W, V_D⟩ = u` for `V_D`'s opening.
pub fn prove<S: Scalar>(
    shape: &ParityShape,
    layout: &InputLayout,
    aux: &ParityCommitted<S>,
    betas: &[Vec<u128>],
    macs: &[u128],
    t: &mut Transcript,
) -> Result<(ParityLinkProof<S>, LinearForm<S>, S), SidecarError> {
    let pads = aux.params.pad_slots();
    let gamma: Vec<S> = (0..shape.mac_bits()).map(|_| S::sample_transcript(t)).collect();
    let mut u = S::ZERO;
    for (m, &g) in gamma.iter().enumerate() {
        let s = aux.sums[m / 128][m % 128];
        let lo = S::from_base(<S::Base as PrimeField>::from_u64(s as u64));
        let hi = S::from_base(<S::Base as PrimeField>::from_u64((s >> 64) as u64));
        let two64 = S::from_base(<S::Base as PrimeField>::from_u64(1 << 32)).square();
        u += g * (lo + hi * two64);
    }
    S::absorb_slice(t, b"pl/u", &[u]);
    let (wq, mu) = quotient_eq(shape, pads, &gamma, macs);
    let mut eqs = vec![SparseLinearEq { weights: wq, target: u - mu }];

    let vars = shape.bits_vars();
    let rho = rho::<S>(vars, t);
    let pm = &aux.masks;
    let s_mask = pm.m.hypercube_sum();
    S::absorb_slice(t, b"pl/b_sm", &[s_mask]);
    let mut w_eq = SparseWeights::with_capacity(4 * vars);
    DegMask::<S>::add_sum_weights_sparse(vars, 3, 5, pm.m_slot, S::ONE, &mut w_eq);
    eqs.push(SparseLinearEq { weights: w_eq, target: s_mask });
    let mut signs = vec![0u8; 1usize << vars];
    for (i, sg) in signs[..shape.aux_len()].iter_mut().enumerate() {
        *sg = (aux.v_aux[pads + i] == <S::Base as PrimeField>::ONE) as u8;
    }
    let (rounds, r_ch, final_sc, children, w_eval) =
        prove_prod_sumcheck_signs::<S, 2, 16>(eq_table(&rho), [&signs, &signs], pm.r, &pm.m, S::ONE + s_mask, b"pl/b_sc", t)?;
    S::absorb_slice(t, b"pl/b_ch", &children);
    let mut w_ev = SparseWeights::with_capacity(4 * vars);
    DegMask::<S>::add_eval_weights_sparse(&r_ch, 3, 5, pm.m_slot, S::ONE, &mut w_ev);
    eqs.push(SparseLinearEq { weights: w_ev, target: final_sc - w_eval * children[0] * children[1] });
    bits_child_eqs(shape, pads, &r_ch, &children, pm.r_slot, &mut eqs);
    let lin = batch_sparse_linear_eqs(1usize << aux.params.log_deg, &eqs, t);
    let aux_opening = basefold::open(&aux.state, &lin.form.materialize(), lin.claim, t)?;
    let proof = ParityLinkProof { aux_root: aux.commitment.clone(), u, bits: ProductLayerProof { s_mask, rounds, children }, aux_opening };
    Ok((proof, vd_form(shape, layout, betas, &gamma), u))
}

/// The verifier's phase 3: checks the zero check and `V_aux`'s opening; returns `⟨W, V_D⟩ = u`
/// for `V_D`'s opening.
pub fn verify<S: Scalar>(
    shape: &ParityShape,
    layout: &InputLayout,
    aux_params: &CircleBaseFoldParams,
    betas: &[Vec<u128>],
    macs: &[u128],
    proof: &ParityLinkProof<S>,
    t: &mut Transcript,
) -> Result<(LinearForm<S>, S), SidecarError> {
    let pads = aux_params.pad_slots();
    let gamma: Vec<S> = (0..shape.mac_bits()).map(|_| S::sample_transcript(t)).collect();
    S::absorb_slice(t, b"pl/u", &[proof.u]);
    let (wq, mu) = quotient_eq(shape, pads, &gamma, macs);
    let mut eqs = vec![SparseLinearEq { weights: wq, target: proof.u - mu }];

    let vars = shape.bits_vars();
    let rho = rho::<S>(vars, t);
    let m_slot = pads + shape.aux_len();
    let r_slot = m_slot + DegMask::<S>::scalar_count(vars, 3, 5) * S::BASE_SLOTS;
    let lp = &proof.bits;
    S::absorb_slice(t, b"pl/b_sm", &[lp.s_mask]);
    let mut w_eq = SparseWeights::with_capacity(4 * vars);
    DegMask::<S>::add_sum_weights_sparse(vars, 3, 5, m_slot, S::ONE, &mut w_eq);
    eqs.push(SparseLinearEq { weights: w_eq, target: lp.s_mask });
    let (r_ch, final_sc) = verify_prod_sumcheck(&lp.rounds, vars, 3, 5, S::ONE + lp.s_mask, b"pl/b_sc", t)?;
    S::absorb_slice(t, b"pl/b_ch", &lp.children);
    let mut w_ev = SparseWeights::with_capacity(4 * vars);
    DegMask::<S>::add_eval_weights_sparse(&r_ch, 3, 5, m_slot, S::ONE, &mut w_ev);
    let w_eval = eq_eval(&rho, &r_ch);
    eqs.push(SparseLinearEq { weights: w_ev, target: final_sc - w_eval * lp.children[0] * lp.children[1] });
    bits_child_eqs(shape, pads, &r_ch, &lp.children, r_slot, &mut eqs);
    let lin = batch_sparse_linear_eqs(1usize << aux_params.log_deg, &eqs, t);
    basefold::verify(aux_params, &proof.aux_root, &lin.form, lin.claim, &proof.aux_opening, t)?;
    Ok((vd_form(shape, layout, betas, &gamma), proof.u))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::fold_scalar_in_place;
    use crate::fields::{FpSecp256k1, FpSecp256k1Ext2};

    /// The MAC's bits are the parities of the lifted sums, for a sparse random string.
    #[test]
    fn parity_sums_are_the_mac_bits() {
        let mut rng = XofRng::from_seed([0x31; 32]);
        for k in [0usize, 1, 3, 6] {
            let betas = &challenges(b"seed", 1, k)[0];
            let blocks: Vec<u128> = (0..1usize << k).map(|_| u128::from_le_bytes(core::array::from_fn(|_| rng.next_u64() as u8))).collect();
            let m = mac(betas, &blocks);
            let s = parity_sums(betas, &blocks);
            let bound = (0..k).fold(1u128 << 7, |b, _| b * 129);
            for c in 0..128 {
                assert_eq!((s[c] & 1) == 1, (m >> c) & 1 == 1, "k {k} bit {c}");
                assert!(s[c] <= bound);
            }
        }
    }

    /// The chain term's materialized weights against the lift computed position by position, and
    /// its fold against folding the materialized weights, on a small layout.
    fn chain_matches<S: Scalar<Base = FpSecp256k1>>() {
        let mut rng = XofRng::from_seed([0x52; 32]);
        // 3 copies of a 300-slot circuit (log_block 9, 4 copy blocks), linked slots 5 .. 270.
        let layout = InputLayout::new(300, 9, 2, 13).unwrap();
        let profile = CircleP256Profile::Everyday80;
        let shape = ParityShape::new(profile, 9, 2, 3, 5, 265).unwrap();
        let betas = challenges(b"chain", 1, shape.k);
        let gamma: Vec<S> = (0..128).map(|_| S::sample_rng(&mut rng)).collect();
        let term = chain_term(&shape, &layout, &betas[0], &gamma);
        let mut form = LinearForm::<S>::new(layout.log_len);
        form.add_chain(term);
        let w = form.materialize();
        // Position by position: W at copy c's slot s is γ · Ã(p).
        let mut want = vec![S::ZERO; 1usize << layout.log_len];
        for c in 0..shape.n {
            for s in shape.link_start..shape.link_end {
                let p = (c << shape.log_block) + s;
                let mut blocks = vec![0u128; 1usize << shape.k];
                blocks[p >> 7] = 1u128 << (p & 127);
                let lifted = parity_sums(&betas[0], &blocks);
                let mut acc = S::ZERO;
                for (cc, &v) in lifted.iter().enumerate() {
                    acc += gamma[cc] * S::from_base(FpSecp256k1::from_u64(v as u64));
                }
                want[layout.slot(c, s)] = acc;
            }
        }
        assert_eq!(w, want);
        for big_m in [0usize, 3, 9, 11, layout.log_len - 3, layout.log_len] {
            let rs: Vec<S> = (0..big_m).map(|_| S::sample_rng(&mut rng)).collect();
            let mut dense = w.clone();
            for &r in &rs {
                fold_scalar_in_place(&mut dense, r);
            }
            assert_eq!(form.fold_eval(&rs), dense, "M = {big_m}");
        }
    }

    #[test]
    fn chain_term_materializes_the_lift_and_folds_in_closed_form() {
        chain_matches::<FpSecp256k1>();
        chain_matches::<FpSecp256k1Ext2>();
    }
}
