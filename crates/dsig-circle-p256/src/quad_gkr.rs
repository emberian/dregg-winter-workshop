//! Zero-Knowledge Layered Quad-GKR over `CircleScalar` (`Fp256` for `Everyday80`, `Fp256Ext2`
//! for `Standard128`), with Libra univariate-separable sumcheck masks and randomized internal layer
//! extensions committed directly inside the single `CircleBaseFold` vector `V_D`.
//!
//! Each layer `j` defines `V_j[g] = sum_{(g, u, v, c) in entries} c * V_{j+1}[u] * V_{j+1}[v]`.
//! Layer `0` is the output layer whose entries must all vanish (`V_0 == 0`). Layer `D` is the
//! committed input layer `V_D` (`2^log_deg` `Fp256` entries), whose low `PAD_SLOTS = 1024` entries
//! are uniform MDS pads, slot `ONE_WIRE = 1024` is pinned to `1`, followed by witness entries and
//! finally the GKR mask entries checked via linear weights in the single `CircleBaseFold` opening.

use dsig_field::rng::XofRng;
use dsig_field::Transcript;

use crate::basefold::PAD_SLOTS;
use crate::circle::{eq_eval, eq_table, fold_scalar_step};
use crate::fp256::{CircleScalar, Fp256};

/// Input-layer index holding the pinned constant `1` (just above the `1024` MDS pad slots).
pub const ONE_WIRE: usize = PAD_SLOTS;

/// One sparse quadratic term `V_out[out] += coeff * V_in[left] * V_in[right]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuadEntry {
    pub out: u32,
    pub left: u32,
    pub right: u32,
    pub coeff: Fp256,
}

/// One layer of a layered quadratic circuit (`V_out` of size `2^log_out`, `V_in` of size `2^log_in`).
#[derive(Clone, Debug)]
pub struct QuadLayer {
    pub log_out: usize,
    pub log_in: usize,
    pub entries: Vec<QuadEntry>,
}

impl QuadLayer {
    #[inline]
    pub fn out_len(&self) -> usize {
        1usize << self.log_out
    }

    #[inline]
    pub fn in_len(&self) -> usize {
        1usize << self.log_in
    }

    /// Evaluate `V_out` from `V_in` over `Fp256`.
    pub fn eval_base(&self, v_in: &[Fp256]) -> Vec<Fp256> {
        debug_assert_eq!(v_in.len(), self.in_len());
        let mut out = vec![Fp256::ZERO; self.out_len()];
        for e in &self.entries {
            out[e.out as usize] += e.coeff * v_in[e.left as usize] * v_in[e.right as usize];
        }
        out
    }
}

/// A depth-`D` layered quadratic program (`layers[0]` produces the zero-checked output layer `V_0`;
/// `layers[D - 1]` reads the committed input layer `V_D`, with `one_wire` pinned to `1`).
#[derive(Clone, Debug)]
pub struct QuadProgram {
    pub one_wire: usize,
    pub layers: Vec<QuadLayer>,
}

impl QuadProgram {
    pub fn depth(&self) -> usize {
        self.layers.len()
    }

    pub fn log_input(&self) -> usize {
        self.layers.last().expect("non-empty layers").log_in
    }

    /// Evaluate all layers from bottom (`V_D = input`) up to top (`V_0`), returning
    /// `[V_0, V_1, ..., V_D]`.
    pub fn eval_all(&self, input: Vec<Fp256>) -> Vec<Vec<Fp256>> {
        let d = self.layers.len();
        let mut vals = vec![Vec::new(); d + 1];
        vals[d] = input;
        for j in (0..d).rev() {
            vals[j] = self.layers[j].eval_base(&vals[j + 1]);
        }
        vals
    }

    /// Total number of `S` mask scalars required across all layers:
    /// * For each internal layer `j = 1..D`: `2` scalars `(a_j, b_j)` for `V'_j`;
    /// * For each layer `j = 0..D`: Phase-1 mask `M_{j,1}` (`1 + 2*n_in + rand`) and Phase-2 mask
    ///   `M_{j,2}` (`1 + 2*n_in + rand`), where `rand = (j + 1 < D)`.
    pub fn mask_scalar_count(&self) -> usize {
        let d = self.layers.len();
        let mut total = 0usize;
        for (j, layer) in self.layers.iter().enumerate() {
            let has_rand = j + 1 < d;
            if has_rand {
                total += 2; // (a_{j+1}, b_{j+1})
            }
            let per_phase = 1 + 2 * layer.log_in + usize::from(has_rand);
            total += 2 * per_phase;
        }
        total
    }
}

/// Layout of all GKR mask scalars inside the committed input vector `V_D` (starting at `base_slot`).
#[derive(Clone, Debug)]
pub struct MaskLayout {
    pub base_slot: usize,
    pub total_base_slots: usize,
    /// Per layer `j`: `(rand_ab_slot, phase1_slot, phase2_slot)` in `Fp256` slot indices.
    pub layers: Vec<(Option<usize>, usize, usize)>,
}

impl MaskLayout {
    pub fn compute<S: CircleScalar>(prog: &QuadProgram, base_slot: usize) -> Self {
        let d = prog.layers.len();
        let stride = S::BASE_SLOTS;
        let mut cur = base_slot;
        let mut layers = Vec::with_capacity(d);
        for (j, layer) in prog.layers.iter().enumerate() {
            let has_rand = j + 1 < d;
            let rand_slot = if has_rand {
                let s = cur;
                cur += 2 * stride;
                Some(s)
            } else {
                None
            };
            let per_phase = 1 + 2 * layer.log_in + usize::from(has_rand);
            let p1 = cur;
            cur += per_phase * stride;
            let p2 = cur;
            cur += per_phase * stride;
            layers.push((rand_slot, p1, p2));
        }
        Self { base_slot, total_base_slots: cur - base_slot, layers }
    }
}

/// One univariate-separable Libra mask `M(x) = m0 + sum_k (c1[k] x_k + c2[k] x_k^2) + c3_last x_{n-1}^3`.
#[derive(Clone, Debug)]
struct LibraMask<S: CircleScalar> {
    m0: S,
    c1: Vec<S>,
    c2: Vec<S>,
    c3_last: Option<S>,
}

impl<S: CircleScalar> LibraMask<S> {
    fn sample(n: usize, cubic_last: bool, rng: &mut XofRng) -> Self {
        let m0 = S::sample_rng(rng);
        let c1 = (0..n).map(|_| S::sample_rng(rng)).collect();
        let c2 = (0..n).map(|_| S::sample_rng(rng)).collect();
        let c3_last = cubic_last.then(|| S::sample_rng(rng));
        Self { m0, c1, c2, c3_last }
    }

    fn write_into(&self, base_slot: usize, input: &mut [Fp256]) {
        let stride = S::BASE_SLOTS;
        let mut pos = base_slot;
        self.m0.write_base_slots(&mut input[pos..pos + stride]);
        pos += stride;
        for &v in &self.c1 {
            v.write_base_slots(&mut input[pos..pos + stride]);
            pos += stride;
        }
        for &v in &self.c2 {
            v.write_base_slots(&mut input[pos..pos + stride]);
            pos += stride;
        }
        if let Some(c3) = self.c3_last {
            c3.write_base_slots(&mut input[pos..pos + stride]);
        }
    }

    /// Hypercube sum `sum_{x in {0,1}^n} M(x)`.
    fn hypercube_sum(&self) -> S {
        let n = self.c1.len();
        let pow_n = pow2_scalar::<S>(n);
        let pow_nm1 = pow2_scalar::<S>(n - 1);
        let mut coeff_sum = S::ZERO;
        for (&a, &b) in self.c1.iter().zip(self.c2.iter()) {
            coeff_sum += a + b;
        }
        if let Some(c3) = self.c3_last {
            coeff_sum += c3;
        }
        pow_n * self.m0 + pow_nm1 * coeff_sum
    }

    /// Evaluate `M(point)` directly.
    fn eval(&self, point: &[S]) -> S {
        let n = self.c1.len();
        debug_assert_eq!(point.len(), n);
        let mut acc = self.m0;
        for k in 0..n {
            let x = point[k];
            let x2 = x.square();
            acc += self.c1[k] * x + self.c2[k] * x2;
        }
        if let Some(c3) = self.c3_last {
            let xl = point[n - 1];
            acc += c3 * xl.square() * xl;
        }
        acc
    }

    /// Add linear weights for `scale * (sum_{x in {0,1}^n} M(x))` to `weights`.
    fn add_sum_weights(n: usize, cubic_last: bool, base_slot: usize, scale: S, weights: &mut [S]) {
        let stride = S::BASE_SLOTS;
        let pow_n = scale * pow2_scalar::<S>(n);
        let pow_nm1 = scale * pow2_scalar::<S>(n - 1);
        let mut pos = base_slot;
        S::add_slot_weight(pow_n, pos, weights);
        pos += stride;
        for _ in 0..n {
            S::add_slot_weight(pow_nm1, pos, weights);
            pos += stride;
        }
        for _ in 0..n {
            S::add_slot_weight(pow_nm1, pos, weights);
            pos += stride;
        }
        if cubic_last {
            S::add_slot_weight(pow_nm1, pos, weights);
        }
    }

    /// Add linear weights for `scale * M(point)` to `weights`.
    fn add_eval_weights(
        point: &[S],
        cubic_last: bool,
        base_slot: usize,
        scale: S,
        weights: &mut [S],
    ) {
        let n = point.len();
        let stride = S::BASE_SLOTS;
        let mut pos = base_slot;
        S::add_slot_weight(scale, pos, weights);
        pos += stride;
        for &x in point {
            S::add_slot_weight(scale * x, pos, weights);
            pos += stride;
        }
        for &x in point {
            S::add_slot_weight(scale * x.square(), pos, weights);
            pos += stride;
        }
        if cubic_last {
            let xl = point[n - 1];
            S::add_slot_weight(scale * xl.square() * xl, pos, weights);
        }
    }
}

#[inline]
fn pow2_scalar<S: CircleScalar>(exp: usize) -> S {
    let mut acc = Fp256::ONE;
    for _ in 0..exp {
        acc = acc.double();
    }
    S::from_base(acc)
}

/// Evaluate degree-2 polynomial given `p(0), p(1), p(2)` at `r`.
#[inline]
fn eval_deg2<S: CircleScalar>(p0: S, p1: S, p2: S, r: S) -> S {
    let one = S::ONE;
    let two = one + one;
    let inv2 = S::from_base(Fp256::INV2);
    p0 * (one - r) * (two - r) * inv2 + p1 * r * (two - r) + p2 * r * (r - one) * inv2
}

/// Evaluate degree-3 polynomial given `p(0), p(1), p(2), p(3)` at `r`.
#[inline]
fn eval_deg3<S: CircleScalar>(p0: S, p1: S, p2: S, p3: S, r: S) -> S {
    let one = S::ONE;
    let two = one + one;
    let three = two + one;
    let inv2 = S::from_base(Fp256::INV2);
    let inv6 = S::from_base(Fp256::from_u64(6).inverse());
    // Lagrange basis at {0, 1, 2, 3}:
    // L0 = -(r-1)(r-2)(r-3)/6, L1 = r(r-2)(r-3)/2, L2 = -r(r-1)(r-3)/2, L3 = r(r-1)(r-2)/6
    let rm1 = r - one;
    let rm2 = r - two;
    let rm3 = r - three;
    let l0 = -(rm1 * rm2 * rm3) * inv6;
    let l1 = r * rm2 * rm3 * inv2;
    let l2 = -(r * rm1 * rm3) * inv2;
    let l3 = r * rm1 * rm2 * inv6;
    p0 * l0 + p1 * l1 + p2 * l2 + p3 * l3
}

/// All sampled masks for one proof (written into `V_D` BEFORE `CircleBaseFold::commit`!).
pub struct QuadGkrMasks<S: CircleScalar> {
    pub layout: MaskLayout,
    rand_ab: Vec<Option<[S; 2]>>,
    phase1: Vec<LibraMask<S>>,
    phase2: Vec<LibraMask<S>>,
}

impl<S: CircleScalar> QuadGkrMasks<S> {
    /// Sample all masks for `prog` and write their base-field limbs into `input[base_slot..]`.
    pub fn sample_and_write(
        prog: &QuadProgram,
        base_slot: usize,
        input: &mut [Fp256],
        rng: &mut XofRng,
    ) -> Result<Self, GkrError> {
        let layout = MaskLayout::compute::<S>(prog, base_slot);
        if base_slot + layout.total_base_slots > input.len() {
            return Err(GkrError::MaskBudget);
        }
        let d = prog.layers.len();
        let stride = S::BASE_SLOTS;
        let mut rand_ab = Vec::with_capacity(d);
        let mut phase1 = Vec::with_capacity(d);
        let mut phase2 = Vec::with_capacity(d);
        for (j, layer) in prog.layers.iter().enumerate() {
            let has_rand = j + 1 < d;
            let (r_slot, p1_slot, p2_slot) = layout.layers[j];
            if let Some(rs) = r_slot {
                let a = S::sample_rng(rng);
                let b = S::sample_rng(rng);
                a.write_base_slots(&mut input[rs..rs + stride]);
                b.write_base_slots(&mut input[rs + stride..rs + 2 * stride]);
                rand_ab.push(Some([a, b]));
            } else {
                rand_ab.push(None);
            }
            let m1 = LibraMask::sample(layer.log_in, has_rand, rng);
            let m2 = LibraMask::sample(layer.log_in, has_rand, rng);
            m1.write_into(p1_slot, input);
            m2.write_into(p2_slot, input);
            phase1.push(m1);
            phase2.push(m2);
        }
        Ok(Self { layout, rand_ab, phase1, phase2 })
    }
}

/// Proof for one sumcheck phase (rounds `0..n-1` degree 2 `[p0, p2]`; last round `n-1` either
/// degree 2 or degree 3 `[p0, p2, p3]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PhaseSumcheckProof<S: CircleScalar> {
    pub deg2_rounds: Vec<[S; 2]>,
    pub last_cubic: Option<S>,
}

/// Proof for one GKR layer transition `j`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuadLayerProof<S: CircleScalar> {
    pub s1: S,
    pub phase1: PhaseSumcheckProof<S>,
    pub y_u: S,
    pub s2: S,
    pub phase2: PhaseSumcheckProof<S>,
    pub y_v: S,
}

/// Full Zero-Knowledge Quad-GKR proof across all `D` layers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuadGkrProof<S: CircleScalar> {
    pub layers: Vec<QuadLayerProof<S>>,
}

impl<S: CircleScalar> QuadGkrProof<S> {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(self.layers.len() as u16).to_le_bytes());
        for lp in &self.layers {
            lp.s1.append_bytes(&mut out);
            Self::write_phase(&lp.phase1, &mut out);
            lp.y_u.append_bytes(&mut out);
            lp.s2.append_bytes(&mut out);
            Self::write_phase(&lp.phase2, &mut out);
            lp.y_v.append_bytes(&mut out);
        }
        out
    }

    fn write_phase(p: &PhaseSumcheckProof<S>, out: &mut Vec<u8>) {
        out.push(p.deg2_rounds.len() as u8);
        out.push(u8::from(p.last_cubic.is_some()));
        for r in &p.deg2_rounds {
            r[0].append_bytes(out);
            r[1].append_bytes(out);
        }
        if let Some(p3) = p.last_cubic {
            p3.append_bytes(out);
        }
    }

    pub fn read_bytes(input: &mut &[u8], prog: &QuadProgram) -> Option<Self> {
        if input.len() < 2 {
            return None;
        }
        let d = u16::from_le_bytes(input[..2].try_into().ok()?) as usize;
        *input = &input[2..];
        if d != prog.layers.len() {
            return None;
        }
        let mut layers = Vec::with_capacity(d);
        for (j, layer) in prog.layers.iter().enumerate() {
            let has_rand = j + 1 < d;
            let s1 = S::read_bytes(input)?;
            let phase1 = Self::read_phase(input, layer.log_in, has_rand)?;
            let y_u = S::read_bytes(input)?;
            let s2 = S::read_bytes(input)?;
            let phase2 = Self::read_phase(input, layer.log_in, has_rand)?;
            let y_v = S::read_bytes(input)?;
            layers.push(QuadLayerProof { s1, phase1, y_u, s2, phase2, y_v });
        }
        Some(Self { layers })
    }

    fn read_phase(input: &mut &[u8], n: usize, expect_cubic: bool) -> Option<PhaseSumcheckProof<S>> {
        if input.len() < 2 {
            return None;
        }
        let rounds_len = input[0] as usize;
        let has_cubic = input[1] != 0;
        *input = &input[2..];
        if rounds_len != n || has_cubic != expect_cubic {
            return None;
        }
        let mut deg2_rounds = Vec::with_capacity(n);
        for _ in 0..n {
            let p0 = S::read_bytes(input)?;
            let p2 = S::read_bytes(input)?;
            deg2_rounds.push([p0, p2]);
        }
        let last_cubic = if has_cubic { Some(S::read_bytes(input)?) } else { None };
        Some(PhaseSumcheckProof { deg2_rounds, last_cubic })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GkrError {
    MaskBudget,
    NonZeroOutput,
    Shape,
    Sumcheck,
}

/// Output of `prove` / `verify`: the single combined linear query `<V_D, weights> = claim`
/// to discharge via `CircleBaseFold` (combining the input-layer evaluation claim, `V_D[ONE_WIRE] = 1`,
/// and every GKR mask linear relation with powers of a fresh random challenge `eta`).
pub struct FinalLinearClaim<S: CircleScalar> {
    pub weights: Vec<S>,
    pub claim: S,
}

/// Run one masked sumcheck phase for `sum_x F(x) * V'(x) + M(x) = total_claim`.
fn prove_phase<S: CircleScalar>(
    mut f_tbl: Vec<S>,
    mut v_tbl: Vec<S>,
    rand_ab: Option<[S; 2]>,
    mask: &LibraMask<S>,
    mut claim: S,
    label: &[u8],
    t: &mut Transcript,
) -> Result<(PhaseSumcheckProof<S>, Vec<S>, S, S), GkrError> {
    let n = mask.c1.len();
    debug_assert_eq!(f_tbl.len(), 1usize << n);
    debug_assert_eq!(v_tbl.len(), 1usize << n);

    let mut deg2_rounds = Vec::with_capacity(n);
    let mut challenges = Vec::with_capacity(n);
    let mut prefix_m = mask.m0;

    // Precompute suffix sums `sum_{t > k} (c1[t] + c2[t] [+ c3])`
    let mut suffix_sums = vec![S::ZERO; n];
    let mut run = mask.c3_last.unwrap_or(S::ZERO);
    for k in (0..n).rev() {
        suffix_sums[k] = run;
        run += mask.c1[k] + mask.c2[k];
    }
    // Wait: suffix_sums[k] needs `sum_{t > k} (c1[t] + c2[t]) + c3_last` (when k < n - 1), and 0 when k == n - 1!
    for k in (0..n).rev() {
        if k == n - 1 {
            suffix_sums[k] = S::ZERO;
        } else {
            let mut s = mask.c1[k + 1] + mask.c2[k + 1];
            if k + 1 == n - 1 {
                if let Some(c3) = mask.c3_last {
                    s += c3;
                }
            }
            suffix_sums[k] = suffix_sums[k + 1] + s;
        }
    }

    let mut last_cubic = None;
    let mut final_v_eval = S::ZERO;

    for k in 0..n {
        let rem = n - 1 - k;
        let scale = pow2_scalar::<S>(rem);
        let m_const = scale * prefix_m + if rem > 0 { pow2_scalar::<S>(rem - 1) * suffix_sums[k] } else { S::ZERO };
        let c1k = scale * mask.c1[k];
        let c2k = scale * mask.c2[k];
        let c3k = if k == n - 1 { mask.c3_last.map(|c| scale * c) } else { None };

        let m_at = |x: S| -> S {
            let x2 = x.square();
            let mut v = m_const + c1k * x + c2k * x2;
            if let Some(c3) = c3k {
                v += c3 * x2 * x;
            }
            v
        };

        let one = S::ONE;
        let two = one + one;
        let three = two + one;

        let mut p0 = m_at(S::ZERO);
        let mut p1 = m_at(one);
        let mut p2 = m_at(two);
        let mut p3 = if k == n - 1 && rand_ab.is_some() { m_at(three) } else { S::ZERO };

        if k < n - 1 || rand_ab.is_none() {
            for (fp, vp) in f_tbl.chunks_exact(2).zip(v_tbl.chunks_exact(2)) {
                let (f0, f1) = (fp[0], fp[1]);
                let (v0, v1) = (vp[0], vp[1]);
                p0 += f0 * v0;
                p1 += f1 * v1;
                let f2 = f1 + f1 - f0;
                let v2 = v1 + v1 - v0;
                p2 += f2 * v2;
            }
            if p0 + p1 != claim {
                return Err(GkrError::Sumcheck);
            }
            S::absorb_slice(t, label, &[p0, p2]);
            let r = S::sample_transcript(t);
            deg2_rounds.push([p0, p2]);
            challenges.push(r);
            claim = eval_deg2(p0, p1, p2, r);
            prefix_m += mask.c1[k] * r + mask.c2[k] * r.square();
            f_tbl = fold_scalar_step(&f_tbl, r);
            v_tbl = fold_scalar_step(&v_tbl, r);
            if k == n - 1 {
                final_v_eval = v_tbl[0];
            }
        } else {
            // Final round with randomized layer `V'(X) = v0 + X*(v1 - v0) + X*(1 - X)*R_const`.
            let [a, b] = rand_ab.unwrap();
            let r0_val = if n > 1 { challenges[0] } else { S::ZERO };
            let r_const = a + b * r0_val;
            let (f0, f1) = (f_tbl[0], f_tbl[1]);
            let (v0, v1) = (v_tbl[0], v_tbl[1]);
            let df = f1 - f0;
            let dv = v1 - v0;
            let eval_fv = |x: S| -> S {
                let fx = f0 + x * df;
                let vx = v0 + x * dv + x * (one - x) * r_const;
                fx * vx
            };
            p0 += eval_fv(S::ZERO);
            p1 += eval_fv(one);
            p2 += eval_fv(two);
            p3 += eval_fv(three);
            if p0 + p1 != claim {
                return Err(GkrError::Sumcheck);
            }
            S::absorb_slice(t, label, &[p0, p2, p3]);
            let r = S::sample_transcript(t);
            deg2_rounds.push([p0, p2]);
            last_cubic = Some(p3);
            challenges.push(r);
            claim = eval_deg3(p0, p1, p2, p3, r);
            final_v_eval = v0 + r * dv + r * (one - r) * r_const;
        }
    }

    Ok((PhaseSumcheckProof { deg2_rounds, last_cubic }, challenges, claim, final_v_eval))
}

/// Verify one masked sumcheck phase, returning `(challenges, final_claim)`.
fn verify_phase<S: CircleScalar>(
    proof: &PhaseSumcheckProof<S>,
    n: usize,
    expect_cubic: bool,
    mut claim: S,
    label: &[u8],
    t: &mut Transcript,
) -> Result<(Vec<S>, S), GkrError> {
    if proof.deg2_rounds.len() != n || proof.last_cubic.is_some() != expect_cubic {
        return Err(GkrError::Shape);
    }
    let mut challenges = Vec::with_capacity(n);
    for (k, &[p0, p2]) in proof.deg2_rounds.iter().enumerate() {
        let p1 = claim - p0;
        if k == n - 1 && expect_cubic {
            let p3 = proof.last_cubic.unwrap();
            S::absorb_slice(t, label, &[p0, p2, p3]);
            let r = S::sample_transcript(t);
            challenges.push(r);
            claim = eval_deg3(p0, p1, p2, p3, r);
        } else {
            S::absorb_slice(t, label, &[p0, p2]);
            let r = S::sample_transcript(t);
            challenges.push(r);
            claim = eval_deg2(p0, p1, p2, r);
        }
    }
    Ok((challenges, claim))
}

/// Accumulator that batches linear checks `<V_D, w_i> = target_i` with powers of `eta`.
struct LinearBatch<S: CircleScalar> {
    weights: Vec<S>,
    claim: S,
    eta: S,
    eta_pow: S,
}

impl<S: CircleScalar> LinearBatch<S> {
    fn new(len: usize, eta: S) -> Self {
        Self { weights: vec![S::ZERO; len], claim: S::ZERO, eta, eta_pow: S::ONE }
    }

    #[inline]
    fn next_scale(&mut self) -> S {
        let s = self.eta_pow;
        self.eta_pow *= self.eta;
        s
    }

    fn finish(self) -> FinalLinearClaim<S> {
        FinalLinearClaim { weights: self.weights, claim: self.claim }
    }
}

/// Recorded mask linear relation to fold into the single final `CircleBaseFold` query.
enum MaskRelation<S: CircleScalar> {
    /// `sum_u M(u) - rand_offset = s1`
    Phase1Sum {
        layer_idx: usize,
        s1: S,
        prev_rand_slot: Option<usize>,
        prev_rand_coeff_a: S,
        prev_rand_coeff_b: S,
    },
    /// `sum_v M2(v) - M1(u*) = s2`
    Phase2Sum { layer_idx: usize, u_star: Vec<S>, s2: S },
    /// `M2(v*) = rhs`
    Phase2Eval { layer_idx: usize, v_star: Vec<S>, rhs: S },
}

/// Prove all layers of `prog` in zero knowledge, returning `(QuadGkrProof, FinalLinearClaim)`
/// to be opened against the committed `V_D`.
pub fn prove<S: CircleScalar>(
    prog: &QuadProgram,
    layer_vals: &[Vec<Fp256>],
    masks: &QuadGkrMasks<S>,
    t: &mut Transcript,
) -> Result<(QuadGkrProof<S>, FinalLinearClaim<S>), GkrError> {
    let d = prog.layers.len();
    if layer_vals.len() != d + 1 {
        return Err(GkrError::Shape);
    }
    // Verify layer 0 is identically zero.
    if layer_vals[0].iter().any(|x| !x.is_zero()) {
        return Err(GkrError::NonZeroOutput);
    }

    // Draw initial random output evaluation point `r_0` (`claim_0 = 0`).
    let r0: Vec<S> = (0..prog.layers[0].log_out).map(|_| S::sample_transcript(t)).collect();
    let mut cur_p = r0;
    let mut cur_q: Option<Vec<S>> = None;
    let mut cur_alpha = S::ONE;
    let mut cur_beta = S::ZERO;
    let mut cur_claim = S::ZERO;

    let mut layer_proofs = Vec::with_capacity(d);
    let mut relations = Vec::with_capacity(3 * d);

    for (j, layer) in prog.layers.iter().enumerate() {
        let has_rand_next = j + 1 < d;
        let v_next_base = &layer_vals[j + 1];
        let v_next: Vec<S> = v_next_base.iter().copied().map(S::from_base).collect();

        // Compute `w_g = alpha * eq(p, g) + beta * eq(q, g)`.
        let mut w_g = eq_table(&cur_p);
        if cur_alpha != S::ONE {
            for x in &mut w_g {
                *x *= cur_alpha;
            }
        }
        if let Some(ref q) = cur_q {
            let eq_q = eq_table(q);
            for (dst, &eqv) in w_g.iter_mut().zip(eq_q.iter()) {
                *dst += cur_beta * eqv;
            }
        }

        // Compute `r_j_val` (layer `j` randomization contribution if `j > 0`).
        let (prev_rand_slot, prev_ca, prev_cb, r_j_val) = if j > 0 {
            let prev_slot = masks.layout.layers[j - 1].0;
            let [a_j, b_j] = masks.rand_ab[j - 1].unwrap();
            let n_out = layer.log_out;
            let zp = cur_p[n_out - 1] * (S::ONE - cur_p[n_out - 1]);
            let p0 = if n_out > 1 { cur_p[0] } else { S::ZERO };
            let mut ca = cur_alpha * zp;
            let mut cb = cur_alpha * zp * p0;
            if let Some(ref q) = cur_q {
                let zq = q[n_out - 1] * (S::ONE - q[n_out - 1]);
                let q0 = if n_out > 1 { q[0] } else { S::ZERO };
                ca += cur_beta * zq;
                cb += cur_beta * zq * q0;
            }
            (prev_slot, ca, cb, ca * a_j + cb * b_j)
        } else {
            (None, S::ZERO, S::ZERO, S::ZERO)
        };

        // Phase 1: `A_j[u] = sum_{(g, u, v, c)} (w_g * c) * V_{j+1}[v]`.
        let mut a_tbl = vec![S::ZERO; layer.in_len()];
        for e in &layer.entries {
            let w = w_g[e.out as usize].mul_base(e.coeff);
            a_tbl[e.left as usize] += w.mul_base(v_next_base[e.right as usize]);
        }

        let s1 = masks.phase1[j].hypercube_sum() - r_j_val;
        S::absorb_slice(t, b"gkr/s1", &[s1]);
        relations.push(MaskRelation::Phase1Sum {
            layer_idx: j,
            s1,
            prev_rand_slot,
            prev_rand_coeff_a: prev_ca,
            prev_rand_coeff_b: prev_cb,
        });

        let (phase1, u_star, v1, y_u) = prove_phase(
            a_tbl,
            v_next.clone(),
            masks.rand_ab[j],
            &masks.phase1[j],
            cur_claim + s1,
            b"gkr/p1",
            t,
        )?;
        S::absorb_slice(t, b"gkr/yu", &[y_u]);

        // Phase 2: `B_j[v] = y_u * sum_{(g, u, v, c)} w_g * c * eq(u*, u)`.
        let eq_u = eq_table(&u_star);
        let mut b_tbl = vec![S::ZERO; layer.in_len()];
        for e in &layer.entries {
            let term = w_g[e.out as usize].mul_base(e.coeff) * eq_u[e.left as usize];
            b_tbl[e.right as usize] += term;
        }
        for x in &mut b_tbl {
            *x *= y_u;
        }

        let m1_u = masks.phase1[j].eval(&u_star);
        let s2 = masks.phase2[j].hypercube_sum() - m1_u;
        S::absorb_slice(t, b"gkr/s2", &[s2]);
        relations.push(MaskRelation::Phase2Sum { layer_idx: j, u_star: u_star.clone(), s2 });

        let (phase2, v_star, v2, y_v) = prove_phase(
            b_tbl,
            v_next,
            masks.rand_ab[j],
            &masks.phase2[j],
            v1 + s2,
            b"gkr/p2",
            t,
        )?;
        S::absorb_slice(t, b"gkr/yv", &[y_v]);

        // Verifier-computable `c_uv = sum_{(g, u, v, c)} w_g * c * eq(u*, u) * eq(v*, v)`.
        let eq_v = eq_table(&v_star);
        let mut c_uv = S::ZERO;
        for e in &layer.entries {
            c_uv += w_g[e.out as usize].mul_base(e.coeff) * eq_u[e.left as usize] * eq_v[e.right as usize];
        }
        let m2_rhs = v2 - y_u * c_uv * y_v;
        debug_assert_eq!(masks.phase2[j].eval(&v_star), m2_rhs, "phase 2 mask eval mismatch at layer {j}");
        relations.push(MaskRelation::Phase2Eval { layer_idx: j, v_star: v_star.clone(), rhs: m2_rhs });

        layer_proofs.push(QuadLayerProof { s1, phase1, y_u, s2, phase2, y_v });

        // Combine `(y_u, y_v)` into the next layer's claim (or input layer).
        let next_alpha = S::sample_transcript(t);
        let next_beta = S::sample_transcript(t);
        cur_p = u_star;
        cur_q = Some(v_star);
        cur_alpha = next_alpha;
        cur_beta = next_beta;
        cur_claim = next_alpha * y_u + next_beta * y_v;
        let _ = has_rand_next;
    }

    let final_claim = build_final_linear_claim(
        prog,
        &masks.layout,
        &cur_p,
        cur_q.as_ref().unwrap(),
        cur_alpha,
        cur_beta,
        cur_claim,
        &relations,
        t,
    );
    Ok((QuadGkrProof { layers: layer_proofs }, final_claim))
}

/// Verify all layers of `prog`, returning the single `FinalLinearClaim` to verify against the
/// committed `V_D` via `CircleBaseFold::verify`.
pub fn verify<S: CircleScalar>(
    prog: &QuadProgram,
    mask_base_slot: usize,
    proof: &QuadGkrProof<S>,
    t: &mut Transcript,
) -> Result<FinalLinearClaim<S>, GkrError> {
    let d = prog.layers.len();
    if proof.layers.len() != d {
        return Err(GkrError::Shape);
    }
    let layout = MaskLayout::compute::<S>(prog, mask_base_slot);
    let input_len = 1usize << prog.log_input();
    if mask_base_slot + layout.total_base_slots > input_len {
        return Err(GkrError::MaskBudget);
    }

    let r0: Vec<S> = (0..prog.layers[0].log_out).map(|_| S::sample_transcript(t)).collect();
    let mut cur_p = r0;
    let mut cur_q: Option<Vec<S>> = None;
    let mut cur_alpha = S::ONE;
    let mut cur_beta = S::ZERO;
    let mut cur_claim = S::ZERO;

    let mut relations = Vec::with_capacity(3 * d);

    for (j, (layer, lp)) in prog.layers.iter().zip(proof.layers.iter()).enumerate() {
        let has_rand_next = j + 1 < d;
        let mut w_g = eq_table(&cur_p);
        if cur_alpha != S::ONE {
            for x in &mut w_g {
                *x *= cur_alpha;
            }
        }
        if let Some(ref q) = cur_q {
            let eq_q = eq_table(q);
            for (dst, &eqv) in w_g.iter_mut().zip(eq_q.iter()) {
                *dst += cur_beta * eqv;
            }
        }

        let (prev_rand_slot, prev_ca, prev_cb) = if j > 0 {
            let prev_slot = layout.layers[j - 1].0;
            let n_out = layer.log_out;
            let zp = cur_p[n_out - 1] * (S::ONE - cur_p[n_out - 1]);
            let p0 = if n_out > 1 { cur_p[0] } else { S::ZERO };
            let mut ca = cur_alpha * zp;
            let mut cb = cur_alpha * zp * p0;
            if let Some(ref q) = cur_q {
                let zq = q[n_out - 1] * (S::ONE - q[n_out - 1]);
                let q0 = if n_out > 1 { q[0] } else { S::ZERO };
                ca += cur_beta * zq;
                cb += cur_beta * zq * q0;
            }
            (prev_slot, ca, cb)
        } else {
            (None, S::ZERO, S::ZERO)
        };

        S::absorb_slice(t, b"gkr/s1", &[lp.s1]);
        relations.push(MaskRelation::Phase1Sum {
            layer_idx: j,
            s1: lp.s1,
            prev_rand_slot,
            prev_rand_coeff_a: prev_ca,
            prev_rand_coeff_b: prev_cb,
        });

        let (u_star, v1) = verify_phase(&lp.phase1, layer.log_in, has_rand_next, cur_claim + lp.s1, b"gkr/p1", t)?;
        S::absorb_slice(t, b"gkr/yu", &[lp.y_u]);

        S::absorb_slice(t, b"gkr/s2", &[lp.s2]);
        relations.push(MaskRelation::Phase2Sum { layer_idx: j, u_star: u_star.clone(), s2: lp.s2 });

        let (v_star, v2) = verify_phase(&lp.phase2, layer.log_in, has_rand_next, v1 + lp.s2, b"gkr/p2", t)?;
        S::absorb_slice(t, b"gkr/yv", &[lp.y_v]);

        let eq_u = eq_table(&u_star);
        let eq_v = eq_table(&v_star);
        let mut c_uv = S::ZERO;
        for e in &layer.entries {
            c_uv += w_g[e.out as usize].mul_base(e.coeff) * eq_u[e.left as usize] * eq_v[e.right as usize];
        }
        let m2_rhs = v2 - lp.y_u * c_uv * lp.y_v;
        relations.push(MaskRelation::Phase2Eval { layer_idx: j, v_star: v_star.clone(), rhs: m2_rhs });

        let next_alpha = S::sample_transcript(t);
        let next_beta = S::sample_transcript(t);
        cur_p = u_star;
        cur_q = Some(v_star);
        cur_alpha = next_alpha;
        cur_beta = next_beta;
        cur_claim = next_alpha * lp.y_u + next_beta * lp.y_v;
    }

    Ok(build_final_linear_claim(
        prog,
        &layout,
        &cur_p,
        cur_q.as_ref().unwrap(),
        cur_alpha,
        cur_beta,
        cur_claim,
        &relations,
        t,
    ))
}

fn build_final_linear_claim<S: CircleScalar>(
    prog: &QuadProgram,
    layout: &MaskLayout,
    in_p: &[S],
    in_q: &[S],
    in_alpha: S,
    in_beta: S,
    in_claim: S,
    relations: &[MaskRelation<S>],
    t: &mut Transcript,
) -> FinalLinearClaim<S> {
    let d = prog.layers.len();
    let input_len = 1usize << prog.log_input();
    let eta = S::sample_transcript(t);
    let mut batch = LinearBatch::new(input_len, eta);

    // 1. Input-layer claim: `in_alpha * V_D~(in_p) + in_beta * V_D~(in_q) = in_claim` (scale = 1).
    let sc0 = batch.next_scale();
    let eq_p = eq_table(in_p);
    let eq_q = eq_table(in_q);
    for i in 0..input_len {
        batch.weights[i] += sc0 * (in_alpha * eq_p[i] + in_beta * eq_q[i]);
    }
    batch.claim += sc0 * in_claim;

    // 2. Pin `V_D[prog.one_wire] == 1`.
    let sc1 = batch.next_scale();
    batch.weights[prog.one_wire] += sc1;
    batch.claim += sc1;

    // 3. All recorded GKR mask linear relations.
    let stride = S::BASE_SLOTS;
    for rel in relations {
        let sc = batch.next_scale();
        match rel {
            MaskRelation::Phase1Sum {
                layer_idx,
                s1,
                prev_rand_slot,
                prev_rand_coeff_a,
                prev_rand_coeff_b,
            } => {
                let n = prog.layers[*layer_idx].log_in;
                let has_rand = *layer_idx + 1 < d;
                let p1_slot = layout.layers[*layer_idx].1;
                LibraMask::add_sum_weights(n, has_rand, p1_slot, sc, &mut batch.weights);
                if let Some(rs) = *prev_rand_slot {
                    S::add_slot_weight(-(sc * *prev_rand_coeff_a), rs, &mut batch.weights);
                    S::add_slot_weight(-(sc * *prev_rand_coeff_b), rs + stride, &mut batch.weights);
                }
                batch.claim += sc * *s1;
            }
            MaskRelation::Phase2Sum { layer_idx, u_star, s2 } => {
                let n = prog.layers[*layer_idx].log_in;
                let has_rand = *layer_idx + 1 < d;
                let (_, p1_slot, p2_slot) = layout.layers[*layer_idx];
                LibraMask::add_sum_weights(n, has_rand, p2_slot, sc, &mut batch.weights);
                LibraMask::add_eval_weights(u_star, has_rand, p1_slot, -sc, &mut batch.weights);
                batch.claim += sc * *s2;
            }
            MaskRelation::Phase2Eval { layer_idx, v_star, rhs } => {
                let has_rand = *layer_idx + 1 < d;
                let p2_slot = layout.layers[*layer_idx].2;
                LibraMask::add_eval_weights(v_star, has_rand, p2_slot, sc, &mut batch.weights);
                batch.claim += sc * *rhs;
            }
        }
    }

    let _ = eq_eval::<S>;
    batch.finish()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::basefold::{self, CircleBaseFoldParams, CircleP256Profile};
    use crate::fp256::Fp256Ext2;

    fn sample_program() -> QuadProgram {
        // Depth-2 toy check: V_2[1025] = x, V_2[1026] = y, V_2[1027] = z (z = x * y^2).
        // Layer 1 (V_1 from V_2): V_1[0] = V_2[1024] (const 1), V_1[1] = x * y, V_1[2] = y, V_1[3] = z.
        // Layer 0 (V_0 from V_1): V_0[0] = V_1[1] * V_1[2] - V_1[0] * V_1[3] == 0.
        let l1 = QuadLayer {
            log_out: 2,
            log_in: 11, // 2048 inputs
            entries: vec![
                QuadEntry { out: 0, left: ONE_WIRE as u32, right: ONE_WIRE as u32, coeff: Fp256::ONE },
                QuadEntry { out: 1, left: (ONE_WIRE + 1) as u32, right: (ONE_WIRE + 2) as u32, coeff: Fp256::ONE },
                QuadEntry { out: 2, left: ONE_WIRE as u32, right: (ONE_WIRE + 2) as u32, coeff: Fp256::ONE },
                QuadEntry { out: 3, left: ONE_WIRE as u32, right: (ONE_WIRE + 3) as u32, coeff: Fp256::ONE },
            ],
        };
        let l0 = QuadLayer {
            log_out: 1,
            log_in: 2,
            entries: vec![
                QuadEntry { out: 0, left: 1, right: 2, coeff: Fp256::ONE },
                QuadEntry { out: 0, left: 0, right: 3, coeff: -Fp256::ONE },
            ],
        };
        QuadProgram { one_wire: ONE_WIRE, layers: vec![l0, l1] }
    }

    fn run_gkr_test<S: CircleScalar>(profile: CircleP256Profile) {
        let prog = sample_program();
        let mut params = CircleBaseFoldParams::for_profile(profile, 11);
        params.grind_bits = 8;
        let mut rng = XofRng::from_seed([0x55; 32]);

        let mut input = vec![Fp256::ZERO; 1 << 11];
        for slot in &mut input[..PAD_SLOTS] {
            *slot = Fp256::sample_rng(&mut rng);
        }
        let x = Fp256::from_u64(13);
        let y = Fp256::from_u64(29);
        let z = x * y * y;
        input[ONE_WIRE] = Fp256::ONE;
        input[ONE_WIRE + 1] = x;
        input[ONE_WIRE + 2] = y;
        input[ONE_WIRE + 3] = z;

        let mask_base = ONE_WIRE + 8;
        let masks = QuadGkrMasks::<S>::sample_and_write(&prog, mask_base, &mut input, &mut rng).unwrap();
        let (com, state) = basefold::commit::<S>(&params, input.clone(), &mut rng).unwrap();

        let vals = prog.eval_all(input);
        let mut tp = Transcript::new(b"test-gkr");
        tp.absorb(b"root", &com.root);
        let (gkr_proof, lin_p) = prove(&prog, &vals, &masks, &mut tp).unwrap();
        let pcs_proof = basefold::open(&state, &lin_p.weights, lin_p.claim, &mut tp).unwrap();

        let gkr_bytes = gkr_proof.to_bytes();
        let mut slice = gkr_bytes.as_slice();
        let gkr_dec = QuadGkrProof::<S>::read_bytes(&mut slice, &prog).expect("gkr wire roundtrip");
        assert!(slice.is_empty());
        assert_eq!(gkr_dec, gkr_proof);

        let mut tv = Transcript::new(b"test-gkr");
        tv.absorb(b"root", &com.root);
        let lin_v = verify(&prog, mask_base, &gkr_dec, &mut tv).unwrap();
        assert_eq!(lin_v.claim, lin_p.claim);
        basefold::verify(&params, &com, &lin_v.weights, lin_v.claim, &pcs_proof, &mut tv).unwrap();

        // Negative: tampering y_u breaks final BaseFold claim check!
        let mut bad_gkr = gkr_dec.clone();
        bad_gkr.layers[0].y_u += S::ONE;
        let mut tv_bad = Transcript::new(b"test-gkr");
        tv_bad.absorb(b"root", &com.root);
        let lin_bad = verify(&prog, mask_base, &bad_gkr, &mut tv_bad).unwrap();
        assert!(basefold::verify(&params, &com, &lin_bad.weights, lin_bad.claim, &pcs_proof, &mut tv_bad).is_err());
    }

    #[test]
    fn zk_quad_gkr_everyday80_and_standard128_roundtrip_and_tamper_rejected() {
        run_gkr_test::<Fp256>(CircleP256Profile::Everyday80);
        run_gkr_test::<Fp256Ext2>(CircleP256Profile::Standard128);
    }
}
