//! Compiled layered quadratic circuits ("templates") over any base field, the builder that
//! produces them, and the per-proof layer views that drive [`crate::quad_gkr`].
//!
//! A template of depth `D` reads the committed input `V_D` (slot `one_wire` pinned to `1`) and
//! computes layers `V_{D-1}, ..., V_0`. Every layer `j < D` carries
//!
//! * static entries `V_j[out] += coeff * V_{j+1}[left] * V_{j+1}[right]`,
//! * zero checks `sum coeff * V_{j+1}[left] * V_{j+1}[right]`, each with a global index `k`, folded
//!   into two accumulator wires `o1`, `o2` of `V_j` with weights `z1^k`, `z2^k` drawn after the
//!   commitment (`(0, 1)` at layer 0, `(1, 2)` above it, relayed down by `one * acc` entries;
//!   a depth-1 template has only layer 0's, and its checks read the input directly),
//!
//! The circuit holds iff `V_0 = 0` for random `z1, z2`, which except with probability
//! `num_checks / |F|` per accumulator means every check vanishes. Wire 0 of every intermediate
//! layer is the constant one (`V_j[0] = V_{j+1}[one] * V_{j+1}[one]`).
//!
//! **Copies.** [`Template::stacked`] runs `n` copies of one template in one GKR, laid out as Lean's
//! `Dsig.Sidecar.QuadCircuit.stack`: copy `c`'s wire `w` of a layer with `2^a` wires per copy is
//! `w + 2^a c`, and each copy has its own one and its own accumulators. The prover's passes run
//! copy by copy over the template's entries (in parallel), and the verifier evaluates one copy's
//! wiring times the copy factor `Σ_{c < n} eq(g_hi, c) eq(u_hi, c) eq(v_hi, c)`
//! ([`copy_factor`]; `Dsig.Sidecar.Succinct.wiringMle_stack`, `prefixPair_eq`), so its work does not
//! grow with `n`.
//!
//! Producers: circuits authored and proved in Lean arrive as `QCR1` bytes ([`crate::qcir`]).


use dsig_field::par;

use crate::domain::eq_table;
use crate::field::{PrimeField, Scalar};
use crate::accel::CHECK;
use crate::quad_gkr::{GkrError, OwnedWiring, QuadEntry, QuadLayerOps, StaticWiring, WiringPoint};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Coeff<B: PrimeField> {
    One,
    NegOne,
    Other(B),
}

impl<B: PrimeField> Coeff<B> {
    #[inline(always)]
    pub(crate) fn from_fp(c: B) -> Self {
        if c == B::ONE {
            Self::One
        } else if c == B::NEG_ONE {
            Self::NegOne
        } else {
            Self::Other(c)
        }
    }

    #[inline(always)]
    fn scale_fp(self, v: B) -> B {
        match self {
            Self::One => v,
            Self::NegOne => -v,
            Self::Other(c) => c * v,
        }
    }

    #[inline(always)]
    fn scale_s<S: Scalar<Base = B>>(self, v: S) -> S {
        match self {
            Self::One => v,
            Self::NegOne => -v,
            Self::Other(c) => v.mul_base(c),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct StaticEntry<B: PrimeField> {
    pub out: u32,
    pub left: u32,
    pub right: u32,
    pub coeff: Coeff<B>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct ZeroTerm<B: PrimeField> {
    pub left: u32,
    pub right: u32,
    pub coeff: Coeff<B>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct ZeroCheck {
    pub check_idx: u32,
    pub terms_start: u32,
    pub terms_len: u32,
}

pub(crate) struct LayerTemplate<B: PrimeField> {
    pub log_out: usize,
    pub log_in: usize,
    pub o1: u32,
    pub o2: u32,
    pub static_entries: Vec<StaticEntry<B>>,
    pub zero_checks: Vec<ZeroCheck>,
    pub zero_terms: Vec<ZeroTerm<B>>,
    /// The layer's device wiring, made on first use ([`StaticWiring`]; `None` for a field without
    /// device words).
    pub device: std::sync::OnceLock<Option<std::sync::Arc<StaticWiring>>>,
}

/// A compiled circuit of depth `layers.len()`, run as `copies` copies.
pub struct Template<B: PrimeField> {
    pub(crate) num_checks: usize,
    /// Input bits of each GKR layer, the copy bits included.
    pub(crate) log_ins: Vec<usize>,
    pub(crate) layers: Vec<LayerTemplate<B>>,
    pub(crate) copies: usize,
    pub(crate) log_copies: usize,
}

/// `⌈log2 n⌉` (Lean `clog2`).
pub fn clog2(n: usize) -> usize {
    if n <= 1 { 0 } else { (usize::BITS - (n - 1).leading_zeros()) as usize }
}

/// `Σ_{c < n} eq(g, c) eq(u, c) eq(v, c)` over the copy bits, one pass from the top bit (Lean
/// `prefixPair`, equal to that sum by `prefixPair_eq` and `eq3_prodAt`).
pub(crate) fn copy_factor<S: Scalar>(g: &[S], u: &[S], v: &[S], n: usize) -> S {
    let k = g.len();
    debug_assert!(u.len() == k && v.len() == k);
    let mut a = if n >> k >= 1 { S::ONE } else { S::ZERO };
    let mut b = S::ONE;
    for t in (0..k).rev() {
        let f1 = g[t] * u[t] * v[t];
        let f0 = (S::ONE - g[t]) * (S::ONE - u[t]) * (S::ONE - v[t]);
        (a, b) = if (n >> t) % 2 == 0 { (f0 * a + f1 * a, f0 * b + f1 * a) } else { (f0 * b + f1 * a, f0 * b + f1 * b) };
    }
    a
}

impl<B: PrimeField> Template<B> {
    pub fn depth(&self) -> usize {
        self.layers.len()
    }
    pub fn log_ins(&self) -> &[usize] {
        &self.log_ins
    }
    pub fn copies(&self) -> usize {
        self.copies
    }
    pub fn log_copies(&self) -> usize {
        self.log_copies
    }
    /// Input bits of one copy.
    pub fn copy_log_input(&self) -> usize {
        self.layers.last().map_or(0, |l| l.log_in)
    }
    /// `n` copies of this one-copy template, each in its own power-of-two block at every layer.
    pub fn stacked(mut self, n: usize) -> Self {
        assert!(n >= 1 && self.copies == 1, "stack a one-copy template");
        self.copies = n;
        self.log_copies = clog2(n);
        for l in &mut self.log_ins {
            *l += self.log_copies;
        }
        self
    }
    pub fn num_checks(&self) -> usize {
        self.num_checks
    }
    /// Static entries plus zero-check terms, per layer (a size measure).
    pub fn layer_sizes(&self) -> Vec<(usize, usize)> {
        self.layers.iter().map(|l| (l.static_entries.len(), l.zero_terms.len())).collect()
    }
}

/// One template layer bound to this proof's `z` powers.
pub(crate) struct LayerView<'a, B: PrimeField> {
    tmpl: &'a LayerTemplate<B>,
    z1_pows: &'a [B],
    z2_pows: &'a [B],
    copies: usize,
    log_copies: usize,
}

pub(crate) fn build_z_powers<B: PrimeField>(num_checks: usize, z1: B, z2: B) -> (Vec<B>, Vec<B>) {
    let mut p1 = Vec::with_capacity(num_checks);
    let mut p2 = Vec::with_capacity(num_checks);
    let mut c1 = B::ONE;
    let mut c2 = B::ONE;
    for _ in 0..num_checks {
        p1.push(c1);
        p2.push(c2);
        c1 *= z1;
        c2 *= z2;
    }
    (p1, p2)
}

/// A layer template's device wiring ([`StaticWiring`]): its static entries and zero-check terms
/// by left input, by right input and by output, `None` for a field without device words.
fn static_wiring<B: PrimeField>(tmpl: &LayerTemplate<B>) -> Option<std::sync::Arc<StaticWiring>> {
    let mut others: Vec<B> = Vec::new();
    // Each distinct coefficient's index, keyed by its words (a circuit has thousands).
    let mut index: std::collections::HashMap<Vec<u64>, u32> = std::collections::HashMap::new();
    let mut code = |c: Coeff<B>| -> u32 {
        match c {
            Coeff::One => 0,
            Coeff::NegOne => 1,
            Coeff::Other(x) => {
                let key = B::device_words(std::slice::from_ref(&x)).map(<[u64]>::to_vec).unwrap_or_default();
                2 + *index.entry(key).or_insert_with(|| {
                    others.push(x);
                    (others.len() - 1) as u32
                })
            }
        }
    };
    let mut by_left = Vec::with_capacity(tmpl.static_entries.len() + tmpl.zero_terms.len());
    let mut by_right = Vec::with_capacity(by_left.capacity());
    let mut by_out = Vec::with_capacity(by_left.capacity() + tmpl.zero_terms.len());
    for e in &tmpl.static_entries {
        let c = code(e.coeff);
        by_left.push((e.left, e.out, [e.right, c]));
        by_right.push((e.right, e.out, [e.left, c]));
        by_out.push((e.out, 0, [e.left, e.right, c]));
    }
    for zc in &tmpl.zero_checks {
        let src = CHECK | zc.check_idx;
        for t in &tmpl.zero_terms[zc.terms_start as usize..(zc.terms_start + zc.terms_len) as usize] {
            let c = code(t.coeff);
            by_left.push((t.left, src, [t.right, c]));
            by_right.push((t.right, src, [t.left, c]));
            by_out.push((tmpl.o1, src, [t.left, t.right, c]));
            by_out.push((tmpl.o2, src, [t.left, t.right, c]));
        }
    }
    let (p1_start, p1_groups, p1_terms) = OwnedWiring::compress(by_left, tmpl.log_in);
    let (p2_start, p2_groups, p2_terms) = OwnedWiring::compress(by_right, tmpl.log_in);
    let (fw_start, fw_groups, fw_terms) = OwnedWiring::compress(by_out, tmpl.log_out);
    Some(std::sync::Arc::new(StaticWiring {
        p1_start,
        p1_groups,
        p1_terms,
        p2_start,
        p2_groups,
        p2_terms,
        fw_start,
        fw_groups,
        fw_terms,
        coeffs: B::device_words(&others)?.to_vec(),
    }))
}

pub(crate) fn make_layer_views<'a, B: PrimeField>(
    tmpl: &'a Template<B>,
    z1_pows: &'a [B],
    z2_pows: &'a [B],
) -> Vec<LayerView<'a, B>> {
    tmpl.layers
        .iter()
        .map(|t| LayerView {
            tmpl: t,
            z1_pows,
            z2_pows,
            copies: tmpl.copies,
            log_copies: tmpl.log_copies,
        })
        .collect()
}


#[inline(always)]
fn mul_skip<B: PrimeField>(vl: B, vr: B) -> B {
    if vl == B::ONE {
        vr
    } else if vr == B::ONE {
        vl
    } else {
        vl * vr
    }
}

impl<'a, B: PrimeField> LayerView<'a, B> {
    /// Run `f(c, block)` on every copy's block of `table` (blocks of `2^log_block`), in parallel.
    fn per_copy<T: Send>(&self, table: &mut [T], log_block: usize, f: impl Fn(usize, &mut [T]) + Sync) {
        if self.copies == 1 {
            f(0, &mut table[..1usize << log_block]);
            return;
        }
        let n = self.copies;
        par::for_each_aligned_chunk_mut(table, 1usize << log_block, 1, |off, chunk| {
            for (j, blk) in chunk.chunks_mut(1usize << log_block).enumerate() {
                let c = (off >> log_block) + j;
                if c >= n {
                    break;
                }
                f(c, blk);
            }
        });
    }

    pub(crate) fn eval_base(&self, v_in: &[B]) -> Vec<B> {
        let (a, b) = (self.tmpl.log_out, self.tmpl.log_in);
        let mut out = vec![B::ZERO; 1usize << (a + self.log_copies)];
        self.per_copy(&mut out, a, |c, blk| self.eval_copy(&v_in[c << b..(c + 1) << b], blk));
        out
    }

    fn eval_copy(&self, v_in: &[B], out: &mut [B]) {
        let tmpl = self.tmpl;
        for e in &tmpl.static_entries {
            let vl = v_in[e.left as usize];
            let vr = v_in[e.right as usize];
            if !vl.is_zero() && !vr.is_zero() {
                out[e.out as usize] += e.coeff.scale_fp(mul_skip(vl, vr));
            }
        }
        let o1 = tmpl.o1 as usize;
        let o2 = tmpl.o2 as usize;
        for zc in &tmpl.zero_checks {
            let start = zc.terms_start as usize;
            let mut val = B::ZERO;
            for t in &tmpl.zero_terms[start..start + zc.terms_len as usize] {
                let vl = v_in[t.left as usize];
                let vr = v_in[t.right as usize];
                if !vl.is_zero() && !vr.is_zero() {
                    val += t.coeff.scale_fp(mul_skip(vl, vr));
                }
            }
            if !val.is_zero() {
                let k = zc.check_idx as usize;
                out[o1] += self.z1_pows[k] * val;
                out[o2] += self.z2_pows[k] * val;
            }
        }
    }

    fn phase1_copy<S: Scalar<Base = B>>(&self, w_g: &[S], v_next_base: &[B], a_tbl: &mut [S]) {
        let tmpl = self.tmpl;
        let entries = &tmpl.static_entries;
        let mut i = 0;
        while i < entries.len() {
            let out = entries[i].out;
            let wg = w_g[out as usize];
            while i < entries.len() && entries[i].out == out {
                let left = entries[i].left;
                let mut v_sum = B::ZERO;
                while i < entries.len() && entries[i].out == out && entries[i].left == left {
                    let e = &entries[i];
                    let vr = v_next_base[e.right as usize];
                    if !vr.is_zero() {
                        v_sum += e.coeff.scale_fp(vr);
                    }
                    i += 1;
                }
                if !v_sum.is_zero() {
                    if v_sum == B::ONE {
                        a_tbl[left as usize] += wg;
                    } else if v_sum == B::NEG_ONE {
                        a_tbl[left as usize] -= wg;
                    } else {
                        a_tbl[left as usize] += wg.mul_base(v_sum);
                    }
                }
            }
        }

        let w1 = w_g[tmpl.o1 as usize];
        let w2 = w_g[tmpl.o2 as usize];
        for zc in &tmpl.zero_checks {
            let start = zc.terms_start as usize;
            let terms = &tmpl.zero_terms[start..start + zc.terms_len as usize];
            let k = zc.check_idx as usize;
            let mut w_comb_opt: Option<S> = None;
            let mut ti = 0;
            while ti < terms.len() {
                let left = terms[ti].left;
                let mut v_sum = B::ZERO;
                while ti < terms.len() && terms[ti].left == left {
                    let t = &terms[ti];
                    let vr = v_next_base[t.right as usize];
                    if !vr.is_zero() {
                        v_sum += t.coeff.scale_fp(vr);
                    }
                    ti += 1;
                }
                if !v_sum.is_zero() {
                    let w_comb = *w_comb_opt
                        .get_or_insert_with(|| w1.mul_base(self.z1_pows[k]) + w2.mul_base(self.z2_pows[k]));
                    if v_sum == B::ONE {
                        a_tbl[left as usize] += w_comb;
                    } else if v_sum == B::NEG_ONE {
                        a_tbl[left as usize] -= w_comb;
                    } else {
                        a_tbl[left as usize] += w_comb.mul_base(v_sum);
                    }
                }
            }
        }

    }

    fn phase2_copy<S: Scalar<Base = B>>(&self, w_g: &[S], eq_u: &[S], h_tbl: &mut [S]) {
        let tmpl = self.tmpl;
        let entries = &tmpl.static_entries;
        let mut i = 0;
        while i < entries.len() {
            let out = entries[i].out;
            let wg = w_g[out as usize];
            while i < entries.len() && entries[i].out == out {
                let left = entries[i].left;
                let w_ol = wg * eq_u[left as usize];
                while i < entries.len() && entries[i].out == out && entries[i].left == left {
                    let e = &entries[i];
                    h_tbl[e.right as usize] += e.coeff.scale_s(w_ol);
                    i += 1;
                }
            }
        }

        let w1 = w_g[tmpl.o1 as usize];
        let w2 = w_g[tmpl.o2 as usize];
        for zc in &tmpl.zero_checks {
            let start = zc.terms_start as usize;
            let terms = &tmpl.zero_terms[start..start + zc.terms_len as usize];
            let k = zc.check_idx as usize;
            let w_comb = w1.mul_base(self.z1_pows[k]) + w2.mul_base(self.z2_pows[k]);
            let mut ti = 0;
            while ti < terms.len() {
                let left = terms[ti].left;
                let w_u = w_comb * eq_u[left as usize];
                while ti < terms.len() && terms[ti].left == left {
                    let t = &terms[ti];
                    h_tbl[t.right as usize] += t.coeff.scale_s(w_u);
                    ti += 1;
                }
            }
        }

    }

    fn wiring_copy<S: Scalar<Base = B>>(&self, w_g: &[S], eq_u: &[S], eq_v: &[S]) -> S {
        let tmpl = self.tmpl;
        let mut total = S::wide_zero();

        let entries = &tmpl.static_entries;
        let mut i = 0;
        while i < entries.len() {
            let out = entries[i].out;
            let mut out_acc = S::wide_zero();
            while i < entries.len() && entries[i].out == out {
                let left = entries[i].left;
                let mut r_acc = S::ZERO;
                while i < entries.len() && entries[i].out == out && entries[i].left == left {
                    let e = &entries[i];
                    r_acc += e.coeff.scale_s(eq_v[e.right as usize]);
                    i += 1;
                }
                S::wide_add_prod(&mut out_acc, eq_u[left as usize], r_acc);
            }
            S::wide_add_prod(&mut total, w_g[out as usize], S::wide_reduce(out_acc));
        }

        let mut acc1 = S::wide_zero();
        let mut acc2 = S::wide_zero();
        for zc in &tmpl.zero_checks {
            let start = zc.terms_start as usize;
            let terms = &tmpl.zero_terms[start..start + zc.terms_len as usize];
            let mut chk_val = S::ZERO;
            let mut ti = 0;
            while ti < terms.len() {
                let left = terms[ti].left;
                let mut r_acc = S::ZERO;
                while ti < terms.len() && terms[ti].left == left {
                    let t = &terms[ti];
                    r_acc += t.coeff.scale_s(eq_v[t.right as usize]);
                    ti += 1;
                }
                chk_val += eq_u[left as usize] * r_acc;
            }
            let k = zc.check_idx as usize;
            S::wide_add_prod_base(&mut acc1, chk_val, self.z1_pows[k]);
            S::wide_add_prod_base(&mut acc2, chk_val, self.z2_pows[k]);
        }


        if !tmpl.zero_checks.is_empty() {
            S::wide_add_prod(&mut total, w_g[tmpl.o1 as usize], S::wide_reduce(acc1));
            S::wide_add_prod(&mut total, w_g[tmpl.o2 as usize], S::wide_reduce(acc2));
        }

        S::wide_reduce(total)
    }
}

impl<'a, B: PrimeField> QuadLayerOps<B> for LayerView<'a, B> {
    #[inline]
    fn log_out(&self) -> usize {
        self.tmpl.log_out + self.log_copies
    }
    #[inline]
    fn log_in(&self) -> usize {
        self.tmpl.log_in + self.log_copies
    }

    fn accumulate_phase1<S: Scalar<Base = B>>(&self, w_g: &[S], v_next_base: &[B], a_tbl: &mut [S]) {
        let (a, b) = (self.tmpl.log_out, self.tmpl.log_in);
        self.per_copy(a_tbl, b, |c, blk| {
            self.phase1_copy(&w_g[c << a..(c + 1) << a], &v_next_base[c << b..(c + 1) << b], blk)
        });
    }

    fn accumulate_phase2<S: Scalar<Base = B>>(&self, w_g: &[S], eq_u: &[S], h_tbl: &mut [S]) {
        let (a, b) = (self.tmpl.log_out, self.tmpl.log_in);
        self.per_copy(h_tbl, b, |c, blk| self.phase2_copy(&w_g[c << a..(c + 1) << a], &eq_u[c << b..(c + 1) << b], blk));
    }

    /// The copy's static entries and zero-check terms by left input (phase 1) and by right input
    /// (phase 2), a zero check's terms weighted by `CHECK | k`: the template's arrays, made once,
    /// with this proof's `z` powers.
    fn device_wiring(&self) -> Result<OwnedWiring, GkrError> {
        let no_words = || GkrError::Accelerator("a field without device words".into());
        let wiring = self.tmpl.device.get_or_init(|| static_wiring(self.tmpl)).clone().ok_or_else(no_words)?;
        Ok(OwnedWiring {
            copies: self.copies,
            log_copies: self.log_copies,
            log_out: self.tmpl.log_out,
            log_in: self.tmpl.log_in,
            o1: self.tmpl.o1,
            o2: self.tmpl.o2,
            wiring,
            z1: B::device_words(self.z1_pows).ok_or_else(no_words)?.to_vec(),
            z2: B::device_words(self.z2_pows).ok_or_else(no_words)?.to_vec(),
        })
    }

    fn eval_layer(&self, v_in: &[B]) -> Vec<B> {
        self.eval_base(v_in)
    }

    /// One copy's wiring at the per-copy parts of the points, the output table scaled by the copy
    /// factor of each point's copy part.
    fn eval_wiring<S: Scalar<Base = B>>(&self, pt: &WiringPoint<'_, S>) -> S {
        let (a, b) = (self.tmpl.log_out, self.tmpl.log_in);
        let (u_hi, v_hi) = (&pt.u[b..], &pt.v[b..]);
        let w_g = pt.output_table(a, |g_hi| copy_factor(g_hi, u_hi, v_hi, self.copies));
        self.wiring_copy(&w_g, &eq_table(&pt.u[..b]), &eq_table(&pt.v[..b]))
    }
}

// ------------------------------------------------------------------------------------------------
// Builder
// ------------------------------------------------------------------------------------------------



/// A depth-`depth` layered quadratic stage tape. Level `depth` is the input; level `0` the output.
pub(crate) struct TemplateBuilder<B: PrimeField> {
    depth: usize,
    log_input: usize,
    next_wire: Vec<u32>,
    static_entries: Vec<Vec<QuadEntry<B>>>,
    zero_checks: Vec<Vec<(u32, Vec<(u32, u32, B)>)>>,
    next_check_idx: u32,
}

impl<B: PrimeField> TemplateBuilder<B> {
    pub fn init(depth: usize, one_wire_input: usize, log_input: usize) -> Self {
        let mut next_wire = vec![0u32; depth];
        let mut static_entries: Vec<Vec<QuadEntry<B>>> = (0..depth).map(|_| Vec::new()).collect();
        next_wire[0] = 2;
        for l in 1..depth {
            next_wire[l] = 3;
            let one_below = if l + 1 == depth { one_wire_input as u32 } else { 0u32 };
            static_entries[l].push(QuadEntry { out: 0, left: one_below, right: one_below, coeff: B::ONE });
            if l + 1 < depth {
                static_entries[l].push(QuadEntry { out: 1, left: one_below, right: 1, coeff: B::ONE });
                static_entries[l].push(QuadEntry { out: 2, left: one_below, right: 2, coeff: B::ONE });
            }
        }
        // Layer 0's accumulators relay those of layer 1, which exist only when layer 1 is not the
        // input: at depth 1 the checks are over the input, whose wires 1 and 2 are copy slots.
        if depth > 1 {
            static_entries[0].push(QuadEntry { out: 0, left: 0, right: 1, coeff: B::ONE });
            static_entries[0].push(QuadEntry { out: 1, left: 0, right: 2, coeff: B::ONE });
        }
        Self {
            depth,
            log_input,
            next_wire,
            static_entries,
            zero_checks: (0..depth).map(|_| Vec::new()).collect(),
            next_check_idx: 0,
        }
    }









    /// Add a raw entry `V_level[out] += coeff * V_{level+1}[left] * V_{level+1}[right]`, growing
    /// the level's wire count to cover `out`.
    pub fn raw_entry(&mut self, level: usize, out: u32, left: u32, right: u32, coeff: B) {
        self.next_wire[level] = self.next_wire[level].max(out + 1);
        self.static_entries[level].push(QuadEntry { out, left, right, coeff });
    }

    /// A zero check at `level` given by raw terms over level `level + 1`.
    pub fn raw_check(&mut self, level: usize, terms: Vec<(u32, u32, B)>) {
        let idx = self.next_check_idx;
        self.next_check_idx += 1;
        let terms = terms.into_iter().map(|(u, v, c)| if u <= v { (u, v, c) } else { (v, u, c) }).collect();
        self.zero_checks[level].push((idx, terms));
    }

    pub fn finish(mut self) -> Template<B> {
        let depth = self.depth;
        let mut log_sizes = vec![0usize; depth + 1];
        log_sizes[depth] = self.log_input;
        for l in 0..depth {
            let sz = (self.next_wire[l] as usize).max(2).next_power_of_two();
            log_sizes[l] = sz.trailing_zeros() as usize;
        }
        let log_ins: Vec<usize> = (0..depth).map(|l| log_sizes[l + 1]).collect();
        let layers = (0..depth)
            .map(|l| {
                let mut raw = core::mem::take(&mut self.static_entries[l]);
                for e in &mut raw {
                    if e.left > e.right {
                        core::mem::swap(&mut e.left, &mut e.right);
                    }
                }
                raw.sort_unstable_by_key(|e| (e.out, e.left, e.right));
                let mut merged: Vec<StaticEntry<B>> = Vec::with_capacity(raw.len());
                let mut i = 0;
                while i < raw.len() {
                    let (out, left, right) = (raw[i].out, raw[i].left, raw[i].right);
                    let mut acc = raw[i].coeff;
                    i += 1;
                    while i < raw.len() && raw[i].out == out && raw[i].left == left && raw[i].right == right {
                        acc += raw[i].coeff;
                        i += 1;
                    }
                    if !acc.is_zero() {
                        merged.push(StaticEntry { out, left, right, coeff: Coeff::from_fp(acc) });
                    }
                }

                let raw_zc = core::mem::take(&mut self.zero_checks[l]);
                let mut zero_checks = Vec::with_capacity(raw_zc.len());
                let mut zero_terms = Vec::new();
                for (check_idx, mut terms) in raw_zc {
                    terms.sort_unstable_by_key(|&(u, v, _)| (u, v));
                    let start = zero_terms.len() as u32;
                    let mut ti = 0;
                    while ti < terms.len() {
                        let (u, v) = (terms[ti].0, terms[ti].1);
                        let mut acc = terms[ti].2;
                        ti += 1;
                        while ti < terms.len() && terms[ti].0 == u && terms[ti].1 == v {
                            acc += terms[ti].2;
                            ti += 1;
                        }
                        if !acc.is_zero() {
                            zero_terms.push(ZeroTerm { left: u, right: v, coeff: Coeff::from_fp(acc) });
                        }
                    }
                    let len = zero_terms.len() as u32 - start;
                    if len > 0 {
                        zero_checks.push(ZeroCheck { check_idx, terms_start: start, terms_len: len });
                    }
                }

                let (o1, o2) = if l == 0 { (0u32, 1u32) } else { (1u32, 2u32) };
                LayerTemplate {
                    log_out: log_sizes[l],
                    log_in: log_sizes[l + 1],
                    o1,
                    o2,
                    static_entries: merged,
                    zero_checks,
                    zero_terms,
                    device: std::sync::OnceLock::new(),
                }
            })
            .collect();
        Template {
            num_checks: self.next_check_idx as usize,
            log_ins,
            layers,
            copies: 1,
            log_copies: 0,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fields::Fp25519Ext2;
    use crate::linear_form::eq_at;
    use dsig_field::rng::XofRng;

    #[test]
    fn copy_factor_is_the_sum_over_copies() {
        let mut rng = XofRng::from_seed([0x3c; 32]);
        for k in 0..6 {
            let pt = |rng: &mut XofRng| (0..k).map(|_| Fp25519Ext2::sample_rng(rng)).collect::<Vec<_>>();
            let (g, u, v) = (pt(&mut rng), pt(&mut rng), pt(&mut rng));
            for n in 0..=(1usize << k) + 1 {
                let mut sum = Fp25519Ext2::ZERO;
                for c in 0..n.min(1 << k) {
                    sum += eq_at(&g, c) * eq_at(&u, c) * eq_at(&v, c);
                }
                assert_eq!(copy_factor(&g, &u, &v, n), sum, "k = {k}, n = {n}");
            }
            if k > 0 {
                let full = copy_factor(&g, &u, &v, 1 << k);
                let mut prod = Fp25519Ext2::ONE;
                for t in 0..k {
                    prod *= g[t] * u[t] * v[t] + (Fp25519Ext2::ONE - g[t]) * (Fp25519Ext2::ONE - u[t]) * (Fp25519Ext2::ONE - v[t]);
                }
                assert_eq!(full, prod);
            }
        }
        assert_eq!((clog2(0), clog2(1), clog2(2), clog2(3), clog2(3343), clog2(4096), clog2(4097)), (0, 0, 1, 2, 12, 12, 13));
    }
}
