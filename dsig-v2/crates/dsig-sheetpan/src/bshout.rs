//! `BinExt`-native write-once read-only arena lookup (`BinExtShoutSpec`), folded directly into
//! [`crate::unified::UnifiedStepCo`]'s single whole-table inner sumcheck (zero extra `lin_rounds`!).
//!
//! Reads `N = 2^log_n` `BinExt` values from a committed `K = 2^log_k` 512-bit `BinExt` arena
//! (`log_k` even, `Base4` with `d = log_k / 2` digits and char-2 exact 1-hotness guard `(e_1 = 1, e_2 = 0)`):
//! - `arena_seg`: `2^log_k` 512-bit `BinExt` slots (`vars == 9 + log_k`).
//! - `ind_seg`: `2^log_n` 64-bit indicator words (`vars == 6 + log_n`), packing:
//!   - bits `0 .. 4*d`: Base-4 1-hot indicators `ra[dig][u]` (`u in 0..4`),
//!   - bits `4*d .. 4*d + log_k`: binary address bits `addr[0..log_k]` (so `4*d + log_k = 3 * log_k <= 64`).
//! - `val_sources`: maps query slices `q_start .. q_start + count` directly onto ALREADY-COMMITTED
//!   `BinExt` slots in other segments (`(seg, lane_start, slot_idx, slot_vars)`), so queried `BinExt`
//!   values need ZERO duplicate storage!

use crate::weight_sink::WeightSink;
use dsig_binfield::ext::pair_products_c02;
use dsig_binfield::poly::{eq_at_index, eq_eval, eq_table, fold};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::sumcheck::{prove_multivariate_with, transcript_channel, verify_rounds};
use dsig_slab::binext_mul::{SLOT_BIT_VARS, SLOT_WORD_STRIDE, tilde_beta_frob};
use dsig_binfield::wire::{Reader, Writer};
use dsig_slab::{Layout, SegId};

use crate::structured::{
    eq_shifted_range, quad_next_claim, read_quad_rounds,
    verify_quad_inner, write_quad_rounds,
};

pub const LABEL_BS_READ: &[u8] = b"dsig-recursion/bshout/read";
pub const LABEL_BS_K: &[u8] = b"dsig-recursion/bshout/k";
pub const LABEL_BS_K_FIN: &[u8] = b"dsig-recursion/bshout/k-fin";
pub const LABEL_BS_PROD: &[u8] = b"dsig-recursion/bshout/prod";
pub const LABEL_BS_PROD_FIN: &[u8] = b"dsig-recursion/bshout/prod-fin";
pub const LABEL_BS_OH: &[u8] = b"dsig-recursion/bshout/oh";
pub const LABEL_BS_OH_FIN: &[u8] = b"dsig-recursion/bshout/oh-fin";

/// Maps query indices `q_start .. q_start + count` to `(seg, lane_start + t, slot_idx)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BinExtShoutValRange {
    pub q_start: usize,
    pub count: usize,
    pub seg: SegId,
    pub lane_vars: usize,
    pub slot_vars: usize,
    pub lane_start: usize,
    pub slot_idx: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinExtShoutSpec {
    pub arena_seg: SegId,
    pub log_k: usize,
    pub ind_seg: SegId,
    pub log_n: usize,
    pub val_sources: Vec<BinExtShoutValRange>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinExtShoutProof {
    pub read: BinExt,
    pub k_rounds: Vec<[BinExt; 2]>,
    pub t_val: BinExt,
    pub e_val: BinExt,
    pub prod_rounds: Vec<Vec<BinExt>>,
    pub prod_finals: Vec<BinExt>,
    pub oh_rounds: Vec<Vec<BinExt>>,
    pub oh_finals: [BinExt; 6],
}

impl BinExtShoutProof {
    pub fn byte_len(&self) -> usize {
        let p_e: usize = self.prod_rounds.iter().map(Vec::len).sum();
        let o_e: usize = self.oh_rounds.iter().map(Vec::len).sum();
        BIN_EXT_BYTES * (1 + 2 * self.k_rounds.len() + 2 + p_e + self.prod_finals.len() + o_e + 6)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.ext(self.read);
        write_quad_rounds(&mut w, &self.k_rounds);
        w.exts(&[self.t_val, self.e_val]);
        w.rounds(&self.prod_rounds);
        w.count(self.prod_finals.len());
        w.exts(&self.prod_finals);
        w.rounds(&self.oh_rounds);
        w.exts(&self.oh_finals);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let read = r.ext()?;
        let k_rounds = read_quad_rounds(&mut r)?;
        let (t_val, e_val) = (r.ext()?, r.ext()?);
        let prod_rounds = r.rounds()?;
        let d = r.count()?;
        if d > 16 {
            return None;
        }
        let prod_finals = r.exts(d)?;
        let oh_rounds = r.rounds()?;
        let oh_finals: [BinExt; 6] = r.exts(6)?.try_into().ok()?;
        r.finish()?;
        Some(Self { read, k_rounds, t_val, e_val, prod_rounds, prod_finals, oh_rounds, oh_finals })
    }
}

/// Challenges & verified claims produced by `BinExtShoutSpec::prove` / `verify`, folded into
/// `UnifiedStepCo`'s single whole-table inner sumcheck.
#[derive(Clone, Debug)]
pub struct BinExtShoutObligation {
    pub tau_i: Vec<BinExt>,
    pub r_k: Vec<BinExt>,
    pub r_i: Vec<BinExt>,
    pub z_m: Vec<BinExt>,
    pub z_i: Vec<BinExt>,
    pub gamma_ind: BinExt,
    pub read: BinExt,
    pub t_val: BinExt,
    pub ind_target: BinExt,
}

#[inline]
fn one_hot_poly(v: &[BinExt; 6], beta: BinExt) -> BinExt {
    let [r0, r1, r2, r3, a0, a1] = *v;
    let e1 = r0 ^ r1 ^ r2 ^ r3 ^ BinExt::ONE;
    let e2 = (r0 * (r1 ^ r2 ^ r3)) ^ (r1 * (r2 ^ r3)) ^ (r2 * r3);
    e1 ^ (beta * (e2 ^ (beta * ((a0 ^ r1 ^ r3) ^ (beta * (a1 ^ r2 ^ r3))))))
}

impl BinExtShoutSpec {
    pub fn digits(&self) -> usize {
        self.log_k / 2
    }

    pub fn digit_vars(&self) -> usize {
        self.digits().next_power_of_two().trailing_zeros().max(1) as usize
    }

    #[inline]
    pub fn ind_bit(m: usize, u: usize) -> usize {
        4 * m + u
    }

    #[inline]
    pub fn addr_bit(&self, b: usize) -> usize {
        4 * self.digits() + b
    }

    #[inline]
    pub fn oh_bit(&self, c: usize, m: usize) -> usize {
        if c < 4 { Self::ind_bit(m, c) } else { self.addr_bit(2 * m + (c - 4)) }
    }

    /// Encode an address `addr < 2^log_k` into the 64-bit indicator + address word stored in `ind_seg`.
    pub fn encode_ind_word(&self, addr: usize) -> u64 {
        assert!(addr < (1usize << self.log_k));
        let mut w = 0u64;
        for m in 0..self.digits() {
            let nib = (addr >> (2 * m)) & 3;
            w |= 1u64 << Self::ind_bit(m, nib);
        }
        w |= (addr as u64) << (4 * self.digits());
        w
    }

    pub fn validate(&self, layout: &Layout) -> bool {
        let d = self.digits();
        if self.log_k < 2
            || !self.log_k.is_multiple_of(2)
            || 4 * d + self.log_k > 64
            || self.log_n == 0
        {
            return false;
        }
        if layout.segments().get(self.arena_seg.0).is_none_or(|s| s.vars != SLOT_BIT_VARS + self.log_k) {
            return false;
        }
        if layout.segments().get(self.ind_seg.0).is_none_or(|s| s.vars != 6 + self.log_n) {
            return false;
        }
        let n = 1usize << self.log_n;
        for vr in &self.val_sources {
            if vr.q_start.checked_add(vr.count).is_none_or(|e| e > n)
                || layout
                    .segments()
                    .get(vr.seg.0)
                    .is_none_or(|s| s.vars != SLOT_BIT_VARS + vr.slot_vars + vr.lane_vars)
                || vr.slot_idx >= (1usize << vr.slot_vars)
                || vr.lane_start.checked_add(vr.count).is_none_or(|e| e > (1usize << vr.lane_vars))
            {
                return false;
            }
        }
        true
    }

    pub fn append_digest_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(b"dsig-recursion/bshout-spec/v1");
        for x in [self.arena_seg.0, self.log_k, self.ind_seg.0, self.log_n, self.val_sources.len()] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        for vr in &self.val_sources {
            for x in [vr.q_start, vr.count, vr.seg.0, vr.lane_vars, vr.slot_vars, vr.lane_start, vr.slot_idx] {
                out.extend_from_slice(&(x as u64).to_le_bytes());
            }
        }
    }

    /// Read the `N = 2^log_n` queried `BinExt` values from `table` (uncovered queries are `0`).
    fn gather_vals(&self, layout: &Layout, words: &[u64]) -> Vec<BinExt> {
        let mut vals = vec![BinExt::ZERO; 1usize << self.log_n];
        for vr in &self.val_sources {
            let sw = &words[layout.word_range(vr.seg)];
            for t in 0..vr.count {
                let base = (((vr.lane_start + t) << vr.slot_vars) | vr.slot_idx) * SLOT_WORD_STRIDE;
                vals[vr.q_start + t] = BinExt(core::array::from_fn(|k| GF2_64(sw[base + k])));
            }
        }
        vals
    }

    /// Check witness consistency on `table`.
    pub fn check_witness(&self, layout: &Layout, words: &[u64]) -> Result<(), usize> {
        let arena_w = &words[layout.word_range(self.arena_seg)];
        let ind_w = &words[layout.word_range(self.ind_seg)];
        let vals = self.gather_vals(layout, words);
        let k_mask = (1usize << self.log_k) - 1;
        let shift = 4 * self.digits();
        for (i, &val) in vals.iter().enumerate() {
            let iw = ind_w[i];
            let addr = ((iw >> shift) as usize) & k_mask;
            if iw != self.encode_ind_word(addr) {
                return Err(i);
            }
            let base = addr * SLOT_WORD_STRIDE;
            let want = BinExt(core::array::from_fn(|k| GF2_64(arena_w[base + k])));
            if val != want {
                return Err(i);
            }
        }
        Ok(())
    }

    /// Run prover rounds and return `(proof, obligation)` for folding into `UnifiedStepCo`.
    pub fn prove(
        &self,
        layout: &Layout,
        words: &[u64],
        t: &mut BinTranscript,
    ) -> (BinExtShoutProof, BinExtShoutObligation) {
        let n = 1usize << self.log_n;
        let k_size = 1usize << self.log_k;
        let d = self.digits();
        let dv = self.digit_vars();

        let tau_i = t.challenge_exts(self.log_n);
        let et_i = eq_table(&tau_i);
        let vals = self.gather_vals(layout, words);
        let read = (0..n).fold(BinExt::ZERO, |acc, i| acc ^ (et_i[i] * vals[i]));
        t.absorb_ext(LABEL_BS_READ, &[read]);

        let arena_w = &words[layout.word_range(self.arena_seg)];
        let mut t_tbl: Vec<BinExt> = (0..k_size)
            .map(|k| {
                let base = k * SLOT_WORD_STRIDE;
                BinExt(core::array::from_fn(|l| GF2_64(arena_w[base + l])))
            })
            .collect();

        let ind_w = &words[layout.word_range(self.ind_seg)];
        let mut e_tbl = vec![BinExt::ZERO; k_size];
        for i in 0..n {
            let iw = ind_w[i];
            let mut addrs = vec![0usize];
            for m in 0..d {
                let mut active = Vec::new();
                for u in 0..4 {
                    if ((iw >> Self::ind_bit(m, u)) & 1) == 1 {
                        active.push(u);
                    }
                }
                let mut next = Vec::with_capacity(addrs.len() * active.len());
                for &a in &addrs {
                    for &u in &active {
                        next.push(a | (u << (2 * m)));
                    }
                }
                addrs = next;
                if addrs.is_empty() {
                    break;
                }
            }
            for a in addrs {
                e_tbl[a] ^= et_i[i];
            }
        }

        // Degree-2 `k`-sumcheck (`[c0, c2]` per round).
        let mut k_rounds = Vec::with_capacity(self.log_k);
        let mut r_k = Vec::with_capacity(self.log_k);
        let mut _claim = read;
        for _ in 0..self.log_k {
            let msg = pair_products_c02(&t_tbl, &e_tbl);
            t.absorb_ext(LABEL_BS_K, &msg);
            let r = t.challenge_ext();
            _claim = quad_next_claim(_claim, msg, r);
            k_rounds.push(msg);
            r_k.push(r);
            t_tbl = fold(&t_tbl, r);
            e_tbl = fold(&e_tbl, r);
        }
        let (t_val, e_val) = (t_tbl[0], e_tbl[0]);
        t.absorb_ext(LABEL_BS_K_FIN, &[t_val, e_val]);

        // Degree-(d+1) product sumcheck on `E~(r_k)`.
        let mut prod_tables = Vec::with_capacity(d + 1);
        prod_tables.push(et_i);
        for m in 0..d {
            let eq_m = eq_table(&r_k[2 * m..2 * m + 2]);
            let col: Vec<BinExt> = (0..n)
                .map(|i| {
                    let iw = ind_w[i];
                    let mut acc = BinExt::ZERO;
                    for u in 0..4 {
                        if ((iw >> Self::ind_bit(m, u)) & 1) == 1 {
                            acc ^= eq_m[u];
                        }
                    }
                    acc
                })
                .collect();
            prod_tables.push(col);
        }
        let mut prod_rounds = Vec::with_capacity(self.log_n);
        let (r_i, p_fin) = prove_multivariate_with(
            prod_tables,
            d + 1,
            |v: &[BinExt]| v.iter().copied().fold(BinExt::ONE, |acc, x| acc * x),
            transcript_channel(t, LABEL_BS_PROD, &mut prod_rounds),
        );
        let prod_finals = p_fin[1..].to_vec();
        t.absorb_ext(LABEL_BS_PROD_FIN, &prod_finals);

        // Degree-3 Base4 1-hotness & addr-binding zerocheck.
        let tau_m = t.challenge_exts(dv);
        let tau_i2 = t.challenge_exts(self.log_n);
        let beta = t.challenge_ext();
        let et_m = eq_table(&tau_m);
        let et_i2 = eq_table(&tau_i2);
        let oh_size = 1usize << (dv + self.log_n);
        let mut oh_tables = vec![vec![BinExt::ZERO; oh_size]; 7];
        for i in 0..n {
            let iw = ind_w[i];
            for m in 0..d {
                let idx = (i << dv) | m;
                oh_tables[0][idx] = et_i2[i] * et_m[m];
                for c in 0..6 {
                    oh_tables[1 + c][idx] = BinExt::from_bit(((iw >> self.oh_bit(c, m)) & 1) == 1);
                }
            }
        }
        let mut oh_rounds = Vec::with_capacity(dv + self.log_n);
        let (zp, o_fin) = prove_multivariate_with(
            oh_tables,
            3,
            move |v: &[BinExt]| {
                let arr: [BinExt; 6] = [v[1], v[2], v[3], v[4], v[5], v[6]];
                v[0] * one_hot_poly(&arr, beta)
            },
            transcript_channel(t, LABEL_BS_OH, &mut oh_rounds),
        );
        let oh_finals: [BinExt; 6] = core::array::from_fn(|c| o_fin[1 + c]);
        t.absorb_ext(LABEL_BS_OH_FIN, &oh_finals);

        let gamma_ind = t.challenge_ext();
        let mut ind_target = BinExt::ZERO;
        let mut gp = BinExt::ONE;
        for &pf in &prod_finals {
            ind_target ^= gp * pf;
            gp *= gamma_ind;
        }
        for &of in &oh_finals {
            ind_target ^= gp * of;
            gp *= gamma_ind;
        }

        let ob = BinExtShoutObligation {
            tau_i,
            r_k,
            r_i,
            z_m: zp[..dv].to_vec(),
            z_i: zp[dv..].to_vec(),
            gamma_ind,
            read,
            t_val,
            ind_target,
        };
        let proof = BinExtShoutProof { read, k_rounds, t_val, e_val, prod_rounds, prod_finals, oh_rounds, oh_finals };
        (proof, ob)
    }

    /// Verify all sumcheck rounds and return `BinExtShoutObligation` to fold into `UnifiedStepCo`.
    pub fn verify(
        &self,
        proof: &BinExtShoutProof,
        t: &mut BinTranscript,
    ) -> Option<BinExtShoutObligation> {
        let d = self.digits();
        let dv = self.digit_vars();
        if proof.prod_finals.len() != d {
            return None;
        }
        let tau_i = t.challenge_exts(self.log_n);
        t.absorb_ext(LABEL_BS_READ, &[proof.read]);

        let (r_k, f_k) = verify_quad_inner(proof.read, &proof.k_rounds, self.log_k, LABEL_BS_K, t)?;
        if f_k != proof.t_val * proof.e_val {
            return None;
        }
        t.absorb_ext(LABEL_BS_K_FIN, &[proof.t_val, proof.e_val]);

        let (r_i, f_prod) = verify_rounds(t, LABEL_BS_PROD, proof.e_val, &proof.prod_rounds, self.log_n, d + 1)?;
        let prod_all = proof.prod_finals.iter().copied().fold(BinExt::ONE, |acc, x| acc * x);
        if f_prod != eq_eval(&tau_i, &r_i) * prod_all {
            return None;
        }
        t.absorb_ext(LABEL_BS_PROD_FIN, &proof.prod_finals);

        let tau_m = t.challenge_exts(dv);
        let tau_i2 = t.challenge_exts(self.log_n);
        let beta = t.challenge_ext();
        let (zp, f_oh) = verify_rounds(t, LABEL_BS_OH, BinExt::ZERO, &proof.oh_rounds, dv + self.log_n, 3)?;
        let (z_m, z_i) = (&zp[..dv], &zp[dv..]);
        let (et_m, ez_m) = (eq_table(&tau_m), eq_table(z_m));
        let m_dot = (0..d).fold(BinExt::ZERO, |acc, m| acc ^ (et_m[m] * ez_m[m]));
        if f_oh != (m_dot * eq_eval(&tau_i2, z_i)) * one_hot_poly(&proof.oh_finals, beta) {
            return None;
        }
        t.absorb_ext(LABEL_BS_OH_FIN, &proof.oh_finals);

        let gamma_ind = t.challenge_ext();
        let mut ind_target = BinExt::ZERO;
        let mut gp = BinExt::ONE;
        for &pf in &proof.prod_finals {
            ind_target ^= gp * pf;
            gp *= gamma_ind;
        }
        for &of in &proof.oh_finals {
            ind_target ^= gp * of;
            gp *= gamma_ind;
        }

        Some(BinExtShoutObligation {
            tau_i,
            r_k,
            r_i,
            z_m: z_m.to_vec(),
            z_i: z_i.to_vec(),
            gamma_ind,
            read: proof.read,
            t_val: proof.t_val,
            ind_target,
        })
    }

    /// Accumulate the 3 linear obligations (`sc_arena`, `sc_val`, `sc_ind`) into `w_table`.
    pub fn accumulate_weights(
        &self,
        layout: &Layout,
        ob: &BinExtShoutObligation,
        sc_arena: BinExt,
        sc_val: BinExt,
        sc_ind: BinExt,
        w_table: &mut (impl WeightSink + ?Sized),
    ) {
        w_table.add_extension_product(1, |add| {
            // 1. Arena: `sum_k eq(r_k, k) * beta(b)` in `arena_seg`.
            let eq_rk = eq_table(&ob.r_k);
            let a_off = layout.segment(self.arena_seg).offset;
            for (k, &ek) in eq_rk.iter().enumerate() {
                let c = sc_arena * ek;
                if c != BinExt::ZERO {
                    let off = a_off + (k << SLOT_BIT_VARS);
                    add(off >> 6, c);
                }
            }

            // 2. Val sources: `sum_i eq(tau_i, i) * val[i]`.
            let eq_ti = eq_table(&ob.tau_i);
            for vr in &self.val_sources {
                let v_off = layout.segment(vr.seg).offset;
                for t in 0..vr.count {
                    let c = sc_val * eq_ti[vr.q_start + t];
                    if c != BinExt::ZERO {
                        let slot_global = ((vr.lane_start + t) << vr.slot_vars) | vr.slot_idx;
                        let off = v_off + (slot_global << SLOT_BIT_VARS);
                        add(off >> 6, c);
                    }
                }
            }
        });

        // 3. Indicator segment (`ind_seg`, 1 `u64` word per query `i in 0..2^log_n`).
        let d = self.digits();
        let n = 1usize << self.log_n;
        let i_off = layout.segment(self.ind_seg).offset;
        let eq_ri = eq_table(&ob.r_i);
        let eq_zi = eq_table(&ob.z_i);
        let eq_zm = eq_table(&ob.z_m);

        // Bit `bit_col` of query word `i` weighs `c * eq_ri[i]` (then `c * eq_zi[i]`): the columns
        // sharing a row weight are one word grid, a bit weight per column.
        assert_eq!(i_off % 64, 0, "the indicator segment starts at a word");
        let mut gp = sc_ind;
        let mut ri_bits = [BinExt::ZERO; 64];
        for m in 0..d {
            let eq_m = eq_table(&ob.r_k[2 * m..2 * m + 2]);
            for u in 0..4 {
                ri_bits[Self::ind_bit(m, u)] ^= gp * eq_m[u];
            }
            gp *= ob.gamma_ind;
        }
        let mut zi_bits = [BinExt::ZERO; 64];
        for c_idx in 0..6 {
            for m in 0..d {
                zi_bits[self.oh_bit(c_idx, m)] ^= gp * eq_zm[m];
            }
            gp *= ob.gamma_ind;
        }
        w_table.add_word_grid(&ri_bits, i_off >> 6, 1, &eq_ri[..n], &[(0, BinExt::ONE)]);
        w_table.add_word_grid(&zi_bits, i_off >> 6, 1, &eq_zi[..n], &[(0, BinExt::ONE)]);
    }

    /// Analytical evaluation of the 3 linear obligations at whole-table point `rho`.
    pub fn eval_weight(
        &self,
        layout: &Layout,
        ob: &BinExtShoutObligation,
        sc_arena: BinExt,
        sc_val: BinExt,
        sc_ind: BinExt,
        rho: &[BinExt],
    ) -> BinExt {
        let beta0 = tilde_beta_frob(0, &rho[..SLOT_BIT_VARS]);

        // 1. Arena weight.
        let a_seg = layout.segment(self.arena_seg);
        let a_sel = eq_at_index(&rho[a_seg.vars..], a_seg.offset >> a_seg.vars);
        let w_arena = sc_arena * a_sel * beta0 * eq_eval(&ob.r_k, &rho[SLOT_BIT_VARS..SLOT_BIT_VARS + self.log_k]);

        // 2. Val sources weight.
        let mut w_val = BinExt::ZERO;
        for vr in &self.val_sources {
            if vr.count == 0 {
                continue;
            }
            let s = layout.segment(vr.seg);
            let sel = eq_at_index(&rho[s.vars..], s.offset >> s.vars);
            let rho_slot = &rho[SLOT_BIT_VARS..SLOT_BIT_VARS + vr.slot_vars];
            let rho_lane = &rho[SLOT_BIT_VARS + vr.slot_vars..SLOT_BIT_VARS + vr.slot_vars + vr.lane_vars];
            let eq_s = eq_at_index(rho_slot, vr.slot_idx);
            let l_len = ob.tau_i.len();
            let r_len = rho_lane.len();
            let lw = if l_len == r_len {
                eq_shifted_range(&ob.tau_i, rho_lane, vr.q_start, vr.lane_start, vr.count)
            } else if l_len < r_len {
                let mut ext = ob.tau_i.clone();
                ext.resize(r_len, BinExt::ZERO);
                eq_shifted_range(&ext, rho_lane, vr.q_start, vr.lane_start, vr.count)
            } else {
                let mut ext = rho_lane.to_vec();
                ext.resize(l_len, BinExt::ZERO);
                eq_shifted_range(&ob.tau_i, &ext, vr.q_start, vr.lane_start, vr.count)
            };
            w_val ^= sc_val * sel * beta0 * eq_s * lw;
        }

        // 3. Indicator weight.
        let i_seg = layout.segment(self.ind_seg);
        let i_sel = eq_at_index(&rho[i_seg.vars..], i_seg.offset >> i_seg.vars);
        let eq_col = eq_table(&rho[..6]);
        let rho_row = &rho[6..6 + self.log_n];
        let d = self.digits();
        let eq_zm = eq_table(&ob.z_m);

        let mut gp = sc_ind;
        let mut prod_cols = BinExt::ZERO;
        for m in 0..d {
            let eq_m = eq_table(&ob.r_k[2 * m..2 * m + 2]);
            let mut col = BinExt::ZERO;
            for u in 0..4 {
                col ^= eq_m[u] * eq_col[Self::ind_bit(m, u)];
            }
            prod_cols ^= gp * col;
            gp *= ob.gamma_ind;
        }
        let mut oh_cols = BinExt::ZERO;
        for c_idx in 0..6 {
            let mut col = BinExt::ZERO;
            for m in 0..d {
                col ^= eq_zm[m] * eq_col[self.oh_bit(c_idx, m)];
            }
            oh_cols ^= gp * col;
            gp *= ob.gamma_ind;
        }
        let w_ind = i_sel * ((eq_eval(&ob.r_i, rho_row) * prod_cols) ^ (eq_eval(&ob.z_i, rho_row) * oh_cols));

        w_arena ^ w_val ^ w_ind
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::structured::{CrossSegMask, RowBinExtRegion, StructWordLin, StructWordRegion};
    use crate::unified::{UnifiedStepCo, UnifiedStepSpec};
    use dsig_binfield::BinTarget;
    use dsig_field::rng::{SplitMix64, XofRng};
    use dsig_slab::{Layout, SlabProver, SlabVerifier};

    #[test]
    fn bshout_and_cross_seg_mask_work_inside_unified_step_co() {
        let mut rng = SplitMix64::new(0x7070);
        let mut ext = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));

        // arena: 16 BinExt slots (log_k=4 -> vars=13), ind: 16 queries (log_n=4 -> vars=10),
        // vals: 16 lanes x 2 slots (vars=14), w_a: 16 lanes x 4 words (vars=12), w_b: 16 lanes x 2 words (vars=11).
        let layout = Layout::new(&[("arena", 13), ("ind", 10), ("vals", 14), ("wa", 12), ("wb", 11)]).unwrap();
        let arena_seg = layout.id("arena").unwrap();
        let ind_seg = layout.id("ind").unwrap();
        let vals_seg = layout.id("vals").unwrap();
        let wa_seg = layout.id("wa").unwrap();
        let wb_seg = layout.id("wb").unwrap();

        let bshout = BinExtShoutSpec {
            arena_seg,
            log_k: 4,
            ind_seg,
            log_n: 4,
            val_sources: vec![BinExtShoutValRange {
                q_start: 0,
                count: 16,
                seg: vals_seg,
                lane_vars: 4,
                slot_vars: 1,
                lane_start: 0,
                slot_idx: 1,
            }],
        };

        let mut words = vec![0u64; layout.words()];
        let arena_vals: Vec<BinExt> = (0..16).map(|_| ext()).collect();
        for (k, &v) in arena_vals.iter().enumerate() {
            RowBinExtRegion::write_slot(&mut words[layout.word_range(arena_seg)], 0, k, 0, v);
        }
        for i in 0..16 {
            let addr = (i * 5 + 3) % 16;
            words[layout.word_range(ind_seg).start + i] = bshout.encode_ind_word(addr);
            RowBinExtRegion::write_slot(&mut words[layout.word_range(vals_seg)], 1, i, 1, arena_vals[addr]);
        }

        // Cross-segment mask in `wa` reading mask word 1 from `wb`!
        let mut wa_reg = StructWordRegion::new(wa_seg, 4, 2);
        wa_reg.push_cross_and(
            2,
            8,
            StructWordLin::same(0),
            CrossSegMask { seg: wb_seg, lane_vars: 4, word_vars: 1, word_idx: 1, lane_base: 4, op: dsig_slab::word_ops::ShiftOp::Id },
            0,
            StructWordLin::same(1),
        );
        for t in 0..8 {
            let a = rng.next_u64();
            let mask = if t % 2 == 0 { 0u64 } else { u64::MAX };
            words[layout.word_range(wa_seg).start + (2 + t) * 4] = a;
            words[layout.word_range(wa_seg).start + (2 + t) * 4 + 1] = a & mask;
            words[layout.word_range(wb_seg).start + (4 + t) * 2 + 1] = mask;
        }

        let spec = UnifiedStepSpec {
            word_regions: vec![wa_reg],
            binext_regions: vec![],
            link_ranges: vec![],
            link_triples: vec![],
            dynamic_positions: vec![],
            min_link_dims: [0; 3],
            bshout: Some(bshout),
            ring_frob: None,
            fft_gkr: None,
            transcript: None,
            squeeze: None,
        };
        assert!(spec.check_witness(&dsig_slab::Bits { layout: &layout, words: &words }, &[]).is_ok());

        let run = |tbl: Vec<u64>| -> Result<(), ()> {
            let mut xrng = XofRng::from_seed([11; 32]);
            let mut tp = BinTranscript::new(b"bs-test");
            let mut sp = SlabProver::commit(layout.clone(), tbl, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"b", &mut tp).unwrap();
            let uni = UnifiedStepCo { spec: &spec, vk_digest: [0x22; 50], dynamic_values: &[], prior_claims: &[], bound: false };
            let proof = sp.run(&uni, &mut xrng, &mut tp).unwrap();
            let op = sp.open(&mut tp).unwrap();
            let mut tv = BinTranscript::new(b"bs-test");
            let mut sv = SlabVerifier::new(layout.clone(), &op.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"b", &mut tv).unwrap();
            sv.run(&uni, &proof, &mut tv).map_err(|_| ())?;
            sv.finish(&op, &mut tv).map_err(|_| ())
        };

        assert!(run(words.clone()).is_ok());
        // Tamper looked-up BinExt value -> rejected!
        let mut bad_val = words.clone();
        bad_val[layout.word_range(vals_seg).start + 16 * 3 + 8] ^= 1;
        assert!(run(bad_val).is_err());
        // Tamper cross-seg mask in `wb` -> rejected!
        let mut bad_mask = words;
        bad_mask[layout.word_range(wb_seg).start + 5 * 2 + 1] ^= 1;
        assert!(run(bad_mask).is_err());
    }
}
