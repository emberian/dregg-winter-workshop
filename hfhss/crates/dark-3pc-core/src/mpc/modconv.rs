//! Checked authenticated share conversion between two-plane `Zm` (`Aw<ZmExt2>`, `M = p61 * m61` with
//! `Ext2(p61) x Ext2(m61)` MACs) and additive / co-held shares modulo an arbitrary modulus `2 <= q < 2^56`
//! (such as `M31 = 2^31 - 1` or `Q5`).
//!
//! ## Security model
//! Active malicious security with abort under at most one corrupt custodian (`<= 2^-121` soundness,
//! `<= 2^-60` statistical privacy on wrap-free `Zm -> Z_q` export, perfect IT privacy on `Z_q -> Zm` import):
//! - **Export ([`Party::convert_to_mod_checked`], [`Party::convert_to_coheld_mod_checked`])**:
//!   1. Masks `[X]` with three pair-seeded centered integers `r_ij in [-2^118, 2^118)` (wrap-free for
//!      `|X| < 2^58`) and opens `[Z] = [X] + [R]` to evaluators `(a, b)` using padded `Ext2` MAC handovers
//!      ([`Party::open2_ext2`]).
//!   2. Decomposes `Z` and each `r_ij` over `Z` into pair-known Euclidean quotients `Q_S` and canonical
//!      residues `S = s_ab + s_da + s_db in [0, 3q - 3]` satisfying `X = q * Q_S + S` identically over `Z`.
//!   3. Proves `X - q * Q_S - S = 0` in `ZmExt2` with a commit-reveal 2-probe linear Freivalds check
//!      ([`Party::coin_commit`] / [`Party::coin_reveal`] + [`Party::zero_test_r`]).
//!   4. Re-randomizes `S` into uniform 3-party shares `y_p in [0, q)`, co-holds `(y_p, y_{p-1})` across
//!      adjacent pairs (rejecting any `>= q`), authenticates `[Y_sum] = sum [y_p]`, and verifies
//!      `Y_sum - S in {-2q, -q, 0, q, 2q}` via [`Party::poly_check2_ext2`], then flushes all MAC streams
//!      before returning `y`.
//! - **Import ([`Party::import_from_mod_checked`], [`Party::import_from_coheld_mod_checked`])**:
//!   1. Shifts by `half = q / 2` if `signed`, co-holds `u_p in [0, q)` (rejecting `>= q`), and authenticates
//!      `[U] = [u_0] + [u_1] + [u_2]` in `ZmExt2`.
//!   2. Dealer `d` deals bit-decomposed uniform mask `r in [0, q)` to evaluators `(a, b)` together with
//!      `r_b = (r - r_a) mod q`. Active checks (all independent of `X`):
//!      - `b_j in {0, 1}` in both planes ([`Party::poly_check2_ext2`]),
//!      - cross-plane integer equality `r_p = r_q` ([`Party::range_check_rns_ext2`], which uniquely pins every
//!        bit across both planes),
//!      - exact bound `r < q` via a `ceil(log2 B)`-round binary prefix comparison tree under fixed dealer `d`
//!        and [`Party::zero_test_r`] on `[r < q] - 1`.
//!   3. Evaluators `(a, b)` open ONLY `z = (U + r) mod q` in 1 private round (never exposing `floor(U / q)` or
//!      sending anything to `d`).
//!   4. Checks `U + r - z in {0, q, 2q, 3q}` via [`Party::poly_check2_ext2`] (catching any `+1` lie in `z_a`,
//!      `z_b`, `r_b`, or `[U]`).
//!   5. Computes exact wrap bit `[lt] = [z < r]` in `ceil(log2 B)` rounds under fixed dealer `d` (`d` stays
//!      strictly zero and learns nothing about `z`), outputs `[X'] = z - [r] + q * [lt]` (minus `half` if
//!      `signed`), and flushes all MAC streams before returning.

use super::ring::{Aw, ZmExt2};
use super::rnsgates::{check_layout, qrand, qsub, Au2Ext};
use super::*;
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_sub, P61};
use dark_nonlin::rns_trunc::{crt_centered, m61_add, m61_from_i128, m61_mul, m61_sub, p61_inv_mod_m61, M61};

/// Maximum supported modulus bound (`3 * q < 2^58`, well inside `i64` and `P61`, `M61`).
pub const MAX_MODCONV_Q: u64 = 1u64 << 56;

/// Elementwise negation of an `Au2Ext` wire (`0 - x`).
fn neg_au2_ext(x: &Au2Ext) -> Au2Ext {
    let n = x.len();
    Au2Ext {
        p: Au { v: vsub(&vec![0; n], &x.p.v), m: vsub(&vec![0; n], &x.p.m) },
        q: Au { v: qsub(&vec![0; n], &x.q.v), m: qsub(&vec![0; n], &x.q.m) },
        p_m1: vsub(&vec![0; n], &x.p_m1),
        q_m1: qsub(&vec![0; n], &x.q_m1),
    }
}

/// Elementwise subtraction `a - b` of `Au2Ext` wires.
fn sub_au2_ext(a: &Au2Ext, b: &Au2Ext) -> Au2Ext {
    Au2Ext {
        p: Au { v: vsub(&a.p.v, &b.p.v), m: vsub(&a.p.m, &b.p.m) },
        q: Au { v: qsub(&a.q.v, &b.q.v), m: qsub(&a.q.m, &b.q.m) },
        p_m1: vsub(&a.p_m1, &b.p_m1),
        q_m1: qsub(&a.q_m1, &b.q_m1),
    }
}

/// Scalar multiplication `s * x` on an `Au2Ext` wire for an integer `s`.
fn scale_au2_ext(x: &Au2Ext, s: i128) -> Au2Ext {
    let (sp, sq) = (fp_from_i128(s), m61_from_i128(s));
    Au2Ext {
        p: Au {
            v: x.p.v.iter().map(|&v| fp61_mul(sp, v)).collect(),
            m: x.p.m.iter().map(|&m| fp61_mul(sp, m)).collect(),
        },
        q: Au {
            v: x.q.v.iter().map(|&v| m61_mul(sq, v)).collect(),
            m: x.q.m.iter().map(|&m| m61_mul(sq, m)).collect(),
        },
        p_m1: x.p_m1.iter().map(|&m| fp61_mul(sp, m)).collect(),
        q_m1: x.q_m1.iter().map(|&m| m61_mul(sq, m)).collect(),
    }
}

/// Append `o` onto `dst` in place.
fn extend_au2_ext(dst: &mut Au2Ext, o: &Au2Ext) {
    dst.p.v.extend_from_slice(&o.p.v);
    dst.p.m.extend_from_slice(&o.p.m);
    dst.q.v.extend_from_slice(&o.q.v);
    dst.q.m.extend_from_slice(&o.q.m);
    dst.p_m1.extend_from_slice(&o.p_m1);
    dst.q_m1.extend_from_slice(&o.q_m1);
}

/// Slice `[start..end]` of an `Au2Ext` wire.
fn slice_au2_ext(x: &Au2Ext, start: usize, end: usize) -> Au2Ext {
    Au2Ext {
        p: Au { v: x.p.v[start..end].to_vec(), m: x.p.m[start..end].to_vec() },
        q: Au { v: x.q.v[start..end].to_vec(), m: x.q.m[start..end].to_vec() },
        p_m1: x.p_m1[start..end].to_vec(),
        q_m1: x.q_m1[start..end].to_vec(),
    }
}

/// Validate canonical length and `< q` range for a received `Z_q` word vector.
fn dec_mod_q(bytes: &[u8], expected_len: usize, q: u64) -> Vec<u64> {
    let words = wire_value(dec_words(bytes));
    if words.len() != expected_len {
        wire_value::<()>(Err(WireError::InvalidLength));
    }
    if words.iter().any(|&w| w >= q) {
        wire_value::<()>(Err(WireError::UnreducedElement));
    }
    words
}

impl Party {
    /// Checked export from authenticated two-plane `Zm` (`Aw<ZmExt2>`) to uniformly re-randomized additive
    /// shares modulo `q` (`2 <= q < 2^56`), for inputs with `|X| < 2^val_bits` (`val_bits <= 58`).
    ///
    /// Flushes all MAC and consistency checks before returning the shares.
    pub fn convert_to_mod_checked(&mut self, x: &Aw<ZmExt2>, q: u64, val_bits: u32) -> Vec<u64> {
        self.convert_to_coheld_mod_checked(x, q, val_bits).0
    }

    /// Checked export from authenticated two-plane `Zm` (`Aw<ZmExt2>`) to co-held additive shares modulo `q`:
    /// custodian `p` receives `(mine = y_p, held = y_{(p+2)%3})` with `y_0 + y_1 + y_2 = X (mod q)` and every
    /// entry strictly in `[0, q)`.
    ///
    /// Pairing with [`Party::import_from_coheld_mod_checked`] after local linear maps mod `q` binds every
    /// custodian to its exported shares across the external boundary.
    pub fn convert_to_coheld_mod_checked(&mut self, x: &Aw<ZmExt2>, q: u64, val_bits: u32) -> (Vec<u64>, Vec<u64>) {
        assert!((2..MAX_MODCONV_Q).contains(&q), "convert_to_mod_checked: modulus q={q} out of range [2, 2^56)");
        assert!(val_bits <= 58, "convert_to_mod_checked: val_bits={val_bits} > 58");
        let n = x.len();
        if n == 0 {
            return (Vec::new(), Vec::new());
        }
        let (c, d, a, b) = self.begin(None);
        let me = self.id;
        let qi = q as i128;
        let x_au = x.to_au2_ext();

        // Step 1: Three pair-seeded centered integer masks `r_ij in [-2^118, 2^118)` -> `|X + R| < 2^120 < M/2`.
        // Statistical distance per coordinate <= 2^(val_bits + 1 - 119) <= 2^-60.
        let pairs = [(0usize, 1usize), (1, 2), (0, 2)];
        let mut pair_r: [Vec<i128>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        let mut rsum = Au2Ext::zeros(n);
        let zeros = vec![0i128; n];
        for (idx, &(i, j)) in pairs.iter().enumerate() {
            let rs = if me == i || me == j {
                let peer = if me == i { j } else { i };
                let mut st = Stream::new(&self.pair[peer], "modconv/exp_r", c);
                let mask119 = (1u128 << 119) - 1;
                let half118 = 1i128 << 118;
                (0..n).map(|_| (st.u128() & mask119) as i128 - half118).collect()
            } else {
                vec![0i128; n]
            };
            rsum = rsum.add(&self.pair_value_ext2(i, j, &rs));
            pair_r[idx] = rs;
        }
        let pair_idx = |u: usize, v: usize| -> usize {
            let (lo, hi) = (u.min(v), u.max(v));
            match (lo, hi) {
                (0, 1) => 0,
                (1, 2) => 1,
                (0, 2) => 2,
                _ => unreachable!(),
            }
        };

        // Step 2: Open `[Z] = [X] + [R]` to evaluators `(a, b)` via padded `Ext2` MAC handover.
        let xhat = x_au.add(&rsum);
        let (zp, mzp0, mzp1, zq, mzq0, mzq1) = self.open2_ext2(d, &xhat);
        let z_int: Vec<i128> = if me == d {
            Vec::new()
        } else {
            self.record_p_ext2(d, &zp, &mzp0, &mzp1);
            self.record_q_ext2(d, &zq, &mzq0, &mzq1);
            let pinv = p61_inv_mod_m61();
            (0..n).map(|i| crt_centered(zp[i], zq[i], pinv)).collect()
        };

        // Step 3: Exact pair-known Euclidean decomposition `X = q * Q_S + S` over Z with `S = s_ab + s_da + s_db`.
        let (idx_ab, idx_da, idx_db) = (pair_idx(a, b), pair_idx(d, a), pair_idx(d, b));
        let (s_ab, qs_ab): (Vec<i128>, Vec<i128>) = if me == a || me == b {
            let mut s = Vec::with_capacity(n);
            let mut qs = Vec::with_capacity(n);
            for i in 0..n {
                let q_z = z_int[i].div_euclid(qi);
                let z_q = z_int[i].rem_euclid(qi);
                let r_ab = pair_r[idx_ab][i];
                let q_ab = r_ab.div_euclid(qi);
                let rho_ab = r_ab.rem_euclid(qi);
                let sab = (z_q - rho_ab).rem_euclid(qi);
                let cab = i128::from(z_q < rho_ab);
                s.push(sab);
                qs.push(q_z - q_ab - cab);
            }
            (s, qs)
        } else {
            (zeros.clone(), zeros.clone())
        };
        let (s_da, qs_da): (Vec<i128>, Vec<i128>) = if me == d || me == a {
            let mut s = Vec::with_capacity(n);
            let mut qs = Vec::with_capacity(n);
            for i in 0..n {
                let r_da = pair_r[idx_da][i];
                let q_da = r_da.div_euclid(qi);
                let rho_da = r_da.rem_euclid(qi);
                let sda = (-rho_da).rem_euclid(qi);
                let cda = i128::from(rho_da > 0);
                s.push(sda);
                qs.push(-q_da - cda);
            }
            (s, qs)
        } else {
            (zeros.clone(), zeros.clone())
        };
        let (s_db, mut qs_db): (Vec<i128>, Vec<i128>) = if me == d || me == b {
            let mut s = Vec::with_capacity(n);
            let mut qs = Vec::with_capacity(n);
            for i in 0..n {
                let r_db = pair_r[idx_db][i];
                let q_db = r_db.div_euclid(qi);
                let rho_db = r_db.rem_euclid(qi);
                let sdb = (-rho_db).rem_euclid(qi);
                let cdb = i128::from(rho_db > 0);
                s.push(sdb);
                qs.push(-q_db - cdb);
            }
            (s, qs)
        } else {
            (zeros.clone(), zeros.clone())
        };

        if (me == d || me == b) && self.fire("convert_export_qs_lie") {
            qs_db[0] += 1;
        }

        let s_wire = self
            .pair_value_ext2(a, b, &s_ab)
            .add(&self.pair_value_ext2(d, a, &s_da))
            .add(&self.pair_value_ext2(d, b, &s_db));
        let qs_wire = self
            .pair_value_ext2(a, b, &qs_ab)
            .add(&self.pair_value_ext2(d, a, &qs_da))
            .add(&self.pair_value_ext2(d, b, &qs_db));

        // Step 4: Commit-reveal 2-probe linear Freivalds check on `diff = X - q * Q_S - S == 0` in `ZmExt2`.
        let q_qs = scale_au2_ext(&qs_wire, qi);
        let diff = sub_au2_ext(&sub_au2_ext(&x_au, &q_qs), &s_wire);
        let com = self.coin_commit("modconv/exp_fv");
        let gammas = self.coin_reveal(com, 2 * n);
        let mut acc = Au2Ext::zeros(2);
        for probe in 0..2 {
            let mut vp = 0u64;
            let mut mp0 = 0u64;
            let mut mp1 = 0u64;
            let mut vq = 0u64;
            let mut mq0 = 0u64;
            let mut mq1 = 0u64;
            let off = probe * n;
            for i in 0..n {
                let g = gammas[off + i];
                // Note `P61 < M61`, so every uniform `Fp61` coin `g` is already canonical in both `Fp61` and `Fm61`.
                vp = fp61_add(vp, fp61_mul(g, diff.p.v[i]));
                mp0 = fp61_add(mp0, fp61_mul(g, diff.p.m[i]));
                mp1 = fp61_add(mp1, fp61_mul(g, diff.p_m1[i]));
                vq = m61_add(vq, m61_mul(g, diff.q.v[i]));
                mq0 = m61_add(mq0, m61_mul(g, diff.q.m[i]));
                mq1 = m61_add(mq1, m61_mul(g, diff.q_m1[i]));
            }
            acc.p.v[probe] = vp;
            acc.p.m[probe] = mp0;
            acc.p_m1[probe] = mp1;
            acc.q.v[probe] = vq;
            acc.q.m[probe] = mq0;
            acc.q_m1[probe] = mq1;
        }
        self.zero_test_r::<ZmExt2>(&Aw::<ZmExt2>::from(&acc));

        // Step 5: Re-randomize `S = s_ab + s_da + s_db` into uniform 3-party shares `y_p in [0, q)`.
        let base: &[i128] = if me == a {
            &s_ab
        } else if me == d {
            &s_da
        } else {
            &s_db
        };
        let (nx, pv) = ((me + 1) % 3, (me + 2) % 3);
        let mut st_nx = Stream::new(&self.pair[nx], "modconv/exp_rerand", c);
        let mut st_pv = Stream::new(&self.pair[pv], "modconv/exp_rerand", c);
        let mut y_me: Vec<u64> = (0..n)
            .map(|i| {
                let b_i = base[i] as u64;
                let pn = st_nx.below(q);
                let pp = st_pv.below(q);
                ((b_i as u128 + pn as u128 + q as u128 - pp as u128) % q as u128) as u64
            })
            .collect();
        if self.fire("convert_export_lie") {
            y_me[0] = (y_me[0] + 1) % q;
        }

        // Step 6: Co-hold `(y_me, y_pv)` across adjacent pairs, authenticate `Y_sum`, and verify
        // `Y_sum - S in {-2q, -q, 0, q, 2q}` via `poly_check2_ext2`.
        let rx = self.net.exchange(vec![(nx, enc_u64(&y_me))], &[pv], Traffic::Online).pop().unwrap();
        let y_pv = dec_mod_q(&rx, n, q);

        let mut y_me_auth: Vec<i128> = y_me.iter().map(|&v| v as i128).collect();
        if self.fire("convert_export_mac_lie") {
            y_me_auth[0] += 1;
        }
        let y_pv_i128: Vec<i128> = y_pv.iter().map(|&v| v as i128).collect();
        let mut y_sum = Au2Ext::zeros(n);
        for i in 0..3 {
            let j = (i + 1) % 3;
            let vals: &[i128] = if me == i {
                &y_me_auth
            } else if me == j {
                &y_pv_i128
            } else {
                &zeros
            };
            y_sum = y_sum.add(&self.pair_value_ext2(i, j, vals));
        }

        let delta = sub_au2_ext(&y_sum, &s_wire);
        let qi64 = q as i64;
        self.poly_check2_ext2(&delta, &[-2 * qi64, -qi64, 0, qi64, 2 * qi64], (d + 2) % 3, "modconv_exp_poly", true);

        // Flush all MAC checks and polynomial checks before releasing unauthenticated mod-q shares!
        self.flush();
        (y_me, y_pv)
    }

    /// Checked import of 3-party additive shares modulo `q` (`2 <= q < 2^56`) into authenticated two-plane
    /// `Zm` (`Aw<ZmExt2>`).
    ///
    /// - If `signed == false`: reconstructs `X = (sum_p xq_p) mod q` in `[0, q)`.
    /// - If `signed == true`: reconstructs centered `X` in `[-(q / 2), q - 1 - (q / 2)]` (symmetric
    ///   `[-(q - 1)/2, (q - 1)/2]` for odd `q` such as `M31` or `Q5`).
    pub fn import_from_mod_checked(&mut self, xq: &[u64], q: u64, signed: bool) -> Aw<ZmExt2> {
        assert!((2..MAX_MODCONV_Q).contains(&q), "import_from_mod_checked: modulus q={q} out of range [2, 2^56)");
        assert!(xq.iter().all(|&v| v < q), "import_from_mod_checked: caller share >= q");
        let n = xq.len();
        if n == 0 {
            return Aw::zeros(0);
        }
        let c = self.next_call();
        let me = self.id;
        let (nx, pv) = ((me + 1) % 3, (me + 2) % 3);
        let half = if signed { q / 2 } else { 0 };

        // Re-randomize and co-hold `u_p` with successor `(p + 1) % 3`.
        let mut st_nx = Stream::new(&self.pair[nx], "modconv/imp_rerand", c);
        let mut st_pv = Stream::new(&self.pair[pv], "modconv/imp_rerand", c);
        let u_me: Vec<u64> = (0..n)
            .map(|i| {
                let shifted = if me == 0 && signed {
                    ((xq[i] as u128 + half as u128) % q as u128) as u64
                } else {
                    xq[i]
                };
                let pn = st_nx.below(q);
                let pp = st_pv.below(q);
                ((shifted as u128 + pn as u128 + q as u128 - pp as u128) % q as u128) as u64
            })
            .collect();
        let rx = self.net.exchange(vec![(nx, enc_u64(&u_me))], &[pv], Traffic::Online).pop().unwrap();
        let u_pv = dec_mod_q(&rx, n, q);
        self.import_from_coheld_inner(&u_me, &u_pv, q, signed, false)
    }

    /// Checked import of co-held shares modulo `q` where custodian `p` holds `(mine = u_p, held = u_{(p+2)%3})`.
    ///
    /// Directly checks that every pair agrees on its co-held share (a single-party `+1` lie on either `mine`
    /// or `held` breaks the pair MAC and aborts before returning!).
    pub fn import_from_coheld_mod_checked(&mut self, mine: &[u64], held: &[u64], q: u64, signed: bool) -> Aw<ZmExt2> {
        assert!((2..MAX_MODCONV_Q).contains(&q), "import_from_coheld_mod_checked: modulus q={q} out of range [2, 2^56)");
        assert_eq!(mine.len(), held.len(), "import_from_coheld_mod_checked: length mismatch");
        if mine.iter().any(|&v| v >= q) || held.iter().any(|&v| v >= q) {
            wire_value::<()>(Err(WireError::UnreducedElement));
        }
        if mine.is_empty() {
            return Aw::zeros(0);
        }
        self.import_from_coheld_inner(mine, held, q, signed, signed)
    }

    /// Core checked import on co-held shares `(u_me, u_pv)` with `u_0 + u_1 + u_2 = X' (mod q)`.
    /// If `apply_shift` is true, shifts `u_0` by `+half mod q` (used when caller supplies unshifted co-held
    /// shares directly to `import_from_coheld_mod_checked`).
    fn import_from_coheld_inner(&mut self, u_me_in: &[u64], u_pv_in: &[u64], q: u64, signed: bool, apply_shift: bool) -> Aw<ZmExt2> {
        let n = u_me_in.len();
        let (c, d, a, b) = self.begin(None);
        let me = self.id;
        let half = if signed { q / 2 } else { 0 };

        // Apply optional `+half` shift consistently to co-held share `u_0` (held by custodians 0 and 1).
        let u_me: Vec<u64> = if apply_shift && me == 0 {
            u_me_in.iter().map(|&v| ((v as u128 + half as u128) % q as u128) as u64).collect()
        } else {
            u_me_in.to_vec()
        };
        let u_pv: Vec<u64> = if apply_shift && me == 1 {
            u_pv_in.iter().map(|&v| ((v as u128 + half as u128) % q as u128) as u64).collect()
        } else {
            u_pv_in.to_vec()
        };

        // Step 1: Authenticate `[U] = [u_0] + [u_1] + [u_2]` via pair-known values in `ZmExt2` (0 rounds).
        let mut u_me_auth: Vec<i128> = u_me.iter().map(|&v| v as i128).collect();
        if self.fire("import_auth_lie") {
            u_me_auth[0] += 1;
        }
        let u_pv_i128: Vec<i128> = u_pv.iter().map(|&v| v as i128).collect();
        let zeros = vec![0i128; n];
        let mut u_wire = Au2Ext::zeros(n);
        for i in 0..3 {
            let j = (i + 1) % 3;
            let vals: &[i128] = if me == i {
                &u_me_auth
            } else if me == j {
                &u_pv_i128
            } else {
                &zeros
            };
            u_wire = u_wire.add(&self.pair_value_ext2(i, j, vals));
        }

        // Step 2: Dealer `d` deals bit-decomposed uniform mask `r in [0, q)` to evaluators `(a, b)` together
        // with additive mod-q shares `(r_a, r_b)` summing to `r mod q`.
        let bits_len: usize = (64 - (q - 1).leading_zeros()) as usize;
        let m = n * bits_len;
        let (bits_wire, r_share_q): (Au2Ext, Vec<u64>) = if me == d {
            let mut own = self.os("modconv/imp_r", c);
            let mut rs: Vec<u64> = (0..n).map(|_| own.below(q)).collect();
            let bad_range = q < (1u64 << bits_len) && self.fire("import_dealer_range_lie");
            if bad_range {
                rs[0] = q;
            }
            let mut bits = Vec::with_capacity(m);
            for &rv in &rs {
                for j in 0..bits_len {
                    bits.push((rv >> j) & 1);
                }
            }
            if self.fire("import_dealer_bit_lie") {
                bits[0] = 2;
            }
            let mut sa = self.ps(a, "modconv/imp_bits_a", c);
            let bp_a = sa.fps(m);
            let bq_a = qrand(&mut sa, m);
            let m0p_a = sa.fps(m);
            let m1p_a = sa.fps(m);
            let m0q_a = qrand(&mut sa, m);
            let m1q_a = qrand(&mut sa, m);
            let r_a: Vec<u64> = (0..n).map(|_| sa.below(q)).collect();

            let bp_b: Vec<u64> = bits.iter().zip(&bp_a).map(|(&x, &y)| fp61_sub(x, y)).collect();
            let bq_b: Vec<u64> = bits.iter().zip(&bq_a).map(|(&x, &y)| m61_sub(x, y)).collect();
            let kd_p0 = fp61_add(self.dk[a], self.dk[b]);
            let kd_p1 = fp61_add(self.dk1[a], self.dk1[b]);
            let kd_q0 = m61_add(self.dk_q[a], self.dk_q[b]);
            let kd_q1 = m61_add(self.dk1_q[a], self.dk1_q[b]);
            let m0p_b: Vec<u64> = bits.iter().zip(&m0p_a).map(|(&x, &u)| fp61_sub(fp61_mul(kd_p0, x), u)).collect();
            let m1p_b: Vec<u64> = bits.iter().zip(&m1p_a).map(|(&x, &u)| fp61_sub(fp61_mul(kd_p1, x), u)).collect();
            let m0q_b: Vec<u64> = bits.iter().zip(&m0q_a).map(|(&x, &u)| m61_sub(m61_mul(kd_q0, x), u)).collect();
            let m1q_b: Vec<u64> = bits.iter().zip(&m1q_a).map(|(&x, &u)| m61_sub(m61_mul(kd_q1, x), u)).collect();
            let mut r_b: Vec<u64> = rs.iter().zip(&r_a).map(|(&rv, &ra)| (rv % q + q - ra) % q).collect();
            if self.fire("import_dealer_r_lie") {
                r_b[0] = (r_b[0] + 1) % q;
            }
            self.dealt_elements.fetch_add((2 * m) as u64, std::sync::atomic::Ordering::Relaxed);
            let mut off = Vec::with_capacity(6 * m + n);
            off.extend_from_slice(&bp_b);
            off.extend_from_slice(&bq_b);
            off.extend_from_slice(&m0p_b);
            off.extend_from_slice(&m1p_b);
            off.extend_from_slice(&m0q_b);
            off.extend_from_slice(&m1q_b);
            off.extend_from_slice(&r_b);
            self.net.exchange(vec![(b, enc_u64(&off))], &[], Traffic::Offline);
            (Au2Ext::zeros(m), Vec::new())
        } else if me == a {
            let mut sd = self.ps(d, "modconv/imp_bits_a", c);
            let bp = sd.fps(m);
            let bq = qrand(&mut sd, m);
            let m0p_base = sd.fps(m);
            let m1p_base = sd.fps(m);
            let m0q_base = qrand(&mut sd, m);
            let m1q_base = qrand(&mut sd, m);
            let r_a: Vec<u64> = (0..n).map(|_| sd.below(q)).collect();
            let (kd_p0, kd_p1, kd_q0, kd_q1) = (self.dk[d], self.dk1[d], self.dk_q[d], self.dk1_q[d]);
            let p_m = m0p_base.iter().zip(&bp).map(|(&u, &v)| fp61_add(u, fp61_mul(kd_p0, v))).collect();
            let p_m1 = m1p_base.iter().zip(&bp).map(|(&u, &v)| fp61_add(u, fp61_mul(kd_p1, v))).collect();
            let q_m = m0q_base.iter().zip(&bq).map(|(&u, &v)| m61_add(u, m61_mul(kd_q0, v))).collect();
            let q_m1 = m1q_base.iter().zip(&bq).map(|(&u, &v)| m61_add(u, m61_mul(kd_q1, v))).collect();
            (Au2Ext { p: Au { v: bp, m: p_m }, q: Au { v: bq, m: q_m }, p_m1, q_m1 }, r_a)
        } else {
            let msg = wire_value(dec_words(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap()));
            check_layout(&msg, &[(m, P61), (m, M61), (m, P61), (m, P61), (m, M61), (m, M61), (n, q)], "modconv import bits");
            let bp = msg[0..m].to_vec();
            let bq = msg[m..2 * m].to_vec();
            let m0p_base = &msg[2 * m..3 * m];
            let m1p_base = &msg[3 * m..4 * m];
            let m0q_base = &msg[4 * m..5 * m];
            let m1q_base = &msg[5 * m..6 * m];
            let r_b = msg[6 * m..6 * m + n].to_vec();
            let (kd_p0, kd_p1, kd_q0, kd_q1) = (self.dk[d], self.dk1[d], self.dk_q[d], self.dk1_q[d]);
            let p_m = m0p_base.iter().zip(&bp).map(|(&u, &v)| fp61_add(u, fp61_mul(kd_p0, v))).collect();
            let p_m1 = m1p_base.iter().zip(&bp).map(|(&u, &v)| fp61_add(u, fp61_mul(kd_p1, v))).collect();
            let q_m = m0q_base.iter().zip(&bq).map(|(&u, &v)| m61_add(u, m61_mul(kd_q0, v))).collect();
            let q_m1 = m1q_base.iter().zip(&bq).map(|(&u, &v)| m61_add(u, m61_mul(kd_q1, v))).collect();
            (Au2Ext { p: Au { v: bp, m: p_m }, q: Au { v: bq, m: q_m }, p_m1, q_m1 }, r_b)
        };

        // Step 3: Active data-independent checks on dealer `d`'s mask bits:
        // (3a) Each bit in {0, 1} per plane.
        self.poly_check2_ext2(&bits_wire, &[0, 1], (d + 2) % 3, "modconv_imp_bits", true);

        // (3b) Recombine `r_wire = sum_j 2^j * b_j` locally (0 comm).
        let mut r_wire = Au2Ext::zeros(n);
        for i in 0..n {
            let (mut vp, mut mp0, mut mp1, mut vq, mut mq0, mut mq1) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
            for j in 0..bits_len {
                let w = 1u64 << j;
                let idx = i * bits_len + j;
                vp = fp61_add(vp, fp61_mul(w, bits_wire.p.v[idx]));
                mp0 = fp61_add(mp0, fp61_mul(w, bits_wire.p.m[idx]));
                mp1 = fp61_add(mp1, fp61_mul(w, bits_wire.p_m1[idx]));
                vq = m61_add(vq, m61_mul(w, bits_wire.q.v[idx]));
                mq0 = m61_add(mq0, m61_mul(w, bits_wire.q.m[idx]));
                mq1 = m61_add(mq1, m61_mul(w, bits_wire.q_m1[idx]));
            }
            r_wire.p.v[i] = vp;
            r_wire.p.m[i] = mp0;
            r_wire.p_m1[i] = mp1;
            r_wire.q.v[i] = vq;
            r_wire.q.m[i] = mq0;
            r_wire.q_m1[i] = mq1;
        }

        // (3c) Cross-plane integer equality check (`r_p == r_q`, which forces `b_{j,p} == b_{j,q}` for every bit).
        self.range_check_rns_ext2(&r_wire, (bits_len as u32).max(3));

        // (3d) Exact bound `[r < q] == 1` whenever `q < 2^bits_len`.
        if q < (1u64 << bits_len) {
            let qs = vec![q; n];
            let r_lt_q = self.cmp_bits_with_pub(&bits_wire, &qs, bits_len, d, true);
            let err = self.add_const2_ext2(&r_lt_q, -1);
            self.zero_test_r::<ZmExt2>(&Aw::<ZmExt2>::from(&err));
        }

        // Step 4: Private 1-round opening of `z = (U + r) mod q` between evaluators `a` and `b` ONLY (`d` sees nothing).
        // `a` knows `u_d` (`u_pv`), `u_a` (`u_me`), and `r_a`; `b` knows `u_b` (`u_me`) and `r_b`.
        let z: Vec<u64> = if me == d {
            Vec::new()
        } else if me == a {
            let mut z_a: Vec<u64> = (0..n)
                .map(|i| ((u_pv[i] as u128 + u_me[i] as u128 + r_share_q[i] as u128) % q as u128) as u64)
                .collect();
            if self.fire("import_open_lie") {
                z_a[0] = (z_a[0] + 1) % q;
            }
            let rx = self.net.exchange(vec![(b, enc_u64(&z_a))], &[b], Traffic::Online).pop().unwrap();
            let z_b = dec_mod_q(&rx, n, q);
            (0..n).map(|i| ((z_a[i] as u128 + z_b[i] as u128) % q as u128) as u64).collect()
        } else {
            let mut z_b: Vec<u64> = (0..n)
                .map(|i| ((u_me[i] as u128 + r_share_q[i] as u128) % q as u128) as u64)
                .collect();
            if self.fire("import_open_lie") {
                z_b[0] = (z_b[0] + 1) % q;
            }
            let rx = self.net.exchange(vec![(a, enc_u64(&z_b))], &[a], Traffic::Online).pop().unwrap();
            let z_a = dec_mod_q(&rx, n, q);
            (0..n).map(|i| ((z_a[i] as u128 + z_b[i] as u128) % q as u128) as u64).collect()
        };

        // Step 5: Consistency check `U + r - z in {0, q, 2q, 3q}` via `poly_check2_ext2`.
        let neg_z: Vec<i128> = z.iter().map(|&v| -(v as i128)).collect();
        let d_wire = self.add_pair_public_ext2(d, &u_wire.add(&r_wire), &neg_z);
        let qi64 = q as i64;
        self.poly_check2_ext2(&d_wire, &[0, qi64, 2 * qi64, 3 * qi64], (d + 2) % 3, "modconv_imp_poly", true);

        // Step 6: Exact wrap bit `[lt] = [z < r]` in `ceil(log2 bits_len)` rounds with fixed dealer `d`.
        let lt = self.cmp_bits_with_pub(&bits_wire, &z, bits_len, d, false);

        // Step 7: Assemble `[X'] = z - [r] + q * [lt]` (at `a, b`; `d` stays zero), then shift by `-half` if signed.
        let q_lt = scale_au2_ext(&lt, q as i128);
        let z_i128: Vec<i128> = z.iter().map(|&v| v as i128).collect();
        let mut out = self.add_pair_public_ext2(d, &neg_au2_ext(&r_wire).add(&q_lt), &z_i128);
        if signed {
            out = self.add_const2_ext2(&out, -(half as i128));
        }

        // Flush all MAC and consistency checks before returning the authenticated wire.
        self.flush();
        Aw::<ZmExt2>::from(&out)
    }

    /// `ceil(log2 bits_len)`-round binary prefix comparison tree under fixed dealer `d`:
    /// - `bits_lt_pub == true`: returns `[r[i] < pub_vals[i]]` (for `pub_vals` known to `(a, b)`),
    /// - `bits_lt_pub == false`: returns `[pub_vals[i] < r[i]]`.
    ///
    /// `bits` is laid out as `n * bits_len` (`i * bits_len + j`, LSB first) and pair-held by `(a, b)` (`d` holds 0).
    /// `d` receives no messages about `pub_vals` throughout the entire tree.
    fn cmp_bits_with_pub(&mut self, bits: &Au2Ext, pub_vals: &[u64], bits_len: usize, d: usize, bits_lt_pub: bool) -> Au2Ext {
        let n = bits.len() / bits_len;
        let me = self.id;

        // Build per-bit `(lt_j, eq_j)` leaves (0 multiplications, `d` stays strictly zero).
        let mut lt_levels: Vec<Au2Ext> = Vec::with_capacity(bits_len);
        let mut eq_levels: Vec<Au2Ext> = Vec::with_capacity(bits_len);
        for j in 0..bits_len {
            let mut b_j = Au2Ext::zeros(n);
            for i in 0..n {
                let idx = i * bits_len + j;
                b_j.p.v[i] = bits.p.v[idx];
                b_j.p.m[i] = bits.p.m[idx];
                b_j.p_m1[i] = bits.p_m1[idx];
                b_j.q.v[i] = bits.q.v[idx];
                b_j.q.m[i] = bits.q.m[idx];
                b_j.q_m1[i] = bits.q_m1[idx];
            }
            let neg_b_j = neg_au2_ext(&b_j);
            let ones = vec![1i128; n];
            let one_minus_b_j = self.add_pair_public_ext2(d, &neg_b_j, &ones);

            if me == d {
                lt_levels.push(Au2Ext::zeros(n));
                eq_levels.push(Au2Ext::zeros(n));
            } else {
                let mut lt_j = Au2Ext::zeros(n);
                let mut eq_j = Au2Ext::zeros(n);
                for i in 0..n {
                    let pj = (pub_vals[i] >> j) & 1;
                    // Copy the selected leaf wire at index `i`.
                    let lt_src = if bits_lt_pub {
                        // r_j < p_j  <=>  p_j == 1 && b_j == 0  <=>  p_j ? (1 - b_j) : 0
                        if pj == 1 { Some(&one_minus_b_j) } else { None }
                    } else {
                        // p_j < r_j  <=>  p_j == 0 && b_j == 1  <=>  p_j == 0 ? b_j : 0
                        if pj == 0 { Some(&b_j) } else { None }
                    };
                    if let Some(src) = lt_src {
                        lt_j.p.v[i] = src.p.v[i];
                        lt_j.p.m[i] = src.p.m[i];
                        lt_j.p_m1[i] = src.p_m1[i];
                        lt_j.q.v[i] = src.q.v[i];
                        lt_j.q.m[i] = src.q.m[i];
                        lt_j.q_m1[i] = src.q_m1[i];
                    }
                    // r_j == p_j  <=>  p_j ? b_j : (1 - b_j)
                    let eq_src = if pj == 1 { &b_j } else { &one_minus_b_j };
                    eq_j.p.v[i] = eq_src.p.v[i];
                    eq_j.p.m[i] = eq_src.p.m[i];
                    eq_j.p_m1[i] = eq_src.p_m1[i];
                    eq_j.q.v[i] = eq_src.q.v[i];
                    eq_j.q.m[i] = eq_src.q.m[i];
                    eq_j.q_m1[i] = eq_src.q_m1[i];
                }
                lt_levels.push(lt_j);
                eq_levels.push(eq_j);
            }
        }

        // Balanced prefix merge tree: merge `(2k, 2k+1)` where `2k+1` is more significant (`hi`).
        while lt_levels.len() > 1 {
            let len = lt_levels.len();
            let pairs = len / 2;
            let need_eq = len > 2;
            let mut lhs = Au2Ext::zeros(0);
            let mut rhs = Au2Ext::zeros(0);
            for k in 0..pairs {
                let lo = 2 * k;
                let hi = 2 * k + 1;
                // eq_hi * lt_lo
                extend_au2_ext(&mut lhs, &eq_levels[hi]);
                extend_au2_ext(&mut rhs, &lt_levels[lo]);
                if need_eq {
                    // eq_hi * eq_lo
                    extend_au2_ext(&mut lhs, &eq_levels[hi]);
                    extend_au2_ext(&mut rhs, &eq_levels[lo]);
                }
            }
            let total = lhs.len();
            let ident: Vec<u32> = (0..total as u32).collect();
            let prod = self
                .mul_map_at_a::<ZmExt2>(&Aw::<ZmExt2>::from(&lhs), &Aw::<ZmExt2>::from(&rhs), &ident, Some(d))
                .to_au2_ext();

            let stride = if need_eq { 2 * n } else { n };
            let mut next_lt = Vec::with_capacity(pairs + (len % 2));
            let mut next_eq = Vec::with_capacity(if need_eq { pairs + (len % 2) } else { 0 });
            for k in 0..pairs {
                let hi = 2 * k + 1;
                let eq_hi_lt_lo = slice_au2_ext(&prod, k * stride, k * stride + n);
                next_lt.push(lt_levels[hi].add(&eq_hi_lt_lo));
                if need_eq {
                    next_eq.push(slice_au2_ext(&prod, k * stride + n, k * stride + 2 * n));
                }
            }
            if len % 2 == 1 {
                next_lt.push(lt_levels.pop().unwrap());
                if need_eq {
                    next_eq.push(eq_levels.pop().unwrap());
                }
            }
            lt_levels = next_lt;
            eq_levels = next_eq;
        }
        lt_levels.pop().unwrap()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    const M31: u64 = (1u64 << 31) - 1;
    const Q5: u64 = 771_400_770_593;

    fn run_three<T: Send + 'static>(f: impl Fn(Party) -> T + Send + Sync + 'static) -> [T; 3] {
        let (meshes, _clients) = Mesh::local_three().expect("local_three");
        let f = std::sync::Arc::new(f);
        let hs: Vec<_> = meshes
            .into_iter()
            .map(|mesh| {
                let f = f.clone();
                std::thread::spawn(move || {
                    let id = mesh.id;
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { [(id.min(j) * 11 + id.max(j)) as u8 + 41; 32] });
                    let own = [id as u8 + 109; 32];
                    let p = Party::new(mesh, pair, own);
                    f(p)
                })
            })
            .collect();
        let mut out: Vec<T> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        let r2 = out.pop().unwrap();
        let r1 = out.pop().unwrap();
        let r0 = out.pop().unwrap();
        [r0, r1, r2]
    }

    fn open_zm_ext2(p: &mut Party, w: &Aw<ZmExt2>) -> Option<Vec<i128>> {
        let au = w.to_au2_ext();
        let (zp, mzp0, mzp1, zq, mzq0, mzq1) = p.open2_ext2(2, &au);
        if p.id != 2 {
            p.record_p_ext2(2, &zp, &mzp0, &mzp1);
            p.record_q_ext2(2, &zq, &mzq0, &mzq1);
        }
        p.flush();
        if p.id != 2 {
            let pinv = p61_inv_mod_m61();
            Some((0..zp.len()).map(|i| crt_centered(zp[i], zq[i], pinv)).collect())
        } else {
            None
        }
    }

    #[test]
    fn roundtrip_m31_q5_and_small_moduli_signed_and_unsigned() {
        let cases: Vec<(u64, bool, u32, Vec<i128>)> = vec![
            // M31 signed: covers 0, +-1, +-half, random interior values
            (M31, true, 31, vec![0, 1, -1, 123_456_789, -987_654_321, (M31 / 2) as i128, -((M31 / 2) as i128)]),
            // M31 unsigned: covers 0, 1, M31 - 1
            (M31, false, 31, vec![0, 1, 42, 1_000_000_000, (M31 - 1) as i128]),
            // Q5 signed: exercises > 32-bit modulus (tests root_poly_fld against i128 overflow!)
            (Q5, true, 40, vec![0, 1, -1, 123_456_789_012, -300_000_000_000, (Q5 / 2) as i128, -((Q5 / 2) as i128)]),
            // Small even power-of-2 modulus q = 256 (signed [-128, 127])
            (256, true, 8, vec![0, 1, -1, 127, -128]),
            // Odd prime q = 257 unsigned
            (257, false, 9, vec![0, 1, 128, 255, 256]),
            // Smallest modulus q = 2 unsigned
            (2, false, 2, vec![0, 1, 1, 0]),
        ];

        for (q, signed, vb, vals) in cases {
            let vals_c = vals.clone();
            let res = run_three(move |mut p| {
                let x = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &vals_c));
                let y_q = p.convert_to_mod_checked(&x, q, vb);
                let back = p.import_from_mod_checked(&y_q, q, signed);
                let opened = open_zm_ext2(&mut p, &back);
                (y_q, opened)
            });

            // Check exported shares sum to vals mod q!
            for i in 0..vals.len() {
                let s = (res[0].0[i] as u128 + res[1].0[i] as u128 + res[2].0[i] as u128) % q as u128;
                let exp = vals[i].rem_euclid(q as i128) as u128;
                assert_eq!(s, exp, "export mismatch q={q} signed={signed} idx={i}: got {s}, exp {exp}");
            }
            // Check imported authenticated wire opens identically at both evaluators to exact `vals`!
            assert_eq!(res[0].1.as_ref().unwrap(), &vals, "import mismatch at party 0 (q={q}, signed={signed})");
            assert_eq!(res[1].1.as_ref().unwrap(), &vals, "import mismatch at party 1 (q={q}, signed={signed})");
        }
    }

    #[test]
    fn export_catches_single_party_plus_one_share_lie() {
        let vals = vec![123_456i128, -654_321, 0, 999_999];
        for class in ["convert_export_lie", "convert_export_mac_lie", "convert_export_qs_lie"] {
            for who in 0..3 {
                // `convert_export_qs_lie` fires on `{d, b}`; for call 0, d = 0, b = 2, so skip `a = 1`.
                if class == "convert_export_qs_lie" && who == 1 {
                    continue;
                }
                let vals_c = vals.clone();
                let res = run_three(move |mut p| {
                    if p.id == who {
                        p.tamper = Some(class.into());
                    }
                    catch_unwind(AssertUnwindSafe(|| {
                        let x = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &vals_c));
                        let _ = p.convert_to_mod_checked(&x, M31, 31);
                    }))
                    .is_err()
                });
                let honest_aborts = (0..3).filter(|&i| i != who && res[i]).count();
                assert!(honest_aborts >= 1, "export tamper {class} by custodian {who} was NOT caught: {res:?}");
            }
        }
    }

    #[test]
    fn import_catches_single_party_plus_one_share_lie_and_dealer_cheating() {
        let vals = vec![42i128, -1_234_567, 500_000_000, -500_000_000];

        // 1. Direct caller-side single-party `+1` lie on co-held share (NO internal fault-injection hook!).
        for corrupt_party in 0..3 {
            for corrupt_held in [false, true] {
                let vals_c = vals.clone();
                let res = run_three(move |mut p| {
                    catch_unwind(AssertUnwindSafe(|| {
                        let x = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &vals_c));
                        let (mut mine, mut held) = p.convert_to_coheld_mod_checked(&x, M31, 31);
                        if p.id == corrupt_party {
                            if corrupt_held {
                                held[0] = (held[0] + 1) % M31;
                            } else {
                                mine[0] = (mine[0] + 1) % M31;
                            }
                        }
                        let _ = p.import_from_coheld_mod_checked(&mine, &held, M31, true);
                    }))
                    .is_err()
                });
                let honest_aborts = (0..3).filter(|&i| i != corrupt_party && res[i]).count();
                assert!(
                    honest_aborts >= 1,
                    "co-held +1 lie (party={corrupt_party}, held={corrupt_held}) was NOT caught: {res:?}"
                );
            }
        }

        // 2. Internal single-party lies during `import_from_mod_checked`:
        // - `import_open_lie`: evaluator `a` or `b` adds `+1 mod q` to `z_a` / `z_b`
        // - `import_auth_lie`: any party adds `+1` when authenticating `[U]`
        // - `import_dealer_r_lie`: dealer adds `+1 mod q` to `r_b`
        // - `import_dealer_bit_lie`: dealer deals bit `2` with consistent MACs
        // - `import_dealer_range_lie`: dealer deals `r = q` with consistent bit MACs
        // Note: `import_from_mod_checked` consumes call 0 for rerand, so `begin` gets call 1 -> d = 1, a = 2, b = 0.
        for (class, who) in [
            ("import_open_lie", 2usize),
            ("import_open_lie", 0),
            ("import_auth_lie", 0),
            ("import_auth_lie", 1),
            ("import_auth_lie", 2),
            ("import_dealer_r_lie", 1),
            ("import_dealer_bit_lie", 1),
            ("import_dealer_range_lie", 1),
        ] {
            let vals_c = vals.clone();
            let res = run_three(move |mut p| {
                if p.id == who {
                    p.tamper = Some(class.into());
                }
                catch_unwind(AssertUnwindSafe(|| {
                    // Valid additive M31 shares of `vals_c`: party 0 holds `vals_c mod M31`, others hold 0.
                    let xq: Vec<u64> = vals_c
                        .iter()
                        .map(|&v| if p.id == 0 { v.rem_euclid(M31 as i128) as u64 } else { 0 })
                        .collect();
                    let _ = p.import_from_mod_checked(&xq, M31, true);
                }))
                .is_err()
            });
            let honest_aborts = (0..3).filter(|&i| i != who && res[i]).count();
            assert!(honest_aborts >= 1, "import tamper {class} by custodian {who} was NOT caught: {res:?}");
        }
    }
}
