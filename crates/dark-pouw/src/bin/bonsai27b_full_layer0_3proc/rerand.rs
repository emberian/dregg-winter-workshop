//! Receiver re-randomisation of dealt product correlations (`--dealer-free`).
//!
//! The dealer `d` of a call knows every value it deals: Beaver masks `X`, `Y`, the product `Z = F(X, Y)` for a
//! bilinear `F` (elementwise, matrix, Gram, triangular), the sacrifice pair `(X_2, Z_2 = F(X_2, Y))`, and the
//! one-hot check tuples. The evaluators `a`, `b` shift each correlation by offsets `S`, `T`, `S_2` drawn from
//! their own pair seed, which `d` does not hold:
//!
//! `X' = X + S`, `Y' = Y + T`, `Z' = Z + F(X, T) + F(S, Y) + F(S, T)`,
//! `X_2' = X_2 + S_2`, `Z_2' = Z_2 + F(X_2, T) + F(S_2, Y) + F(S_2, T)`.
//!
//! `S`, `T` are public to the pair, so every term is linear in the shares. `a` adds the constant terms, and MACs
//! follow with `[Delta c] = k_p c` for the pair constant `c` (`k_a = Delta_d + Delta_b`, `k_b = Delta_a`). The
//! shifted tuple is a correct, correctly MAC'd correlation whenever the dealt one was
//! (`lean/Hfhss/ReceiverRerandomisation.lean`), and `X'`, `Y'`, `X_2'` are uniform given `d`'s view. An error
//! `delta` that `d` puts into `Z` stays `delta` in `Z'`, so the sacrifice catches it exactly as before.

use super::*;

/// `x += s` for the lead (`a`); every holder adds `k s` to the MAC.
fn lshift(lead: bool, k: u64, x: &mut [u64], mx: Option<&mut [u64]>, s: &[u64]) {
    if lead {
        for (v, &d) in x.iter_mut().zip(s) {
            *v = fp61_add(*v, d);
        }
    }
    if let Some(mx) = mx {
        for (m, &d) in mx.iter_mut().zip(s) {
            *m = fp61_add(*m, fp61_mul(k, d));
        }
    }
}

/// `z += F(x, t) + F(s, y) + [lead] F(s, t)`, `mz += F(mx, t) + F(s, my) + k F(s, t)`, from the pre-shift shares.
#[allow(clippy::too_many_arguments)]
fn bshift(lead: bool, k: u64, f: &dyn Fn(&[u64], &[u64]) -> Vec<u64>, x: &[u64], y: &[u64], mx: Option<&[u64]>, my: Option<&[u64]>, s: &[u64], t: &[u64], z: &mut [u64], mz: Option<&mut [u64]>) {
    let (xt, sy, st) = (f(x, t), f(s, y), f(s, t));
    for i in 0..z.len() {
        z[i] = fp61_add(z[i], fp61_add(xt[i], sy[i]));
        if lead {
            z[i] = fp61_add(z[i], st[i]);
        }
    }
    if let Some(mz) = mz {
        let (mxt, smy) = (f(mx.unwrap(), t), f(s, my.unwrap()));
        for i in 0..mz.len() {
            mz[i] = fp61_add(mz[i], fp61_add(fp61_add(mxt[i], smy[i]), fp61_mul(k, st[i])));
        }
    }
}

impl Party {
    fn lead_k(&self, d: usize) -> (bool, u64) {
        (self.id == (d + 1) % 3, self.kp(d))
    }

    /// Offsets of length `len` from the `a`-`b` pair seed (`d` does not hold it).
    pub(super) fn pair_offsets(&self, c: u64, other: usize, lab: &str, len: usize) -> Vec<u64> {
        Stream::new(&self.pair[other], &format!("rerand/{lab}"), c).fps(len)
    }

    /// `Z += F(X, T) + F(S, Y) + F(S, T)` with MACs, from the pre-shift `X`, `Y` and their MACs.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn shift_product(&self, d: usize, f: &dyn Fn(&[u64], &[u64]) -> Vec<u64>, x: &[u64], mx: &[u64], y: &[u64], my: &[u64], s: &[u64], t: &[u64], z: &mut [u64], mz: &mut [u64]) {
        let (lead, k) = self.lead_k(d);
        bshift(lead, k, f, x, y, Some(mx), Some(my), s, t, z, Some(mz));
    }

    /// Sacrifice pair `(X_2, Z_2 = F(X_2, Y))`: `Z_2 += F(X_2, T) + F(S_2, Y) + F(S_2, T)`, then `X_2 += S_2`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn shift_sacrifice(&self, d: usize, f: &dyn Fn(&[u64], &[u64]) -> Vec<u64>, x2: &mut [u64], y: &[u64], s2: &[u64], t: &[u64], z2: &mut [u64]) {
        let (lead, k) = self.lead_k(d);
        bshift(lead, k, f, x2, y, None, None, s2, t, z2, None);
        lshift(lead, k, x2, None, s2);
    }

    /// `X += S` with MAC.
    pub(super) fn shift_value(&self, d: usize, x: &mut [u64], mx: &mut [u64], s: &[u64]) {
        let (lead, k) = self.lead_k(d);
        lshift(lead, k, x, Some(mx), s);
    }

    /// Shift the one-hot check tuples `(x, x^2, y, xy)` of a spline call (no MACs; `a` is the lead).
    pub(super) fn rerandomise_check_tuples(&self, slot: u64, other: usize, a: usize, tuples: &mut [CheckTupleShare]) {
        let lead = self.id == a;
        let mut st = Stream::new(&self.pair[other], "rerand/onehot", slot);
        for tu in tuples.iter_mut() {
            let (s, t) = (st.fp(), st.fp());
            // (x + s)^2 = x^2 + 2 s x + s^2; (x + s)(y + t) = xy + t x + s y + s t.
            tu.xx = fp61_add(tu.xx, fp61_mul(fp61_add(s, s), tu.x));
            tu.xy = fp61_add(tu.xy, fp61_add(fp61_mul(t, tu.x), fp61_mul(s, tu.y)));
            if lead {
                tu.xx = fp61_add(tu.xx, fp61_mul(s, s));
                tu.xy = fp61_add(tu.xy, fp61_mul(s, t));
                tu.x = fp61_add(tu.x, s);
                tu.y = fp61_add(tu.y, t);
            }
        }
    }
}
