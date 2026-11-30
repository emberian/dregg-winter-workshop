//! Freivalds check of products whose right operand is a public linear image of an authenticated vector.
//!
//! `dark_attention_3proc/rep.rs` checks `Z = X Y` by `s^T Z r = (s^T X) (Y r)` with `X`, `Y` authenticated. In the
//! MoE selection `Y = G_t` is every expert's gate and up pre-activation for token `t`, `G_t[e] = W_e x_t` with public
//! `W_e`, never materialized with MACs: `G_t r = M x_t` with `M[e] = sum_j r_j W_e[j, :]` (`E x d`), a public matrix
//! once the coin is known, so `Y r` is a local linear map of the authenticated `x_t` ([`LinCheck`] takes `u = s^T X`,
//! `w = Y r` and `s^T Z r` as authenticated values the caller computed from the revealed coin).
//!
//! Soundness is `rep.rs`'s: `X` and `x_t` are the authenticated operands, so a custodian that forwarded a wrong
//! replicated copy (of `O` or of `x`) or authenticated a wrong local product shifts `Z` away from `X Y` for the
//! authenticated `X`, `Y`, and the zero test of `sum_t (s_t^T X_t)(Y_t r) - s_t^T Z_t r` fails except with probability
//! `<= 2 / p61` over the coin (committed before the products), plus the MAC forgery bound of the opened zero.

use super::mpc::{Au, Party};
use super::rep::{dot, vsub};
use dark_nonlin::field61::fp61_add;

pub struct LinCheck {
    coin: ([u8; 32], [[u8; 32]; 3]),
}

impl LinCheck {
    /// Commit to the coin; create before the first product the check covers.
    pub fn new(p: &mut Party, label: &str) -> Self {
        Self { coin: p.coin_commit(label) }
    }

    /// Reveal `n` public coins (after every checked product is authenticated).
    pub fn reveal(self, p: &mut Party, n: usize) -> Vec<u64> {
        p.coin_reveal(self.coin, n)
    }

    /// Zero test of `u . w - zs` (one Beaver inner product with dealer 0), then flush. `u`, `w` of equal length; `zs` one
    /// element. Returns whether the test ran (`false` under `--weaken freivalds`, which only flushes).
    pub fn finish(p: &mut Party, u: &Au, w: &Au, zs: &Au) -> bool {
        assert_eq!(u.len(), w.len(), "lincheck: u and w differ in length");
        assert_eq!(zs.len(), 1);
        if !p.checks.freivalds || u.len() == 0 {
            p.flush();
            return false;
        }
        const DEALER: usize = 0;
        let k = u.len();
        let up = p.to_pair(u, DEALER);
        let wp = p.to_pair(w, DEALER);
        let d = p.matmul_pair(DEALER, &[up], &[wp], 1, k, 1, false).pop().unwrap();
        let diff = Au { v: vsub(&d.v, &zs.v), m: vsub(&d.m, &zs.m) };
        p.zero_test(&diff);
        p.flush();
        true
    }
}

/// `s^T Z r` for `Z` (`m x n`, value or MAC shares) accumulated into `acc`.
pub fn bilin_into(acc: &mut u64, s: &[u64], z: &[u64], r: &[u64], m: usize, n: usize) {
    assert_eq!(z.len(), m * n);
    for i in 0..m {
        *acc = fp61_add(*acc, dark_nonlin::field61::fp61_mul(s[i], dot(&z[i * n..(i + 1) * n], r)));
    }
}
