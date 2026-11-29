// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Ciphertext assembly, mask release and the client's opening, each gated on checked shares.
//!
//! Order of events for one batch:
//!
//! 1. every body share is checked ([`crate::coheld::verify_body`]); only then is the ciphertext formed
//!    ([`assemble_ciphertext`]) and handed to the miner;
//! 2. the miner's product is publicly settled (`settle_q5_lift`), giving a `Settled` value;
//! 3. every partial decryption is checked ([`crate::coheld::verify_partial`]);
//! 4. a custodian releases its mask components to the client only from the settled product and the checked
//!    partial decryptions ([`release`]);
//! 5. the client opens only if the three releases agree ([`client_open`]).
//!
//! No step that depends on the plaintext happens before step 5, and steps 1 to 4 decide on data that is
//! independent of it.

use crate::coheld::{next, prev, BatchCtx, BodyShare, DecCtx, PartialDec};
use crate::gate::{Checked, Policy, Reject};
use crate::zq::{self, D_LWE5, H5, Q5};
use dark_pouw::bonsai_ternary_pouw::{IntWeight, Mlwe5Ct, DEC5_FAIL_LOG2_MAX, SAMPLE_CAP5};
use dark_pouw::par::par_map;
use dark_pouw::proof_freivalds::{signed_operand_digest, Settled, SettledRelation};
use dark_pouw::subring_ct_pt::JointRoundParams;
use dark_pouw::xof::Digest;

/// Rows of Matrix-LWE samples published under one key: the key shares' rows and every batch.
#[derive(Debug)]
pub struct SampleBudget {
    used: u64,
}

impl SampleBudget {
    /// A fresh key has already spent [`crate::wf::KEY_ROWS`] rows on its published key shares.
    pub fn after_keygen() -> Self {
        Self { used: crate::wf::KEY_ROWS as u64 }
    }

    pub fn charge(&mut self, rows: usize) -> Result<(), Reject> {
        let n = self.used.checked_add(rows as u64).filter(|&n| n <= SAMPLE_CAP5).ok_or(Reject::SampleBudget)?;
        self.used = n;
        Ok(())
    }

    pub fn used(&self) -> u64 {
        self.used
    }
}

/// Bernstein bound (`log2`) on `Pr[|sum_k w_k e_k| >= tau]` for the six-component noise of a ciphertext:
/// independent zero-mean `e_k` with `Var(e) = 3/4`, `|e| <= 6`.
pub fn noise_tail_log2(l2sq: u64, wmax: u32, tau: f64) -> f64 {
    let v = 0.75 * l2sq as f64;
    let b = 6.0 * wmax as f64;
    1.0 - tau * tau / (2.0 * (v + b * tau / 3.0)) / std::f64::consts::LN_2
}

/// Rounding parameters with room for the flooding terms: decryption is exact while
/// `|E W| + 6 * flood_bound < Delta / 4` (`Hfhss.ActiveFhe.flood_round_correct`).
#[derive(Clone, Copy, Debug)]
pub struct ActivePlan {
    pub jr: JointRoundParams,
    /// Bound `B` of each of the six flooding components.
    pub flood_bound: u64,
    pub fail_log2: f64,
    pub msg_abs_max: i64,
    /// Largest admissible `||X_t||_2` (Cauchy-Schwarz against the largest column norm of the weight).
    pub x_l2_max: f64,
}

impl ActivePlan {
    pub fn for_weight(w: &IntWeight, entries: usize, flood_bound: u64) -> Option<Self> {
        for db in 4..=36u32 {
            let quarter = (1u64 << db) / 4;
            if quarter <= 1 + 6 * flood_bound {
                continue;
            }
            let tau = (quarter - 1 - 6 * flood_bound) as f64;
            let fail = noise_tail_log2(w.col_l2sq_max, w.wmax, tau) + (entries.max(1) as f64).log2();
            if fail <= DEC5_FAIL_LOG2_MAX {
                let delta = 1u64 << db;
                let window = (H5 - delta / 2) / delta;
                if window < 4 {
                    return None;
                }
                let jr = JointRoundParams::new(Q5, db, window / 2);
                let msg_abs_max = (-jr.msg_min()).min(jr.msg_max()) - 1;
                let x_l2_max = msg_abs_max as f64 / (w.col_l2sq_max as f64).sqrt();
                return Some(Self { jr, flood_bound, fail_log2: fail, msg_abs_max, x_l2_max });
            }
        }
        None
    }
}

/// Offline hint `U_p = S_p W` (`D_LWE5 x N`).
pub fn hint(s: &[i8], w: &IntWeight) -> Vec<i32> {
    let (k, n) = (w.k, w.n);
    assert_eq!(s.len(), D_LWE5 * k);
    assert!((k as u64) * 127 < 1 << 31);
    par_map(D_LWE5, |d| {
        let mut row = vec![0i32; n];
        for kk in 0..k {
            let sv = s[d * k + kk] as i32;
            if sv != 0 {
                for (r, &x) in row.iter_mut().zip(&w.w[kk * n..(kk + 1) * n]) {
                    *r += sv * x as i32;
                }
            }
        }
        row
    })
    .concat()
}

fn strict_or_weakened<T>(policy: &Policy, items: &[&Checked<T>]) -> Result<(), Reject> {
    if policy.is_strict() && items.iter().any(|c| !c.is_strict()) {
        return Err(Reject::WeakenedCheck);
    }
    Ok(())
}

/// The ciphertext of a batch from a custodian's own body share and the two it checked.
pub fn assemble_ciphertext(policy: &Policy, k: usize, own: &BodyShare, others: [&Checked<BodyShare>; 2]) -> Result<Mlwe5Ct, Reject> {
    strict_or_weakened(policy, &others)?;
    let (a, b) = (others[0].value(), others[1].value());
    let mut owners = [own.owner, a.owner, b.owner];
    owners.sort_unstable();
    let ctx: BatchCtx = own.ctx;
    if owners != [0, 1, 2] || [a.body.len(), b.body.len(), own.body.len()] != [ctx.t * k; 3] {
        return Err(Reject::Shape);
    }
    if policy.freshness && (a.ctx != ctx || b.ctx != ctx) {
        return Err(Reject::Stale);
    }
    let b_body = zq::add_vec(&zq::add_vec(&own.body, &a.body), &b.body);
    Ok(Mlwe5Ct { t_tok: ctx.t, k, seed_a: ctx.seed_a, batch: ctx.batch, b_body })
}

/// The digest a settlement carries for this ciphertext.
pub fn ciphertext_digest(ct: &Mlwe5Ct) -> Digest {
    signed_operand_digest(&ct.centered(), ct.t_tok, ct.k, H5)
}

/// One uniform mask component, as sent to the client by one of its two holders.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RhoComponent {
    pub owner: usize,
    pub holder: usize,
    pub rho: Vec<u64>,
}

/// What a custodian sends the client for one decryption.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Release {
    pub from: usize,
    pub ctx: DecCtx,
    /// `Y5 + offset + d_0 + d_1 + d_2 mod Q5`: the masked noisy plaintext, public among the custodians.
    pub v_pub: Vec<u64>,
    /// The four mask components this custodian holds: two of its own, one of each peer.
    pub rho: Vec<RhoComponent>,
}

/// Releases a custodian's mask components. Requires the settled product of this very ciphertext and
/// weight, and both peers' partial decryptions as checked values for this very decryption.
#[allow(clippy::too_many_arguments)]
pub fn release(
    policy: &Policy,
    me: usize,
    ctx: &DecCtx,
    plan: &ActivePlan,
    n: usize,
    settled: &Settled<Vec<i64>>,
    own: &PartialDec,
    others: [&Checked<PartialDec>; 2],
    rho: Vec<RhoComponent>,
) -> Result<Release, Reject> {
    strict_or_weakened(policy, &others)?;
    let t = ctx.batch.t;
    let st = settled.statement();
    if st.relation != SettledRelation::Q5Lift || st.m != t || st.n != n || st.a_abs_max != H5 || st.a_digest != ctx.ct_digest || st.w_digest != ctx.w_digest {
        return Err(Reject::Settlement);
    }
    let (a, b) = (others[0].value(), others[1].value());
    let mut owners = [own.owner, a.owner, b.owner];
    owners.sort_unstable();
    if own.owner != me || owners != [0, 1, 2] || [own.d.len(), a.d.len(), b.d.len()] != [t * n; 3] {
        return Err(Reject::Shape);
    }
    if own.ctx != *ctx || (policy.freshness && (a.ctx != *ctx || b.ctx != *ctx)) {
        return Err(Reject::Stale);
    }
    let want = [(me, next(me)), (me, prev(me)), (next(me), me), (prev(me), me)];
    if rho.len() != 4 || rho.iter().zip(want).any(|(c, w)| (c.owner, c.holder) != w || c.rho.len() != t * n) {
        return Err(Reject::Shape);
    }
    let offset = plan.jr.offset() % Q5;
    let v_pub = settled
        .value()
        .iter()
        .enumerate()
        .map(|(i, &y)| zq::add(zq::add(zq::from_i64(y), offset), zq::add(own.d[i], zq::add(a.d[i], b.d[i]))))
        .collect();
    Ok(Release { from: me, ctx: *ctx, v_pub, rho })
}

/// The client's opening: `X W` (`T x N`) if the three releases agree on the public value and on both copies
/// of every mask component.
pub fn client_open(plan: &ActivePlan, n: usize, releases: &[Release; 3]) -> Result<Vec<i64>, Reject> {
    let ctx = releases[0].ctx;
    let len = ctx.batch.t * n;
    if releases.iter().enumerate().any(|(p, r)| r.from != p || r.rho.len() != 4 || r.v_pub.len() != len) {
        return Err(Reject::Shape);
    }
    if releases.iter().any(|r| r.ctx != ctx || r.v_pub != releases[0].v_pub) {
        return Err(Reject::ReleaseMismatch);
    }
    let mut phase = releases[0].v_pub.clone();
    for owner in 0..3 {
        for holder in [next(owner), prev(owner)] {
            let find = |from: usize| releases[from].rho.iter().find(|c| (c.owner, c.holder) == (owner, holder));
            let (Some(x), Some(y)) = (find(owner), find(holder)) else { return Err(Reject::Shape) };
            if x.rho.len() != len || x.rho != y.rho {
                return Err(Reject::ReleaseMismatch);
            }
            for (v, &r) in phase.iter_mut().zip(&x.rho) {
                *v = zq::sub(*v, r);
            }
        }
    }
    let jr = &plan.jr;
    Ok(phase.iter().map(|&v| (v >> jr.delta_bits) as i64 - jr.m_bias as i64).collect())
}

/// Client side of the input: six uniform components of `x` (`[owner][0]` for `next(owner)`, `[owner][1]`
/// for `prev(owner)`) summing to `x mod Q5`.
pub fn client_split(x: &[i64], seed: &Digest) -> [[Vec<u64>; 2]; 3] {
    let mut out: [[Vec<u64>; 2]; 3] =
        std::array::from_fn(|p| std::array::from_fn(|c| zq::uniform_rows(seed, b"fhe-active/client-split", &[p as u64, c as u64], 1, x.len())));
    let last = x
        .iter()
        .enumerate()
        .map(|(i, &v)| {
            let others = (0..5).fold(0u64, |s, j| zq::add(s, out[j / 2][j % 2][i]));
            zq::sub(zq::from_i64(v), others)
        })
        .collect();
    out[2][1] = last;
    out
}
