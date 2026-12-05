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
//!
//! **What the client learns.** The release opens the phase `Delta X W + E W + sum phi` to the client, not just
//! `X W`. The flooding terms `phi` (six components, each uniform in `[-B, B]`) blur `E W` but cannot hide it
//! statistically: smudging to `2^-kappa` needs `B >= 2^kappa |E W|`, while exact rounding needs
//! `6 B + |E W| < Delta / 4 < Q5 / 4`, which for `kappa = 40` leaves no `|E W| >= 1`
//! (`Hfhss.ActiveFhe.smudging_infeasible`). So this path gives the client noisy linear equations in the key
//! (`A S W`, error `E W + sum phi`), and it is a test harness for the checks, not a private decryption. The
//! 3-custodian pipeline (`bonsai27b_full_layer0_3proc`, Mode B) opens nothing noise-bearing: the custodians
//! round the phase inside the MPC.

use crate::coheld::{self, next, prev, BatchCtx, BodyShare, DecCtx, PartialDec};
use crate::gate::{strict_or_weakened, Checked, Policy, Reject};
use crate::zq::{self, H5, Q5};
use dark_pouw::bonsai_ternary_pouw::{IntWeight, Mlwe5Ct, DEC5_FAIL_LOG2_MAX, SAMPLE_CAP5};
use dark_pouw::par::par_chunks_mut;
use dark_pouw::proof_freivalds::{signed_operand_digest, Settled, SettledRelation};
use dark_pouw::subring_ct_pt::JointRoundParams;
use dark_pouw::xof::{ds, Digest, Ts};

/// Rows of Matrix-LWE samples published under one key.
#[derive(Debug)]
pub struct SampleBudget {
    ledger: std::sync::Arc<dark_pouw::xof::RowLedger>,
}

impl SampleBudget {
    pub fn new(derivation: &[Digest]) -> Self {
        Self { ledger: dark_pouw::xof::key_row_budget("coheld-bonsai", derivation, false) }
    }

    /// Each synced journal entry is (last_batch, cumulative_rows), scoped by the
    /// key-derived ledger filename. No masks leave the custodian before this returns.
    fn reserve(&self, batch: u64, rows: usize) -> std::io::Result<Result<(), Reject>> {
        use std::fs::{File, OpenOptions};
        use std::io::{Read, Seek, SeekFrom, Write};
        let path = self.ledger.path().ok_or_else(|| std::io::Error::other("missing durable ledger"))?;
        let mut file = OpenOptions::new().read(true).append(true).create(true).open(path)?;
        file.lock()?;
        let len = file.metadata()?.len();
        // A legacy 8-byte row count has no nonce history. Rotate that key.
        if len % 16 != 0 { return Ok(Err(Reject::Retired)); }
        let used = if len == 0 { 0 } else {
            file.seek(SeekFrom::End(-16))?;
            let mut entry = [0; 16];
            file.read_exact(&mut entry)?;
            let last = u64::from_le_bytes(entry[..8].try_into().unwrap());
            if batch <= last { return Ok(Err(Reject::Stale)); }
            u64::from_le_bytes(entry[8..].try_into().unwrap())
        };
        let Some(total) = used.checked_add(rows as u64).filter(|&n| rows > 0 && n <= SAMPLE_CAP5)
            else { return Ok(Err(Reject::SampleBudget)); };
        let mut entry = [0; 16];
        entry[..8].copy_from_slice(&batch.to_le_bytes());
        entry[8..].copy_from_slice(&total.to_le_bytes());
        file.write_all(&entry)?;
        file.sync_all()?;
        if len == 0 {
            // The new directory entry lives in the immediate parent; ancestors hold no entry this call made.
            let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(std::path::Path::new("."));
            File::open(parent)?.sync_all()?;
        }
        Ok(Ok(()))
    }

    pub(crate) fn reserve_batch(&self, batch: u64, rows: usize) -> Result<(), Reject> {
        self.reserve(batch, rows).map_err(|_| Reject::Retired)?
    }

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
            let fail = coheld::noise_tail_log2(w.col_l2sq_max, w.wmax, tau) + (entries.max(1) as f64).log2();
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

/// The miner's product for a ciphertext, settled unless the verifier runs without the settlement check.
pub struct Product {
    y5: Vec<i64>,
    settled: Option<Settled<Vec<i64>>>,
}

impl Product {
    pub fn settled(s: Settled<Vec<i64>>) -> Self {
        Self { y5: s.value().clone(), settled: Some(s) }
    }

    /// The miner's word, for a verifier with `Policy::settle` off.
    #[cfg(feature = "fault-injection")]
    pub fn unsettled(y5: Vec<i64>) -> Self {
        Self { y5, settled: None }
    }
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
    product: &Product,
    own: &PartialDec,
    others: [&Checked<PartialDec>; 2],
    rho: Vec<RhoComponent>,
) -> Result<Release, Reject> {
    strict_or_weakened(policy, &others)?;
    let t = ctx.batch.t;
    match &product.settled {
        Some(s) => {
            let st = s.statement();
            if st.relation != SettledRelation::Q5Lift || st.m != t || st.n != n || st.a_abs_max != H5 || st.a_digest != ctx.ct_digest || st.w_digest != ctx.w_digest {
                return Err(Reject::Settlement);
            }
        }
        None if policy.settle => return Err(Reject::Settlement),
        None => {}
    }
    if product.y5.len() != t * n {
        return Err(Reject::Shape);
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
    let v_pub = product
        .y5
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

/// Client side of the input: three uniform components of `x` summing to `x mod Q5`. Component `p` is custodian
/// `p`'s message share and is also handed to `next(p)`, its co-holder.
pub fn client_split(x: &[i64], seed: &Digest) -> [Vec<u64>; 3] {
    let mut out: [Vec<u64>; 3] = std::array::from_fn(|p| zq::uniform_rows(seed, b"fhe-active/client-split", &[p as u64], 1, x.len()));
    out[2] = x.iter().enumerate().map(|(i, &v)| zq::sub(zq::sub(zq::from_i64(v), out[0][i]), out[1][i])).collect();
    out
}

/// Flooding component `phi` of `owner`'s partial decryption, uniform in `[-bound, bound]`, from a pair seed.
pub fn flood_component(pair_seed: &Digest, ctx: &DecCtx, owner: usize, n: usize, bound: u64) -> Vec<i64> {
    let mut phi = vec![0i64; ctx.batch.t * n];
    let scope = ctx.digest();
    let mut seed = Ts::new(ds::NOISE);
    seed.absorb(b"fhe-active/phi/v2").absorb(pair_seed).absorb(&scope);
    let seed = seed.digest();
    par_chunks_mut(&mut phi, n.max(1), |r, row| {
        let mut st = zq::stream(&seed, b"fhe-active/phi-row", &[owner as u64, r as u64]);
        for v in row {
            *v = st.next_below(2 * bound + 1) as i64 - bound as i64;
        }
    });
    phi
}

/// `rho + phi mod Q5`: one co-held component of the client-path mask.
pub fn masked_flood(rho: &[u64], phi: &[i64]) -> Vec<u64> {
    rho.iter().zip(phi).map(|(&r, &f)| zq::add(r, zq::from_i64(f))).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The first reservation creates the journal and syncs the directory that holds it. A directory above it
    /// that cannot be opened for reading does not stop the reservation, and later batches append.
    #[cfg(unix)]
    #[test]
    fn first_reservation_syncs_only_the_journal_directory() {
        use std::os::unix::fs::PermissionsExt;
        let outer = std::env::temp_dir().join(format!("sample-budget-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&outer);
        let dir = outer.join("state");
        std::fs::create_dir_all(&dir).unwrap();
        let budget = SampleBudget { ledger: dark_pouw::xof::RowLedger::shared_at(&dir, "coheld-bonsai", &[5u8; 32]) };
        // search-only: `state` stays reachable, `outer` itself cannot be opened
        std::fs::set_permissions(&outer, std::fs::Permissions::from_mode(0o300)).unwrap();
        let outer_unreadable = std::fs::File::open(&outer).is_err();
        let first = budget.reserve_batch(1, 3);
        let stale = budget.reserve_batch(1, 3);
        let second = budget.reserve_batch(2, 3);
        std::fs::set_permissions(&outer, std::fs::Permissions::from_mode(0o700)).unwrap();
        assert!(outer_unreadable, "test needs a non-root user");
        assert!(first.is_ok(), "{first:?}");
        assert!(matches!(stale, Err(Reject::Stale)), "{stale:?}");
        assert!(second.is_ok(), "{second:?}");
        assert_eq!(std::fs::metadata(budget.ledger.path().unwrap()).unwrap().len(), 32);
        let _ = std::fs::remove_dir_all(&outer);
    }
}
