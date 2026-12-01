//! Mode B with checked share encryption and partial decryption (`dark_pouw::coheld5`).
//!
//! Every value the `Q5` side of Mode B feeds into decryption is fixed by data two custodians know, or by public
//! data, and is checked before anything noise-bearing is computed:
//!
//! 1. **Keys.** `S_p = T_{p,next} + T_{p,prev}` from the pair seeds ([`dark_pouw::coheld5::fp`]): short by
//!    construction, so no key-generation proof is needed.
//! 2. **Message components.** The `Z_Q5` shares of the activation limbs (`trunc_mod` output) are re-randomised with
//!    pair pads and each custodian sends its share to `next`, so `X = X_{01} + X_{12} + X_{20} mod Q5` with
//!    `X_{p,next}` known to `p` and `next(p)`. The three components are authenticated without communication
//!    ([`Party::auth_known`]) and `sum_ij X_ij - X` is checked to lie in `{0, Q5, 2 Q5, 3 Q5}` against the
//!    authenticated `X` (sacrificed degree-4 tuple), before any body share exists.
//! 3. **Body shares**, masked by zero-sum pair pads so that no peer can strip one to a single-component Matrix-LWE
//!    sample, are sent to both peers as well as to the miner and fingerprint-checked; each custodian forms
//!    the ciphertext from checked shares only and verifies the miner's product by the public settlement (the miner
//!    returns the lift `Z`).
//! 4. **Partial decryptions** `d_p = -A U_p + rho_p` (`rho_p` uniform, co-held) are published and
//!    fingerprint-checked.
//! 5. **Phase.** With `V = Y5 + offset + d_0 + d_1 + d_2` public and the pair masks `M_ij = rho_i^(j) + rho_j^(i)`
//!    pair-known, `z = (V - M_01 mod Q5) - M_12 - M_20 + 2 Q5 = P + w Q5` with the phase `P` and `w in {0, 1, 2}`.
//!    The pair-known values are authenticated without communication, and `w` is decoded from one verified
//!    truncation and a sacrificed degree-8 polynomial, using the gap the message window leaves above `P`
//!    (`P < Q5 / 2 + 2 Delta`). The authenticated `P` then enters the exact decryption of `modeb.rs`.
//!
//! No custodian contributes a value it alone knows to steps 2 to 5, so the remaining deviations are inside
//! verified gates or are rejected by a check whose outcome does not depend on the plaintext, the noise or the
//! masks. The message check, the fingerprints and the settlement decide in their own round. A lie about a
//! pair-known value of step 5 shows up as a MAC error in the masked opening of the wrap decode, and the MAC streams
//! are compared right after it, before the exact decryption of `modeb.rs` starts.

use super::*;
use dark_pouw::bonsai_ternary_pouw::{settle_q5_lift, Dec5Plan, IntWeight, H5, Q5, SAMPLE_CAP5};
use dark_pouw::coheld5::fp::{self as cf, next, prev, BatchCtx, BodyShare, DecCtx, Fingerprint, FpKey, HeldKey, PartialDec};
use dark_pouw::coheld5::gate::{strict_or_weakened, Checked, Policy, Reject};
use dark_pouw::coheld5::zq;
use dark_pouw::proof_freivalds::{signed_operand_digest, weight_digest_i8, Settled};
use dark_pouw::subring_ct_pt::JointRoundParams;
use dark_pouw::xof::Digest;

/// Scale and public shift of the wrap decode: `y = floor((z + WRAP_SHIFT) / 2^WRAP_SCALE) + c` lies in
/// `[3 w, 3 w + 2]` for every `P < Q5 / 2 + 2 Delta` and carry `c in {0, 1}` (`Hfhss.ActiveFhe.wrap_decode_window`),
/// and for the bit-dealt truncation's `c in {-1, 0}` on multiples of `2^WRAP_SCALE`
/// (`Hfhss.BitTruncation.wrap_decode_window_bits`).
pub const WRAP_SCALE: u32 = 38;
pub const WRAP_SHIFT: u64 = 107_374_182_400;
/// Truncation domain of the wrap decode: `0 < z + WRAP_SHIFT < 3 Q5 + WRAP_SHIFT < 2^WRAP_VB`.
const WRAP_VB: u32 = 42;

const _: () = assert!(3 * Q5 + WRAP_SHIFT < 1 << WRAP_VB);

/// `true` iff every `P < p_max` decodes to its `w` with any truncation error: `{0, 1}`, or `-1` on a multiple of
/// `2^WRAP_SCALE` (bit-dealt truncation). The lowest value is at `P = 0`, one less if that is a multiple; any later
/// multiple has a floor above it.
pub fn wrap_decode_ok(p_max: u64) -> bool {
    let c = 1u64 << WRAP_SCALE;
    (0..3u64).all(|w| {
        let base = WRAP_SHIFT + w * Q5;
        let lo = base / c - u64::from(base % c == 0);
        let hi = (WRAP_SHIFT + w * Q5 + p_max - 1) / c + 1;
        lo >= 3 * w && hi <= 3 * w + 2
    })
}

/// Decryption plan for the six-component noise (variance [`cf::NOISE_VAR`]), failure budget `2^-64` over
/// `entries`, and room for the wrap decode.
pub fn active_plan(w: &IntWeight, entries: usize) -> Dec5Plan {
    for db in 4..=36u32 {
        let tau = ((1u64 << db) / 4 - 1) as f64;
        let fail = cf::noise_tail_log2(w.col_l2sq_max, w.wmax, tau) + (entries.max(1) as f64).log2();
        if fail <= dark_pouw::bonsai_ternary_pouw::DEC5_FAIL_LOG2_MAX {
            let delta = 1u64 << db;
            let window = (H5 - delta / 2) / delta;
            let jr = JointRoundParams::new(Q5, db, window / 2);
            assert!(wrap_decode_ok(H5 + 2 * delta), "Delta = 2^{db} leaves no room for the wrap decode");
            let msg_abs_max = (-jr.msg_min()).min(jr.msg_max()) - 1;
            let x_l2_max = msg_abs_max as f64 / (w.col_l2sq_max as f64).sqrt();
            return Dec5Plan { jr, fail_log2: fail, msg_abs_max, x_l2_max };
        }
    }
    panic!("no Delta <= 2^36 meets the 2^-64 decryption failure budget for {}", w.name);
}

impl Party {
    /// Authenticated sharing of a value both `holders` know, without communication: `holders[0]` takes the value
    /// as its share with MAC share `(Delta_j + Delta_k) v`, `holders[1]` takes MAC share `Delta_i v`, the third
    /// custodian zero. A holder that uses another value leaves a MAC error carrying the key part it does not know
    /// (`Hfhss.ActiveFhe.known_auth_mac_sum`, `known_auth_forgery_le_one`).
    pub fn auth_known(&self, holders: [usize; 2], v: Option<&[u64]>, n: usize) -> Au {
        let (i, j) = (holders[0], holders[1]);
        assert!(i != j && i < 3 && j < 3);
        let k = 3 - i - j;
        let me = self.id;
        assert_eq!(v.is_some(), me != k, "custodian {me}: pair-known value held by the wrong custodians");
        if me == k {
            return Au::zeros(n);
        }
        let v = v.unwrap();
        assert_eq!(v.len(), n);
        if me == i {
            let kij = fp61_add(self.dk[j], self.dk[k]);
            Au { v: v.to_vec(), m: v.iter().map(|&x| fp61_mul(kij, x)).collect() }
        } else {
            Au { v: vec![0; n], m: v.iter().map(|&x| fp61_mul(self.dk[i], x)).collect() }
        }
    }

    fn pair_seed(&self, j: usize) -> Digest {
        assert_ne!(j, self.id);
        self.pair[j]
    }

    fn reject(&self, stage: &str, r: Reject) -> ! {
        panic!("custodian {}: {stage} rejected ({r:?})", self.id)
    }
}

fn policy(p: &Party) -> Policy {
    Policy { fingerprint: p.checks.fingerprint, freshness: true, settle: p.checks.settle }
}

/// One custodian's Mode B state for the checked `Q5` path.
pub struct ModeBActive {
    me: usize,
    k: usize,
    n: usize,
    key_id: Digest,
    w_digest: Digest,
    /// This custodian's key share `S_me` (`D_LWE5 x K`).
    pub s: Vec<i8>,
    /// `U_me = S_me W_int` (`D_LWE5 x N`).
    pub hint: Vec<i32>,
    fps: [Option<(Fingerprint, FpKey)>; 3],
    pub fingerprint_bytes: usize,
    /// Batches issued under this key: every batch gets fresh noise, pads, masks and `A`.
    batches: u64,
    rows_used: u64,
}

impl ModeBActive {
    pub fn new(p: &mut Party, w: &IntWeight) -> Self {
        let (me, k, n) = (p.id, w.k, w.n);
        let mut key_id = [0u8; 32];
        dark_nonlin::turboshake::turboshake256(b"bonsai27b-3proc/mode-b/key/v1", 0x1F, &mut key_id);
        let w_digest = weight_digest_i8(&w.w, k, n);
        let mut s = cf::key_share(&cf::key_component(&p.pair_seed(next(me)), me, &key_id, k), &cf::key_component(&p.pair_seed(prev(me)), me, &key_id, k));
        if p.fire("modeb_key") {
            // One coordinate off by one, used consistently in the body and the hint.
            s[0] += if s[0] < 2 { 1 } else { -1 };
        }
        let hint = cf::hint(&s, w);
        let mut fps: [Option<(Fingerprint, FpKey)>; 3] = [None, None, None];
        let mut fingerprint_bytes = 0;
        for owner in [next(me), prev(me)] {
            let other = 3 - owner - me;
            let held = HeldKey::derive(&p.pair_seed(owner), owner, me, &key_id, k);
            let key = FpKey::derive(&p.pair_seed(other), owner, &key_id, &w_digest, k, n);
            let fp = Fingerprint::build(&held, &key, w);
            fingerprint_bytes += fp.bytes();
            fps[owner] = Some((fp, key));
        }
        Self { me, k, n, key_id, w_digest, s, hint, fps, fingerprint_bytes, batches: 0, rows_used: 0 }
    }

    fn fp(&self, owner: usize) -> &(Fingerprint, FpKey) {
        self.fps[owner].as_ref().expect("co-held owner")
    }

    /// The next batch under this key. Every per-batch stream (noise, pads, masks) and `A` is bound to it, so no
    /// two encryptions reuse them.
    pub fn next_batch(&mut self, p: &Party, t_rows: usize, seed_a: &Digest) -> BatchCtx {
        // Every batch is `t_rows` Matrix-LWE samples under this key: charge them before any work.
        let used = self.rows_used.checked_add(t_rows as u64).filter(|&u| u <= SAMPLE_CAP5).unwrap_or_else(|| p.reject("mode-b sample budget", Reject::SampleBudget));
        self.rows_used = used;
        let batch = self.batches;
        self.batches += 1;
        BatchCtx { key_id: self.key_id, seed_a: *seed_a, batch, t: t_rows }
    }

    /// Step 2: from this custodian's `trunc_mod` shares `xq` of the authenticated limbs `x`, the message component
    /// it encrypts (`X_{me,next}`) and the one it co-holds (`X_{prev,me}`). Checks `sum X_ij = X mod Q5` before
    /// returning.
    pub fn message_components(&self, p: &mut Party, ctx: &BatchCtx, x: &Au, xq: &[u64]) -> (Vec<u64>, Vec<u64>) {
        let (me, len) = (self.me, xq.len());
        assert_eq!(x.len(), len);
        // Re-randomise: x'_me = x_me + pad(me -> next) - pad(prev -> me), so any two components are uniform.
        let out_pad = cf::pair_pad(&p.pair_seed(next(me)), ctx, &[b'x', me as u8], len);
        let in_pad = cf::pair_pad(&p.pair_seed(prev(me)), ctx, &[b'x', prev(me) as u8], len);
        let mut mine: Vec<u64> = (0..len).map(|i| zq::sub(zq::add(xq[i], out_pad[i]), in_pad[i])).collect();
        if p.fire("modeb_msg") {
            // A wrong message component, sent to `next` and used in this custodian's body share.
            mine[0] = zq::add(mine[0], 1);
        }
        let held = dec_w(&p.net.exchange(vec![(next(me), enc_w(&mine, 5))], &[prev(me)], Traffic::Online).pop().unwrap(), 5);
        assert_eq!(held.len(), len);
        if held.iter().any(|&v| v >= Q5) {
            p.reject("mode-b message component", Reject::Range);
        }
        // Authenticate X_{01}, X_{12}, X_{20} (X_{i,i+1} is known to i and i + 1).
        let mut sum = Au::zeros(len);
        for i in 0..3 {
            let v = if i == me { Some(&mine[..]) } else if next(i) == me { Some(&held[..]) } else { None };
            sum = sum.add(&p.auth_known([i, next(i)], v, len));
        }
        if p.checks.msg {
            let d = Au { v: vsub(&sum.v, &x.v), m: vsub(&sum.m, &x.m) };
            let q = Q5 as i64;
            let dealer = (p.call % 3) as usize;
            p.poly_check(&d, &[0, q, 2 * q, 3 * q], dealer, true, "msg_tuple");
            // The check only records MAC residuals; compare the streams now, before any body share is formed.
            p.flush();
        }
        (mine, held)
    }

    /// Two-plane (`Zm`) version of [`Self::message_components`]: checks `sum X_ij - X in {0, Q5, 2 Q5, 3 Q5}` in both
    /// planes via [`Party::poly_check2`] before any body share exists.
    pub fn message_components_zm(&self, p: &mut Party, ctx: &BatchCtx, x: &super::rnsgates::Au2, xq: &[u64]) -> (Vec<u64>, Vec<u64>) {
        use super::rnsgates::Au2;
        use dark_nonlin::rns_trunc::m61_sub;
        let (me, len) = (self.me, xq.len());
        assert_eq!(x.len(), len);
        let out_pad = cf::pair_pad(&p.pair_seed(next(me)), ctx, &[b'x', me as u8], len);
        let in_pad = cf::pair_pad(&p.pair_seed(prev(me)), ctx, &[b'x', prev(me) as u8], len);
        let mut mine: Vec<u64> = (0..len).map(|i| zq::sub(zq::add(xq[i], out_pad[i]), in_pad[i])).collect();
        if p.fire("modeb_msg") {
            mine[0] = zq::add(mine[0], 1);
        }
        let held = dec_w(&p.net.exchange(vec![(next(me), enc_w(&mine, 5))], &[prev(me)], Traffic::Online).pop().unwrap(), 5);
        assert_eq!(held.len(), len);
        if held.iter().any(|&v| v >= Q5) {
            p.reject("mode-b message component", Reject::Range);
        }
        let mut sum = Au2::zeros(len);
        let zeros = vec![0i128; len];
        let mine_i: Vec<i128> = mine.iter().map(|&v| v as i128).collect();
        let held_i: Vec<i128> = held.iter().map(|&v| v as i128).collect();
        for i in 0..3 {
            let vals = if i == me { &mine_i } else if next(i) == me { &held_i } else { &zeros };
            sum = sum.add(&p.pair_value(i, next(i), vals));
        }
        if p.checks.msg {
            let d = Au2 {
                p: Au { v: vsub(&sum.p.v, &x.p.v), m: vsub(&sum.p.m, &x.p.m) },
                q: Au {
                    v: sum.q.v.iter().zip(&x.q.v).map(|(&a, &b)| m61_sub(a, b)).collect(),
                    m: sum.q.m.iter().zip(&x.q.m).map(|(&a, &b)| m61_sub(a, b)).collect(),
                },
            };
            let q = Q5 as i64;
            let dealer = (p.call % 3) as usize;
            p.poly_check2(&d, &[0, q, 2 * q, 3 * q], dealer, "msg_tuple", true);
            p.flush();
        }
        (mine, held)
    }

    /// Step 3: body share under this custodian's key, broadcast to the peers and the miner, the peers' body shares
    /// fingerprint-checked, the ciphertext assembled from checked shares, and the miner's product settled.
    #[allow(clippy::too_many_arguments)]
    pub fn encrypt_and_settle(&self, p: &mut Party, ctx: &BatchCtx, a: &[u64], delta: u64, w: &IntWeight, x_mine: &[u64], x_held: &[u64]) -> MinerProduct {
        let (me, k) = (self.me, self.k);
        let t = ctx.t;
        let e = [next(me), prev(me)].map(|c| cf::noise_component(&p.pair_seed(c), ctx, me, k));
        let pi = [cf::body_mask(&p.pair_seed(prev(me)), ctx, me, k), cf::body_mask(&p.pair_seed(next(me)), ctx, next(me), k)];
        let mut own = cf::body_share(me, ctx, a, &self.s, k, delta, x_mine, [&e[0], &e[1]], [&pi[0], &pi[1]]);
        if p.fire("modeb_body") {
            own.body[0] = (own.body[0] + (1 << 20)) % Q5;
        }
        let ob = enc_w(&own.body, 5);
        p.net.miner.as_mut().expect("miner link").send(&ob).expect("miner send");
        let r = p.net.exchange(vec![(next(me), ob.clone()), (prev(me), ob)], &[next(me), prev(me)], Traffic::Online);
        let bodies: Vec<BodyShare> = [next(me), prev(me)].iter().zip(r).map(|(&o, b)| BodyShare { owner: o, ctx: *ctx, body: dec_w(&b, 5) }).collect();
        // My half for owner `o` goes to `o`'s other co-holder.
        let halves: Vec<Vec<u64>> = bodies
            .iter()
            .map(|m| {
                let (fp, key) = self.fp(m.owner);
                let x_comp = if next(m.owner) == me { Some(x_held) } else { None };
                let e_c = cf::noise_component(&p.pair_seed(m.owner), ctx, m.owner, k);
                let mask_c = cf::body_mask_part(&p.pair_seed(m.owner), ctx, m.owner, me, k);
                cf::body_half(fp, key, a, t, delta, x_comp, &e_c, &mask_c)
            })
            .collect();
        let other = |o: usize| 3 - o - me;
        let r = p.net.exchange(bodies.iter().zip(&halves).map(|(m, h)| (other(m.owner), enc_w(h, 5))).collect(), &[other(bodies[0].owner), other(bodies[1].owner)], Traffic::Online);
        let pol = policy(p);
        let mut checked: Vec<Checked<BodyShare>> = Vec::new();
        for ((m, mine), peer) in bodies.into_iter().zip(&halves).zip(r) {
            let key = &self.fp(m.owner).1;
            match cf::verify_body(&pol, ctx, ctx, m, key, mine, &dec_w(&peer, 5)) {
                Ok(c) => checked.push(c),
                Err(e) => p.reject("mode-b body share", e),
            }
        }
        strict_or_weakened(&pol, &checked.iter().collect::<Vec<_>>()).unwrap_or_else(|e| p.reject("mode-b body share", e));
        let mut b_body = own.body.clone();
        for c in &checked {
            b_body = zq::add_vec(&b_body, &c.value().body);
        }
        let b_c: Vec<i64> = b_body.iter().map(|&v| zq::center(v)).collect();
        // The miner's product, lift and context binding.
        let miner = p.net.miner.as_mut().expect("miner link");
        let reply = miner.recv().expect("miner recv");
        let (y5, z, root) = decode_settle_claim(&reply, t, w.n);
        let settled = if p.checks.settle {
            Some(settle_q5_lift(&b_c, w, &y5, &z, t, &root).unwrap_or_else(|| p.reject("mode-b miner product", Reject::Settlement)))
        } else {
            None
        };
        MinerProduct { b_c, y5, settled }
    }

    /// Steps 4 and 5: this custodian's partial decryption, the peers' checked, and the authenticated phase
    /// `P = Delta (m + bias) + e + offset` (`T x N`, exact, in `[0, Q5 / 2 + 2 Delta)`).
    pub fn decrypt_phase(&self, p: &mut Party, ctx: &BatchCtx, a: &[u64], prod: &MinerProduct, jr: &JointRoundParams) -> Au {
        let (me, n) = (self.me, self.n);
        let t = ctx.t;
        let dctx = DecCtx { batch: *ctx, ct_digest: signed_operand_digest(&prod.b_c, t, self.k, H5), w_digest: self.w_digest };
        // Only a settled product is decrypted; the weakened `settle` checker takes the miner's word.
        let y5: &[i64] = match &prod.settled {
            Some(s) => {
                let st = s.statement();
                if st.a_digest != dctx.ct_digest || st.w_digest != dctx.w_digest || st.m != t || st.n != n {
                    p.reject("mode-b settlement statement", Reject::Settlement);
                }
                s.value()
            }
            None => {
                assert!(!p.checks.settle);
                &prod.y5
            }
        };
        // `owner`'s mask component co-held with `with`, from the seed of the pair {owner, with} (this custodian is one of them).
        let rho = |p: &Party, owner: usize, with: usize| cf::mask_component(&p.pair_seed(if owner == me { with } else { owner }), &dctx, owner, n);
        let (r_nx, r_pv) = (rho(p, me, next(me)), rho(p, me, prev(me)));
        let mut own = cf::partial_dec(me, &dctx, a, &self.hint, n, [&r_nx, &r_pv]);
        if p.fire("modeb_dec") {
            own.d[0] = (own.d[0] + 16 * jr.delta()) % Q5;
        }
        // Selective-failure probe: a shift of `k Delta / 8` in one entry. The decoder sees only noise plus shift,
        // so the acceptance of a check after decryption, as a function of `k`, is its dependence on the noise.
        if let Some(class) = p.tamper.clone().filter(|c| c.starts_with("modeb_dec_eighths:")) {
            let k: u64 = class["modeb_dec_eighths:".len()..].parse().expect("modeb_dec_eighths:<k>");
            if p.fire(&class) {
                own.d[0] = (own.d[0] + k * jr.delta() / 8) % Q5;
            }
        }
        let od = enc_w(&own.d, 5);
        let r = p.net.exchange(vec![(next(me), od.clone()), (prev(me), od)], &[next(me), prev(me)], Traffic::Online);
        let partials: Vec<PartialDec> = [next(me), prev(me)].iter().zip(r).map(|(&o, b)| PartialDec { owner: o, ctx: dctx, d: dec_w(&b, 5) }).collect();
        let halves: Vec<Vec<u64>> = partials
            .iter()
            .map(|m| {
                let (fp, key) = self.fp(m.owner);
                cf::dec_half(fp, key, a, t, &rho(p, m.owner, m.owner))
            })
            .collect();
        let other = |o: usize| 3 - o - me;
        let r = p.net.exchange(partials.iter().zip(&halves).map(|(m, h)| (other(m.owner), enc_w(h, 5))).collect(), &[other(partials[0].owner), other(partials[1].owner)], Traffic::Online);
        let pol = policy(p);
        let mut checked: Vec<Checked<PartialDec>> = Vec::new();
        for ((m, mine), peer) in partials.into_iter().zip(&halves).zip(r) {
            let (fp, key) = self.fp(m.owner);
            match cf::verify_partial(&pol, &dctx, &dctx, m, fp, key, mine, &dec_w(&peer, 5)) {
                Ok(c) => checked.push(c),
                Err(e) => p.reject("mode-b partial decryption", e),
            }
        }
        strict_or_weakened(&pol, &checked.iter().collect::<Vec<_>>()).unwrap_or_else(|e| p.reject("mode-b partial decryption", e));
        // Public V = Y5 + offset + sum_p d_p (mod Q5).
        let off = jr.offset() % Q5;
        let v_pub: Vec<u64> = (0..t * n)
            .map(|i| {
                let s = checked.iter().fold(own.d[i], |acc, c| zq::add(acc, c.value().d[i]));
                zq::add(zq::add(zq::from_i64(y5[i]), off), s)
            })
            .collect();
        // Pair masks: M_{i,i+1} = rho_i^(i+1) + rho_{i+1}^(i), known to i and i + 1.
        let m_with = |p: &Party, c: usize| -> Vec<u64> {
            let (lo, hi) = if next(me) == c { (me, c) } else { (c, me) };
            zq::add_vec(&rho(p, lo, hi), &rho(p, hi, lo))
        };
        let len = t * n;
        // R1 = V - M_01 mod Q5 (pair {0, 1}); M_12 (pair {1, 2}); M_20 (pair {2, 0}).
        let r1 = if me == 0 || me == 1 { Some(zq::sub_vec(&v_pub, &m_with(p, 1 - me))) } else { None };
        let m12 = if me == 1 || me == 2 { Some(m_with(p, 3 - me)) } else { None };
        let m20 = if me == 2 || me == 0 { Some(m_with(p, 2 - me)) } else { None };
        let a1 = p.auth_known([0, 1], r1.as_deref(), len);
        let a2 = p.auth_known([1, 2], m12.as_deref(), len);
        let a3 = p.auth_known([2, 0], m20.as_deref(), len);
        let z = Au { v: (0..len).map(|i| fp61_sub(fp61_sub(a1.v[i], a2.v[i]), a3.v[i])).collect(), m: (0..len).map(|i| fp61_sub(fp61_sub(a1.m[i], a2.m[i]), a3.m[i])).collect() };
        let z = p.add_const(&z, 2 * Q5);
        let y = p.trunc_v(&p.add_const(&z, WRAP_SHIFT), WRAP_VB, WRAP_SCALE, false, None);
        let wpoly = super::vgates::interp_coeffs(&(0..9).map(|v| (v, v / 3)).collect::<Vec<_>>());
        let dealer = (p.call % 3) as usize;
        let wrap = p.poly_core(&y, &wpoly, dealer, true, "wrap_tuple");
        // A holder that lied about a pair-known value left a MAC error in the opening of `z + WRAP_SHIFT`; compare
        // the MAC streams now rather than at the next stage boundary.
        p.flush();
        Au { v: (0..len).map(|i| fp61_sub(z.v[i], fp61_mul(Q5, wrap.v[i]))).collect(), m: (0..len).map(|i| fp61_sub(z.m[i], fp61_mul(Q5, wrap.m[i]))).collect() }
    }

    /// Two-plane (`Zm`) version of [`Self::decrypt_phase`]: authenticates the pair-known `Q5` masks in both planes
    /// and decodes the wrap quotient `w in {0, 1, 2}` via a 64-bucket `F = 0` [`Party::spline_rns`] step table
    /// (`Q5 / 2^36 = 11.23`, `H5 / 2^36 = 5.61`, leaving >= 3-bucket margins between `w = 0, 1, 2`).
    pub fn decrypt_phase_zm(&self, p: &mut Party, ctx: &BatchCtx, a: &[u64], prod: &MinerProduct, jr: &JointRoundParams) -> super::rnsgates::Au2 {
        use super::rnsgates::Au2;
        use super::rnsspline::PointCheck;
        use dark_nonlin::rns_trunc::{m61_mul, m61_sub};
        use dark_nonlin::vec_spline3pc::VecSplineTable;
        let (me, n) = (self.me, self.n);
        let t = ctx.t;
        let dctx = DecCtx { batch: *ctx, ct_digest: signed_operand_digest(&prod.b_c, t, self.k, H5), w_digest: self.w_digest };
        let y5: &[i64] = match &prod.settled {
            Some(s) => {
                let st = s.statement();
                if st.a_digest != dctx.ct_digest || st.w_digest != dctx.w_digest || st.m != t || st.n != n {
                    p.reject("mode-b settlement statement", Reject::Settlement);
                }
                s.value()
            }
            None => {
                assert!(!p.checks.settle);
                &prod.y5
            }
        };
        let rho = |p: &Party, owner: usize, with: usize| cf::mask_component(&p.pair_seed(if owner == me { with } else { owner }), &dctx, owner, n);
        let (r_nx, r_pv) = (rho(p, me, next(me)), rho(p, me, prev(me)));
        let mut own = cf::partial_dec(me, &dctx, a, &self.hint, n, [&r_nx, &r_pv]);
        if p.fire("modeb_dec") {
            own.d[0] = (own.d[0] + 16 * jr.delta()) % Q5;
        }
        if let Some(class) = p.tamper.clone().filter(|c| c.starts_with("modeb_dec_eighths:")) {
            let k: u64 = class["modeb_dec_eighths:".len()..].parse().expect("modeb_dec_eighths:<k>");
            if p.fire(&class) {
                own.d[0] = (own.d[0] + k * jr.delta() / 8) % Q5;
            }
        }
        let od = enc_w(&own.d, 5);
        let r = p.net.exchange(vec![(next(me), od.clone()), (prev(me), od)], &[next(me), prev(me)], Traffic::Online);
        let partials: Vec<PartialDec> = [next(me), prev(me)].iter().zip(r).map(|(&o, b)| PartialDec { owner: o, ctx: dctx, d: dec_w(&b, 5) }).collect();
        let halves: Vec<Vec<u64>> = partials
            .iter()
            .map(|m| {
                let (fp, key) = self.fp(m.owner);
                cf::dec_half(fp, key, a, t, &rho(p, m.owner, m.owner))
            })
            .collect();
        let other = |o: usize| 3 - o - me;
        let r = p.net.exchange(partials.iter().zip(&halves).map(|(m, h)| (other(m.owner), enc_w(h, 5))).collect(), &[other(partials[0].owner), other(partials[1].owner)], Traffic::Online);
        let pol = policy(p);
        let mut checked: Vec<Checked<PartialDec>> = Vec::new();
        for ((m, mine), peer) in partials.into_iter().zip(&halves).zip(r) {
            let (fp, key) = self.fp(m.owner);
            match cf::verify_partial(&pol, &dctx, &dctx, m, fp, key, mine, &dec_w(&peer, 5)) {
                Ok(c) => checked.push(c),
                Err(e) => p.reject("mode-b partial decryption", e),
            }
        }
        strict_or_weakened(&pol, &checked.iter().collect::<Vec<_>>()).unwrap_or_else(|e| p.reject("mode-b partial decryption", e));
        let off = jr.offset() % Q5;
        let v_pub: Vec<u64> = (0..t * n)
            .map(|i| {
                let s = checked.iter().fold(own.d[i], |acc, c| zq::add(acc, c.value().d[i]));
                zq::add(zq::add(zq::from_i64(y5[i]), off), s)
            })
            .collect();
        let m_with = |p: &Party, c: usize| -> Vec<u64> {
            let (lo, hi) = if next(me) == c { (me, c) } else { (c, me) };
            zq::add_vec(&rho(p, lo, hi), &rho(p, hi, lo))
        };
        let len = t * n;
        let zeros = vec![0i128; len];
        let r1: Vec<i128> = if me == 0 || me == 1 { zq::sub_vec(&v_pub, &m_with(p, 1 - me)).into_iter().map(|v| v as i128).collect() } else { zeros.clone() };
        let m12: Vec<i128> = if me == 1 || me == 2 { m_with(p, 3 - me).into_iter().map(|v| v as i128).collect() } else { zeros.clone() };
        let m20: Vec<i128> = if me == 2 || me == 0 { m_with(p, 2 - me).into_iter().map(|v| v as i128).collect() } else { zeros };
        let a1 = p.pair_value(0, 1, &r1);
        let a2 = p.pair_value(1, 2, &m12);
        let a3 = p.pair_value(2, 0, &m20);
        let z = Au2 {
            p: Au {
                v: (0..len).map(|i| fp61_sub(fp61_sub(a1.p.v[i], a2.p.v[i]), a3.p.v[i])).collect(),
                m: (0..len).map(|i| fp61_sub(fp61_sub(a1.p.m[i], a2.p.m[i]), a3.p.m[i])).collect(),
            },
            q: Au {
                v: (0..len).map(|i| m61_sub(m61_sub(a1.q.v[i], a2.q.v[i]), a3.q.v[i])).collect(),
                m: (0..len).map(|i| m61_sub(m61_sub(a1.q.m[i], a2.q.m[i]), a3.q.m[i])).collect(),
            },
        };
        let z = p.add_const2(&z, 2 * Q5 as i128);
        let wrap_tab = [VecSplineTable {
            k_bits: 6,
            frac_bits: 0,
            degree: 0,
            out_bits: 0,
            x_min: -2.0,
            width: 64.0,
            c: vec![(0..64).map(|b| if b < 11 { 0 } else if b < 22 { 1 } else { 2 }).collect()],
        }];
        let wrap_spec = SplineSpec { tables: &wrap_tab, tab_of: None, in_frac: 36, val_bits: 42 };
        let wrap = p.spline_rns(&wrap_spec, &z, PointCheck::Hint);
        p.flush();
        Au2 {
            p: Au {
                v: (0..len).map(|i| fp61_sub(z.p.v[i], fp61_mul(Q5, wrap.p.v[i]))).collect(),
                m: (0..len).map(|i| fp61_sub(z.p.m[i], fp61_mul(Q5, wrap.p.m[i]))).collect(),
            },
            q: Au {
                v: (0..len).map(|i| m61_sub(z.q.v[i], m61_mul(Q5, wrap.q.v[i]))).collect(),
                m: (0..len).map(|i| m61_sub(z.q.m[i], m61_mul(Q5, wrap.q.m[i]))).collect(),
            },
        }
    }
}

/// The ciphertext a custodian assembled from checked body shares, and the miner's product for it.
pub struct MinerProduct {
    pub b_c: Vec<i64>,
    y5: Vec<i64>,
    settled: Option<Settled<Vec<i64>>>,
}

/// Miner reply: settled `Y5` (centered, `T x N`), the lift `Z` and the job root, in one frame.
pub fn encode_settle_claim(y5: &[i64], z: &[i32], root: &Digest) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 * y5.len() + 4 * z.len() + 32);
    for &v in y5 {
        out.extend_from_slice(&v.to_le_bytes());
    }
    for &v in z {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out.extend_from_slice(root);
    out
}

fn decode_settle_claim(b: &[u8], t: usize, n: usize) -> (Vec<i64>, Vec<i32>, Digest) {
    assert_eq!(b.len(), 12 * t * n + 32, "miner reply length");
    let y5 = b[..8 * t * n].chunks_exact(8).map(|c| i64::from_le_bytes(c.try_into().unwrap())).collect();
    let z = b[8 * t * n..12 * t * n].chunks_exact(4).map(|c| i32::from_le_bytes(c.try_into().unwrap())).collect();
    (y5, z, b[12 * t * n..].try_into().unwrap())
}
