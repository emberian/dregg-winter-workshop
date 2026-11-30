//! Secret weights: 2-of-3 replicated sharing of a weight matrix, products against authenticated activations, and one
//! batched Freivalds check per batch of products.
//!
//! ## Security model
//! Three custodians, at most one corrupt, actively malicious, security with abort (the model of [`super`]). The model
//! owner (the client process in the benches) is honest towards its own weights and deals them once, offline.
//!
//! - **Dealing.** `W = W_0 + W_1 + W_2` over `Fp61` with `W_0`, `W_1` uniform (expanded from two fresh owner seeds)
//!   and `W_2 = W - W_0 - W_1`. Custodian `p` receives `W_p` and `W_{p+1}`: custodian 0 the two seeds, custodian 1
//!   seed 1 and `W_2`, custodian 2 `W_2` and seed 0. Any two of `W_0, W_1, W_2` are uniform and independent, so one
//!   custodian's view of the weights is uniform whatever `W` is (`lean/Hfhss/RssWeights.lean`, `rss_view_bijective`;
//!   computationally, since two shares are PRG expansions). The custodian keeps `W_p` and `S_p = W_p + W_{p+1}`.
//! - **Product** ([`Party::rss_matmul`]), for authenticated additive shares `X = X_0 + X_1 + X_2` (`t x k`):
//!   1. each custodian re-randomizes its value share with a zero sharing from the pair seeds,
//!      `X'_p = X_p + F(s_{p,p+1}) - F(s_{p+2,p})`, and sends `X'_p` to `p - 1`. Custodian `p` then holds `X'_p` and
//!      `X'_{p+1}`; `X'_{p+1}` is masked by `F(s_{p+1,p+2})`, which `p` does not hold. Before the zero sharing a
//!      share can be `0` (outputs of the pair primitives are held by two custodians only), and two of the raw shares
//!      would then be the whole activation.
//!   2. locally `Z_p = X'_p S_p^T + X'_{p+1} W_p^T`. Over the three custodians these are the nine cross terms
//!      `X'_i W_j` once each, so `sum_p Z_p = X W` (`rss_local_product_sum`).
//!   3. `Z_p` plus a second zero sharing is authenticated by [`Party::auth3`] (`t x n` elements per custodian, one
//!      round). Before this step `Z_p` is a function of `p`'s own view, and later primitives hand shares to peers in
//!      clear ([`Party::to_pair`]), which would show `X'_p W_p + ...` to a neighbour without the second mask.
//!
//!   Online traffic is `t (k + n)` elements per custodian per product, independent of the weight size `n k`.
//!   Nothing in steps 1-3 is checked: a corrupt custodian can forward a wrong `X'`, use a wrong weight copy or
//!   authenticate a wrong `Z_p`, and the authenticated output is then `X W + E` for an `E` of its choice.
//! - **Check** ([`RssBatch::verify`]), before anything computed from the outputs is opened. A coin committed before
//!   the batch's first product ([`Party::coin_commit`]) is revealed after every output is authenticated, so it is
//!   independent of every `E`. It gives `s` (`t`) and one `r_j` (`n_j`) per product. Every custodian computes
//!   locally the authenticated `u_j = s^T X_j` and `w_j = W_j r_j` (the MAC of a replicated share is local:
//!   `Delta_{p+2} W_p + Delta_{p+1} S_p` over `p` sums to `Delta W`, `rss_weight_mac_sum`), one Beaver inner product
//!   gives `sum_j u_j . w_j`, and the zero test checks it against the linear `sum_j s^T Z_j r_j`. The tested value
//!   is `-sum_j s^T E_j r_j`. If some `E_j != 0` it vanishes with probability `<= 2 / p61` over the coin
//!   (`freivalds_batch_count`), and the MAC of the opened zero cannot be forged except with probability `1 / p61`
//!   (`mac_stream_forgery_fp61`). The weight's MAC uses each custodian's own copies: a custodian that uses a wrong
//!   copy `W_p + delta` in its check shifts the value of `w_j` without the `Delta_p` part of its MAC, which only the
//!   other holders add (`rss_weight_copy_residual`). Its product cannot follow the same wrong copy everywhere: the
//!   other holder of `W_p` computes `X'_{p+2} W_p` with the dealt copy, so the zero test's value is
//!   `s^T X'_{p+2} delta r`, not zero, as well (the `rss_weight_copy` row).
//!
//! Who learns what: a custodian sees its two weight shares (uniform), the masked `X'_{p+1}` (uniform given its view),
//! the `auth3` openings (uniform), the coin (public), and in the check the re-randomized hand-offs from dealer 0, the
//! Beaver openings (dealt masks) and the zero test's re-randomized MAC share (`rss_full_view_same_law`). The client sees only what the enclosing
//! protocol opens to it. A corrupt custodian can make the run abort; whether it aborts depends on the coin and on its
//! own deviation, not on the secret inputs.

use super::*;
use dark_nonlin::field61::fp61_pow;

/// Elements per PRG chunk of an expanded weight share (each chunk is its own `Stream` call index).
const CHUNK: usize = 1 << 16;

/// Expand a weight share of `len` elements from an owner seed (chunked, so the expansion runs in parallel).
pub fn expand_share(seed: &[u8; 32], len: usize) -> Vec<u64> {
    let chunks = par_map(len.div_ceil(CHUNK), |c| Stream::new(seed, "rss/weight-share", c as u64).fps(CHUNK.min(len - c * CHUNK)));
    let mut out = Vec::with_capacity(len);
    for c in chunks {
        out.extend_from_slice(&c);
    }
    out
}

/// The owner's dealing of one weight matrix: two seeds and the explicit third share.
pub struct RssDeal {
    pub n: usize,
    pub k: usize,
    pub seeds: [[u8; 32]; 2],
    pub w2: Vec<u64>,
}

impl RssDeal {
    /// `w`: the secret matrix in `Fp61`, `n x k` row-major (row `j` is output `j`). `seeds` must be fresh uniform.
    pub fn new(w: &[u64], n: usize, k: usize, seeds: [[u8; 32]; 2]) -> Self {
        assert_eq!(w.len(), n * k);
        let (w0, w1) = (expand_share(&seeds[0], n * k), expand_share(&seeds[1], n * k));
        let w2 = (0..n * k).map(|i| fp61_sub(fp61_sub(w[i], w0[i]), w1[i])).collect();
        Self { n, k, seeds, w2 }
    }

    /// The message to custodian `p`: header `[n, k]`, then `p`'s two components in the order `W_p, W_{p+1}`, each a
    /// tag byte (`0` seed, `1` explicit) and its body.
    pub fn message(&self, p: usize) -> Vec<u8> {
        let mut m = enc_u64(&[self.n as u64, self.k as u64]);
        for j in [p, (p + 1) % 3] {
            if j == 2 {
                m.push(1);
                m.extend_from_slice(&enc_u64(&self.w2));
            } else {
                m.push(0);
                m.extend_from_slice(&self.seeds[j]);
            }
        }
        m
    }
}

/// Custodian `p`'s replicated share of a secret weight matrix (`n x k`): `W_p` and `S_p = W_p + W_{p+1}`.
pub struct RssWeight {
    pub n: usize,
    pub k: usize,
    pub w: Vec<u64>,
    pub s: Vec<u64>,
}

impl RssWeight {
    /// Parse [`RssDeal::message`]. Errors on a malformed message (wrong length or tag).
    pub fn from_message(msg: &[u8]) -> Result<Self, String> {
        if msg.len() < 16 {
            return Err("rss weight message: short header".into());
        }
        let hdr = dec_u64(&msg[..16]);
        let (n, k) = (hdr[0] as usize, hdr[1] as usize);
        let len = n.checked_mul(k).ok_or("rss weight message: n k overflows")?;
        let mut off = 16;
        let mut comp = || -> Result<Vec<u64>, String> {
            let tag = *msg.get(off).ok_or("rss weight message: missing component")?;
            off += 1;
            match tag {
                0 => {
                    let seed: [u8; 32] = msg.get(off..off + 32).ok_or("rss weight message: short seed")?.try_into().unwrap();
                    off += 32;
                    Ok(expand_share(&seed, len))
                }
                1 => {
                    let body = msg.get(off..off + 8 * len).ok_or("rss weight message: short explicit share")?;
                    off += 8 * len;
                    let v = dec_u64(body);
                    if v.iter().any(|&x| x >= P61) {
                        return Err("rss weight message: share element not reduced".into());
                    }
                    Ok(v)
                }
                t => Err(format!("rss weight message: unknown component tag {t}")),
            }
        };
        let w = comp()?;
        let wn = comp()?;
        if off != msg.len() {
            return Err(format!("rss weight message: {} trailing bytes", msg.len() - off));
        }
        let s = vadd(&w, &wn);
        Ok(Self { n, k, w, s })
    }
}

/// `y = x a^T + x2 b^T` for `x`, `x2` (`t x k`) and `a`, `b` (`n x k`), over `Fp61`. Each weight row is streamed
/// once per block of [`TB`] tokens (the activations are transposed so that block is contiguous); lazy reduction:
/// 16 steps of two products below `2^122` each stay below `2^127`.
pub fn gemm2_nt(x: &[u64], a: &[u64], x2: &[u64], b: &[u64], t: usize, k: usize, n: usize) -> Vec<u64> {
    assert!(x.len() == t * k && x2.len() == t * k && a.len() == n * k && b.len() == n * k);
    let tp = t.div_ceil(TB) * TB;
    // `xt[c * tp + r] = x[r][c]`, zero-padded to a whole number of token blocks.
    let transpose = |m: &[u64]| -> Vec<u64> {
        let mut o = vec![0u64; k * tp];
        for r in 0..t {
            for c in 0..k {
                o[c * tp + r] = m[r * k + c];
            }
        }
        o
    };
    let (xt, x2t) = (transpose(x), transpose(x2));
    // A block of NB weight rows is produced together, one KC-column slice at a time, so the slice of the
    // activations (KC x tp x 16 bytes) stays in cache for all NB rows instead of being re-read for each row.
    const NB: usize = 16;
    const KC: usize = 512;
    let blocks = par_map(n.div_ceil(NB), |cb| {
        let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
        let nb = n1 - n0;
        let mut res = vec![0u64; nb * tp];
        for k0 in (0..k).step_by(KC) {
            let k1 = (k0 + KC).min(k);
            for jj in 0..nb {
                let j = n0 + jj;
                let (ar, br) = (&a[j * k..(j + 1) * k], &b[j * k..(j + 1) * k]);
                for r0 in (0..tp).step_by(TB) {
                    let mut part = [0u64; TB];
                    let mut c0 = k0;
                    while c0 < k1 {
                        let c1 = (c0 + 16).min(k1);
                        let mut acc = [0u128; TB];
                        for c in c0..c1 {
                            let (av, bv) = (ar[c] as u128, br[c] as u128);
                            let (xs, x2s) = (&xt[c * tp + r0..c * tp + r0 + TB], &x2t[c * tp + r0..c * tp + r0 + TB]);
                            for q in 0..TB {
                                acc[q] += xs[q] as u128 * av + x2s[q] as u128 * bv;
                            }
                        }
                        for q in 0..TB {
                            part[q] = fp61_add(part[q], fp61_reduce128(acc[q]));
                        }
                        c0 = c1;
                    }
                    for q in 0..TB {
                        res[jj * tp + r0 + q] = fp61_add(res[jj * tp + r0 + q], part[q]);
                    }
                }
            }
        }
        let mut out = vec![0u64; t * nb];
        for jj in 0..nb {
            for r in 0..t {
                out[r * nb + jj] = res[jj * tp + r];
            }
        }
        out
    });
    let mut y = vec![0u64; t * n];
    for (cb, blk) in blocks.into_iter().enumerate() {
        let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
        for r in 0..t {
            y[r * n + n0..r * n + n1].copy_from_slice(&blk[r * (n1 - n0)..(r + 1) * (n1 - n0)]);
        }
    }
    y
}

/// Token block of [`gemm2_nt`].
const TB: usize = 4;

/// `(a^T r, b^T r)` for `a`, `b` (`n x k`) and `r` (`n`): the `k`-vectors `sum_j r_j a_j`.
fn gemv2_t(a: &[u64], b: &[u64], r: &[u64], n: usize, k: usize) -> (Vec<u64>, Vec<u64>) {
    const KB: usize = 256;
    let parts = par_map(k.div_ceil(KB), |cb| {
        let (k0, k1) = (cb * KB, ((cb + 1) * KB).min(k));
        let w = k1 - k0;
        let (mut ra, mut rb) = (vec![0u64; w], vec![0u64; w]);
        let (mut aa, mut ab) = (vec![0u128; w], vec![0u128; w]);
        for j in 0..n {
            let rj = r[j] as u128;
            for c in 0..w {
                aa[c] += a[j * k + k0 + c] as u128 * rj;
                ab[c] += b[j * k + k0 + c] as u128 * rj;
            }
            if j % 32 == 31 || j == n - 1 {
                for c in 0..w {
                    ra[c] = fp61_add(ra[c], fp61_reduce128(aa[c]));
                    rb[c] = fp61_add(rb[c], fp61_reduce128(ab[c]));
                    aa[c] = 0;
                    ab[c] = 0;
                }
            }
        }
        (ra, rb)
    });
    let (mut ya, mut yb) = (Vec::with_capacity(k), Vec::with_capacity(k));
    for (ra, rb) in parts {
        ya.extend(ra);
        yb.extend(rb);
    }
    (ya, yb)
}

/// `s^T M` for `M` (`t x k`).
fn vec_mat(s: &[u64], m: &[u64], t: usize, k: usize) -> Vec<u64> {
    let mut out = vec![0u64; k];
    for i in 0..t {
        for c in 0..k {
            out[c] = fp61_add(out[c], fp61_mul(s[i], m[i * k + c]));
        }
    }
    out
}

/// `s^T M r` for `M` (`t x n`).
fn bilin(s: &[u64], m: &[u64], r: &[u64], t: usize, n: usize) -> u64 {
    let mut acc = 0u64;
    for i in 0..t {
        let mut row = 0u64;
        for j in 0..n {
            row = fp61_add(row, fp61_mul(m[i * n + j], r[j]));
        }
        acc = fp61_add(acc, fp61_mul(s[i], row));
    }
    acc
}

impl Party {
    /// Zero-sharing term of call `c`: `F(s_{p,p+1}) - F(s_{p+2,p})` (sums to `0` over the custodians).
    fn rss_zero(&self, label: &str, c: u64, len: usize) -> Vec<u64> {
        let (nx, pv) = ((self.id + 1) % 3, (self.id + 2) % 3);
        vsub(&Stream::new(&self.pair[nx], label, c).fps(len), &Stream::new(&self.pair[pv], label, c).fps(len))
    }

    /// Authenticated shares of `X W^T` for authenticated `x` (`t x k`) and the secret `w` (`n x k`); unchecked until
    /// the enclosing [`RssBatch::verify`] (module doc). The flag is the `rss_weight_copy` deviation (this custodian
    /// computed with a wrong copy of `W_p`, and its check must use the same copy).
    fn rss_matmul(&mut self, x: &Au, w: &RssWeight, t: usize) -> (Au, bool) {
        let (n, k) = (w.n, w.k);
        assert_eq!(x.len(), t * k, "rss_matmul: activation is not t x k");
        let c = self.call;
        self.call += 1;
        let (nx, pv) = ((self.id + 1) % 3, (self.id + 2) % 3);
        let xr = vadd(&x.v, &self.rss_zero("rss/x-zero", c, t * k));
        let mut send = xr.clone();
        if self.fire("rss_forward") {
            send[0] = fp61_add(send[0], TAMPER_DELTA);
        }
        let xn = dec_u64(&self.net.exchange(vec![(pv, enc_u64(&send))], &[nx], Traffic::Online).pop().unwrap());
        assert_eq!(xn.len(), t * k, "rss_matmul: forwarded share has the wrong length");
        assert!(xn.iter().all(|&v| v < P61), "rss_matmul: forwarded share element not reduced mod p61");
        let bad_copy = self.fire("rss_weight_copy");
        // `rss_weight_copy_product`: the wrong copy in the product only; the check then uses the dealt one.
        let bad_product = self.fire("rss_weight_copy_product");
        let tampered: (Vec<u64>, Vec<u64>);
        let (ws, ss): (&[u64], &[u64]) = if bad_copy || bad_product {
            let (mut wt, mut st) = (w.w.clone(), w.s.clone());
            wt[0] = fp61_add(wt[0], TAMPER_DELTA);
            st[0] = fp61_add(st[0], TAMPER_DELTA);
            tampered = (wt, st);
            (&tampered.0, &tampered.1)
        } else {
            (&w.w, &w.s)
        };
        let mut z = vadd(&gemm2_nt(&xr, ss, &xn, ws, t, k, n), &self.rss_zero("rss/z-zero", c, t * n));
        if self.fire("rss_local") {
            z[0] = fp61_add(z[0], TAMPER_DELTA);
        }
        (self.auth3(&z), bad_copy)
    }

}

impl Party {
    /// A secret weight vector (`w.n = 1`) as authenticated 3-way shares, with no communication: value share `W_p`,
    /// MAC share `Delta_{p+2} W_p + Delta_{p+1} S_p` (`rss_weight_mac_sum`), both re-randomized by a fresh zero
    /// sharing, so any primitive may hand them to a peer. A custodian that uses a wrong copy of `W_p` here leaves the
    /// MAC residual `-Delta_p delta` (`rss_weight_copy_residual`), caught at the first opening of a value computed
    /// from it (`rss_vec_copy`).
    pub fn rss_au(&mut self, w: &RssWeight) -> Au {
        assert_eq!(w.n, 1, "rss_au: a weight vector is 1 x k");
        let c = self.call;
        self.call += 1;
        let me = self.id;
        let (d1, d2) = (self.dk[(me + 1) % 3], self.dk[(me + 2) % 3]);
        let (mut wv, mut sv) = (w.w.clone(), w.s.clone());
        if self.fire("rss_vec_copy") {
            wv[0] = fp61_add(wv[0], TAMPER_DELTA);
            sv[0] = fp61_add(sv[0], TAMPER_DELTA);
        }
        let k = w.k;
        let m: Vec<u64> = (0..k).map(|i| fp61_add(fp61_mul(d2, wv[i]), fp61_mul(d1, sv[i]))).collect();
        Au { v: vadd(&wv, &self.rss_zero("rss/vec-v", c, k)), m: vadd(&m, &self.rss_zero("rss/vec-m", c, k)) }
    }
}

/// One product of a batch: the authenticated input, the weight and the authenticated output.
struct Item<'w> {
    x: Au,
    w: &'w RssWeight,
    z: Au,
    t: usize,
    bad_copy: bool,
}

/// Products checked together by one Freivalds test ([`RssBatch::verify`]).
pub struct RssBatch<'w> {
    coin: ([u8; 32], [[u8; 32]; 3]),
    items: Vec<Item<'w>>,
}

impl<'w> RssBatch<'w> {
    /// Commit to the batch's coin before any product exists.
    pub fn new(p: &mut Party) -> Self {
        Self { coin: p.coin_commit("rss/freivalds"), items: Vec::new() }
    }

    /// [`Party::rss_matmul`], recorded for the check.
    pub fn matmul(&mut self, p: &mut Party, x: &Au, w: &'w RssWeight, t: usize) -> Au {
        let (z, bad_copy) = p.rss_matmul(x, w, t);
        self.items.push(Item { x: x.clone(), w, z: z.clone(), t, bad_copy });
        z
    }

    /// Reveal the coin, run the zero test of `sum_j s_j^T (X_j W_j^T - Z_j) r_j` and flush the MAC checks, so a
    /// wrong product aborts before anything computed from it is opened. Each product gets its own `s_j`, `r_j`.
    ///
    /// Every share this custodian hands to a peer (`s^T X` and `W^T r` to the Beaver pair, the zero test's MAC
    /// share) is first re-randomized, value and MAC alike, with a zero sharing from the pair seeds, so what `a`
    /// receives from `d` is masked by `F(s_{d+2,d})`, which `a` does not hold. Without it (`--weaken rss_mask`)
    /// custodian 1 reads custodian 0's shares of `W^T r`, `v_0 = W_0^T r` and `m_0 = Delta_2 v_0 + Delta_1 (v_0 +
    /// W_1^T r)`, and every entry gives it `Delta_1 = (m_0 - Delta_2 v_0) / (v_0 + W_1^T r)`, its own missing key
    /// part: the whole MAC key. The suite's `rss_curious` row runs exactly that computation on the bytes received.
    pub fn verify(self, p: &mut Party) -> VerifyReport {
        let n_coin: usize = self.items.iter().map(|it| it.t + it.w.n).sum();
        let coin = p.coin_reveal(self.coin, n_coin);
        if !p.checks.freivalds || self.items.is_empty() {
            p.flush();
            return VerifyReport { checked: 0, curious_delta: None };
        }
        let c = p.call;
        p.call += 1;
        let me = p.id;
        let (d1, d2) = (p.dk[(me + 1) % 3], p.dk[(me + 2) % 3]);
        let ktot: usize = self.items.iter().map(|it| it.w.k).sum();
        let mut u = Au { v: Vec::with_capacity(ktot), m: Vec::with_capacity(ktot) };
        let mut wr = Au { v: Vec::with_capacity(ktot), m: Vec::with_capacity(ktot) };
        let mut own_wr = Vec::with_capacity(ktot);
        let mut zsum = Au::zeros(1);
        let mut off = 0;
        for it in &self.items {
            let (t, n, k) = (it.t, it.w.n, it.w.k);
            let (s, r) = (&coin[off..off + t], &coin[off + t..off + t + n]);
            off += t + n;
            u.v.extend(vec_mat(s, &it.x.v, t, k));
            u.m.extend(vec_mat(s, &it.x.m, t, k));
            let (mut w_r, mut s_r) = gemv2_t(&it.w.w, &it.w.s, r, n, k);
            if it.bad_copy {
                // The deviating custodian of `rss_weight_copy` checks with the same wrong copy it computed with.
                w_r[0] = fp61_add(w_r[0], fp61_mul(TAMPER_DELTA, r[0]));
                s_r[0] = fp61_add(s_r[0], fp61_mul(TAMPER_DELTA, r[0]));
            }
            wr.m.extend((0..k).map(|c| fp61_add(fp61_mul(d2, w_r[c]), fp61_mul(d1, s_r[c]))));
            own_wr.extend_from_slice(&w_r);
            wr.v.extend(w_r);
            zsum.v[0] = fp61_add(zsum.v[0], bilin(s, &it.z.v, r, t, n));
            zsum.m[0] = fp61_add(zsum.m[0], bilin(s, &it.z.m, r, t, n));
        }
        if p.fire("rss_check_wr") {
            // A deviation inside the check only (the product is honest): a shifted value share of `W^T r`.
            wr.v[0] = fp61_add(wr.v[0], TAMPER_DELTA);
        }
        // One Beaver inner product `u . wr` with dealer 0 (both inputs handed to custodians 1, 2 first).
        const D: usize = 0;
        let (u, _) = p.rss_handoff(&u, D, c, "rss/check-u");
        let (wr, got) = p.rss_handoff(&wr, D, c, "rss/check-wr");
        // Honest-but-curious custodian 1 (`rss_curious`): solve the received shares for its missing key part.
        let curious_delta = match got {
            Some(g) if p.tamper.as_deref() == Some("rss_curious") && me == 1 => {
                let (v0, m0) = (g[0], g[ktot]);
                let den = fp61_add(v0, own_wr[0]);
                Some(fp61_mul(fp61_sub(m0, fp61_mul(d1, v0)), fp61_pow(den, P61 - 2)))
            }
            _ => None,
        };
        let dot = p.matmul_pair(D, &[u], &[wr], 1, ktot, 1, false).pop().unwrap();
        // The dealer's output share is zero, so `zsum` is subtracted under the original 3-way sharing.
        let mut diff = Au { v: vsub(&dot.v, &zsum.v), m: vsub(&dot.m, &zsum.m) };
        if p.checks.rss_mask {
            diff.m = vadd(&diff.m, &p.rss_zero("rss/check-diff-m", c, 1));
        }
        p.zero_test(&diff);
        p.flush();
        VerifyReport { checked: self.items.len(), curious_delta }
    }
}

/// What [`RssBatch::verify`] did: products checked, and the `rss_curious` probe's key candidate (custodian 1 only).
/// Read by the `rss_weights_3proc` bench; the layer binary ignores it.
#[allow(dead_code)]
pub struct VerifyReport {
    pub checked: usize,
    pub curious_delta: Option<u64>,
}

impl Party {
    /// [`Party::to_pair`] after a zero-shared re-randomization of the value and MAC shares (unless `--weaken
    /// rss_mask`). Returns the pair-held value and, at `a`, the raw shares it received from `d`.
    fn rss_handoff(&mut self, x: &Au, d: usize, c: u64, label: &str) -> (Au, Option<Vec<u64>>) {
        let n = x.len();
        let x = if self.checks.rss_mask {
            Au { v: vadd(&x.v, &self.rss_zero(&format!("{label}/v"), c, n)), m: vadd(&x.m, &self.rss_zero(&format!("{label}/m"), c, n)) }
        } else {
            x.clone()
        };
        let (a, _b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        if me == d {
            let mut msg = enc_u64(&x.v);
            msg.extend(enc_u64(&x.m));
            self.net.exchange(vec![(a, msg)], &[], Traffic::Online);
            (Au::zeros(n), None)
        } else if me == a {
            let got = dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap());
            assert_eq!(got.len(), 2 * n, "rss hand-off: wrong length");
            assert!(got.iter().all(|&v| v < P61), "rss hand-off: element not reduced mod p61");
            (Au { v: vadd(&x.v, &got[..n]), m: vadd(&x.m, &got[n..]) }, Some(got))
        } else {
            (x, None)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seeded(tag: u8) -> [u8; 32] {
        [tag; 32]
    }

    /// `rss_handoff` on an input pair-held by the dealer `0` and `a = 1` (the previous output's holders): with the zero
    /// sharing (`rss_mask`) `a`'s view (its own share, the message, the pair seed it shares with `0`) does not give the
    /// value; with `--weaken rss_mask` its own share plus the message is the value.
    #[test]
    fn unmasked_rss_handoff_lets_a_read_a_value_pair_held_with_the_dealer() {
        const X: u64 = 123_456_789;
        let r = 987_654_321u64;
        let mut read = Vec::new();
        for mask in [false, true] {
            let tag = if mask { "rss-hand-mask" } else { "rss-hand-raw" };
            let dir = std::env::temp_dir().join(format!("rss-hand-{}-{tag}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
            let client = std::thread::spawn(move || (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
            let hs: Vec<_> = (0..3)
                .map(|id| {
                    let dir = dir.clone();
                    std::thread::spawn(move || {
                        let pair: [[u8; 32]; 3] = std::array::from_fn(|j| [(id.min(j) * 3 + id.max(j)) as u8 + 11; 32]);
                        let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, [id as u8 + 60; 32]);
                        p.checks.rss_mask = mask;
                        let share = match id {
                            0 => fp61_sub(X, r),
                            1 => r,
                            _ => 0,
                        };
                        let xa = p.auth3(&[share]);
                        let (_, got) = p.rss_handoff(&xa, 0, 7, "test/hand");
                        p.flush();
                        // Custodian 1's readings: own original share plus the message, with and without the pad term
                        // it can expand itself (the seed it shares with the dealer).
                        got.map(|g| {
                            let plain = fp61_add(g[0], r);
                            [plain, fp61_sub(plain, Stream::new(&pair[0], "test/hand/v", 7).fps(1)[0])]
                        })
                    })
                })
                .collect();
            let per: Vec<Option<[u64; 2]>> = hs.into_iter().map(|h| h.join().unwrap()).collect();
            drop(client.join().unwrap());
            let _ = std::fs::remove_dir_all(&dir);
            assert!(per[0].is_none() && per[2].is_none(), "only a = 1 receives the hand-off");
            read.push(per[1].unwrap().contains(&X));
        }
        assert_eq!(read, vec![true, false], "custodian 1 reads x without the zero sharing and only then");
    }

    #[test]
    fn dealt_shares_sum_to_the_weight_and_co_holders_agree() {
        let (n, k) = (7, 33);
        let w: Vec<u64> = Stream::new(&seeded(9), "test/w", 0).fps(n * k);
        let deal = RssDeal::new(&w, n, k, [seeded(1), seeded(2)]);
        let parts: Vec<RssWeight> = (0..3).map(|p| RssWeight::from_message(&deal.message(p)).unwrap()).collect();
        for p in 0..3 {
            // W_{p+1} held by p (as S_p - W_p) equals W_{p+1} held by p + 1.
            assert_eq!(vsub(&parts[p].s, &parts[p].w), parts[(p + 1) % 3].w, "custodians {p} and {} disagree on W_{}", p + 1, (p + 1) % 3);
        }
        assert_eq!(vadd(&vadd(&parts[0].w, &parts[1].w), &parts[2].w), w);
    }

    #[test]
    fn weight_message_with_trailing_bytes_or_unreduced_share_is_refused() {
        let (n, k) = (2, 3);
        let deal = RssDeal::new(&vec![5u64; n * k], n, k, [seeded(1), seeded(2)]);
        let mut m = deal.message(1);
        assert!(RssWeight::from_message(&m).is_ok());
        m.push(0);
        assert!(RssWeight::from_message(&m).is_err());
        // Custodian 1's second component is the explicit W_2: replace its first element by p61.
        let mut m = deal.message(1);
        let off = 16 + 1 + 32 + 1;
        m[off..off + 8].copy_from_slice(&P61.to_le_bytes());
        assert!(RssWeight::from_message(&m).is_err());
    }

    #[test]
    fn gemm2_nt_matches_entrywise_products_for_a_ragged_token_count() {
        // t = 5 is not a multiple of the token block; compare with one fp61_mul per term.
        // k > KC exercises the column slices, n > NB the row blocks.
        let (t, k, n) = (5, 1100, 18);
        let mut st = Stream::new(&seeded(4), "test/g", 0);
        let (x, x2, a, b) = (st.fps(t * k), st.fps(t * k), st.fps(n * k), st.fps(n * k));
        let y = gemm2_nt(&x, &a, &x2, &b, t, k, n);
        for r in 0..t {
            for j in 0..n {
                let want = (0..k).fold(0u64, |acc, c| fp61_add(acc, fp61_add(fp61_mul(x[r * k + c], a[j * k + c]), fp61_mul(x2[r * k + c], b[j * k + c]))));
                assert_eq!(y[r * n + j], want, "entry ({r}, {j})");
            }
        }
    }

    #[test]
    fn gemm2_nt_is_exact_at_the_largest_field_elements() {
        // Every input p61 - 1: each lazily accumulated product is (p61 - 1)^2, the worst case for the u128 sum.
        let (t, k, n) = (2, 100, 3);
        let big = vec![P61 - 1; t * k];
        let wb = vec![P61 - 1; n * k];
        let y = gemm2_nt(&big, &wb, &big, &wb, t, k, n);
        // sum over k of 2 (-1)(-1) = 2 k.
        assert!(y.iter().all(|&v| v == 2 * k as u64));
    }
}
