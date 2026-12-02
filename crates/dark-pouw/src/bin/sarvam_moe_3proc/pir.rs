//! Authenticated DPF-PIR lookup of public table rows at secret indices ([`pir_lookup`]).
//!
//! ## Protocol (dealer `d`, evaluators `a = d + 1`, `b = d + 2`; `L` lookups into a table of `V = 2^n` rows)
//! 1. A coin is committed. Per lookup the dealer samples `r in [0, V)` and `h in [0, 2^(56 - n))` and
//!    - inputs the bits `b_j` of `r` and `h` as authenticated values (`auth3`, its share is the value);
//!    - sends `a` and `b` two `BGI16` DPF keys at the point `r` over `Fp61`: payload `1` and payload
//!      `Delta_a + Delta_b` (it holds both key parts).
//! 2. The pair opens `z = i + V (h + 2^(k - 1) + 2) - r`, `k = 56 - n` (MAC-checked). The offset covers the range check's
//!    negative slack, so for every `h` the check accepts `0 < z < p61` (no wrap) and sets `s = z mod V = (i - r) mod V`. `z` hides `i` statistically: its low `n` bits are
//!    uniform through `r`, the rest through `h` (`2^-(56 - n)`).
//! 3. Each evaluator expands both keys over the domain: `v`, `v'`. With `m = v' + Delta_d v` (`a`, `b` hold `Delta_d`)
//!    the pair holds an authenticated vector `e` (`d` holds zeros) whenever `v' = (Delta_a + Delta_b) v`.
//! 4. **Binding check** (after the coin is revealed): with public `rho`, `gamma_l`, one zero test of
//!    `sum_l gamma_l (sum_j rho^j e_l[j] - rho^(r_l))`, where `rho^(r_l) = prod_j (1 + b_j (rho^(2^j) - 1))` is a
//!    product tree over the authenticated bits; and one zero test of `sum gamma'_(l,j) (b_j^2 - b_j)` (the bits are
//!    bits). If some `e_l` is not the unit vector at `r_l` the tested value is a nonzero polynomial in `rho` of degree
//!    below `V` (fixed before the coin), zero with probability at most `V / p61`; if the payload half is off
//!    (`v' != (Delta_a + Delta_b) v`), the MAC of the tested value carries `sum gamma rho^j eps_j`, which the dealer
//!    cannot cancel without `Delta_d` (the argument of the verified spline's "MAC half" check in `vgates.rs`).
//!    An evaluator that shifts its share of `e` leaves a MAC residual it cannot complete (it lacks its own key part).
//! 5. **Output** `T[i] = sum_j e_l[(j - s) mod V] T[j]`: a local scan of the whole table on value and MAC shares, so
//!    the row is authenticated with no reshare and no further communication.
//!
//! Who learns what: `d` learns nothing about `i` (it sends only); `a`, `b` see `z` (statistically hiding), their keys
//! (pseudorandom), and the zero tests' pass bits. A corrupt dealer can make the run abort, never output a wrong row
//! except with probability `<= (V + 2) / p61` per batch.

use super::mpc::{Au, Party};
use super::net::*;
use dark_nonlin::dpf::{dpf_eval_full_into, dpf_gen, DpfKey};
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_reduce128, fp61_sub, P61};

/// `h < 2^(H_BITS - n)` (proved by the range check up to its slack, below `2^(58 - n)`).
const H_BITS: u32 = 56;

/// What a run of [`pir_lookup`] cost and checked.
#[allow(dead_code)]
#[derive(Default, Debug, Clone, Copy)]
pub struct PirReport {
    pub lookups: usize,
    pub key_bytes: usize,
    pub scan_macs: u64,
}

fn key_bytes(k: &DpfKey) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&k.root_seed);
    out.push(k.party);
    out.extend_from_slice(&k.t_cw_packed.to_le_bytes());
    for s in &k.s_cw {
        out.extend_from_slice(s);
    }
    for w in &k.leaf_cw {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

fn key_from(b: &[u8], n: usize) -> (DpfKey, usize) {
    let mut o = 0;
    let root_seed: [u8; 16] = b[o..o + 16].try_into().unwrap();
    o += 16;
    let party = b[o];
    o += 1;
    let t_cw_packed = u32::from_le_bytes(b[o..o + 4].try_into().unwrap());
    o += 4;
    let levels = n.saturating_sub(dark_nonlin::dpf::DPF_LEAF_BITS);
    let mut s_cw = Vec::with_capacity(levels);
    for _ in 0..levels {
        s_cw.push(b[o..o + 16].try_into().unwrap());
        o += 16;
    }
    let mut leaf_cw = [0u64; dark_nonlin::dpf::DPF_LEAF_SLOTS];
    for w in leaf_cw.iter_mut() {
        *w = u64::from_le_bytes(b[o..o + 8].try_into().unwrap());
        o += 8;
    }
    (DpfKey { domain_bits: n, party, modulus: P61, root_seed, s_cw, t_cw_packed, leaf_cw }, o)
}

fn rand_u64(st: &mut Stream) -> u64 {
    u64::from_le_bytes(st.block()[..8].try_into().unwrap())
}

/// Rows `T[i_l]` (`L x width`, authenticated, pair-held by `d`'s evaluators) of the public table `table`
/// (`2^n x width`, row-major) at the authenticated indices `idx` (`L` values in `[0, 2^n)`). `dealer` is `d`.
#[allow(dead_code)]
pub fn pir_lookup(p: &mut Party, table: &[i32], n: usize, width: usize, idx: &Au, dealer: usize, own: &mut Stream) -> (Au, PirReport) {
    assert_eq!(table.len(), (1usize << n) * width, "pir: table is not 2^n x width");
    let (u, mut report) = pir_select(p, n, idx, dealer, own);
    let l = idx.len();
    let mut out = Au { v: vec![0; l * width], m: vec![0; l * width] };
    if p.id != dealer {
        for i in 0..l {
            let (ov, om) = scan(table, width, 1 << n, &u[i]);
            out.v[i * width..(i + 1) * width].copy_from_slice(&ov);
            out.m[i * width..(i + 1) * width].copy_from_slice(&om);
        }
        report.scan_macs = (2 * l * (1usize << n) * width) as u64;
    }
    (out, report)
}

/// Steps 1-4 of the module doc: per lookup the authenticated unit vector `u_l` at `i_l` (`u_l[j] = e_l[(j - s) mod V]`),
/// checked, held by the evaluators (`d` holds zeros). A row is then `sum_j u_l[j] T[j]`, a local scan.
pub fn pir_select(p: &mut Party, n: usize, idx: &Au, dealer: usize, own: &mut Stream) -> (Vec<Au>, PirReport) {
    let v = 1usize << n;
    // the scan's i128 accumulators hold 2^35 terms below 2^92
    assert!(n >= dark_nonlin::dpf::DPF_LEAF_BITS && n <= 18, "pir: dpf_gen supports 3 to 18 domain bits, not {n}");
    let l = idx.len();
    let me = p.id;
    let (d, a, b) = (dealer, (dealer + 1) % 3, (dealer + 2) % 3);
    let coin = p.coin_commit("pir/bind");
    // ---- dealing ----
    let (mut rs, mut hs) = (vec![0u64; l], vec![0u64; l]);
    if me == d {
        for i in 0..l {
            rs[i] = rand_u64(own) & (v as u64 - 1);
            hs[i] = rand_u64(own) & ((1u64 << (H_BITS - n as u32)) - 1);
        }
        // Malicious-dealer test: h = -1 (inside the range check's slack) with a consistent r = V - 1.
        if l > 0 && p.fire("pir_h_negative") {
            hs[0] = P61 - 1;
            rs[0] = v as u64 - 1;
        }
    }
    // dealer inputs: n bits per lookup, then h per lookup
    let mut din = Vec::with_capacity(l * (n + 1));
    for i in 0..l {
        for j in 0..n {
            din.push(if me == d { (rs[i] >> j) & 1 } else { 0 });
        }
    }
    din.extend(if me == d { hs.clone() } else { vec![0; l] });
    let dealt = p.auth3(&din);
    let bits = dealt.range(0..l * n);
    let h = dealt.range(l * n..l * n + l);
    let mut report = PirReport { lookups: l, ..Default::default() };
    // keys
    let keys: Vec<(DpfKey, DpfKey)> = if me == d {
        let kab = fp61_add(p.key_part(a), p.key_part(b));
        let mut ka = Vec::new();
        let mut kb = Vec::new();
        for i in 0..l {
            let mut alpha = rs[i] as usize;
            if p.fire("pir_key_point") {
                alpha = (alpha + 1) % v;
            }
            let mut beta2 = kab;
            if p.fire("pir_key_payload") {
                beta2 = fp61_add(beta2, 1);
            }
            let s = |st: &mut Stream| -> [u8; 16] { st.block() };
            let (k1a, k1b) = dpf_gen(n, alpha, 1, P61, s(own), s(own));
            let (k2a, k2b) = dpf_gen(n, alpha, beta2, P61, s(own), s(own));
            ka.extend(key_bytes(&k1a));
            ka.extend(key_bytes(&k2a));
            kb.extend(key_bytes(&k1b));
            kb.extend(key_bytes(&k2b));
        }
        report.key_bytes = ka.len() + kb.len();
        p.net.exchange(vec![(a, ka), (b, kb)], &[], Traffic::Offline);
        Vec::new()
    } else {
        let got = p.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
        let mut o = 0;
        let mut out = Vec::with_capacity(l);
        for _ in 0..l {
            let (k1, u1) = key_from(&got[o..], n);
            o += u1;
            let (k2, u2) = key_from(&got[o..], n);
            o += u2;
            out.push((k1, k2));
        }
        assert_eq!(o, got.len(), "pir: key message has trailing bytes");
        out
    };
    // ---- range of h, then the opening of z = i + V (h + 1) - r ----
    p.range_check(&h, H_BITS - n as u32);
    let mut w = Au { v: Vec::with_capacity(l), m: Vec::with_capacity(l) };
    let vf = v as u64;
    for i in 0..l {
        let r_v = (0..n).fold(0u64, |acc, j| fp61_add(acc, fp61_mul(1u64 << j, bits.v[i * n + j])));
        let r_m = (0..n).fold(0u64, |acc, j| fp61_add(acc, fp61_mul(1u64 << j, bits.m[i * n + j])));
        w.v.push(fp61_sub(fp61_add(idx.v[i], fp61_mul(vf, h.v[i])), r_v));
        w.m.push(fp61_sub(fp61_add(idx.m[i], fp61_mul(vf, h.m[i])), r_m));
    }
    // The range check proves h only up to its slack, h in [-2^(k-1) - 1, 2^(k+1) - 1) for k = H_BITS - n (j = 1).
    // Offsetting h by 2^(k-1) + 2 makes z = i + V (h + 2^(k-1) + 2) - r positive for every accepted h, and below
    // V (2^(k+1) + 2^(k-1) + 3) < 2^59 < p61: z never wraps p61, so z mod V = (i - r) mod V. (Without the offset a
    // dealer's h = -1 passes the check and, with r = V - 1, turns every row i < V - 1 into row i + 1.)
    let k = H_BITS - n as u32;
    let w = p.add_const(&w, fp61_mul(vf, (1u64 << (k - 1)) + 2));
    let wp = p.to_pair(&w, d);
    let z = p.open_pair(d, &wp, "pir_open");
    // ---- expansion ----
    let mut e: Vec<Au> = Vec::with_capacity(l);
    if me != d {
        let kd = p.key_part(d);
        for (i, (k1, k2)) in keys.iter().enumerate() {
            let mut v1 = vec![0u64; v];
            let mut v2 = vec![0u64; v];
            dpf_eval_full_into(k1, &mut v1);
            dpf_eval_full_into(k2, &mut v2);
            if me == a && i == 0 && p.fire("pir_eval_share") {
                v1[0] = fp61_add(v1[0], 1);
            }
            let m: Vec<u64> = v1.iter().zip(&v2).map(|(&x, &y)| fp61_add(y, fp61_mul(kd, x))).collect();
            e.push(Au { v: v1, m });
        }
    } else {
        for _ in 0..l {
            e.push(Au::zeros(v));
        }
    }
    // ---- binding check ----
    let coins = p.coin_reveal(coin, 2 + l + l * n);
    let rho = coins[0];
    let gam = &coins[2..2 + l];
    let gbit = &coins[2 + l..];
    // rho^(2^j) and rho^j
    let mut rho2 = vec![rho; n];
    for j in 1..n {
        rho2[j] = fp61_mul(rho2[j - 1], rho2[j - 1]);
    }
    let mut pw = vec![1u64; v];
    for j in 1..v {
        pw[j] = fp61_mul(pw[j - 1], rho);
    }
    // factors 1 + b_j (rho^(2^j) - 1), multiplied by a tree
    let mut fac = Au { v: Vec::with_capacity(l * n), m: Vec::with_capacity(l * n) };
    for i in 0..l {
        for j in 0..n {
            let c = fp61_sub(rho2[j], 1);
            fac.v.push(fp61_mul(c, bits.v[i * n + j]));
            fac.m.push(fp61_mul(c, bits.m[i * n + j]));
        }
    }
    let mut fac = p.add_const(&fac, 1);
    let mut width_now = n;
    while width_now > 1 {
        let half = width_now / 2;
        let (mut x, mut y) = (Au::default(), Au::default());
        for i in 0..l {
            let row = fac.range(i * width_now..(i + 1) * width_now);
            x.extend(&row.gather(&(0..half).map(|q| 2 * q).collect::<Vec<_>>()));
            y.extend(&row.gather(&(0..half).map(|q| 2 * q + 1).collect::<Vec<_>>()));
        }
        let pr = p.mul(&x, &y);
        let nw = width_now.div_ceil(2);
        let mut next = Au::default();
        for i in 0..l {
            next.extend(&pr.range(i * half..(i + 1) * half));
            if width_now % 2 == 1 {
                let last = i * width_now + width_now - 1;
                next.extend(&fac.range(last..last + 1));
            }
        }
        fac = next;
        width_now = nw;
    }
    // fac[i] = rho^(r_i)
    let lin = |vals: &[u64]| -> u64 {
        let mut acc = 0u64;
        for c0 in (0..vals.len()).step_by(32) {
            let s: u128 = (c0..(c0 + 32).min(vals.len())).map(|j| vals[j] as u128 * pw[j] as u128).sum();
            acc = fp61_add(acc, fp61_reduce128(s));
        }
        acc
    };
    let mut t = Au::zeros(1);
    for i in 0..l {
        let (ev, em) = (lin(&e[i].v), lin(&e[i].m));
        t.v[0] = fp61_add(t.v[0], fp61_mul(gam[i], fp61_sub(ev, fac.v[i])));
        t.m[0] = fp61_add(t.m[0], fp61_mul(gam[i], fp61_sub(em, fac.m[i])));
    }
    p.zero_test(&t);
    let sq = p.square(&bits);
    let mut tb = Au::zeros(1);
    for q in 0..l * n {
        tb.v[0] = fp61_add(tb.v[0], fp61_mul(gbit[q], fp61_sub(sq.v[q], bits.v[q])));
        tb.m[0] = fp61_add(tb.m[0], fp61_mul(gbit[q], fp61_sub(sq.m[q], bits.m[q])));
    }
    p.zero_test(&tb);
    p.flush();
    // ---- rotation by s = z mod V ----
    let mut u = Vec::with_capacity(l);
    for i in 0..l {
        if me == d {
            u.push(Au::zeros(v));
            continue;
        }
        let sft = (z[i] % vf) as usize;
        let rot = |x: &[u64]| -> Vec<u64> { (0..v).map(|j| x[(j + v - sft) % v]).collect() };
        u.push(Au { v: rot(&e[i].v), m: rot(&e[i].m) });
    }
    (u, report)
}

/// `sum_j u[j] T[j]` on value and MAC shares.
pub fn scan(table: &[i32], width: usize, v: usize, e: &Au) -> (Vec<u64>, Vec<u64>) {
    const CB: usize = 256;
    let blocks = width.div_ceil(CB);
    let parts = dark_pouw::par::par_map(blocks, |bi| {
        let (c0, c1) = (bi * CB, ((bi + 1) * CB).min(width));
        let mut av = vec![0i128; c1 - c0];
        let mut am = vec![0i128; c1 - c0];
        for j in 0..v {
            let (ev, em) = (e.v[j] as i128, e.m[j] as i128);
            let row = &table[j * width + c0..j * width + c1];
            for (c, &t) in row.iter().enumerate() {
                av[c] += ev * t as i128;
                am[c] += em * t as i128;
            }
        }
        let red = |x: i128| x.rem_euclid(P61 as i128) as u64;
        (av.into_iter().map(red).collect::<Vec<_>>(), am.into_iter().map(red).collect::<Vec<_>>())
    });
    let (mut ov, mut om) = (Vec::with_capacity(width), Vec::with_capacity(width));
    for (a, b) in parts {
        ov.extend(a);
        om.extend(b);
    }
    (ov, om)
}
