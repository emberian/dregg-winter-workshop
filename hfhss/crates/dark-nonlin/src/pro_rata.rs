//! `DarkCoord` Exact Integer 3-Custodian Pro-Rata Fills via `O(N)` Early-Termination `DCF`s.

use crate::dcf::{dcf_eval, dcf_gen, DCF_MOD_MASK};
use crate::turboshake::{prg_block25, turboshake128};

#[derive(Clone, Debug)]
pub struct ProRataReport {
    pub alloc_shares: Vec<[u32; 3]>,
    pub base_fill_shares: Vec<[u32; 3]>,
    pub dcf_count: usize,
    pub single_dcf_key_bytes: usize,
    pub total_dcf_key_bytes: usize,
}

#[inline]
fn add24(a: u32, b: u32) -> u32 { a.wrapping_add(b) & DCF_MOD_MASK }

#[inline]
fn sub24(a: u32, b: u32) -> u32 { a.wrapping_sub(b) & DCF_MOD_MASK }

/// Share integer order `q >= 1` across 3 custodians BEFORE aggregate demand `D` is known
/// using 104-bit signed masks (`2^-88` statistical security, exact sum `q_0 + q_1 + q_2 == q` in `i128`).
pub fn share_order_3pc(q: u32, seed: &[u8], idx: u64) -> [i128; 3] {
    let mut s16 = [0u8; 16];
    let take = seed.len().min(16);
    s16[..take].copy_from_slice(&seed[..take]);
    let st = prg_block25(&s16, 0x0ADE_2000, idx);
    let m0 = (((st[0] as u128) | ((st[1] as u128) << 64)) as i128) >> 24;
    let m1 = (((st[2] as u128) | ((st[3] as u128) << 64)) as i128) >> 24;
    [m0, m1, (q as i128) - m0 - m1]
}

/// Deterministic verifiable `TurboSHAKE128` Fisher–Yates priority ranks `0..n`.
pub fn public_priority_ranks(n: usize, epoch_seed: &[u8]) -> Vec<usize> {
    let mut perm: Vec<usize> = (0..n).collect();
    let mut stream = vec![0u8; 8 * n.max(1)];
    turboshake128(epoch_seed, 0x1F, &mut stream);
    for i in (1..n).rev() {
        let w = u64::from_le_bytes(stream[8 * i..8 * i + 8].try_into().unwrap());
        perm.swap(i, (w as usize) % (i + 1));
    }
    perm
}

/// Execute 3-custodian exact integer pro-rata clearing across `N` secret-shared orders.
pub fn eval_pro_rata_3pc(
    q_shares: &[[i128; 3]],
    supply_s: u32,
    demand_d: u32,
    epoch_seed: [u8; 16],
) -> ProRataReport {
    let n = q_shares.len();
    assert!(n > 0 && n <= 4096, "batch size N must be in 1..=4096");
    assert!(demand_d > 0 && demand_d < 65536, "16-bit DCF domain covers D in 1..65536");
    if supply_s >= demand_d {
        let full: Vec<[u32; 3]> = q_shares.iter().map(|qs| {
            [(qs[0].rem_euclid(1 << 24)) as u32, (qs[1].rem_euclid(1 << 24)) as u32, (qs[2].rem_euclid(1 << 24)) as u32]
        }).collect();
        return ProRataReport { alloc_shares: full.clone(), base_fill_shares: full, dcf_count: 0, single_dcf_key_bytes: 0, total_dcf_key_bytes: 0 };
    }

    let d128 = demand_d as i128;
    let s128 = supply_s as i128;
    let mod_ring = d128 << 24;
    let d_bits = (64 - (demand_d - 1).leading_zeros() as usize).clamp(12, 16);

    let eval_one = |i: usize, qs: &[i128; 3]| -> ([u32; 3], usize) {
        let (c, a, b) = (i % 3, (i + 1) % 3, (i + 2) % 3);
        let st = prg_block25(&epoch_seed, 0x7202_A7A0, i as u64);
        let w0 = (st[0] as u128) | ((st[1] as u128) << 64);
        let w1 = (st[2] as u128) | ((st[3] as u128) << 64);
        let w2 = (st[4] as u128) | ((st[5] as u128) << 64);
        let rho_i = (w0 % (demand_d as u128)) as i128;
        let qr24 = (st[6] as u32) & DCF_MOD_MASK;
        let r_total = (d128 * (qr24 as i128) + rho_i).rem_euclid(mod_ring);
        let r_a = (w1 % (mod_ring as u128)) as i128;
        let r_b = (w2 % (mod_ring as u128)) as i128;
        let r_c = (r_total - r_a - r_b).rem_euclid(mod_ring);

        let u_c = (s128 * qs[c] + r_c).rem_euclid(mod_ring);
        let u_a = (s128 * qs[a] + r_a).rem_euclid(mod_ring);
        let u_b = (s128 * qs[b] + r_b).rem_euclid(mod_ring);
        let hat_num = (u_a + u_b + u_c).rem_euclid(mod_ring);
        let hat_q = ((hat_num / d128) as u32) & DCF_MOD_MASK;
        let hat_rho = (hat_num % d128) as usize;

        let mut seed0 = [0u8; 16];
        let mut seed1 = [0u8; 16];
        seed0[0..8].copy_from_slice(&st[7].to_le_bytes()); seed0[8..16].copy_from_slice(&st[8].to_le_bytes());
        seed1[0..8].copy_from_slice(&st[9].to_le_bytes()); seed1[8..16].copy_from_slice(&st[10].to_le_bytes());
        let (k0, k1) = dcf_gen(d_bits, rho_i as usize, 1, seed0, seed1);
        let kb = 20 + 19 * k0.s_cw.len() + 24;
        let (borrow_a, borrow_b) = (dcf_eval(&k0, hat_rho), dcf_eval(&k1, hat_rho));
        let qr_a = ((st[6] >> 32) as u32) & DCF_MOD_MASK;
        let qr_b = sub24(qr24, qr_a);
        let mut f = [0u32; 3];
        f[c] = 0;
        f[a] = sub24(sub24(hat_q, qr_a), borrow_a);
        f[b] = sub24(sub24(0, qr_b), borrow_b);
        (f, kb)
    };

    let workers = std::thread::available_parallelism().map(|p| p.get()).unwrap_or(4).min(24);
    let mut base_shares = vec![[0u32; 3]; n];
    let mut single_key_bytes = 0usize;
    if n >= 64 && workers > 1 {
        let chunk = n.div_ceil(workers);
        std::thread::scope(|s| {
            let handles: Vec<_> = q_shares.chunks(chunk).zip(base_shares.chunks_mut(chunk)).enumerate().map(|(ci, (qc, oc))| {
                s.spawn(move || {
                    let mut kb0 = 0;
                    for (off, qs) in qc.iter().enumerate() { let (f, kb) = eval_one(ci * chunk + off, qs); oc[off] = f; kb0 = kb; }
                    kb0
                })
            }).collect();
            for h in handles { single_key_bytes = h.join().unwrap(); }
        });
    } else {
        for (i, qs) in q_shares.iter().enumerate() { let (f, kb) = eval_one(i, qs); base_shares[i] = f; single_key_bytes = kb; }
    }

    let mut k_rem_sh = [supply_s & DCF_MOD_MASK, 0u32, 0u32];
    for f in &base_shares { for p in 0..3 { k_rem_sh[p] = sub24(k_rem_sh[p], f[p]); } }
    let m_rem: usize = 4096;
    let rst = prg_block25(&epoch_seed, 0x9E4D_DCF0, 0);
    let rho_star = (rst[0] as usize) & (m_rem - 1);
    let (rs0, rs1) = (((rst[0] >> 16) as usize) & (m_rem - 1), ((rst[0] >> 32) as usize) & (m_rem - 1));
    let rs2 = (rho_star + 2 * m_rem - rs0 - rs1) & (m_rem - 1);
    let hat_k = ((k_rem_sh[0].wrapping_add(rs0 as u32)).wrapping_add(k_rem_sh[1].wrapping_add(rs1 as u32)).wrapping_add(k_rem_sh[2].wrapping_add(rs2 as u32)) as usize) & (m_rem - 1);
    let mut rseed0 = [0u8; 16];
    let mut rseed1 = [0u8; 16];
    rseed0[0..8].copy_from_slice(&rst[1].to_le_bytes()); rseed0[8..16].copy_from_slice(&rst[2].to_le_bytes());
    rseed1[0..8].copy_from_slice(&rst[3].to_le_bytes()); rseed1[8..16].copy_from_slice(&rst[4].to_le_bytes());
    let (rk0, rk1) = dcf_gen(12, rho_star, 1, rseed0, rseed1);
    let total_key_bytes = 2 * n * single_key_bytes + 2 * rk0.to_bytes().len();
    let (wrap_a, wrap_b) = (dcf_eval(&rk0, hat_k), dcf_eval(&rk1, hat_k));
    let ranks = public_priority_ranks(n, &epoch_seed);
    let alloc_shares = (0..n).map(|i| {
        let w_i = (hat_k + m_rem - 1 - (ranks[i] & (m_rem - 1))) & (m_rem - 1);
        let pub_lt = if w_i < hat_k { 1u32 } else { 0u32 };
        let bonus_a = add24(sub24(pub_lt, dcf_eval(&rk0, w_i)), wrap_a);
        let bonus_b = add24(sub24(0, dcf_eval(&rk1, w_i)), wrap_b);
        [base_shares[i][0], add24(base_shares[i][1], bonus_a), add24(base_shares[i][2], bonus_b)]
    }).collect();

    ProRataReport { alloc_shares, base_fill_shares: base_shares, dcf_count: n + 1, single_dcf_key_bytes: single_key_bytes, total_dcf_key_bytes: total_key_bytes }
}
