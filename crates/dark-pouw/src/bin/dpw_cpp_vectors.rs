// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Cross-implementation vectors for the C++ Dark-PoUW miner (llama.cpp `tools/dark-pouw`, `llama-dark-pouw-test`).
//!
//! `dpw_cpp_vectors M K N PREFIX` writes `PREFIX.json` and `PREFIX.c<t>.bin` for a job of `M` rows (`M` a multiple of
//! 16; `M % 128 != 0` exercises a short last row tile), `r = 128`, two planes (`p = 251, 241`), with the operands the
//! C++ test regenerates from the same xorshift: `A` 41-bit signed integers, `B` ternary. Per plane: the `E_R` block 0
//! head, the denoised `C = A B mod p`, best ticket and winner count for `ProductTile` and `RunningSum`, the stacked-`H`
//! cheater's best and winners, and the winning-tile proof coordinates. The `"jr"` section holds joint-rounding vectors
//! (`JointRoundParams::round_entry` over the per-64-entry dealer streams of the distributed decryption).

use dark_pouw::cheater::{solve_plane_honest, solve_plane_stacked_cheater};
use dark_pouw::field::Prime;
use dark_pouw::pouw::{noise_block, DigestMode, Dims, Header, Job, Kind, TranscriptMode};
use dark_pouw::proof_freivalds::{prove_winning_tile, verify_winning_tile};
use dark_pouw::subring_ct_pt::JointRoundParams;
use dark_pouw::xof::{ds, Ts};

struct Xs(u64);
impl Xs {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 5 {
        eprintln!("usage: dpw_cpp_vectors M K N PREFIX");
        std::process::exit(2);
    }
    let (m, k, n): (usize, usize, usize) = (args[1].parse().unwrap(), args[2].parse().unwrap(), args[3].parse().unwrap());
    let prefix = &args[4];
    let d = Dims { m, k, n, r: 128 };
    d.check();
    let primes = vec![Prime::new(251), Prime::new(241)];

    // Same operand stream as test-dark-pouw.cpp.
    let mut g = Xs(0x9E37_79B9_7F4A_7C15);
    let a_int: Vec<i64> = (0..m * k).map(|_| (g.next() % (1u64 << 41)) as i64 - (1i64 << 40)).collect();
    let b_int: Vec<i8> = (0..k * n).map(|_| (g.next() % 3) as i8 - 1).collect();
    let res = |v: i64, p: u32| v.rem_euclid(p as i64) as u8;
    let a: Vec<Vec<u8>> = primes.iter().map(|f| a_int.iter().map(|&v| res(v, f.p)).collect()).collect();
    let b: Vec<Vec<u8>> = primes.iter().map(|f| b_int.iter().map(|&v| res(v as i64, f.p)).collect()).collect();
    let w_reg = dark_pouw::weight_binding::WeightTree::commit(k, n, 128, &primes, &b).record;
    let job = Job::commit(d, primes.clone(), a, b);
    let h = Header { sigma: [7u8; 32], eta: 42, root: job.root() };
    let target = u64::MAX / 64;

    let mut planes = Vec::new();
    for (t, f) in primes.iter().enumerate() {
        let er0 = noise_block(&h, t, Kind::ER, 0, f, d.r);
        let er0_head: Vec<u8> = er0[..16].iter().map(|&v| v as u8).collect();
        let (c, st, _) = solve_plane_honest(&job, &h, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, target, true);
        assert_eq!(st.subtiles as usize, d.transcript_subtiles());
        let c8: Vec<u8> = c.iter().map(|&v| v as u8).collect();
        std::fs::write(format!("{prefix}.c{t}.bin"), &c8).unwrap();
        let (_, rs, _) = solve_plane_honest(&job, &h, t, TranscriptMode::RunningSum, DigestMode::TurboShake256, target, true);
        let cz = solve_plane_stacked_cheater(&d, f, &h, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, target, true);
        let (bi, bl, bj, su, sv) = st.best_at;
        let pf = prove_winning_tile(&job, &h, t, bi as usize, bl as usize, bj as usize, su as usize, sv as usize);
        assert!(verify_winning_tile(&h, &d, &primes, &pf, DigestMode::TurboShake256, st.best + 1));
        planes.push(format!(
            "{{\"p\":{},\"er0_head\":\"{}\",\"best\":{},\"winners\":{},\"best_at\":[{bi},{bl},{bj},{su},{sv}],\"subtiles\":{},\"rs_best\":{},\"rs_winners\":{},\"cheat_best\":{},\"cheat_winners\":{}}}",
            f.p,
            hex(&er0_head),
            st.best,
            st.winners,
            st.subtiles,
            rs.best,
            rs.winners,
            cz.best,
            cz.winners
        ));
    }

    // Joint rounding: Q = 251 * 241 * 239 * 233 * 229 * 227 * 223, Delta = 2^22, m_bias = 10^6; u shares from the
    // same xorshift continued; dealer streams per 64 entries keyed by a fixed mask seed.
    let q: u64 = [251u64, 241, 239, 233, 229, 227, 223].iter().product();
    let jr = JointRoundParams::new(q, 22, 1_000_000);
    let mask_seed = [0x6du8; 32];
    let entries = 192usize;
    let mut rows = Vec::new();
    for blk in 0..entries.div_ceil(64) {
        let mut hq = Ts::new(ds::NOISE);
        hq.absorb(&mask_seed).absorb(b"cmlwe_dist_qpt6_blk").absorb_u64(blk as u64);
        let mut stq = hq.reader();
        let mut hp = Ts::new(ds::NOISE);
        hp.absorb(&mask_seed).absorb(b"cmlwe_dist_po2_blk").absorb_u64(blk as u64);
        let mut stp = hp.reader();
        for idx in blk * 64..((blk + 1) * 64).min(entries) {
            let u = [g.next() % q, g.next() % q, g.next() % q];
            let o = jr.round_entry(idx, u, &mut stq, &mut stp);
            rows.push(format!("[{},{},{},{},{},{}]", u[0], u[1], u[2], o[0], o[1], o[2]));
        }
    }

    let json = format!(
        "{{\"m\":{m},\"k\":{k},\"n\":{n},\"r\":128,\"root\":\"{}\",\"w_registered_root\":\"{}\",\"transcript_subtiles\":{},\"planes\":[{}],\n\"jr\":{{\"q\":{q},\"delta_bits\":22,\"m_bias\":1000000,\"mask_seed\":\"{}\",\"entries\":[{}]}}}}\n",
        hex(&h.root),
        hex(&dark_pouw::weight_binding::WeightTree::from_job(&job).record.root),
        d.transcript_subtiles(),
        planes.join(","),
        hex(&mask_seed),
        rows.join(",")
    );
    assert_eq!(w_reg.root, dark_pouw::weight_binding::WeightTree::from_job(&job).record.root);
    std::fs::write(format!("{prefix}.json"), json).unwrap();
    println!("wrote {prefix}.json and {prefix}.c{{0,1}}.bin (root {})", hex(&h.root));
}
