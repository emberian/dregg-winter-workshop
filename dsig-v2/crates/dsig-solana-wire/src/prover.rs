//! Host-side `SolanaKeccakSlab` v2 prover (`std` feature): builds single-instance (`B = 1`) and
//! algebraically batched (`B = 2^{log_b}`, `1 <= B <= 8`) Lean `WPRG` + `ShoutRead` + `PublicIO`
//! proofs over the Wiedemann binary tower `GF(2^16) ⊂ GF(2^64) ⊂ GF(2^192)` and Keccak-256
//! (`sol_keccak256`-identical) with parallel `[HKKTW26]` PoW grinding and HVZK BaseFold openings.
//!
//! Every blinding value (blind words, pads, mask coefficients, `omega`, Stage-0 salts) comes from a
//! `ProverTape` keyed by the caller's 32 bytes of entropy ([`os_entropy`] in production), so a
//! proof hides its witness only as well as that entropy is secret and fresh.

extern crate std;

use std::vec;
use std::vec::Vec;

use dsig_field::rng::XofRng;

use crate::field::{
    CosetDomain, Ext3, GF2_64, bit_reverse, eq_at_index, fill_eq_table, mle_u64_with_eq,
    xor_transform_ext3,
};
use crate::keccak::{Digest, HostKeccak256, host_keccak256};
use crate::pcs::{
    BaseFoldParams, MAX_QUERIES, STAGE0_SALT_BYTES, eval_phi, fold_pair, hash_inner_leaf_4,
    hash_merkle_node, hash_stage0_leaf,
};
use crate::slab::*;
use crate::transcript::KeccakTranscript;
use crate::wire::MAX_BATCH_COUNT;
use crate::slbc::{
    BlockRef, LRow, LSide, LowerSink, SLBC_MAGIC, SLIR_MAGIC, SLIR_VERSION, SlbcError, SlbcHeader,
    SlbcVk, ceil_log2, lower_and_rows, lower_tail, slir_layout,
};
use crate::wprg::{LeanShiftOp, VkView, WprgView};

/// 32 bytes of operating-system randomness (`/dev/urandom`, as `dsig_field::rng::XofRng::from_os`)
/// for the `entropy` argument of [`prove_solana_slab`], [`prove_solana_slab_batch`] and
/// [`prove_slbc_for_sbf`]. Fixed entropy is for reproducible test vectors only.
pub fn os_entropy() -> std::io::Result<[u8; 32]> {
    use std::io::Read;
    let mut e = [0u8; 32];
    std::fs::File::open("/dev/urandom")?.read_exact(&mut e)?;
    Ok(e)
}

const TAPE_DOMAIN: &[u8] = b"dsig-solana-wire/prover-tape/v1";

/// The random tape of one proving attempt: TurboSHAKE256 ([`XofRng`]) keyed by
/// `keccak256(TAPE_DOMAIN | entropy | vk_digest | statements_root | witness_digest | attempt)`.
///
/// Keying by the statement and the witness as well as the entropy hedges a repeated or constant
/// `entropy`: proofs of distinct witnesses never share a tape, so the joint linear system that
/// recovers witnesses from proofs sharing one (the HVZK audit's R-1) does not arise.
pub(crate) struct ProverTape(XofRng);

impl ProverTape {
    fn derive(
        entropy: &[u8; 32],
        vk_digest: &Digest,
        statements_root: &Digest,
        witness_digest: &Digest,
        attempt: u64,
    ) -> Self {
        let mut key_in = Vec::with_capacity(TAPE_DOMAIN.len() + 4 * 32 + 8);
        key_in.extend_from_slice(TAPE_DOMAIN);
        key_in.extend_from_slice(entropy);
        key_in.extend_from_slice(vk_digest);
        key_in.extend_from_slice(statements_root);
        key_in.extend_from_slice(witness_digest);
        key_in.extend_from_slice(&attempt.to_le_bytes());
        Self(XofRng::from_seed(host_keccak256(&key_in)))
    }

    fn next_u64(&mut self) -> u64 {
        let v = self.0.next_u64();
        #[cfg(test)]
        hvzk_tests::TAPE_TRACE.with(|t| t.borrow_mut().push(v));
        v
    }

    pub fn next_ext3(&mut self) -> Ext3 {
        Ext3([self.next_u64(), self.next_u64(), self.next_u64()])
    }

    pub fn next_salt(&mut self) -> [u8; STAGE0_SALT_BYTES] {
        let mut out = [0u8; STAGE0_SALT_BYTES];
        out[0..8].copy_from_slice(&self.next_u64().to_le_bytes());
        out[8..16].copy_from_slice(&self.next_u64().to_le_bytes());
        out
    }
}

/// Complete Merkle tree storing all levels bottom-up for Octopus-deduplicated opening emission.
struct MerkleTree {
    levels: Vec<Vec<Digest>>,
}

impl MerkleTree {
    fn build(leaves: Vec<Digest>) -> Self {
        assert!(leaves.len().is_power_of_two());
        let mut levels = vec![leaves];
        let mut lvl_idx = 0u8;
        while levels.last().unwrap().len() > 1 {
            let prev = levels.last().unwrap();
            let mut next = Vec::with_capacity(prev.len() / 2);
            for (p, pair) in prev.chunks_exact(2).enumerate() {
                next.push(hash_merkle_node(&HostKeccak256, lvl_idx, p as u32, &pair[0], &pair[1]));
            }
            levels.push(next);
            lvl_idx += 1;
        }
        Self { levels }
    }

    fn root(&self) -> Digest {
        self.levels.last().unwrap()[0]
    }

    fn emit_octopus_siblings(&self, sorted_unique_indices: &[usize], out: &mut Vec<u8>) {
        let height = self.levels.len() - 1;
        let mut cur: Vec<usize> = sorted_unique_indices.to_vec();
        for lvl in 0..height {
            let nodes = &self.levels[lvl];
            let mut next = Vec::with_capacity(cur.len());
            let mut i = 0usize;
            while i < cur.len() {
                let idx = cur[i];
                let parent = idx >> 1;
                if (idx & 1) == 0 && i + 1 < cur.len() && cur[i + 1] == idx + 1 {
                    next.push(parent);
                    i += 2;
                } else {
                    let sib = idx ^ 1;
                    out.extend_from_slice(&nodes[sib]);
                    next.push(parent);
                    i += 1;
                }
            }
            cur = next;
        }
        debug_assert_eq!(cur, vec![0]);
    }
}

/// In-place Möbius transform on `GF(2^64)` vector of power-of-two length.
fn mobius_gf64(a: &mut [GF2_64]) {
    let n = a.len();
    debug_assert!(n.is_power_of_two());
    let mut step = 1usize;
    while step < n {
        let chunk = step << 1;
        let mut base = 0usize;
        while base < n {
            for i in 0..step {
                let lo = a[base + i];
                a[base + step + i] ^= lo;
            }
            base += chunk;
        }
        step = chunk;
    }
}

/// Evaluate `2^m` LCH novel-basis `GF(2^64)` coefficients on disjoint coset `dom` at step 0.
fn coset_fft_gf64(coeffs: &[GF2_64], d: usize, dom: &CosetDomain) -> Vec<GF2_64> {
    let m = coeffs.len().trailing_zeros() as usize;
    let n = 1usize << d;
    let mut cur: Vec<GF2_64> = (0..n).map(|k| coeffs[bit_reverse(k >> (d - m), m)]).collect();
    let mut next = vec![GF2_64::ZERO; n];
    for s in (0..m).rev() {
        let half_bits = d - s - 1;
        let half = 1usize << half_bits;
        let half_mask = half - 1;
        let block = half << 1;
        for p in 0..(n / 2) {
            let group = p >> half_bits;
            let j = p & half_mask;
            let base = group * block;
            let tw = dom.twiddle(s, p);
            let o = cur[base + half + j];
            let lo = cur[base + j] ^ (o * tw);
            next[2 * p] = lo;
            next[2 * p + 1] = lo ^ o;
        }
        core::mem::swap(&mut cur, &mut next);
    }
    cur
}

/// Evaluate `2^m` LCH novel-basis `Ext3` coefficients on disjoint coset `dom` at step 0.
fn coset_fft_ext3(coeffs: &[Ext3], d: usize, dom: &CosetDomain) -> Vec<Ext3> {
    let m = coeffs.len().trailing_zeros() as usize;
    let n = 1usize << d;
    let mut cur: Vec<Ext3> = (0..n).map(|k| coeffs[bit_reverse(k >> (d - m), m)]).collect();
    let mut next = vec![Ext3::ZERO; n];
    for s in (0..m).rev() {
        let half_bits = d - s - 1;
        let half = 1usize << half_bits;
        let half_mask = half - 1;
        let block = half << 1;
        for p in 0..(n / 2) {
            let group = p >> half_bits;
            let j = p & half_mask;
            let base = group * block;
            let tw = dom.twiddle(s, p);
            let o = cur[base + half + j];
            let lo = cur[base + j] ^ o.mul_gf64(tw);
            next[2 * p] = lo;
            next[2 * p + 1] = lo ^ o;
        }
        core::mem::swap(&mut cur, &mut next);
    }
    cur
}

fn fold_ext3_vec(v: &[Ext3], r: Ext3) -> Vec<Ext3> {
    v.chunks_exact(2).map(|p| p[0] ^ (r * (p[0] ^ p[1]))).collect()
}

fn quad_round_msg(a: &[Ext3], b: &[Ext3]) -> [Ext3; 2] {
    let (mut c0, mut c2) = (Ext3::ZERO, Ext3::ZERO);
    for (p, q) in a.chunks_exact(2).zip(b.chunks_exact(2)) {
        c0 ^= p[0] * q[0];
        c2 ^= (p[0] ^ p[1]) * (q[0] ^ q[1]);
    }
    [c0, c2]
}

/// Parallel multi-threaded `[HKKTW26]` Keccak-256 PoW grinder on host.
fn grind_pow_host(t: &KeccakTranscript, pow_bits: u32) -> u64 {
    if pow_bits == 0 {
        return 0;
    }
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).min(24);
    let found = AtomicBool::new(false);
    let winner = AtomicU64::new(0);
    let state = t.state;
    std::thread::scope(|s| {
        for tid in 0..n_threads {
            let found_ref = &found;
            let winner_ref = &winner;
            s.spawn(move || {
                let mut frame = [0u8; 44];
                frame[..32].copy_from_slice(&state);
                frame[32..36].copy_from_slice(b"POW1");
                let mut nonce = tid as u64;
                let stride = n_threads as u64;
                let mut iter = 0u32;
                loop {
                    if (iter & 0x3FFF) == 0 && found_ref.load(Ordering::Relaxed) {
                        return;
                    }
                    frame[36..44].copy_from_slice(&nonce.to_le_bytes());
                    let d = host_keccak256(&frame);
                    let lo = u64::from_le_bytes(d[0..8].try_into().unwrap());
                    if lo.trailing_zeros() >= pow_bits {
                        if !found_ref.swap(true, Ordering::SeqCst) {
                            winner_ref.store(nonce, Ordering::SeqCst);
                        }
                        return;
                    }
                    nonce = nonce.wrapping_add(stride);
                    iter = iter.wrapping_add(1);
                }
            });
        }
    });
    winner.load(Ordering::SeqCst)
}

/// Check `GF(2)`-span of `{eq(rho_w, w)}_{w < 2^wv}` equals `Ext3` (`192` bits) for exact HVZK.
fn eq_spans_gf192(rho_w: &[Ext3]) -> bool {
    let n = 1usize << rho_w.len();
    let mut eq = vec![Ext3::ZERO; n];
    fill_eq_table(rho_w, &mut eq);
    let mut basis: Vec<([u64; 3], usize)> = Vec::with_capacity(192);
    for e in eq {
        let mut x = e.0;
        for &(b, p) in &basis {
            if ((x[p / 64] >> (p % 64)) & 1) == 1 {
                x[0] ^= b[0];
                x[1] ^= b[1];
                x[2] ^= b[2];
            }
        }
        let mut piv = None;
        for limb in 0..3 {
            if x[limb] != 0 {
                piv = Some(limb * 64 + x[limb].trailing_zeros() as usize);
                break;
            }
        }
        if let Some(p) = piv {
            basis.push((x, p));
            if basis.len() == 192 {
                return true;
            }
        }
    }
    false
}

/// Whether the blind weights `{eq(r_rows_lo, i) eq(r_j, j)}` of an outer final span `GF(2^192)`
/// over `GF(2)`, i.e. whether the final is uniformly masked. Impossible below two blind row
/// variables (`64 << 1 < 192` weights), which `wprg::MIN_ROW_VARS` rules out.
fn outer_finals_masked(r_j: &[Ext3], r_rows_lo: &[Ext3]) -> bool {
    let vars: Vec<Ext3> = r_j.iter().chain(r_rows_lo).copied().collect();
    eq_spans_gf192(&vars)
}

/// Encode public I/O word constraints `[(word_idx, value)]` into canonical bytes and return `(bytes, digest)`.
pub fn encode_public_io(pub_words: &[(u16, u64)]) -> (Vec<u8>, Digest) {
    assert!(pub_words.len() <= 64);
    let mut out = Vec::with_capacity(2 + 10 * pub_words.len());
    out.extend_from_slice(&(pub_words.len() as u16).to_le_bytes());
    for &(w, v) in pub_words {
        out.extend_from_slice(&w.to_le_bytes());
        out.extend_from_slice(&v.to_le_bytes());
    }
    let digest = host_keccak256(&out);
    (out, digest)
}

/// Encode `B = 2^{log_b}` batched public I/O statements into packed blocks and compute
/// `statements_root = keccak256(B_u16_le || pub_io_digest_0 || ... || pub_io_digest_{B-1})`.
pub fn encode_batched_statements(pub_words_batch: &[&[(u16, u64)]]) -> (Vec<u8>, Digest) {
    let b = pub_words_batch.len();
    assert!(b.is_power_of_two() && b <= MAX_BATCH_COUNT);
    let mut packed = Vec::new();
    let mut root_in = Vec::with_capacity(2 + 32 * b);
    root_in.extend_from_slice(&(b as u16).to_le_bytes());
    for pw in pub_words_batch {
        let (blk, d) = encode_public_io(pw);
        packed.extend_from_slice(&blk);
        root_in.extend_from_slice(&d);
    }
    let root = host_keccak256(&root_in);
    (packed, root)
}

/// Encode a `WprgVk` PDA payload (`[wprg_len: u32][wprg_bytes][shout_spec_bytes]`) and return `(payload, vk_digest)`.
pub fn encode_vk_payload(
    wprg_bytes: &[u8],
    shout_pairs: &[(u16, u16)],
    shout_table: &[u64],
) -> (Vec<u8>, Digest) {
    let mut out = Vec::with_capacity(4 + wprg_bytes.len() + 4 + 4 * shout_pairs.len() + 8 * shout_table.len());
    out.extend_from_slice(&(wprg_bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(wprg_bytes);
    if shout_pairs.is_empty() {
        assert!(shout_table.is_empty());
        out.extend_from_slice(&[0u8; 4]);
    } else {
        assert!(shout_pairs.len().is_power_of_two() && shout_table.len().is_power_of_two());
        let log_t = shout_table.len().trailing_zeros() as u8;
        out.extend_from_slice(&(shout_pairs.len() as u16).to_le_bytes());
        out.push(log_t);
        out.push(0);
        for &(aw, vw) in shout_pairs {
            out.extend_from_slice(&aw.to_le_bytes());
            out.extend_from_slice(&vw.to_le_bytes());
        }
        for &entry in shout_table {
            out.extend_from_slice(&entry.to_le_bytes());
        }
    }
    assert!(VkView::parse(&out).is_some(), "encoded VK payload must parse cleanly");
    let digest = host_keccak256(&out);
    (out, digest)
}

/// Execute a `PanZk.Zkvm.WordCompile.compileWordRegion` circuit on its input words, producing the
/// full word trace.
///
/// Compiled rows are causal: row `r` defines word `input_words + r`, which occurs unshifted in
/// `C` and otherwise only left-shifted, so each bit is fixed from bit `0` upward by the residual
/// `(A & B) ^ C` of the row. Returns `None` if the circuit does not have this shape or a row is
/// left unsatisfied.
pub fn solve_lean_wprg_trace(wprg: &WprgView<'_>, inputs: &[u64]) -> Option<Vec<u64>> {
    if inputs.len() != wprg.input_words || wprg.num_words != wprg.input_words + wprg.num_and_rows {
        return None;
    }
    let mut w = vec![0u64; wprg.num_words];
    w[..inputs.len()].copy_from_slice(inputs);
    for row in 0..wprg.num_and_rows {
        let target = wprg.input_words + row;
        let mut val = 0u64;
        for bit in 0..64 {
            w[target] = val;
            let [a, b, c] = wprg.eval_row(row, &w);
            val |= (((a & b) ^ c) >> bit & 1) << bit;
        }
        w[target] = val;
        let [a, b, c] = wprg.eval_row(row, &w);
        if (a & b) ^ c != 0 {
            return None;
        }
    }
    Some(w)
}

/// The HVZK mask polynomial of the inner sumcheck (see `slab.rs`):
/// `g(x) = a_0 prod_l x_l + sum_i (d_i + c_i x_i^2) prod_{l != i} x_l`.
pub(crate) struct InnerMask {
    a0: Ext3,
    d: Vec<Ext3>,
    c: Vec<Ext3>,
}

impl InnerMask {
    /// `coeffs` in slot order: `a_0`, `d_0..d_n`, `c_0..c_n`.
    pub(crate) fn new(coeffs: &[Ext3], n: usize) -> Self {
        assert_eq!(coeffs.len(), zk_mask_coeff_count(n));
        Self { a0: coeffs[0], d: coeffs[1..1 + n].to_vec(), c: coeffs[1 + n..].to_vec() }
    }

    /// `sum_{x in {0,1}^n} g(x) = a_0 + sum_i c_i` (the `d_i` cancel in characteristic 2).
    pub(crate) fn hypercube_sum(&self) -> Ext3 {
        self.c.iter().fold(self.a0, |acc, &c| acc ^ c)
    }
}

/// Run the inner sumcheck on `W M + lambda g`. `round(c0, c2)` publishes one round message and
/// returns its challenge. Returns `(rho, M(rho), g(rho))`.
pub(crate) fn masked_inner_sumcheck(
    mut w_tbl: Vec<Ext3>,
    mut m_tbl: Vec<Ext3>,
    mask: &InnerMask,
    lambda: Ext3,
    mut round: impl FnMut(Ext3, Ext3) -> Ext3,
) -> (Vec<Ext3>, Ext3, Ext3) {
    let n = mask.d.len();
    assert_eq!(w_tbl.len(), 1usize << n);
    let mut rho = Vec::with_capacity(n);
    // `p = prod_{l<k} rho_l`; `acc = sum_{i<k} u_i(rho_i) prod_{l<k, l != i} rho_l`.
    let (mut p, mut acc) = (Ext3::ONE, Ext3::ZERO);
    for k in 0..n {
        let [f0, f2] = quad_round_msg(&w_tbl, &m_tbl);
        let c0 = f0 ^ (lambda * p * mask.d[k]);
        let c2 = f2 ^ (lambda * p * mask.c[k]);
        let r = round(c0, c2);
        #[cfg(test)]
        hvzk_tests::INNER_TRACE.with(|tr| {
            let (w, m) = ([w_tbl[0], w_tbl[1]], [m_tbl[0], m_tbl[1]]);
            tr.borrow_mut().push(hvzk_tests::RoundTrace { f: [f0, f2], c: [c0, c2], w, m, r })
        });
        rho.push(r);
        acc = (r * acc) ^ (p * (mask.d[k] ^ (mask.c[k] * r * r)));
        p *= r;
        w_tbl = fold_ext3_vec(&w_tbl, r);
        m_tbl = fold_ext3_vec(&m_tbl, r);
    }
    (rho, m_tbl[0], (mask.a0 * p) ^ acc)
}

/// Output of the host prover: canonical v2 binary proof + digests for Solana instructions.
pub struct ProvedSlab {
    pub proof_bytes: Vec<u8>,
    pub vk_digest: Digest,
    pub statements_root: Digest,
    pub batch_count: u16,
    pub security_tier: u8,
}

/// Prove a single (`B = 1`) Lean `WPRG` + optional `ShoutRead` + `PublicIO` statement under `Everyday80`,
/// blinded from `entropy` (see `ProverTape`; [`os_entropy`] for production).
pub fn prove_solana_slab(
    vk_payload: &[u8],
    witness: &[u64],
    pub_words: &[(u16, u64)],
    entropy: &[u8; 32],
) -> ProvedSlab {
    prove_solana_slab_batch(vk_payload, &[witness], &[pub_words], entropy)
}

/// Prove `B = 2^{log_b}` (`1 <= B <= 8`) independent statements of the same frozen `WprgVk` inside
/// ONE unified `SolanaKeccakSlab` v2 proof sharing ONE outer zerocheck, ONE `ShoutRead` GKR + table
/// check, ONE Ring-Switch, and ONE 190-query Disjoint-Coset `ZkBaseFold` opening, blinded from
/// `entropy` (see `ProverTape`; [`os_entropy`] for production).
pub fn prove_solana_slab_batch(
    vk_payload: &[u8],
    witnesses: &[&[u64]],
    pub_words_batch: &[&[(u16, u64)]],
    entropy: &[u8; 32],
) -> ProvedSlab {
    let batch_count = witnesses.len();
    assert_eq!(batch_count, pub_words_batch.len());
    assert!(batch_count.is_power_of_two() && batch_count <= MAX_BATCH_COUNT);
    let log_b = batch_count.trailing_zeros() as usize;

    let vk = VkView::parse(vk_payload).expect("valid VK payload");
    let rows = host_rows(&vk);
    for inst in 0..batch_count {
        let w = witnesses[inst];
        assert_eq!(w.len(), vk.wprg.num_words);
        assert!(host_rows_hold(&rows, w), "witness[{inst}] must satisfy every AND row");
        assert!(vk.shout.eval_check(w), "witness[{inst}] must satisfy ShoutRead table lookups");
        for &(w_idx, val) in pub_words_batch[inst] {
            assert_eq!(w[w_idx as usize], val, "witness[{inst}] must satisfy PublicIO word {w_idx}");
        }
    }

    let vk_digest = host_keccak256(vk_payload);
    let (pub_blocks, statements_root) = encode_batched_statements(pub_words_batch);
    let wv_s = vk.wprg.word_vars();
    let rv_s = vk.row_vars();
    let wv_total = wv_s + log_b;
    let rv_total = rv_s + log_b;
    let params = BaseFoldParams::everyday80(wv_total).expect("supported word_vars_total in 8..=13");
    let m = params.code_word_vars;
    let d0 = params.d0();
    let h = HostKeccak256;
    let dom = CosetDomain::disjoint(d0, m);

    let single_words = 1usize << wv_s;
    let half_words = 1usize << wv_total;
    // Each outer final carries `64 << mv` blind bits, which must be able to cover `GF(2^192)`.
    let mv = rv_total.min(wv_total - 2);
    assert!(64usize << mv >= 192, "outer finals cannot be blinded with {mv} blind row variables");

    let mut witness_bytes = Vec::with_capacity(8 * batch_count * vk.wprg.num_words);
    for w in witnesses {
        w.iter().for_each(|x| witness_bytes.extend_from_slice(&x.to_le_bytes()));
    }
    let witness_digest = host_keccak256(&witness_bytes);
    drop(witness_bytes);

    let mut attempt = 0u64;
    loop {
        let mut rng = ProverTape::derive(entropy, &vk_digest, &statements_root, &witness_digest, attempt);
        attempt += 1;

        let mut data_words = vec![0u64; half_words];
        for (inst, w) in witnesses.iter().enumerate() {
            let base = inst << wv_s;
            data_words[base..base + w.len()].copy_from_slice(w);
        }
        let blind_words: Vec<u64> = (0..half_words).map(|_| rng.next_u64()).collect();

        // Build `P_M[0..2^m]`: lower half `M` (`b = 0` then `b = 1`), upper subcube `P_r` uniform pads.
        let mut p_m = vec![GF2_64::ZERO; 1usize << m];
        for i in 0..half_words {
            p_m[i] = GF2_64(data_words[i]);
            p_m[half_words + i] = GF2_64(blind_words[i]);
        }
        let pad_start = (1usize << m) - (1usize << params.pad_vars);
        for slot in &mut p_m[pad_start..] {
            *slot = GF2_64(rng.next_u64());
        }
        // HVZK inner-sumcheck mask coefficients (see `slab.rs`), three limbs each, below the pads.
        let inner_vars = 6 + wv_total + 1;
        let mask_coeffs: Vec<Ext3> = (0..zk_mask_coeff_count(inner_vars)).map(|_| rng.next_ext3()).collect();
        let mask_off = zk_mask_offset(m);
        assert!(half_words << 1 <= mask_off && mask_off + ZK_MASK_SLOTS <= pad_start);
        for (v, coeff) in mask_coeffs.iter().enumerate() {
            for limb in 0..3 {
                p_m[mask_off + ((limb << 6) | v)] = GF2_64(coeff.0[limb]);
            }
        }
        let omega: Vec<Ext3> = (0..(1usize << m)).map(|_| rng.next_ext3()).collect();

        // Encode `P_M` and `omega` on disjoint coset `e_d0 + span(e_0, ..., e_{d0-1})`.
        let mut p_m_coeffs = p_m.clone();
        mobius_gf64(&mut p_m_coeffs);
        let code_m = coset_fft_gf64(&p_m_coeffs, d0, &dom);

        let mut omega_coeffs = omega.clone();
        xor_transform_ext3(&mut omega_coeffs);
        let code_omega = coset_fft_ext3(&omega_coeffs, d0, &dom);

        // Build Stage-0 Merkle tree (`fold_0 = 1`, 2 symbols per leaf + 16 B salt).
        let n_leaves0 = params.stage0_leaves();
        let salts0: Vec<[u8; STAGE0_SALT_BYTES]> = (0..n_leaves0).map(|_| rng.next_salt()).collect();
        let leaves0: Vec<Digest> = (0..n_leaves0)
            .map(|q| {
                hash_stage0_leaf(
                    &h,
                    code_m[2 * q],
                    code_m[2 * q + 1],
                    code_omega[2 * q],
                    code_omega[2 * q + 1],
                    &salts0[q],
                )
            })
            .collect();
        let tree0 = MerkleTree::build(leaves0);
        let root0 = tree0.root();

        // Assemble v2 proof header + batched public I/O blocks.
        let mut proof = Vec::with_capacity(108_000);
        proof.extend_from_slice(PROOF_MAGIC);
        proof.push(PROOF_VERSION);
        proof.push(params.security_tier);
        proof.push(wv_s as u8);
        proof.push(rv_s as u8);
        proof.push(log_b as u8);
        proof.push(0u8);
        proof.extend_from_slice(&(pub_blocks.len() as u16).to_le_bytes());
        proof.extend_from_slice(&root0);
        proof.extend_from_slice(&pub_blocks);

        let mut t = KeccakTranscript::new(&h, b"solana-keccak-slab");
        t.absorb_digest(&h, TAG_VK, &vk_digest);
        t.absorb_digest(&h, TAG_PUB_IO, &statements_root);
        t.absorb_u64(&h, TAG_BATCH, batch_count as u64);
        t.absorb(&h, TAG_PARAMS, &params.descriptor());
        t.absorb_digest(&h, TAG_ROOT0, &root0);

        // 1. WPRG Outer Zerocheck (`6 + rv_s + log_b + 1` degree-3 rounds on Wiedemann nodes `{0, 1, X_0, X_0+1}`).
        let mut tau_j = [Ext3::ZERO; 6];
        let mut tau_i = vec![Ext3::ZERO; rv_s];
        let mut tau_b = vec![Ext3::ZERO; log_b];
        t.fill_challenges(&h, &mut tau_j);
        t.fill_challenges(&h, &mut tau_i);
        t.fill_challenges(&h, &mut tau_b);

        let mut eq_tau_j = [Ext3::ZERO; 64];
        fill_eq_table(&tau_j, &mut eq_tau_j);
        let mut eq_tau_i = vec![Ext3::ZERO; 1usize << rv_s];
        fill_eq_table(&tau_i, &mut eq_tau_i);
        let mut eq_tau_b = vec![Ext3::ZERO; batch_count];
        fill_eq_table(&tau_b, &mut eq_tau_b);

        let outer_vars = 6 + rv_total + 1;
        let outer_size = 1usize << outer_vars;
        let sub_total = wv_total - 2;
        let quad_stride = 1usize << sub_total;

        let mut e_tbl = vec![Ext3::ZERO; outer_size];
        let mut a_tbl = vec![Ext3::ZERO; outer_size];
        let mut b_tbl = vec![Ext3::ZERO; outer_size];
        let mut c_tbl = vec![Ext3::ZERO; outer_size];

        for inst in 0..batch_count {
            let inst_words = &data_words[inst * single_words..(inst + 1) * single_words];
            let etb = eq_tau_b[inst];
            for (i, row) in rows.iter().enumerate() {
                let [va, vb, vc] = eval_host_row(row, inst_words);
                let base = (inst << (rv_s + 6)) | (i << 6);
                let eti = etb * eq_tau_i[i];
                for j in 0..64 {
                    e_tbl[base | j] = eti * eq_tau_j[j];
                    a_tbl[base | j] = Ext3::from_bit(((va >> j) & 1) == 1);
                    b_tbl[base | j] = Ext3::from_bit(((vb >> j) & 1) == 1);
                    c_tbl[base | j] = Ext3::from_bit(((vc >> j) & 1) == 1);
                }
            }
        }
        let rb1_base = 1usize << (6 + rv_total);
        for i in 0..(1usize << mv) {
            let base = rb1_base | (i << 6);
            let ba = blind_words[i];
            let bb = blind_words[quad_stride + i];
            let bc = blind_words[2 * quad_stride + i];
            for j in 0..64 {
                a_tbl[base | j] = Ext3::from_bit(((ba >> j) & 1) == 1);
                b_tbl[base | j] = Ext3::from_bit(((bb >> j) & 1) == 1);
                c_tbl[base | j] = Ext3::from_bit(((bc >> j) & 1) == 1);
            }
        }

        let mut r_outer = Vec::with_capacity(outer_vars);
        for _ in 0..outer_vars {
            let half = e_tbl.len() / 2;
            let (mut g0, mut g2, mut g3) = (Ext3::ZERO, Ext3::ZERO, Ext3::ZERO);
            for k in 0..half {
                let (e0, e1) = (e_tbl[2 * k], e_tbl[2 * k + 1]);
                let (a0, a1) = (a_tbl[2 * k], a_tbl[2 * k + 1]);
                let (b0, b1) = (b_tbl[2 * k], b_tbl[2 * k + 1]);
                let (c0, c1) = (c_tbl[2 * k], c_tbl[2 * k + 1]);
                g0 ^= e0 * ((a0 * b0) ^ c0);
                let (de, da, db, dc) = (e0 ^ e1, a0 ^ a1, b0 ^ b1, c0 ^ c1);
                let ex = e0 ^ de.mul_x0();
                let ax = a0 ^ da.mul_x0();
                let bx = b0 ^ db.mul_x0();
                let cx = c0 ^ dc.mul_x0();
                g2 ^= ex * ((ax * bx) ^ cx);
                let ex1 = ex ^ de;
                let ax1 = ax ^ da;
                let bx1 = bx ^ db;
                let cx1 = cx ^ dc;
                g3 ^= ex1 * ((ax1 * bx1) ^ cx1);
            }
            proof.extend_from_slice(&g0.to_bytes());
            proof.extend_from_slice(&g2.to_bytes());
            proof.extend_from_slice(&g3.to_bytes());
            t.absorb_ext3(&h, TAG_OUTER_RD, &[g0, g2, g3]);
            let r = t.challenge_ext3(&h);
            r_outer.push(r);
            e_tbl = fold_ext3_vec(&e_tbl, r);
            a_tbl = fold_ext3_vec(&a_tbl, r);
            b_tbl = fold_ext3_vec(&b_tbl, r);
            c_tbl = fold_ext3_vec(&c_tbl, r);
        }
        let finals = [a_tbl[0], b_tbl[0], c_tbl[0]];
        for f in finals {
            proof.extend_from_slice(&f.to_bytes());
        }
        t.absorb_ext3(&h, TAG_OUTER_FIN, &finals);
        let gamma_word = t.challenge_nonzero_ext3(&h);

        let r_j = &r_outer[0..6];
        let r_i = &r_outer[6..6 + rv_s];
        let r_b = &r_outer[6 + rv_s..6 + rv_total];
        let r_rows = &r_outer[6..6 + rv_total];
        let r_rb = r_outer[6 + rv_total];
        if r_rb.is_zero() || r_rb == Ext3::ONE {
            continue;
        }
        // Each final is `(1 + r_rb) data + r_rb pad_tail sum_{i,j} eq(r_rows_lo, i) eq(r_j, j) blind(i, j)`:
        // uniform given the data exactly when `pad_tail != 0` and those weights span `GF(2^192)`.
        let pad_tail = r_rows[mv..rv_total].iter().fold(Ext3::ONE, |acc, &x| acc * (Ext3::ONE ^ x));
        if pad_tail.is_zero() || !outer_finals_masked(r_j, &r_rows[..mv]) {
            continue;
        }
        let scale_data = Ext3::ONE ^ r_rb;

        // 2. Optional batched ShoutRead sub-protocol (`num_reads_s * B` reads into ONE shared table).
        let mut tau_k_shout = Vec::new();
        let mut tau_j_shout = [Ext3::ZERO; 6];
        let mut r_gkr_b = Vec::new();
        let mut r_gkr_k = Vec::new();
        if vk.shout.enabled() {
            let rvars_s = vk.shout.read_vars();
            let rvars_total = rvars_s + log_b;
            let num_reads_total = vk.shout.num_reads * batch_count;
            let log_t = vk.shout.log_table;
            let depth = vk.shout.gkr_depth();
            tau_k_shout = vec![Ext3::ZERO; rvars_total];
            t.fill_challenges(&h, &mut tau_k_shout);
            t.fill_challenges(&h, &mut tau_j_shout);

            let mut eq_tk = vec![Ext3::ZERO; 1usize << rvars_total];
            fill_eq_table(&tau_k_shout, &mut eq_tk);
            let mut eq_tj = [Ext3::ZERO; 64];
            fill_eq_table(&tau_j_shout, &mut eq_tj);

            let mut v_read = Ext3::ZERO;
            let mut e_vec = vec![Ext3::ZERO; 1usize << log_t];
            for inst in 0..batch_count {
                for k in 0..vk.shout.num_reads {
                    let (aw, vw) = vk.shout.read_pair(k);
                    let k_tot = (inst << rvars_s) | k;
                    let aw_tot = (inst << wv_s) | aw;
                    let vw_tot = (inst << wv_s) | vw;
                    v_read ^= eq_tk[k_tot] * mle_u64_with_eq(data_words[vw_tot], &eq_tj);
                    e_vec[data_words[aw_tot] as usize] ^= eq_tk[k_tot];
                }
            }
            proof.extend_from_slice(&v_read.to_bytes());
            t.absorb_ext3(&h, TAG_SHOUT_VREAD, &[v_read]);

            let mut t_vec: Vec<Ext3> = (0..(1usize << log_t))
                .map(|ti| mle_u64_with_eq(vk.shout.table_entry(ti), &eq_tj))
                .collect();
            let mut r_t = Vec::with_capacity(log_t);
            for _ in 0..log_t {
                let [c0, c2] = quad_round_msg(&t_vec, &e_vec);
                proof.extend_from_slice(&c0.to_bytes());
                proof.extend_from_slice(&c2.to_bytes());
                t.absorb_ext3(&h, TAG_SHOUT_T_RD, &[c0, c2]);
                let r = t.challenge_ext3(&h);
                r_t.push(r);
                t_vec = fold_ext3_vec(&t_vec, r);
                e_vec = fold_ext3_vec(&e_vec, r);
            }
            let ek_val = e_vec[0];
            proof.extend_from_slice(&ek_val.to_bytes());
            t.absorb_ext3(&h, TAG_SHOUT_EK, &[ek_val]);

            let mut layers: Vec<Vec<Ext3>> = vec![Vec::new(); depth + 1];
            let mut leaves = vec![Ext3::ZERO; num_reads_total * log_t];
            for inst in 0..batch_count {
                for k in 0..vk.shout.num_reads {
                    let (aw, _) = vk.shout.read_pair(k);
                    let k_tot = (inst << rvars_s) | k;
                    let addr = data_words[(inst << wv_s) | aw];
                    for b in 0..log_t {
                        let bit = ((addr >> b) & 1) == 1;
                        leaves[(k_tot << depth) | b] = (Ext3::ONE ^ r_t[b]) ^ Ext3::from_bit(bit);
                    }
                }
            }
            layers[depth] = leaves;
            for d in (0..depth).rev() {
                let child = &layers[d + 1];
                layers[d] = child.chunks_exact(2).map(|p| p[0] * p[1]).collect();
            }

            let mut cur_z = tau_k_shout.clone();
            for layer in 0..depth {
                let child = &layers[layer + 1];
                let mut left_v: Vec<Ext3> = child.chunks_exact(2).map(|p| p[0]).collect();
                let mut right_v: Vec<Ext3> = child.chunks_exact(2).map(|p| p[1]).collect();
                let mut eq_z = vec![Ext3::ZERO; 1usize << cur_z.len()];
                fill_eq_table(&cur_z, &mut eq_z);

                let mut r_layer = Vec::with_capacity(cur_z.len());
                for _ in 0..cur_z.len() {
                    let half = eq_z.len() / 2;
                    let (mut g0, mut g2, mut g3) = (Ext3::ZERO, Ext3::ZERO, Ext3::ZERO);
                    for k in 0..half {
                        let (e0, e1) = (eq_z[2 * k], eq_z[2 * k + 1]);
                        let (l0, l1) = (left_v[2 * k], left_v[2 * k + 1]);
                        let (r0, r1) = (right_v[2 * k], right_v[2 * k + 1]);
                        g0 ^= e0 * l0 * r0;
                        let (de, dl, dr) = (e0 ^ e1, l0 ^ l1, r0 ^ r1);
                        let ex = e0 ^ de.mul_x0();
                        let lx = l0 ^ dl.mul_x0();
                        let rx = r0 ^ dr.mul_x0();
                        g2 ^= ex * lx * rx;
                        g3 ^= (ex ^ de) * (lx ^ dl) * (rx ^ dr);
                    }
                    proof.extend_from_slice(&g0.to_bytes());
                    proof.extend_from_slice(&g2.to_bytes());
                    proof.extend_from_slice(&g3.to_bytes());
                    t.absorb_ext3(&h, TAG_SHOUT_GKR_RD, &[g0, g2, g3]);
                    let r = t.challenge_ext3(&h);
                    r_layer.push(r);
                    eq_z = fold_ext3_vec(&eq_z, r);
                    left_v = fold_ext3_vec(&left_v, r);
                    right_v = fold_ext3_vec(&right_v, r);
                }
                let (lv, rv_elem) = (left_v[0], right_v[0]);
                proof.extend_from_slice(&lv.to_bytes());
                proof.extend_from_slice(&rv_elem.to_bytes());
                t.absorb_ext3(&h, TAG_SHOUT_GKR_LR, &[lv, rv_elem]);
                let chal = t.challenge_ext3(&h);
                let mut next_z = Vec::with_capacity(r_layer.len() + 1);
                next_z.push(chal);
                next_z.extend_from_slice(&r_layer);
                cur_z = next_z;
            }
            r_gkr_b = cur_z[..depth].to_vec();
            r_gkr_k = cur_z[depth..].to_vec();
        }

        // 3. Batched Public I/O challenges.
        let mut tau_j_pub = [Ext3::ZERO; 6];
        t.fill_challenges(&h, &mut tau_j_pub);
        let eta_pub = t.challenge_nonzero_ext3(&h);
        let eta_batch = t.challenge_nonzero_ext3(&h);

        // 4. Unified Inner Sumcheck (`6 + wv_total + 1` degree-2 rounds on `M`).
        let beta_sv = t.challenge_nonzero_ext3(&h);
        let beta_sa = t.challenge_nonzero_ext3(&h);
        let beta_shi = t.challenge_nonzero_ext3(&h);
        let beta_pub = t.challenge_nonzero_ext3(&h);

        let inner_size = 1usize << inner_vars;
        let b1_off = half_words << 6;
        let mut w_tbl = vec![Ext3::ZERO; inner_size];

        let mut eq_r_j = [Ext3::ZERO; 64];
        fill_eq_table(r_j, &mut eq_r_j);
        let mut eq_r_i = vec![Ext3::ZERO; 1usize << rv_s];
        fill_eq_table(r_i, &mut eq_r_i);
        let mut eq_r_b = vec![Ext3::ZERO; batch_count];
        fill_eq_table(r_b, &mut eq_r_b);
        let g2 = gamma_word * gamma_word;

        // Data half (`b = 0`): batched WPRG transpose weights.
        for inst in 0..batch_count {
            let inst_scale = scale_data * eq_r_b[inst];
            for (i, (_, sides)) in rows.iter().enumerate() {
                let ei = inst_scale * eq_r_i[i];
                let coeffs = [ei, ei * gamma_word, ei * g2];
                for (side, &coeff) in coeffs.iter().enumerate() {
                    for &(w, op) in &sides[side] {
                        let base = ((inst << wv_s) | w) << 6;
                        for dst_bit in 0..64 {
                            if let Some(src_bit) = op.src_bit(dst_bit) {
                                w_tbl[base | src_bit] ^= coeff * eq_r_j[dst_bit];
                            }
                        }
                    }
                }
            }
        }

        // Blinding half (`b = 1`): WPRG blinding quadrants 0, 1, 2 across unified `r_rows`.
        let mut eq_r_rows_lo = vec![Ext3::ZERO; 1usize << mv];
        fill_eq_table(&r_rows[..mv], &mut eq_r_rows_lo);
        let scale_blind = r_rb * pad_tail;
        for i in 0..(1usize << mv) {
            let si = scale_blind * eq_r_rows_lo[i];
            let base_a = b1_off | (i << 6);
            let base_b = b1_off | ((quad_stride + i) << 6);
            let base_c = b1_off | ((2 * quad_stride + i) << 6);
            for j in 0..64 {
                let wij = si * eq_r_j[j];
                w_tbl[base_a | j] ^= wij;
                w_tbl[base_b | j] ^= gamma_word * wij;
                w_tbl[base_c | j] ^= g2 * wij;
            }
        }

        // Data half (`b = 0`): batched ShoutRead weights.
        if vk.shout.enabled() {
            let rvars_s = vk.shout.read_vars();
            let log_t = vk.shout.log_table;
            let mut eq_js = [Ext3::ZERO; 64];
            fill_eq_table(&tau_j_shout, &mut eq_js);
            for inst in 0..batch_count {
                for k in 0..vk.shout.num_reads {
                    let (aw, vw) = vk.shout.read_pair(k);
                    let k_tot = (inst << rvars_s) | k;
                    let aw_tot = (inst << wv_s) | aw;
                    let vw_tot = (inst << wv_s) | vw;
                    let ek_tau = eq_at_index(&tau_k_shout, k_tot);
                    let ek_gkr = eq_at_index(&r_gkr_k, k_tot);
                    for j in 0..64 {
                        w_tbl[(vw_tot << 6) | j] ^= beta_sv * ek_tau * eq_js[j];
                    }
                    for b in 0..log_t {
                        w_tbl[(aw_tot << 6) | b] ^= beta_sa * ek_gkr * eq_at_index(&r_gkr_b, b);
                    }
                    for j in log_t..64 {
                        w_tbl[(aw_tot << 6) | j] ^= beta_shi * ek_tau * eq_js[j];
                    }
                }
            }
        }

        // Data half (`b = 0`): batched Public I/O weights.
        let mut eq_jp = [Ext3::ZERO; 64];
        fill_eq_table(&tau_j_pub, &mut eq_jp);
        let mut eta_b_pow = Ext3::ONE;
        for (inst, pub_words) in pub_words_batch.iter().enumerate() {
            let mut eta_p_pow = Ext3::ONE;
            for &(w_idx, _) in *pub_words {
                let base = ((inst << wv_s) | (w_idx as usize)) << 6;
                let sc = beta_pub * eta_b_pow * eta_p_pow;
                for j in 0..64 {
                    w_tbl[base | j] ^= sc * eq_jp[j];
                }
                eta_p_pow *= eta_pub;
            }
            eta_b_pow *= eta_batch;
        }

        let mut m_tbl = Vec::with_capacity(inner_size);
        for &word in data_words.iter().chain(&blind_words) {
            for j in 0..64 {
                m_tbl.push(Ext3::from_bit(((word >> j) & 1) == 1));
            }
        }

        let mask = InnerMask::new(&mask_coeffs, inner_vars);
        let mask_sum = mask.hypercube_sum();
        // Test-only cheat: publish `G + e` for the mask sum (then fix up `g(rho)` below).
        #[cfg(test)]
        let forge_e = hvzk_tests::FORGE_MASK_SUM.with(|f| f.get());
        #[cfg(test)]
        let mask_sum = mask_sum ^ forge_e.unwrap_or(Ext3::ZERO);
        proof.extend_from_slice(&mask_sum.to_bytes());
        t.absorb_ext3(&h, TAG_ZK_MASK_SUM, &[mask_sum]);
        let zk_lambda = t.challenge_nonzero_ext3(&h);

        let (rho, seg_val, mask_eval) =
            masked_inner_sumcheck(w_tbl, m_tbl, &mask, zk_lambda, |c0, c2| {
                proof.extend_from_slice(&c0.to_bytes());
                proof.extend_from_slice(&c2.to_bytes());
                t.absorb_ext3(&h, TAG_INNER_RD, &[c0, c2]);
                t.challenge_ext3(&h)
            });
        proof.extend_from_slice(&seg_val.to_bytes());
        t.absorb_ext3(&h, TAG_SEG_VAL, &[seg_val]);
        // The cheat's `e` reaches the verifier's last inner claim as `lambda e prod rho`; claiming
        // `g(rho) + e prod rho` passes the inner check, so only the `g(rho)` binding can catch it.
        #[cfg(test)]
        let mask_eval = mask_eval ^ forge_e.map_or(Ext3::ZERO, |e| rho.iter().fold(e, |acc, &r| acc * r));
        proof.extend_from_slice(&mask_eval.to_bytes());
        t.absorb_ext3(&h, TAG_ZK_MASK_EVAL, &[mask_eval]);

        let rho_w = &rho[6..6 + wv_total];
        let rho_b = rho[6 + wv_total];
        // A zero challenge would make the mask's `P_k` vanish; resample (probability `2^-192`).
        if rho_b.is_zero() || rho_b == Ext3::ONE || !eq_spans_gf192(rho_w) || rho.iter().any(|r| r.is_zero()) {
            continue;
        }

        // 5. Wiedemann-Tower Galois–Vandermonde Ring-Switching (`s[0..64]` hidden unconditionally).
        let z_hi = &rho[6..6 + wv_total + 1];
        let mut eq_zhi = vec![Ext3::ZERO; 1usize << (wv_total + 1)];
        fill_eq_table(z_hi, &mut eq_zhi);
        let mut s_vec = [Ext3::ZERO; 64];
        for (y, &word) in data_words.iter().chain(&blind_words).enumerate() {
            let ey = eq_zhi[y];
            let mut bits = word;
            while bits != 0 {
                let u = bits.trailing_zeros() as usize;
                s_vec[u] ^= ey;
                bits &= bits - 1;
            }
        }
        let s_start = proof.len();
        for su in s_vec {
            proof.extend_from_slice(&su.to_bytes());
        }
        t.absorb(&h, TAG_RS_S, &proof[s_start..]);
        let alpha_rs = t.challenge_nonzero_ext3(&h);
        let zk_mu = t.challenge_nonzero_ext3(&h);

        // 6. Interleaved mask fold + Lockstep BaseFold sumcheck & Merkle commitments.
        // Weight: ring switch on `M`, plus `mu * L` on the HVZK mask block.
        let mut w_rs = vec![Ext3::ZERO; 1usize << m];
        for y in 0..(1usize << (wv_total + 1)) {
            w_rs[y] = eval_phi(alpha_rs, eq_zhi[y]);
        }
        let mut mono = [Ext3::ZERO; ZK_MASK_MAX_COEFFS];
        zk_mask_monomials(&rho, &mut mono);
        for v in 0..mask_coeffs.len() {
            for limb in 0..3 {
                w_rs[mask_off + ((limb << 6) | v)] = zk_mu * zk_mask_limb_basis(limb) * mono[v];
            }
        }
        let mut mask_claim = Ext3::ZERO;
        for (om, wr) in omega.iter().zip(&w_rs) {
            mask_claim ^= *om * *wr;
        }
        proof.extend_from_slice(&mask_claim.to_bytes());
        t.absorb_ext3(&h, TAG_BF_MASK, &[mask_claim]);
        let gamma_bf = t.challenge_nonzero_ext3(&h);

        let mut p_gamma: Vec<Ext3> = p_m
            .iter()
            .zip(&omega)
            .map(|(&pm, &om)| Ext3::from_gf64(pm) ^ (gamma_bf * om))
            .collect();
        let mut code_cur: Vec<Ext3> = code_m
            .iter()
            .zip(&code_omega)
            .map(|(&cm, &co)| Ext3::from_gf64(cm) ^ (gamma_bf * co))
            .collect();

        let total_folds = params.total_folds();
        let mut inner_trees: Vec<(Vec<Ext3>, MerkleTree)> = Vec::new();
        let mut tree_idx = 0usize;
        let mut next_commit_step = params.fold_schedule[0];

        for step in 0..total_folds {
            let [c0, c2] = quad_round_msg(&p_gamma, &w_rs);
            proof.extend_from_slice(&c0.to_bytes());
            proof.extend_from_slice(&c2.to_bytes());
            t.absorb_ext3(&h, TAG_BF_RD, &[c0, c2]);
            let r = t.challenge_ext3(&h);

            p_gamma = fold_ext3_vec(&p_gamma, r);
            w_rs = fold_ext3_vec(&w_rs, r);
            code_cur = (0..code_cur.len() / 2)
                .map(|j| fold_pair(code_cur[2 * j], code_cur[2 * j + 1], dom.twiddle(step, j), r))
                .collect();

            if step + 1 == next_commit_step && tree_idx + 1 < params.num_trees {
                tree_idx += 1;
                let leaves: Vec<Digest> = code_cur
                    .chunks_exact(4)
                    .map(|ch| hash_inner_leaf_4(&h, &[ch[0], ch[1], ch[2], ch[3]]))
                    .collect();
                let tree = MerkleTree::build(leaves);
                let root_t = tree.root();
                proof.extend_from_slice(&root_t);
                t.absorb_digest(&h, TAG_BF_ROOT, &root_t);
                inner_trees.push((code_cur.clone(), tree));
                next_commit_step += params.fold_schedule[tree_idx];
            }
        }

        let mut final_coeffs = p_gamma;
        xor_transform_ext3(&mut final_coeffs);
        let fc_start = proof.len();
        for &c in &final_coeffs {
            proof.extend_from_slice(&c.to_bytes());
        }
        t.absorb(&h, TAG_BF_FINAL, &proof[fc_start..]);

        // 7. PoW grinding + sorted deduplicated Stage-0 & inner Octopus openings.
        let pow_nonce = grind_pow_host(&t, params.pow_bits);
        proof.extend_from_slice(&pow_nonce.to_le_bytes());
        assert!(t.verify_pow(&h, params.pow_bits, pow_nonce));

        let mut q_buf = [0u32; MAX_QUERIES];
        let unique_q = t.sample_sorted_unique_queries(&h, params.stage0_leaves(), params.queries, &mut q_buf);
        let mut active: Vec<usize> = q_buf[..unique_q].iter().map(|&q| q as usize).collect();

        for &q in &active {
            proof.extend_from_slice(&code_m[2 * q].to_bytes());
            proof.extend_from_slice(&code_m[2 * q + 1].to_bytes());
            proof.extend_from_slice(&code_omega[2 * q].to_bytes());
            proof.extend_from_slice(&code_omega[2 * q + 1].to_bytes());
            proof.extend_from_slice(&salts0[q]);
        }
        tree0.emit_octopus_siblings(&active, &mut proof);

        for (stage_code, stage_tree) in &inner_trees {
            let mut next_active = Vec::with_capacity(active.len());
            let mut pos = 0usize;
            while pos < active.len() {
                let fib = active[pos] >> 2;
                let mut present = [false; 4];
                while pos < active.len() && (active[pos] >> 2) == fib {
                    present[active[pos] & 3] = true;
                    pos += 1;
                }
                for slot in 0..4 {
                    if !present[slot] {
                        proof.extend_from_slice(&stage_code[4 * fib + slot].to_bytes());
                    }
                }
                next_active.push(fib);
            }
            stage_tree.emit_octopus_siblings(&next_active, &mut proof);
            active = next_active;
        }

        return ProvedSlab {
            proof_bytes: proof,
            vk_digest,
            statements_root,
            batch_count: batch_count as u16,
            security_tier: params.security_tier,
        };
    }
}

/// Host builder for a canonical 36-byte Lean `WPRG` v1 binary circuit (exact mirror of
/// `PanZk.Zkvm.WordCompile.encodeWordCircuitWprg`).
pub struct LeanWprgBuilder {
    pub num_words: usize,
    pub input_words: usize,
    pub output_offset: usize,
    pub output_words: usize,
    rows: Vec<([u64; 3], [Vec<(usize, LeanShiftOp)>; 3])>,
}

impl LeanWprgBuilder {
    pub fn new(input_words: usize) -> Self {
        Self { num_words: input_words, input_words, output_offset: 0, output_words: 0, rows: Vec::new() }
    }

    pub fn alloc_word(&mut self) -> usize {
        let id = self.num_words;
        self.num_words += 1;
        id
    }

    pub fn push_row(
        &mut self,
        ca: u64,
        ta: Vec<(usize, LeanShiftOp)>,
        cb: u64,
        tb: Vec<(usize, LeanShiftOp)>,
        cc: u64,
        tc: Vec<(usize, LeanShiftOp)>,
    ) {
        self.rows.push(([ca, cb, cc], [ta, tb, tc]));
    }

    /// Encode into exact 36-byte-header Lean `WPRG` v1 format.
    pub fn encode(&self) -> Vec<u8> {
        let num_and_rows = self.rows.len();
        let num_lins = 3 * num_and_rows;
        let total_terms: usize = self.rows.iter().map(|(_, t)| t[0].len() + t[1].len() + t[2].len()).sum();
        let mut out = Vec::with_capacity(36 + 8 * num_lins + 4 * (num_lins + 1) + 6 * total_terms);
        out.extend_from_slice(b"WPRG");
        out.extend_from_slice(&1u32.to_le_bytes());
        out.extend_from_slice(&(self.num_words as u32).to_le_bytes());
        out.extend_from_slice(&(self.input_words as u32).to_le_bytes());
        out.extend_from_slice(&(self.output_offset as u32).to_le_bytes());
        out.extend_from_slice(&(self.output_words as u32).to_le_bytes());
        out.extend_from_slice(&(num_and_rows as u32).to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&(total_terms as u32).to_le_bytes());
        for (c, _) in &self.rows {
            for &cv in c {
                out.extend_from_slice(&cv.to_le_bytes());
            }
        }
        let mut off = 0u32;
        out.extend_from_slice(&off.to_le_bytes());
        for (_, t) in &self.rows {
            for side in t {
                off += side.len() as u32;
                out.extend_from_slice(&off.to_le_bytes());
            }
        }
        for (_, t) in &self.rows {
            for side in t {
                for &(w, op) in side {
                    let (tag, arg) = op.encode();
                    out.extend_from_slice(&(w as u32).to_le_bytes());
                    out.push(tag);
                    out.push(arg);
                }
            }
        }
        assert!(WprgView::parse(&out).is_some());
        out
    }
}

/// One unrolled AND row: side constants and `(word, op)` terms.
pub type HostRow = ([u64; 3], [Vec<(usize, LeanShiftOp)>; 3]);

/// `(A, B, C)` of `row` on `words`.
pub fn eval_host_row(row: &HostRow, words: &[u64]) -> [u64; 3] {
    let (consts, sides) = row;
    let mut out = *consts;
    for (side, terms) in sides.iter().enumerate() {
        for &(w, op) in terms {
            out[side] ^= op.apply(words[w]);
        }
    }
    out
}

/// Every row satisfies `(A & B) ^ C = 0` on `words`.
pub fn host_rows_hold(rows: &[HostRow], words: &[u64]) -> bool {
    rows.iter().all(|row| {
        let [a, b, c] = eval_host_row(row, words);
        (a & b) ^ c == 0
    })
}

fn decode_terms(bytes: &[u8]) -> Vec<(u32, LeanShiftOp)> {
    bytes
        .chunks_exact(6)
        .map(|t| {
            let idx = u32::from_le_bytes([t[0], t[1], t[2], t[3]]);
            (idx, LeanShiftOp::decode(t[4], t[5]).expect("validated shift op"))
        })
        .collect()
}

/// Every row `0..row_span` of a circuit as the prover's outer zerocheck sees it: a `WPRG`
/// circuit's rows, or an `SLBC` circuit's flat rows at `flat_base + i` and every block instance
/// row at `row_base | (r << tpl_vars) | t`, with the padding rows empty.
pub fn host_rows(vk: &VkView<'_>) -> Vec<HostRow> {
    let empty = || ([0u64; 3], [Vec::new(), Vec::new(), Vec::new()]);
    let flat_row = |i: usize| -> HostRow {
        let f = &vk.wprg;
        let consts = f.row_consts(i);
        let sides = [0, 1, 2].map(|side| {
            let (lo, hi) = f.row_term_range(i, side);
            (lo..hi).map(|idx| f.term(idx)).collect()
        });
        (consts, sides)
    };
    let Some(s) = &vk.slbc else {
        return (0..vk.wprg.num_and_rows).map(flat_row).collect();
    };
    let mut rows: Vec<HostRow> = (0..s.row_span).map(|_| empty()).collect();
    for i in 0..vk.wprg.num_and_rows {
        rows[s.flat_base + i] = flat_row(i);
    }
    for b in 0..s.n_blocks {
        let blk = s.block(b).expect("frozen block");
        for t in 0..blk.n_rows {
            let tpl = [0, 1, 2].map(|side| decode_terms(blk.side_terms(t, side)));
            for r in 0..blk.count {
                let mut consts = blk.row_consts(t);
                let mut sides: [Vec<(usize, LeanShiftOp)>; 3] = [Vec::new(), Vec::new(), Vec::new()];
                for side in 0..3 {
                    for &(code, op) in &tpl[side] {
                        match blk.reference(code as usize) {
                            BlockRef::Affine { off, stride } => {
                                sides[side].push((off as usize + r * stride as usize, op));
                            }
                            BlockRef::Index => consts[side] ^= op.apply((blk.idx_base + r) as u64),
                        }
                    }
                }
                rows[blk.row_base | (r << blk.tpl_vars) | t] = (consts, sides);
            }
        }
    }
    rows
}

/// Row-major CSR of lowered rows, as `WPRG` and `SLIR` block records store them.
#[derive(Default)]
struct CsrRows {
    consts: Vec<u64>,
    offsets: Vec<u32>,
    terms: Vec<u8>,
}

impl CsrRows {
    fn push(&mut self, row: &LRow<'_>) {
        if self.offsets.is_empty() {
            self.offsets.push(0);
        }
        for side in row {
            self.consts.push(side.constant());
            self.terms.extend_from_slice(side.lin_terms());
            for t in side.extras() {
                self.terms.extend_from_slice(&t.bytes());
            }
            self.offsets.push((self.terms.len() / 6) as u32);
        }
    }
    fn rows(&self) -> usize {
        self.consts.len() / 3
    }
    fn total_terms(&self) -> usize {
        self.terms.len() / 6
    }
    fn write(&self, out: &mut Vec<u8>) {
        for c in &self.consts {
            out.extend_from_slice(&c.to_le_bytes());
        }
        let offsets: &[u32] = if self.offsets.is_empty() { &[0] } else { &self.offsets };
        for o in offsets {
            out.extend_from_slice(&o.to_le_bytes());
        }
        out.extend_from_slice(&self.terms);
    }
}

struct BlockRec {
    count: u32,
    idx_base: u32,
    refs: Vec<BlockRef>,
    rows: CsrRows,
}

/// [`LowerSink`] writing the canonical `SLIR` of a lowering walk.
#[derive(Default)]
struct SlirBuilder {
    flat: CsrRows,
    blocks: Vec<BlockRec>,
    open: Option<BlockRec>,
}

impl LowerSink for SlirBuilder {
    fn flat_row(&mut self, row: &LRow<'_>, _def: Option<u32>) -> Result<(), SlbcError> {
        self.flat.push(row);
        Ok(())
    }
    fn block_begin(&mut self, count: u32, idx_base: u32) -> Result<(), SlbcError> {
        self.open = Some(BlockRec { count, idx_base, refs: Vec::new(), rows: CsrRows::default() });
        Ok(())
    }
    fn block_ref(&mut self, r: BlockRef) -> Result<(), SlbcError> {
        self.open.as_mut().ok_or(SlbcError::Malformed)?.refs.push(r);
        Ok(())
    }
    fn block_row(&mut self, row: &LRow<'_>, _def: Option<u32>) -> Result<(), SlbcError> {
        self.open.as_mut().ok_or(SlbcError::Malformed)?.rows.push(row);
        Ok(())
    }
    fn block_end(&mut self) -> Result<(), SlbcError> {
        let b = self.open.take().ok_or(SlbcError::Malformed)?;
        self.blocks.push(b);
        Ok(())
    }
}

/// Encode the Solana VK payload `[slbc_len: u32][SLBC][SLIR]` of a Lean `SLBC` v1/v2 circuit and
/// return `(payload, vk_digest)`. The payload passes the same check `OP_FREEZE_VK` runs.
pub fn encode_slbc_vk_payload(slbc: &[u8]) -> Result<(Vec<u8>, Digest), SlbcError> {
    let hdr = SlbcHeader::parse(slbc)?;
    let mut sink = SlirBuilder::default();
    let (_, pos) = lower_and_rows(slbc, &hdr, hdr.and_off, hdr.n_and, usize::MAX, &mut sink)?;
    let ext_words = lower_tail(slbc, &hdr, pos, &mut sink)?;
    if sink.flat.rows() == 0 {
        sink.flat.push(&[LSide::ZERO; 3]);
    }
    if sink.blocks.len() > crate::slbc::MAX_SLIR_BLOCKS {
        return Err(SlbcError::Unsupported);
    }

    let mut vars = vec![ceil_log2(sink.flat.rows()) as u8];
    for b in &sink.blocks {
        vars.push((ceil_log2(b.rows.rows()) + ceil_log2(b.count as usize)) as u8);
    }
    if vars.iter().any(|&v| v as usize > crate::wprg::MAX_ROW_VARS) {
        return Err(SlbcError::Unsupported);
    }
    let mut bases = vec![0u32; vars.len()];
    let span = slir_layout(&vars, &mut bases)?;

    let mut wprg = Vec::new();
    wprg.extend_from_slice(b"WPRG");
    for v in [1, ext_words, hdr.num_words, 0, 0, sink.flat.rows(), 0, sink.flat.total_terms()] {
        wprg.extend_from_slice(&(v as u32).to_le_bytes());
    }
    sink.flat.write(&mut wprg);

    let mut blocks = Vec::new();
    for (k, b) in sink.blocks.iter().enumerate() {
        let n_rows = b.rows.rows();
        for v in [b.count, b.idx_base, bases[k + 1]] {
            blocks.extend_from_slice(&v.to_le_bytes());
        }
        blocks.push(ceil_log2(n_rows) as u8);
        blocks.push(ceil_log2(b.count as usize) as u8);
        blocks.extend_from_slice(&[0, 0]);
        for v in [b.refs.len(), n_rows, b.rows.total_terms()] {
            blocks.extend_from_slice(&(v as u32).to_le_bytes());
        }
        for r in &b.refs {
            let (tag, off, stride) = match *r {
                BlockRef::Affine { off, stride } => (0u32, off, stride),
                BlockRef::Index => (1, 0, 0),
            };
            for v in [tag, off, stride] {
                blocks.extend_from_slice(&v.to_le_bytes());
            }
        }
        b.rows.write(&mut blocks);
    }

    let mut out = Vec::with_capacity(4 + slbc.len() + 32 + wprg.len() + blocks.len());
    out.extend_from_slice(&(slbc.len() as u32).to_le_bytes());
    out.extend_from_slice(slbc);
    out.extend_from_slice(SLIR_MAGIC);
    for v in [SLIR_VERSION as usize, ext_words, span, bases[0] as usize] {
        out.extend_from_slice(&(v as u32).to_le_bytes());
    }
    out.push(vars[0]);
    out.push(sink.blocks.len() as u8);
    out.extend_from_slice(&[0, 0]);
    out.extend_from_slice(&(wprg.len() as u32).to_le_bytes());
    out.extend_from_slice(&(blocks.len() as u32).to_le_bytes());
    out.extend_from_slice(&wprg);
    out.extend_from_slice(&blocks);
    debug_assert_eq!(&out[4..8], SLBC_MAGIC);
    SlbcVk::parse(&out)?;
    let digest = host_keccak256(&out);
    Ok((out, digest))
}

/// One template or flat row side with its terms decoded.
#[derive(Clone)]
struct HostSide {
    konst: u64,
    terms: Vec<(u32, LeanShiftOp)>,
}

fn host_side(s: &LSide<'_>) -> HostSide {
    let mut terms = Vec::with_capacity(s.term_count());
    s.for_each_term(|t| terms.push((t.idx, t.op().expect("lowered op decodes"))));
    HostSide { konst: s.constant(), terms }
}

/// Fix word `target` bit by bit from bit `0` so that `eval(words)` satisfies its AND row.
fn solve_def(w: &mut [u64], target: usize, eval: impl Fn(&[u64]) -> [u64; 3]) {
    let mut val = 0u64;
    for bit in 0..64 {
        w[target] = val;
        let [a, b, c] = eval(w);
        val |= (((a & b) ^ c) >> bit & 1) << bit;
    }
    w[target] = val;
}

/// [`LowerSink`] solving the extended witness: every defining row in walk order, flat rows when
/// emitted and block rows instance by instance at the end of their block.
struct WitnessSolver {
    w: Vec<u64>,
    open: Option<(u32, u32, Vec<BlockRef>, Vec<([HostSide; 3], Option<u32>)>)>,
}

impl WitnessSolver {
    fn eval_flat(row: &[HostSide; 3], w: &[u64]) -> [u64; 3] {
        row.each_ref().map(|s| s.terms.iter().fold(s.konst, |acc, &(i, op)| acc ^ op.apply(w[i as usize])))
    }
}

impl LowerSink for WitnessSolver {
    fn flat_row(&mut self, row: &LRow<'_>, def: Option<u32>) -> Result<(), SlbcError> {
        if let Some(target) = def {
            let row = row.each_ref().map(host_side);
            solve_def(&mut self.w, target as usize, |w| Self::eval_flat(&row, w));
        }
        Ok(())
    }
    fn block_begin(&mut self, count: u32, idx_base: u32) -> Result<(), SlbcError> {
        self.open = Some((count, idx_base, Vec::new(), Vec::new()));
        Ok(())
    }
    fn block_ref(&mut self, r: BlockRef) -> Result<(), SlbcError> {
        self.open.as_mut().ok_or(SlbcError::Malformed)?.2.push(r);
        Ok(())
    }
    fn block_row(&mut self, row: &LRow<'_>, def: Option<u32>) -> Result<(), SlbcError> {
        self.open.as_mut().ok_or(SlbcError::Malformed)?.3.push((row.each_ref().map(host_side), def));
        Ok(())
    }
    fn block_end(&mut self) -> Result<(), SlbcError> {
        let (count, idx_base, refs, rows) = self.open.take().ok_or(SlbcError::Malformed)?;
        for r in 0..count as usize {
            for (tpl, def) in &rows {
                let Some(code) = def else { continue };
                let inst = tpl.each_ref().map(|s| {
                    let mut out = HostSide { konst: s.konst, terms: Vec::with_capacity(s.terms.len()) };
                    for &(c, op) in &s.terms {
                        match refs[c as usize] {
                            BlockRef::Affine { off, stride } => out.terms.push((off + r as u32 * stride, op)),
                            BlockRef::Index => out.konst ^= op.apply((idx_base as usize + r) as u64),
                        }
                    }
                    out
                });
                let BlockRef::Affine { off, stride } = refs[*code as usize] else {
                    return Err(SlbcError::Malformed);
                };
                solve_def(&mut self.w, (off + r as u32 * stride) as usize, |w| Self::eval_flat(&inst, w));
            }
        }
        Ok(())
    }
}

/// Extend a Lean witness (`numWords` words) to the lowered circuit's witness: address and operand
/// projections, bit-select and multiplexer words, and the `IntMul` Horner records.
pub fn extend_slbc_witness(slbc: &[u8], lean: &[u64]) -> Result<Vec<u64>, SlbcError> {
    let hdr = SlbcHeader::parse(slbc)?;
    if lean.len() != hdr.num_words {
        return Err(SlbcError::Malformed);
    }
    let mut w = vec![0u64; 1usize << crate::wprg::MAX_WORD_VARS];
    w[..lean.len()].copy_from_slice(lean);
    let mut solver = WitnessSolver { w, open: None };
    let (_, pos) = lower_and_rows(slbc, &hdr, hdr.and_off, hdr.n_and, usize::MAX, &mut solver)?;
    let ext_words = lower_tail(slbc, &hdr, pos, &mut solver)?;
    solver.w.truncate(ext_words);
    Ok(solver.w)
}

/// Why [`prove_slbc_for_sbf`] produced no proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SlbcProveError {
    Circuit(SlbcError),
    /// No witnesses, more than [`MAX_BATCH_COUNT`], or not a power of two.
    BatchSize,
    /// Witness `k` has the wrong length or violates the circuit (`Sat` fails).
    Unsatisfied(usize),
}

impl From<SlbcError> for SlbcProveError {
    fn from(e: SlbcError) -> Self {
        Self::Circuit(e)
    }
}

/// A `SolanaKeccakSlab` proof of `B` statements of one `SLBC` circuit, with its VK payload and
/// the pinned public words of each statement (the circuit's `pubIoWords`, in order).
pub struct SlbcSbfProof {
    pub vk_payload: Vec<u8>,
    pub proved: ProvedSlab,
    pub pub_words: Vec<Vec<(u16, u64)>>,
}

/// Prove `B = lean_witnesses.len()` (`1, 2, 4` or `8`) satisfying Lean witnesses of one `SLBC`
/// v1/v2 circuit as one `SolanaKeccakSlab` proof that the `#![no_std]` crank verifies against the
/// payload from [`encode_slbc_vk_payload`], blinded from `entropy` ([`os_entropy`] for production).
pub fn prove_slbc_for_sbf(
    slbc: &[u8],
    lean_witnesses: &[&[u64]],
    entropy: &[u8; 32],
) -> Result<SlbcSbfProof, SlbcProveError> {
    let b = lean_witnesses.len();
    if b == 0 || !b.is_power_of_two() || b > MAX_BATCH_COUNT {
        return Err(SlbcProveError::BatchSize);
    }
    let (vk_payload, _) = encode_slbc_vk_payload(slbc)?;
    let vk = VkView::parse(&vk_payload).ok_or(SlbcError::Malformed)?;
    let s = vk.slbc.ok_or(SlbcError::Malformed)?;
    let rows = host_rows(&vk);
    let mut exts = Vec::with_capacity(b);
    let mut pub_words = Vec::with_capacity(b);
    for (k, lean) in lean_witnesses.iter().enumerate() {
        let ext = extend_slbc_witness(slbc, lean).map_err(|_| SlbcProveError::Unsatisfied(k))?;
        if !host_rows_hold(&rows, &ext) {
            return Err(SlbcProveError::Unsatisfied(k));
        }
        let pubs = (0..s.hdr.n_pub)
            .map(|p| {
                let w = s.hdr.pub_word(slbc, p);
                (w as u16, ext[w])
            })
            .collect();
        exts.push(ext);
        pub_words.push(pubs);
    }
    let ext_refs: Vec<&[u64]> = exts.iter().map(Vec::as_slice).collect();
    let pub_refs: Vec<&[(u16, u64)]> = pub_words.iter().map(Vec::as_slice).collect();
    let proved = prove_solana_slab_batch(&vk_payload, &ext_refs, &pub_refs, entropy);
    Ok(SlbcSbfProof { vk_payload, proved, pub_words })
}

/// One linear form `constant ^ XOR_k op_k(word_k)` of an [`SlbcBuilder`] circuit (terms index
/// codes inside a block template).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SlbcLin {
    pub constant: u64,
    pub terms: Vec<(u32, LeanShiftOp)>,
}

impl SlbcLin {
    pub fn new(constant: u64, terms: &[(u32, LeanShiftOp)]) -> Self {
        Self { constant, terms: terms.to_vec() }
    }
    pub fn word(w: u32) -> Self {
        Self::new(0, &[(w, LeanShiftOp::Id)])
    }
}

/// `SLBC` `ShoutTable`: `2^addr_bits` rows of `tuple` words, public constants (row-major) or a
/// witness slice starting at word `off`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlbcTable {
    Public { addr_bits: u32, tuple: u32, rows: Vec<u64> },
    Witness { addr_bits: u32, tuple: u32, off: u32 },
}

/// `SLBC` `ShoutRead`: `table[addr]` equals `vals` (one form per tuple word).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlbcRead {
    pub table: u32,
    pub addr: SlbcLin,
    pub vals: Vec<SlbcLin>,
}

/// `SLBC` v2 `UniformRowBlock`: `count` instances of template AND rows and reads over `refs`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlbcBlock {
    pub count: u32,
    pub idx_base: u32,
    pub refs: Vec<BlockRef>,
    pub and_rows: Vec<[SlbcLin; 3]>,
    pub reads: Vec<SlbcRead>,
}

/// Host builder for Lean `SLBC` bytes in the layout `Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc`
/// writes (v1 without blocks, v2 with). Encoding does not validate: [`encode_slbc_vk_payload`]
/// does, exactly as the loader on chain.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SlbcBuilder {
    pub num_words: u32,
    pub pub_words: Vec<u32>,
    pub and_rows: Vec<[SlbcLin; 3]>,
    pub mul_rows: Vec<[SlbcLin; 4]>,
    pub tables: Vec<SlbcTable>,
    pub reads: Vec<SlbcRead>,
    pub blocks: Vec<SlbcBlock>,
}

impl SlbcBuilder {
    pub fn encode(&self) -> Vec<u8> {
        fn u32s(o: &mut Vec<u8>, vs: &[u32]) {
            vs.iter().for_each(|v| o.extend_from_slice(&v.to_le_bytes()));
        }
        fn lin(o: &mut Vec<u8>, l: &SlbcLin) {
            o.extend_from_slice(&l.constant.to_le_bytes());
            u32s(o, &[l.terms.len() as u32]);
            for &(i, op) in &l.terms {
                let (tag, amt) = op.encode();
                u32s(o, &[i]);
                o.extend_from_slice(&[tag, amt]);
            }
        }
        fn read(o: &mut Vec<u8>, r: &SlbcRead) {
            u32s(o, &[r.table, r.vals.len() as u32]);
            lin(o, &r.addr);
            r.vals.iter().for_each(|v| lin(o, v));
        }
        let v2 = !self.blocks.is_empty();
        let mut o = SLBC_MAGIC.to_vec();
        u32s(&mut o, &[if v2 { 2 } else { 1 }, self.num_words, self.pub_words.len() as u32]);
        u32s(&mut o, &[self.and_rows.len() as u32, self.mul_rows.len() as u32]);
        u32s(&mut o, &[self.tables.len() as u32, self.reads.len() as u32]);
        if v2 {
            u32s(&mut o, &[self.blocks.len() as u32]);
        }
        u32s(&mut o, &self.pub_words);
        self.and_rows.iter().flatten().for_each(|l| lin(&mut o, l));
        self.mul_rows.iter().flatten().for_each(|l| lin(&mut o, l));
        for t in &self.tables {
            match t {
                SlbcTable::Public { addr_bits, tuple, rows } => {
                    u32s(&mut o, &[*addr_bits, *tuple]);
                    o.push(0);
                    rows.iter().for_each(|r| o.extend_from_slice(&r.to_le_bytes()));
                }
                SlbcTable::Witness { addr_bits, tuple, off } => {
                    u32s(&mut o, &[*addr_bits, *tuple]);
                    o.push(1);
                    u32s(&mut o, &[*off]);
                }
            }
        }
        self.reads.iter().for_each(|r| read(&mut o, r));
        for b in &self.blocks {
            u32s(&mut o, &[b.count, b.idx_base, b.refs.len() as u32, b.and_rows.len() as u32, b.reads.len() as u32]);
            for r in &b.refs {
                match *r {
                    BlockRef::Affine { off, stride } => {
                        o.push(0);
                        u32s(&mut o, &[off, stride]);
                    }
                    BlockRef::Index => o.push(1),
                }
            }
            b.and_rows.iter().flatten().for_each(|l| lin(&mut o, l));
            b.reads.iter().for_each(|r| read(&mut o, r));
        }
        o
    }
}

#[cfg(test)]
mod hvzk_tests {
    //! GLM audit S-1: the inner sumcheck must not publish a deterministic functional of the witness.
    use super::*;
    use crate::field::quad_next_claim;
    use crate::slab::{verify_crank_step, zk_mask_limb_basis, zk_mask_monomials, zk_mask_weight_mle};
    use crate::wire::*;
    use core::cell::{Cell, RefCell};

    /// One inner round as the prover saw it: unmasked `(f0, f2)`, published `(c0, c2)`, and the
    /// first two entries of the weight and word tables before the fold.
    #[derive(Clone, Copy)]
    pub(super) struct RoundTrace {
        pub f: [Ext3; 2],
        pub c: [Ext3; 2],
        pub w: [Ext3; 2],
        pub m: [Ext3; 2],
        pub r: Ext3,
    }

    std::thread_local! {
        pub(super) static INNER_TRACE: RefCell<Vec<RoundTrace>> = const { RefCell::new(Vec::new()) };
        /// Every word the prover drew from its tape, in order, across attempts.
        pub(super) static TAPE_TRACE: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
        /// Makes the prover publish `G + e` and the matching unbound `g(rho)` (see the prover).
        pub(super) static FORGE_MASK_SUM: Cell<Option<Ext3>> = const { Cell::new(None) };
    }

    fn take_tape() -> Vec<u64> {
        TAPE_TRACE.with(|t| core::mem::take(&mut *t.borrow_mut()))
    }

    fn take_trace() -> Vec<RoundTrace> {
        INNER_TRACE.with(|tr| core::mem::take(&mut *tr.borrow_mut()))
    }

    /// Brute-force `g(x)` on any point (the polynomial as written, `x_i^2` included).
    fn g_at(mask: &InnerMask, x: &[Ext3]) -> Ext3 {
        let n = x.len();
        let prod_except = |skip: Option<usize>| {
            (0..n).filter(|&l| Some(l) != skip).fold(Ext3::ONE, |acc, l| acc * x[l])
        };
        let mut v = mask.a0 * prod_except(None);
        for i in 0..n {
            v ^= (mask.d[i] ^ (mask.c[i] * x[i] * x[i])) * prod_except(Some(i));
        }
        v
    }

    /// Test data (not prover randomness): a tape keyed by `tag` alone.
    fn ext_rng(tag: u8) -> ProverTape {
        ProverTape(XofRng::from_seed([tag; 32]))
    }

    #[test]
    fn masked_sumcheck_matches_brute_force_mask_polynomial() {
        let n = 5;
        let mut rng = ext_rng(0x5E);
        let w: Vec<Ext3> = (0..1 << n).map(|_| rng.next_ext3()).collect();
        let m: Vec<Ext3> = (0..1 << n).map(|_| Ext3::from_bit(rng.next_u64() & 1 == 1)).collect();
        let coeffs: Vec<Ext3> = (0..zk_mask_coeff_count(n)).map(|_| rng.next_ext3()).collect();
        let mask = InnerMask::new(&coeffs, n);
        let lambda = rng.next_ext3();

        // `G` against the brute-force hypercube sum.
        let mut g_sum = Ext3::ZERO;
        for x in 0..1usize << n {
            let pt: Vec<Ext3> = (0..n).map(|i| Ext3::from_bit((x >> i) & 1 == 1)).collect();
            g_sum ^= g_at(&mask, &pt);
        }
        assert_eq!(mask.hypercube_sum(), g_sum);

        let f_sum = w.iter().zip(&m).fold(Ext3::ZERO, |acc, (&a, &b)| acc ^ (a * b));
        let mut claim = f_sum ^ (lambda * g_sum);
        let challenges: Vec<Ext3> = (0..n).map(|_| rng.next_ext3()).collect();
        let mut k = 0;
        let (rho, seg, g_eval) = masked_inner_sumcheck(w.clone(), m.clone(), &mask, lambda, |c0, c2| {
            let r = challenges[k];
            k += 1;
            claim = quad_next_claim(claim, c0, c2, r);
            r
        });
        let _ = take_trace();
        assert_eq!(rho, challenges);
        assert_eq!(g_eval, g_at(&mask, &rho), "g(rho) from the round recurrence");
        let mut mono = [Ext3::ZERO; ZK_MASK_MAX_COEFFS];
        zk_mask_monomials(&rho, &mut mono);
        let via_mono = coeffs.iter().zip(&mono).fold(Ext3::ZERO, |acc, (&c, &mv)| acc ^ (c * mv));
        assert_eq!(g_eval, via_mono, "g(rho) as the committed-coefficient dot product");
        let mut eq_rho = vec![Ext3::ZERO; 1 << n];
        fill_eq_table(&rho, &mut eq_rho);
        let w_rho = w.iter().zip(&eq_rho).fold(Ext3::ZERO, |acc, (&a, &e)| acc ^ (a * e));
        assert_eq!(claim, (w_rho * seg) ^ (lambda * g_eval), "chain ends at W(rho) M(rho) + lambda g(rho)");
    }

    #[test]
    fn mask_weight_mle_matches_dense_fold_and_limb_packing() {
        let mut rng = ext_rng(0xFA);
        let n = 15;
        let rho: Vec<Ext3> = (0..n).map(|_| rng.next_ext3()).collect();
        let coeffs: Vec<Ext3> = (0..zk_mask_coeff_count(n)).map(|_| rng.next_ext3()).collect();
        let mut mono = [Ext3::ZERO; ZK_MASK_MAX_COEFFS];
        zk_mask_monomials(&rho, &mut mono);
        let mut dense_w = vec![Ext3::ZERO; 256];
        let mut packed = Ext3::ZERO;
        for (v, c) in coeffs.iter().enumerate() {
            for limb in 0..3 {
                let s = (limb << 6) | v;
                dense_w[s] = zk_mask_limb_basis(limb) * mono[v];
                packed ^= Ext3::from_gf64(GF2_64(c.0[limb])) * dense_w[s];
            }
        }
        let direct = coeffs.iter().zip(&mono).fold(Ext3::ZERO, |acc, (&c, &mv)| acc ^ (c * mv));
        assert_eq!(packed, direct, "three GF(2^64) limbs against Y^limb weights rebuild the Ext3 dot");
        let r8: Vec<Ext3> = (0..8).map(|_| rng.next_ext3()).collect();
        let mut cur = dense_w;
        for &r in &r8 {
            cur = fold_ext3_vec(&cur, r);
        }
        assert_eq!(cur[0], zk_mask_weight_mle(&rho, &r8));
    }

    /// `w2 = w0 & w1` (public) plus a secret word `w3` that no row reads, as in the audit's toy.
    fn secret_word_circuit() -> Vec<u8> {
        let mut b = LeanWprgBuilder::new(2);
        let w2 = b.alloc_word();
        let _secret = b.alloc_word();
        b.push_row(0, vec![(0, LeanShiftOp::Id)], 0, vec![(1, LeanShiftOp::Id)], 0, vec![(w2, LeanShiftOp::Id)]);
        b.encode()
    }

    fn host_verify(vk_payload: &[u8], proof: &ProvedSlab) -> Result<(), u32> {
        host_verify_at(vk_payload, proof).map_err(|(_, e)| e)
    }

    /// Crank to the end; on rejection, the step that rejected and its error code.
    fn host_verify_at(vk_payload: &[u8], proof: &ProvedSlab) -> Result<(), (u8, u32)> {
        let vk = VkView::parse(vk_payload).expect("payload parses");
        let p = &proof.proof_bytes;
        let mut stage = vec![0u8; STAGE_PAYLOAD_OFF + p.len() + vk.wprg.scratch_tail_bytes()];
        stage[0..8].copy_from_slice(STAGE_MAGIC);
        stage[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(&proof.vk_digest);
        stage[STAGE_STATEMENTS_ROOT..STAGE_TIER].copy_from_slice(&proof.statements_root);
        stage[STAGE_TIER] = proof.security_tier;
        stage[STAGE_PHASE] = PHASE_FROZEN;
        stage[STAGE_PROOF_LEN..STAGE_WRITTEN].copy_from_slice(&(p.len() as u32).to_le_bytes());
        stage[STAGE_BATCH_COUNT..STAGE_RESERVED].copy_from_slice(&proof.batch_count.to_le_bytes());
        stage[STAGE_PAYLOAD_OFF..STAGE_PAYLOAD_OFF + p.len()].copy_from_slice(p);
        let mut n = 0;
        loop {
            let step = stage[STAGE_CRANK_STEP];
            match verify_crank_step(&HostKeccak256, &vk, &mut stage, DEFAULT_ROW_CHUNK) {
                Ok(true) => break,
                Ok(false) => {}
                Err(e) => return Err((step, e)),
            }
            n += 1;
            assert!(n < 20_000);
        }
        Ok(())
    }

    /// The audit's attack: from the last inner round, `c0 * W(rho', 0)^-1` is `M_data(rho')`, and a
    /// 4-bit secret is read off by matching candidates. The test checks the attack against the
    /// unmasked message (it works there, so the test has teeth) and against the published one.
    #[test]
    fn s1_last_inner_round_no_longer_reveals_the_data_half() {
        let wprg = secret_word_circuit();
        let (vk_payload, _) = encode_vk_payload(&wprg, &[], &[]);
        let secret_word = 3usize;
        let mut residuals = Vec::new();
        for secret in [0u64, 5, 11, 15] {
            for entropy in [[11u8; 32], [12; 32]] {
                let (a, b) = (0xF0F0_1234_5678_9ABCu64, 0x0FF0_FFFF_0000_1111u64);
                let witness = [a, b, a & b, 0xDEAD_BEEF_0000_0000 | secret];
                let _ = take_trace();
                let proved = prove_solana_slab(&vk_payload, &witness, &[(2, a & b)], &entropy);
                let trace = take_trace();
                host_verify(&vk_payload, &proved).expect("masked proof verifies");

                // The proof may have been retried; the last `inner_vars` rounds are the published ones.
                let vk = VkView::parse(&vk_payload).unwrap();
                let wv = vk.wprg.word_vars();
                let n = 6 + wv + 1;
                let rounds = &trace[trace.len() - n..];
                let last = rounds[n - 1];
                // Every round is masked.
                for r in rounds {
                    assert!(r.c[0] != r.f[0] && r.c[1] != r.f[1], "a published round equals its unmasked message");
                }
                // Ground truth: the folded data entry `M_data(rho')`.
                let m_data = last.m[0];
                assert_eq!(last.f[0], last.w[0] * m_data, "the unmasked c0 is exactly W * M_data (the leak)");
                let estimate_unmasked = last.f[0] * last.w[0].inverse();
                let estimate = last.c[0] * last.w[0].inverse();
                assert_eq!(estimate_unmasked, m_data);
                assert_ne!(estimate, m_data, "published c0 still yields M_data(rho')");

                // Enumerate the 4-bit secret: candidates differ from the truth only in bits 0..3 of word 3.
                // `M_data(rho')` is linear in the bits, so a candidate's value is the truth plus the
                // difference bits weighted by `eq(rho_j, bit) * eq(rho_w, word)`; `rho'` is public.
                let rho_vals: Vec<Ext3> = rounds.iter().map(|r| r.r).collect();
                let word_eq = eq_at_index(&rho_vals[6..6 + wv], secret_word);
                let mut matches_unmasked = Vec::new();
                let mut matches_published = Vec::new();
                for cand in 0..16u64 {
                    let mut v = m_data;
                    for bit in 0..4 {
                        if ((cand ^ secret) >> bit) & 1 == 1 {
                            v ^= eq_at_index(&rho_vals[..6], bit) * word_eq;
                        }
                    }
                    if v == estimate_unmasked {
                        matches_unmasked.push(cand);
                    }
                    if v == estimate {
                        matches_published.push(cand);
                    }
                }
                assert_eq!(matches_unmasked, vec![secret], "unmasked message recovers the secret");
                assert!(matches_published.is_empty(), "published message matches candidate(s) {matches_published:?}");
                residuals.push(last.c[0] ^ last.f[0]);
            }
        }
        // The residual is fresh prover randomness: no two proofs share it.
        let mut sorted: Vec<[u64; 3]> = residuals.iter().map(|r| r.0).collect();
        sorted.sort();
        sorted.dedup();
        assert_eq!(sorted.len(), residuals.len());
    }

    #[test]
    fn s5_shout_read_vks_are_not_reported_hvzk() {
        let (plain, _) = encode_vk_payload(&secret_word_circuit(), &[], &[]);
        assert!(VkView::parse(&plain).unwrap().hvzk());
        let (shout, _) = encode_vk_payload(&secret_word_circuit(), &[(0, 1)], &(0..16).collect::<Vec<u64>>());
        assert!(!VkView::parse(&shout).unwrap().hvzk());
    }

    #[test]
    fn masked_proofs_of_wv8_commit_in_the_m11_code() {
        let p = BaseFoldParams::everyday80(8).unwrap();
        assert_eq!(p.code_word_vars, 11);
        let n = 6 + 8 + 1;
        assert!(zk_mask_offset(11) + ZK_MASK_SLOTS <= (1 << 11) - (1 << p.pad_vars));
        assert!(zk_mask_coeff_count(n) <= ZK_MASK_MAX_COEFFS);
    }

    /// Prove the secret-word circuit with secret `secret` under `entropy`; return the proof and
    /// every word the prover drew from its tape.
    fn prove_secret(secret: u64, entropy: &[u8; 32]) -> (Vec<u8>, ProvedSlab, Vec<u64>) {
        let (vk_payload, _) = encode_vk_payload(&secret_word_circuit(), &[], &[]);
        let (a, b) = (0xF0F0_1234_5678_9ABCu64, 0x0FF0_FFFF_0000_1111u64);
        let witness = [a, b, a & b, secret];
        let _ = take_tape();
        let proved = prove_solana_slab(&vk_payload, &witness, &[(2, a & b)], entropy);
        let tape = take_tape();
        let _ = take_trace();
        host_verify(&vk_payload, &proved).expect("honest proof verifies");
        (vk_payload, proved, tape)
    }

    /// Positions at which two tapes drew the same word (over their common prefix).
    fn shared_words(x: &[u64], y: &[u64]) -> usize {
        x.iter().zip(y).filter(|(a, b)| a == b).count()
    }

    /// Audit R-1: the tape was `SplitMix64(u64 seed)`, so one constant seed gave every proof the same
    /// blind words, pads, mask coefficients, `omega` and salts, and ten such proofs determine all ten
    /// witnesses from Stage-0 bytes. The tape is now keyed by entropy, statement and witness:
    /// * one witness under two entropies: no tape word in common, and the proofs differ;
    /// * two witnesses of one statement under ONE entropy (the audit's constant-seed caller): no
    ///   tape word in common, so there is no shared unknown for the joint system to solve for;
    /// * same entropy, witness and statement: byte-identical proofs (fixed test vectors stay fixed).
    #[test]
    fn r1_tape_is_fresh_per_entropy_and_per_witness() {
        let (_, p1, t1) = prove_secret(0xDEAD_BEEF_0000_0005, &[0x11; 32]);
        let (_, p2, t2) = prove_secret(0xDEAD_BEEF_0000_0005, &[0x22; 32]);
        assert!(t1.len() > 4096 && t2.len() > 4096, "the tape covers blind words, pads, mask, omega, salts");
        assert_eq!(shared_words(&t1, &t2), 0, "two entropies share tape words");
        assert_eq!(p1.statements_root, p2.statements_root);
        let root0 = PROOF_HEADER_BYTES - 32..PROOF_HEADER_BYTES;
        assert_ne!(p1.proof_bytes[root0.clone()], p2.proof_bytes[root0.clone()], "Stage-0 roots coincide");

        let (_, q1, u1) = prove_secret(0xDEAD_BEEF_0000_0005, &[0x33; 32]);
        let (_, q2, u2) = prove_secret(0xDEAD_BEEF_0000_000B, &[0x33; 32]);
        assert_eq!(q1.statements_root, q2.statements_root, "one public statement, two secret witnesses");
        assert_eq!(shared_words(&u1, &u2), 0, "one entropy gave two witnesses a shared tape");

        let (_, again, t1_again) = prove_secret(0xDEAD_BEEF_0000_0005, &[0x11; 32]);
        assert_eq!(t1_again, t1);
        assert_eq!(again.proof_bytes, p1.proof_bytes);
    }

    #[test]
    fn os_entropy_is_fresh() {
        let (e1, e2) = (os_entropy().unwrap(), os_entropy().unwrap());
        assert_ne!(e1, e2);
        assert_ne!(e1, [0; 32]);
    }

    /// Audit R-2/R-4: `g(rho)` is published after the last inner round, so the inner check alone
    /// accepts any claim the prover can solve for. The cheat publishes `G + e` and
    /// `g(rho) + e prod rho`, which passes `STEP_INNER_FINAL` exactly; the `mu * g(rho)` term of the
    /// ring-switch target against the committed mask's `mu * L` weight must reject it in
    /// `STEP_BF_WFINAL`.
    #[test]
    fn r2_unbound_mask_evaluation_is_rejected_by_the_ring_switch_binding() {
        let (vk_payload, _) = encode_vk_payload(&secret_word_circuit(), &[], &[]);
        let (a, b) = (0x1234_5678_9ABC_DEF0u64, 0x0F0F_0F0F_F0F0_F0F0u64);
        let witness = [a, b, a & b, 7];
        for (k, e) in [Ext3([1, 0, 0]), Ext3([0x5EED, 0xC0DE, 0xF00D])].into_iter().enumerate() {
            FORGE_MASK_SUM.with(|f| f.set(Some(e)));
            let forged = prove_solana_slab(&vk_payload, &witness, &[(2, a & b)], &[0x40 + k as u8; 32]);
            FORGE_MASK_SUM.with(|f| f.set(None));
            let _ = (take_trace(), take_tape());
            assert_eq!(
                host_verify_at(&vk_payload, &forged),
                Err((STEP_BF_WFINAL, ERR_BASEFOLD_SUMCHECK)),
                "a forged g(rho) passed the inner sumcheck and must die at the binding"
            );
        }
        let honest = prove_solana_slab(&vk_payload, &witness, &[(2, a & b)], &[0x40; 32]);
        let _ = (take_trace(), take_tape());
        host_verify_at(&vk_payload, &honest).expect("the same statement proves honestly");
    }

    /// Audit R-5: an outer final is masked by `64 << mv` blind bits (`mv = min(rv, wv - 2)`), so it
    /// leaks below `mv = 2` whatever the challenges. `row_vars` floors at `MIN_ROW_VARS`, a
    /// one-row circuit sits on that floor, and the prover's per-proof span check holds there.
    #[test]
    fn r5_row_floor_is_what_masks_the_outer_finals() {
        use crate::wprg::MIN_ROW_VARS;
        let (vk_payload, _) = encode_vk_payload(&secret_word_circuit(), &[], &[]);
        let vk = VkView::parse(&vk_payload).unwrap();
        assert_eq!(vk.wprg.num_and_rows, 1);
        assert_eq!(vk.row_vars(), MIN_ROW_VARS, "a one-row circuit sits on the floor");
        let mv = vk.row_vars().min(vk.wprg.word_vars() - 2);

        let mut rng = ext_rng(0x55);
        let r: Vec<Ext3> = (0..6 + MIN_ROW_VARS).map(|_| rng.next_ext3()).collect();
        for blind_rows in 0..2 {
            assert!(!outer_finals_masked(&r[..6], &r[6..6 + blind_rows]), "{} weights spanned GF(2^192)", 64 << blind_rows);
        }
        assert!(outer_finals_masked(&r[..6], &r[6..6 + mv]));
        // And a proof at the floor goes through the prover's check (it would loop on a VK below it).
        prove_secret(3, &[0x66; 32]);
    }
}
