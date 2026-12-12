//! Regression test for ZK-Ligero's leaf salts. An Octopus opening reveals the digests of unopened
//! columns beside the opened ones, and once a candidate message is fixed the transcript pins every
//! other random value the prover committed:
//!
//! * the `queries` pads of a row by the `queries` opened values of that row (a Lagrange bijection,
//!   so it determines them in both directions);
//! * the row-sumcheck mask `(c_top, a0, a2)` of `M_g` by `mask_sum` and the round messages, given
//!   the witness part of each round;
//! * `omega` by `z_blind = tau eq(r_row)^T M + M_g + beta omega`.
//!
//! Without a salt, a verifier holding a candidate message rebuilds every committed row, re-encodes,
//! rehashes and compares the root with the commitment, which decides which candidate was committed.
//! With a fresh salt in every leaf, an unopened column's digest is a hiding commitment and the
//! reconstruction no longer reproduces the root for either candidate.

use super::*;

fn rand_ext(rng: &mut XofRng) -> BinExt {
    BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
}

/// Solve `A x = b` over `GF(2^64)` (square, invertible) by Gaussian elimination.
fn solve_gf64(mut a: Vec<Vec<GF2_64>>, mut b: Vec<GF2_64>) -> Vec<GF2_64> {
    let n = b.len();
    for col in 0..n {
        let piv = (col..n).find(|&r| a[r][col] != GF2_64::ZERO).expect("invertible pad system");
        a.swap(col, piv);
        b.swap(col, piv);
        let inv = a[col][col].inverse();
        for c in col..n {
            a[col][c] = a[col][c] * inv;
        }
        b[col] = b[col] * inv;
        for r in 0..n {
            if r != col && a[r][col] != GF2_64::ZERO {
                let f = a[r][col];
                for c in col..n {
                    let v = a[col][c];
                    a[r][c] ^= f * v;
                }
                let v = b[col];
                b[r] ^= f * v;
            }
        }
    }
    b
}

/// The verifier's reconstruction of the commitment root from the public proof and a candidate
/// message `msg`.
fn root_from_candidate(
    params: &ZkLigeroParams,
    com: &ZkLigeroCommitment,
    weights: &[BinExt],
    claim: BinExt,
    proof: &ZkLigeroProof,
    label: &[u8],
    msg: &[GF2_64],
) -> LigeroRoot {
    // The attacker's best salt guess: the revealed salts of opened columns, zero elsewhere.
    let (q, rc, dc, nr, mr) = (params.queries, params.row_cols, params.data_cols, params.num_rows, params.msg_rows);
    let g_off = q + dc;

    // Replay the transcript exactly as `verify_ligero` does.
    let mut t = BinTranscript::new(label);
    t.absorb_ext(b"zkligero/weights", weights);
    bind_ligero_header(params, com, claim, &mut t);
    t.absorb_ext(b"zkligero/mask-sum", &[proof.mask_sum]);
    let lambda = t.challenge_ext();
    let mut r_row = Vec::new();
    for &[c0, c2] in &proof.row_sumcheck {
        t.absorb_ext(b"zkligero/row-sc", &[c0, c2]);
        r_row.push(t.challenge_ext());
    }
    let tau = t.challenge_ext();
    t.absorb_ext(b"zkligero/s-omega", &[proof.s_omega]);
    let beta = t.challenge_ext();
    t.absorb_ext(b"zkligero/z-blind", &proof.z_blind);
    let _ = squeeze_pow_seed(&mut t);
    t.absorb(b"zkligero/pow-nonce", &proof.pow_nonce.to_le_bytes());
    let indices = sample_column_indices(params, &mut t);
    let total_rows = params.total_rows();
    let opened = |k: usize, row: usize| proof.opened_cols[k * total_rows + row];

    // Unit-row codewords for the pad coordinates, restricted to the opened columns.
    let d = params.log_code_cols();
    let units: Vec<Vec<GF2_64>> = (0..q)
        .map(|c| {
            let mut row = vec![GF2_64::ZERO; rc];
            row[c] = GF2_64(1);
            row
        })
        .collect();
    let unit_refs: Vec<&[GF2_64]> = units.iter().map(Vec::as_slice).collect();
    let unit_codes = encode_ligero_rows_cpu(&unit_refs, d);
    let pad_matrix: Vec<Vec<GF2_64>> = indices.iter().map(|&j| (0..q).map(|c| unit_codes[c][j]).collect()).collect();
    let recover_pads = |row: &mut Vec<GF2_64>, opened_row: usize| {
        let code = encode_ligero_rows_cpu(&[row.as_slice()], d).remove(0);
        let rhs: Vec<GF2_64> = indices.iter().enumerate().map(|(k, &j)| opened(k, opened_row) ^ code[j]).collect();
        let pads = solve_gf64(pad_matrix.clone(), rhs);
        row[..q].copy_from_slice(&pads);
    };

    // 1. Message rows: payload in place, pads from the opened columns; rows `mr..nr` are zero.
    let mut m_rows: Vec<Vec<GF2_64>> = (0..nr)
        .map(|r| {
            let mut row = vec![GF2_64::ZERO; rc];
            let start = r * dc;
            if start < msg.len() {
                let take = dc.min(msg.len() - start);
                row[q..q + take].copy_from_slice(&msg[start..start + take]);
            }
            row
        })
        .collect();
    for (r, row) in m_rows.iter_mut().enumerate().take(mr) {
        recover_pads(row, r);
    }

    // 2. The row-sumcheck mask from the round messages minus their witness part.
    let mut w_cur: Vec<Vec<BinExt>> = (0..nr)
        .map(|r| {
            let mut row = vec![BinExt::ZERO; dc];
            let start = r * dc;
            if start < weights.len() {
                let take = dc.min(weights.len() - start);
                row[..take].copy_from_slice(&weights[start..start + take]);
            }
            row
        })
        .collect();
    let mut m_cur: Vec<Vec<BinExt>> = m_rows.iter().map(|row| row[q..g_off].iter().map(|&x| BinExt::from_gf64(x)).collect()).collect();
    let (mut a0, mut a2) = (Vec::new(), Vec::new());
    let mut prefix = BinExt::ONE;
    for (k, &[c0, c2]) in proof.row_sumcheck.iter().enumerate() {
        let (mut w0, mut w2) = (BinExt::ZERO, BinExt::ZERO);
        for j in 0..m_cur.len() / 2 {
            for c in 0..dc {
                w0 ^= w_cur[2 * j][c] * m_cur[2 * j][c];
                w2 ^= (w_cur[2 * j][c] ^ w_cur[2 * j + 1][c]) * (m_cur[2 * j][c] ^ m_cur[2 * j + 1][c]);
            }
        }
        let inv = (lambda * prefix).inverse();
        a0.push((c0 ^ w0) * inv);
        a2.push((c2 ^ w2) * inv);
        let r = r_row[k];
        let fold_rows = |rows: &[Vec<BinExt>]| -> Vec<Vec<BinExt>> {
            (0..rows.len() / 2)
                .map(|j| rows[2 * j].iter().zip(&rows[2 * j + 1]).map(|(&x, &y)| x ^ (r * (x ^ y))).collect())
                .collect()
        };
        m_cur = fold_rows(&m_cur);
        w_cur = fold_rows(&w_cur);
        prefix *= r;
    }
    let c_top = a2.iter().fold(proof.mask_sum, |acc, &x| acc ^ x);
    let mask = RowSumcheckMask { c_top, a0, a2 };
    let mut m_g = vec![GF2_64::ZERO; rc];
    mask.write_into_row(&mut m_g[g_off..]);
    recover_pads(&mut m_g, mr);

    // 3. `omega` from `z_blind`.
    let eq_r = eq_table(&r_row);
    let beta_inv = beta.inverse();
    let omega: Vec<BinExt> = (0..rc)
        .map(|c| {
            let a = eq_r.iter().zip(&m_rows).fold(BinExt::ZERO, |acc, (&e, row)| acc ^ e.mul_gf64(row[c]));
            (proof.z_blind[c] ^ (tau * a) ^ BinExt::from_gf64(m_g[c])) * beta_inv
        })
        .collect();
    let limbs: Vec<Vec<GF2_64>> = (0..5).map(|l| omega.iter().map(|w| w.0[l]).collect()).collect();

    // 4. Re-encode, rehash, root.
    let mut rows: Vec<&[GF2_64]> = m_rows[..mr].iter().map(Vec::as_slice).collect();
    rows.push(&m_g);
    rows.extend(limbs.iter().map(Vec::as_slice));
    let code_rows = encode_ligero_rows_cpu(&rows, d);
    let sb = params.salt_bytes;
    let mut salts = vec![0u8; params.code_cols * sb];
    for (k, &j) in indices.iter().enumerate() {
        salts[j * sb..(j + 1) * sb].copy_from_slice(&proof.opened_salts[k * sb..(k + 1) * sb]);
    }
    LigeroMerkle::from_columns(params.profile, &code_rows, params.code_cols, &salts).root()
}

/// A verifier with two candidate messages (equal claims, differing in one word) tries to decide
/// which one a ZK-Ligero proof committed, from the proof and the commitment alone. With the salt
/// forced to zero the search singles out the committed message; with fresh salts it matches
/// neither.
#[test]
fn candidate_message_search_fails_against_salted_leaves() {
    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        for salt in [LeafSalt::Zero, LeafSalt::Fresh] {
            let mut rng = XofRng::from_seed([0x4C + profile.id(); 32]);
            let msg_len = 2500usize;
            let params = ZkLigeroParams::new(msg_len, profile).unwrap();
            let label = b"ligero-merkle-leak";
            let msg_a: Vec<GF2_64> = (0..msg_len).map(|_| GF2_64(rng.next_u64())).collect();
            // `msg_b` differs from `msg_a` in word 7, which the query does not weigh, so both
            // candidates satisfy the public statement.
            let mut weights: Vec<BinExt> = (0..msg_len).map(|_| rand_ext(&mut rng)).collect();
            weights[7] = BinExt::ZERO;
            let claim = dot_gf64(&weights, &msg_a);
            let mut msg_b = msg_a.clone();
            msg_b[7] ^= GF2_64(1);
            assert_eq!(dot_gf64(&weights, &msg_b), claim, "both candidates satisfy the public statement");

            let (com, state) =
                commit_ligero_salted::<ZkLigeroError, _>(&params, &msg_a, &mut rng, |rows, d| Ok(encode_ligero_rows_cpu(rows, d)), salt)
                    .unwrap();
            let proof = open_ligero(state, &weights, claim, &mut BinTranscript::new(label)).unwrap();
            verify_ligero(&params, &com, &weights, claim, &proof, &mut BinTranscript::new(label)).unwrap();

            let root_a = root_from_candidate(&params, &com, &weights, claim, &proof, label, &msg_a);
            let root_b = root_from_candidate(&params, &com, &weights, claim, &proof, label, &msg_b);
            assert_ne!(root_b, com.root, "{profile:?}: the uncommitted candidate never reproduces the root");
            match salt {
                LeafSalt::Zero => {
                    assert_eq!(root_a, com.root, "{profile:?}: unsalted, the committed message's reconstruction reproduces the root")
                }
                LeafSalt::Fresh => {
                    assert_ne!(root_a, com.root, "{profile:?}: salted, the committed message's reconstruction does not either")
                }
            }
        }
    }
}
