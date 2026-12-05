//! Differential equivalence tests proving the fast `QSAGHQM2` verifier (`verify_hem_quintic_128`)
//! agrees with `qsag_whir_verified::verify_qsaghqm2_multiproof_and_rounds` on both valid proofs
//! (`TurboShake400` and `Poseidon2Gl24`) and tampered/non-canonical/truncated payloads.
#![cfg(feature = "std")]

use qsag_agg::field::{GOLDILOCKS_PRIME, Goldilocks, GoldilocksOps as _};
use qsag_agg::sig::{EpochWalSink, SigError, WalEpochState};
use qsag_agg::trace::{LOG_TRACE_COLS, NUM_TRACE_COLS, rows_per_signer};
use qsag_agg::zk_hem::v2::{field5::Fp5, params, pcs};
use qsag_agg::{
    AggSigProfile, HemQuinticProfile, HemQuinticProof, SignerBitmap, SigningMode,
    ValidatorKeypair, prove_hem_quintic_128, verify_hem_quintic_128,
};

const INV_TWO: Goldilocks = Goldilocks::from_u64_reduced(0x7FFF_FFFF_8000_0001);

fn fold_fiber_ref(
    stage: usize,
    mut bytes: &[u8],
    d: &pcs::StageDims,
    j: usize,
    chals: &[[Fp5; 3]],
) -> Option<Fp5> {
    let arity = d.arity();
    let mut vals = Vec::with_capacity(arity);
    for _ in 0..arity {
        if stage == 0 {
            let b = bytes.split_off(..8)?;
            vals.push(Fp5::from_base(Goldilocks::from_u64_reduced(
                qsag_whir_verified::decode_canonical_u64_at(b, 0)?,
            )));
        } else {
            let b = bytes.split_off(..40)?;
            vals.push(Fp5::from_verified(
                qsag_whir_verified::decode_canonical_fp5_at(b, 0)?,
            ));
        }
    }
    let mut x =
        Goldilocks::NON_RESIDUE.const_mul(Goldilocks::two_adic_generator(d.log_domain).pow(j as u64));
    let mut x_inv = x.inv();
    let mut zeta = Goldilocks::two_adic_generator(d.step_vars);
    let mut zeta_inv = zeta.inv();
    let mut len = arity;
    for &[theta, alpha, beta] in chals {
        let half = len / 2;
        let (mut xt, mut xt_inv) = (x, x_inv);
        for t in 0..half {
            vals[t] = Fp5::from_verified(qsag_whir_verified::cwyz_duet_fold_fp5(
                vals[t].to_verified(),
                vals[t + half].to_verified(),
                INV_TWO.const_mul(xt_inv).to_canonical_u64(),
                INV_TWO.to_canonical_u64(),
                xt.square().to_canonical_u64(),
                theta.to_verified(),
                alpha.to_verified(),
                beta.to_verified(),
            ));
            xt = xt.const_mul(zeta);
            xt_inv = xt_inv.const_mul(zeta_inv);
        }
        len = half;
        x = x.square();
        x_inv = x_inv.square();
        zeta = zeta.square();
        zeta_inv = zeta_inv.square();
    }
    Some(vals[0])
}

#[derive(Default)]
struct MemoryWal(Option<WalEpochState>);

impl EpochWalSink for MemoryWal {
    fn recovered_state(&self, _pk_root: &[u8; 32]) -> Result<Option<WalEpochState>, SigError> {
        Ok(self.0)
    }

    fn persist_latched_epoch(
        &mut self,
        _pk_root: &[u8; 32],
        next_unused_epoch: u32,
        latched_epoch: u32,
        mu_bytes: &[u8; 32],
    ) -> Result<(), SigError> {
        self.0 = Some((next_unused_epoch, latched_epoch, *mu_bytes));
        Ok(())
    }
}

fn aeneas_envelope_check(
    profile: HemQuinticProfile,
    pks: &[qsag_agg::ValidatorPublicKey],
    mode: &SigningMode<'_>,
    proof: &HemQuinticProof,
) -> bool {
    let wire = proof.to_bytes();
    let mut input = wire.as_slice();
    let Some(magic) = input.split_off(..8) else {
        return false;
    };
    if magic != b"QSAGHQM2" {
        return false;
    }
    let Some(&tag) = input.split_off_first() else {
        return false;
    };
    if tag != profile as u8 {
        return false;
    }
    let Some((bitmap, used)) = SignerBitmap::from_bytes_canonical(input) else {
        return false;
    };
    input = &input[used..];
    let Some(len_bytes) = input.split_off(..8) else {
        return false;
    };
    let declared_len = u64::from_le_bytes(len_bytes.try_into().unwrap());
    if declared_len as usize != input.len() {
        return false;
    }
    let payload = input;

    let scheme = pks[bitmap.first_active().unwrap()].profile;
    let active_count = bitmap.count_ones();
    let slots = active_count.next_power_of_two();
    let cells = slots * rows_per_signer(scheme) * NUM_TRACE_COLS;
    let log_cells = cells.ilog2() as usize;
    let log_rows = log_cells - LOG_TRACE_COLS;
    let Some(sched) = params::schedule(log_cells) else {
        return false;
    };
    let Some(dims) = pcs::stage_dims(log_cells, &sched) else {
        return false;
    };
    let Some(mut tr) = profile.open_transcript(pks, &bitmap, mode) else {
        return false;
    };

    let digest_len = match profile {
        HemQuinticProfile::TurboShake400 => 50usize,
        HemQuinticProfile::Poseidon2Gl24 => 56usize,
    };
    let mut cur = payload;
    let Some(root0) = cur.split_off(..digest_len) else {
        return false;
    };
    tr.absorb(b"ROOT", root0);
    for _ in 0..log_rows {
        let _ = tr.squeeze_fp5(b"TAU");
    }
    let _ = tr.squeeze_fp5(b"GAMMA");
    let Some(row_bytes) = cur.split_off(..360 * log_rows) else {
        return false;
    };
    let mut row_chals = Vec::with_capacity(log_rows);
    for chunk in row_bytes.chunks_exact(360) {
        tr.absorb(b"ROW_VALUES", chunk);
        row_chals.push(tr.squeeze_fp5(b"ROW_POINT").to_verified());
    }
    let Some(col_bytes) = cur.split_off(..40 * NUM_TRACE_COLS) else {
        return false;
    };
    tr.absorb(b"COLUMNS", col_bytes);
    for _ in 0..LOG_TRACE_COLS {
        let _ = tr.squeeze_fp5(b"COLUMN_POINT");
    }
    for _ in 0..5 {
        let _ = tr.squeeze_fp5(b"OOD_POINT");
    }
    let Some(first_ood) = cur.split_off(..40 * 5) else {
        return false;
    };
    tr.absorb(b"FIRST_OOD", first_ood);
    for _ in 0..5 {
        let _ = tr.squeeze_fp5(b"OOD_WEIGHT");
    }

    let mut queries = Vec::with_capacity(dims.len());
    let mut prev_chals: Vec<[Fp5; 3]> = Vec::new();
    for (i, d) in dims.iter().enumerate() {
        if i > 0 {
            let Some(next_root) = cur.split_off(..digest_len) else {
                return false;
            };
            tr.absorb(b"ROOT", next_root);
            for _ in 0..2 {
                let _ = tr.squeeze_fp5(b"OOD_POINT");
            }
            let Some(ood_vals) = cur.split_off(..40 * 2) else {
                return false;
            };
            tr.absorb(b"OOD_EVAL", ood_vals);
            let prev = &dims[i - 1];
            let idx = tr.squeeze_distinct_indices(b"QUERY", prev.fibers, prev.queries);
            let Some((split, end)) = qsag_whir_verified::qsaghqm2_opening_bounds(
                cur,
                0,
                &idx,
                prev.log_leaves() as u32,
                prev.step_vars as u32,
                i - 1 == 0,
                profile as u8,
            ) else {
                return false;
            };
            let Some(opening) = cur.split_off(..end) else {
                return false;
            };
            let symbols = &opening[..split];
            let width = prev.arity() * if i - 1 == 0 { 8 } else { 40 };
            let mut vals = Vec::with_capacity(idx.len());
            for (&j, raw) in idx.iter().zip(symbols.chunks_exact(width)) {
                let Some(v) = fold_fiber_ref(i - 1, raw, prev, j, &prev_chals) else {
                    return false;
                };
                vals.push(v);
            }
            tr.absorb_fp5_slice(b"QUERY_VALUES", &vals);
            for _ in 0..2 {
                let _ = tr.squeeze_fp5(b"OOD_WEIGHT");
            }
            let _ = tr.squeeze_fp5(b"QUERY_GAMMA");
            queries.push(idx);
        }
        prev_chals.clear();
        let Some(fold_bytes) = cur.split_off(..200 * d.step_vars) else {
            return false;
        };
        for chunk in fold_bytes.chunks_exact(200) {
            tr.absorb(b"FOLD_A", &chunk[..120]);
            let _ = tr.squeeze_fp5(b"FOLD_PHI");
            tr.absorb(b"FOLD_B", &chunk[120..]);
            let theta = tr.squeeze_fp5(b"FOLD_THETA");
            let alpha = tr.squeeze_fp5(b"FOLD_ALPHA");
            let beta = tr.squeeze_fp5(b"FOLD_BETA");
            prev_chals.push([theta, alpha, beta]);
        }
    }
    let last = dims.last().unwrap();
    let early = last.vars - last.step_vars;
    let final_len = (1 << early) + 2;
    let Some(final_bytes) = cur.split_off(..40 * final_len) else {
        return false;
    };
    tr.absorb(b"FINAL_POLY", final_bytes);
    let idx = tr.squeeze_distinct_indices(b"QUERY", last.fibers, last.queries);
    queries.push(idx);

    let mut envs = dims
        .iter()
        .zip(&queries)
        .map(|(d, idx)| qsag_whir_verified::StageEnvelope {
            step_vars: d.step_vars as u32,
            log_leaves: d.log_leaves() as u32,
            indices: idx,
        });
    let stages = qsag_whir_verified::PayloadStages {
        first: envs.next().unwrap(),
        second: envs.next().unwrap(),
        third: envs.next().unwrap(),
        fourth: envs.next(),
    };
    qsag_whir_verified::verify_qsaghqm2_multiproof_and_rounds(
        payload,
        profile as u8,
        &row_chals,
        early as u32,
        stages,
    )
    .is_some()
}

#[test]
fn fast_verifier_agrees_with_aeneas_envelope_on_valid_and_tampered_proofs() {
    let mut keys: Vec<ValidatorKeypair> = (0..3)
        .map(|i| {
            ValidatorKeypair::keygen_deterministic(AggSigProfile::JortsPoseidon2, &[0x55; 32], i)
        })
        .collect();
    let pks: Vec<_> = keys.iter().map(|kp| kp.pk).collect();
    let msg = b"aeneas-fast-verifier-differential-equivalence";
    let bitmap = SignerBitmap::from_active_indices(3, &[0, 2]).unwrap();
    let sigs: Vec<_> = [0usize, 2]
        .into_iter()
        .map(|i| {
            let mut wal = MemoryWal::default();
            keys[i].sign_stateful(msg, 0, &mut wal).unwrap()
        })
        .collect();
    let mode = SigningMode::SharedMessage(msg);

    for profile in [
        HemQuinticProfile::TurboShake400,
        HemQuinticProfile::Poseidon2Gl24,
    ] {
        let proof = prove_hem_quintic_128(profile, &pks, &bitmap, &mode, &sigs).unwrap();
        assert!(verify_hem_quintic_128(profile, &pks, &mode, &proof));
        assert!(aeneas_envelope_check(profile, &pks, &mode, &proof));

        let wire = proof.to_bytes();
        // Tamper 1: non-canonical Goldilocks limb in row sumcheck round 0
        let digest_len = if profile == HemQuinticProfile::TurboShake400 {
            50
        } else {
            56
        };
        let header_len = 8 + 1 + bitmap.to_bytes().len() + 8;
        let payload_start = header_len;
        let mut non_canon_row = wire.clone();
        non_canon_row[payload_start + digest_len..payload_start + digest_len + 8]
            .copy_from_slice(&GOLDILOCKS_PRIME.to_le_bytes());
        let p_bad_row = HemQuinticProof::from_bytes(&non_canon_row).unwrap();
        assert!(!verify_hem_quintic_128(profile, &pks, &mode, &p_bad_row));
        assert!(!aeneas_envelope_check(profile, &pks, &mode, &p_bad_row));

        // Tamper 2: flip a bit in row round 0 (breaks row sumcheck boolean sum)
        let mut bad_sum = wire.clone();
        bad_sum[payload_start + digest_len] ^= 1;
        let p_bad_sum = HemQuinticProof::from_bytes(&bad_sum).unwrap();
        assert!(!verify_hem_quintic_128(profile, &pks, &mode, &p_bad_sum));
        assert!(!aeneas_envelope_check(profile, &pks, &mode, &p_bad_sum));

        // Tamper 3: trailing byte added to payload (updates declared length)
        let mut trailing = wire.clone();
        let orig_len = u64::from_le_bytes(
            trailing[payload_start - 8..payload_start]
                .try_into()
                .unwrap(),
        );
        trailing[payload_start - 8..payload_start].copy_from_slice(&(orig_len + 1).to_le_bytes());
        trailing.push(0);
        let p_trailing = HemQuinticProof::from_bytes(&trailing).unwrap();
        assert!(!verify_hem_quintic_128(profile, &pks, &mode, &p_trailing));
        assert!(!aeneas_envelope_check(profile, &pks, &mode, &p_trailing));

        // Tamper 4: non-canonical tail word in Gl24 sibling block
        if profile == HemQuinticProfile::Poseidon2Gl24 {
            let mut bad_gl = wire.clone();
            let tail_off = bad_gl.len() - 8;
            bad_gl[tail_off..].copy_from_slice(&GOLDILOCKS_PRIME.to_le_bytes());
            let p_bad_gl = HemQuinticProof::from_bytes(&bad_gl).unwrap();
            assert!(!verify_hem_quintic_128(profile, &pks, &mode, &p_bad_gl));
            assert!(!aeneas_envelope_check(profile, &pks, &mode, &p_bad_gl));
        }
    }
}
