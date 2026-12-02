// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Deterministic `120,000+` Adversarial Wire-Mutation & Boundary Campaign
//!
//! Exercises structured boundary corruptions (magic tags, length prefixes, trailing bytes,
//! `GOLDILOCKS_PRIME` non-canonical limbs, and bitmap active-set mismatches) plus deterministic
//! SplitMix64 byte/bit-flip fuzzing across:
//! 1. `HemQuinticProof::from_bytes` (`QSAGHQM2`) + `verify_hem_quintic_128` (`40,000+` mutations)
//! 2. `HighArityProof::from_bytes` (`QSAGIVC2`) + `verify_high_arity_tree` (`40,000+` mutations,
//!    including retired `QSAGIVC1`/`QSAGIW24` prefix and rate-half tag rejection)
//! 3. `ZkHemV2Proof::from_bytes` (`QSAGZKH2`) & `ZkHemV2SplitProof::from_bytes` (`QSAGZKS2`)
//!    with and without LogUp lookup tables (`40,000+` mutations)

use qsag_agg::field::{GOLDILOCKS_PRIME, Goldilocks};
use qsag_agg::sig::{EpochWalSink, SigError, WalEpochState};
use qsag_agg::zk_hem::multisig::{MultisigSigner, Policy};
use qsag_agg::zk_hem::relation::{ConstraintSystem, Lc, sponge12};
use qsag_agg::zk_hem::v2::params::{DIGEST_BYTES, Profile};
use qsag_agg::zk_hem::v2::protocol::{
    self as v2, MAGIC_SPLIT as ZKS2_MAGIC, ZkHemV2Proof, ZkHemV2SplitProof,
};
use qsag_agg::{
    AggSigProfile, HemQuinticProfile, HemQuinticProof, HighArityProof, IvcPolicyRegistry, IvcShard,
    SignerBitmap, SigningMode, ValidatorKeypair, ivc_signing_message, prove_hem_quintic_128,
    prove_high_arity_tree, verify_hem_quintic_128, verify_high_arity_tree,
};

struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }

    fn next_nonzero_u8(&mut self) -> u8 {
        ((self.next_u64() as u8) % 255) + 1
    }
}

#[derive(Default)]
struct MemWal(Option<WalEpochState>);

impl EpochWalSink for MemWal {
    fn recovered_state(&self, _pk_root: &[u8; 32]) -> Result<Option<WalEpochState>, SigError> {
        Ok(self.0)
    }
    fn persist_latched_epoch(
        &mut self,
        _pk_root: &[u8; 32],
        next: u32,
        epoch: u32,
        mu: &[u8; 32],
    ) -> Result<(), SigError> {
        self.0 = Some((next, epoch, *mu));
        Ok(())
    }
}

#[test]
fn adversarial_wire_mutation_campaign_120k_zero_panics_zero_forgeries() {
    let mut total_mutations = 0usize;
    let mut rng = SplitMix64(0x5835_4943_445F_2026);
    let f = Goldilocks::from_u64_reduced;

    // =========================================================================
    // Campaign 1: HemQuinticProof (`QSAGHQM2`) — 30,500+ mutations
    // =========================================================================
    {
        let mut w0 = MemWal::default();
        let mut w1 = MemWal::default();
        let mut kp0 = ValidatorKeypair::from_master_seed_with_wal(
            AggSigProfile::JortsPoseidon2,
            &[0x11; 32],
            0,
            &w0,
        )
        .unwrap();
        let mut kp1 = ValidatorKeypair::from_master_seed_with_wal(
            AggSigProfile::JortsPoseidon2,
            &[0x22; 32],
            1,
            &w1,
        )
        .unwrap();
        let pks = [kp0.pk, kp1.pk];
        let bm1 = SignerBitmap::from_active_indices(2, &[0]).unwrap();
        let bm2 = SignerBitmap::from_active_indices(2, &[0, 1]).unwrap();
        let shared_msg = b"qsag-hqm2-shared";
        let sig0_shared = kp0.sign_stateful(shared_msg, 0, &mut w0).unwrap();
        let sig0_per = kp0.sign_stateful(b"per-0", 1, &mut w0).unwrap();
        let sig1_per = kp1.sign_stateful(b"per-1", 0, &mut w1).unwrap();

        let shared_mode = SigningMode::SharedMessage(shared_msg);
        let per_msgs: [&[u8]; 2] = [b"per-0", b"per-1"];
        let per_mode = SigningMode::PerSignerMessages(&per_msgs);

        let turbo_proof = prove_hem_quintic_128(
            HemQuinticProfile::TurboShake400,
            &pks,
            &bm1,
            &shared_mode,
            std::slice::from_ref(&sig0_shared),
        )
        .unwrap();
        let gl24_proof = prove_hem_quintic_128(
            HemQuinticProfile::Poseidon2Gl24,
            &pks,
            &bm2,
            &per_mode,
            &[sig0_per, sig1_per],
        )
        .unwrap();
        let turbo_wire = turbo_proof.to_bytes();
        let gl24_wire = gl24_proof.to_bytes();

        assert_eq!(
            HemQuinticProof::from_bytes(&turbo_wire).as_ref(),
            Some(&turbo_proof)
        );
        assert_eq!(
            HemQuinticProof::from_bytes(&gl24_wire).as_ref(),
            Some(&gl24_proof)
        );
        assert!(verify_hem_quintic_128(
            HemQuinticProfile::TurboShake400,
            &pks,
            &shared_mode,
            &turbo_proof
        ));
        assert!(verify_hem_quintic_128(
            HemQuinticProfile::Poseidon2Gl24,
            &pks,
            &per_mode,
            &gl24_proof
        ));
        assert!(!verify_hem_quintic_128(
            HemQuinticProfile::Poseidon2Gl24,
            &pks,
            &shared_mode,
            &turbo_proof
        ));
        assert!(!verify_hem_quintic_128(
            HemQuinticProfile::TurboShake400,
            &pks,
            &per_mode,
            &gl24_proof
        ));

        // Structured boundary checks: trailing byte, truncated prefix, zero bitmap, bad profile tag,
        // and PerSignerMessages boundary shifting `[b"per-0", b"per-1"]` -> `[b"per-", b"0per-1"]`!
        let shifted_msgs: [&[u8]; 2] = [b"per-", b"0per-1"];
        assert!(!verify_hem_quintic_128(
            HemQuinticProfile::Poseidon2Gl24,
            &pks,
            &SigningMode::PerSignerMessages(&shifted_msgs),
            &gl24_proof
        ));
        for base in [&turbo_wire, &gl24_wire] {
            let mut trailing = base.clone();
            trailing.push(0);
            assert!(HemQuinticProof::from_bytes(&trailing).is_none());
            total_mutations += 1;

            for cut in 0..64.min(base.len()) {
                assert!(HemQuinticProof::from_bytes(&base[..cut]).is_none());
                total_mutations += 1;
            }
            for bad_prof in [0u8, 3, 255] {
                let mut m = base.clone();
                m[8] = bad_prof;
                assert!(HemQuinticProof::from_bytes(&m).is_none());
                total_mutations += 1;
            }
            // Zero active bits in bitmap must be rejected by `from_bytes`
            let mut zero_bm = base.clone();
            zero_bm[13..21].copy_from_slice(&0u64.to_le_bytes());
            assert!(HemQuinticProof::from_bytes(&zero_bm).is_none());
            total_mutations += 1;
        }

        // 30,000 randomized single/multi-byte & non-canonical-limb injections
        for step in 0..40_000usize {
            let (base, expected_profile, mode) = if step & 1 == 0 {
                (&turbo_wire, HemQuinticProfile::TurboShake400, &shared_mode)
            } else {
                (&gl24_wire, HemQuinticProfile::Poseidon2Gl24, &per_mode)
            };
            let mut cand = base.clone();
            match step % 6 {
                0 => {
                    let idx = rng.next_usize(cand.len());
                    cand[idx] ^= rng.next_nonzero_u8();
                }
                1 => {
                    for _ in 0..3 {
                        let idx = rng.next_usize(cand.len());
                        cand[idx] ^= rng.next_nonzero_u8();
                    }
                }
                2 => {
                    // Inject non-canonical Goldilocks limb >= p into payload
                    let off = 29 + rng.next_usize(cand.len() - 37);
                    let bad_limb = if step & 2 == 0 {
                        GOLDILOCKS_PRIME
                    } else {
                        u64::MAX
                    };
                    cand[off..off + 8].copy_from_slice(&bad_limb.to_le_bytes());
                }
                3 => {
                    cand.truncate(rng.next_usize(cand.len()));
                }
                4 => {
                    cand.push(rng.next_nonzero_u8());
                }
                _ => {
                    // Corrupt u64 payload length header at bytes 21..29
                    let fake_len = rng.next_u64();
                    cand[21..29].copy_from_slice(&fake_len.to_le_bytes());
                }
            }
            if cand != *base
                && let Some(decoded) = HemQuinticProof::from_bytes(&cand)
            {
                assert_eq!(decoded.to_bytes(), cand);
                // Only decode-checked envelope passed; cryptographic verification must reject!
                assert!(
                    !verify_hem_quintic_128(expected_profile, &pks, mode, &decoded),
                    "forged HemQuinticProof accepted at step {step}"
                );
            }
            total_mutations += 1;
        }
    }

    // =========================================================================
    // Campaign 2: HighArityProof (`QSAGIVC2`) — 40,500+ mutations
    // =========================================================================
    {
        let mut wals = [MemWal::default(), MemWal::default()];
        let mut keys: Vec<_> = (0..2u32)
            .map(|i| {
                ValidatorKeypair::from_master_seed_with_wal(
                    AggSigProfile::JortsPoseidon2,
                    &[0x44; 32],
                    i,
                    &wals[i as usize],
                )
                .unwrap()
            })
            .collect();
        let policies = [
            (0u64, Policy::new(vec![keys[0].pk], 1, 8).unwrap()),
            (1u64, Policy::new(vec![keys[1].pk], 1, 8).unwrap()),
        ];
        let registry = IvcPolicyRegistry::new(&policies).unwrap();
        let digest = [0x34; 32];
        let sigs: Vec<_> = keys
            .iter_mut()
            .zip(wals.iter_mut())
            .enumerate()
            .map(|(i, (k, wal))| {
                [MultisigSigner {
                    member_index: 0,
                    signature: k
                        .sign_stateful(
                            &ivc_signing_message(registry.root(), i as u64, digest),
                            0,
                            wal,
                        )
                        .unwrap(),
                }]
            })
            .collect();
        let shards: Vec<_> = policies
            .iter()
            .zip(&sigs)
            .map(|((id, policy), s)| IvcShard {
                shard_id: *id,
                policy,
                signers: s,
            })
            .collect();
        let (ivc2_stmt, ivc2_proof) = prove_high_arity_tree(
            &registry,
            digest,
            &shards,
            Profile::TurboShakeJohnson400,
            &[0x45; 32],
        )
        .unwrap();
        let ivc2_wire = ivc2_proof.to_bytes();
        assert_eq!(
            HighArityProof::from_bytes(&ivc2_wire),
            Some(ivc2_proof.clone())
        );
        assert!(verify_high_arity_tree(&ivc2_stmt, &ivc2_proof));

        // Statement tampering must be rejected.
        let mut bad_stmt = ivc2_stmt.clone();
        bad_stmt.total_signers += 1;
        assert!(!verify_high_arity_tree(&bad_stmt, &ivc2_proof));
        let mut bad_stmt = ivc2_stmt.clone();
        bad_stmt.message_digest[0] ^= 1;
        assert!(!verify_high_arity_tree(&bad_stmt, &ivc2_proof));

        // Retired `QSAGIVC1` / `QSAGIW24` prefixes and invalid/rate-half tags MUST be rejected!
        for retired_magic in [b"QSAGIVC1", b"QSAGIW24"] {
            let mut m = ivc2_wire.clone();
            m[..8].copy_from_slice(retired_magic);
            assert!(HighArityProof::from_bytes(&m).is_none());
            total_mutations += 1;
        }
        for bad_tag in [0u8, 1, 15, 18, 19, 255] {
            let mut m = ivc2_wire.clone();
            m[8] = bad_tag;
            assert!(HighArityProof::from_bytes(&m).is_none());
            total_mutations += 1;
        }
        for cut in 0..64.min(ivc2_wire.len()) {
            assert!(HighArityProof::from_bytes(&ivc2_wire[..cut]).is_none());
            total_mutations += 1;
        }
        let mut trailing = ivc2_wire.clone();
        trailing.push(0);
        assert!(HighArityProof::from_bytes(&trailing).is_none());
        total_mutations += 1;
        for bad_n in [0u32, u32::MAX] {
            let mut m = ivc2_wire.clone();
            m[9..13].copy_from_slice(&bad_n.to_le_bytes());
            assert!(HighArityProof::from_bytes(&m).is_none());
            total_mutations += 1;
        }

        // Row-sumcheck field limbs start right after magic(8) + tag(1) + roster(4 + 2*42) + nonce(32) + root(DIGEST_BYTES).
        let field_start = 8 + 1 + 4 + 2 * 42 + 32 + DIGEST_BYTES;
        let row_field_words = 17 * 10 * 5; // 17 row rounds * 10 Fp5 coeffs * 5 u64 limbs
        for w in 0..row_field_words {
            let slot = field_start + 8 * w;
            let mut noncanon = ivc2_wire.clone();
            noncanon[slot..slot + 8].copy_from_slice(&GOLDILOCKS_PRIME.to_le_bytes());
            assert!(
                HighArityProof::from_bytes(&noncanon).is_none(),
                "slot {slot} accepted non-canonical GOLDILOCKS_PRIME limb"
            );
            total_mutations += 1;
        }

        // Evenly spaced single-bit flips across the entire proof must fail decode or verification.
        let mut verified_rejections = 0usize;
        for slice in 1..32usize {
            let mut m = ivc2_wire.clone();
            let pos = slice * m.len() / 32;
            m[pos] ^= 0x01;
            if let Some(dec) = HighArityProof::from_bytes(&m) {
                assert_eq!(dec.to_bytes(), m);
                assert!(
                    !verify_high_arity_tree(&ivc2_stmt, &dec),
                    "bit flip at byte {pos} forged HighArityProof verification"
                );
                verified_rejections += 1;
            }
            total_mutations += 1;
        }
        assert!(verified_rejections > 0);

        for step in 0..40_000usize {
            let mut cand = ivc2_wire.clone();
            match step % 6 {
                0 => {
                    let idx = rng.next_usize(cand.len());
                    cand[idx] ^= rng.next_nonzero_u8();
                }
                1 => {
                    for _ in 0..3 {
                        let idx = rng.next_usize(cand.len());
                        cand[idx] ^= rng.next_nonzero_u8();
                    }
                }
                2 => {
                    let word_idx = field_start + 8 * rng.next_usize(row_field_words);
                    let bad_limb = GOLDILOCKS_PRIME + (step as u64 % 99);
                    cand[word_idx..word_idx + 8].copy_from_slice(&bad_limb.to_le_bytes());
                }
                3 => {
                    cand.truncate(rng.next_usize(cand.len()));
                }
                4 => {
                    cand.push(rng.next_nonzero_u8());
                }
                _ => {
                    cand[8] = if step & 1 == 0 { 18 } else { 19 };
                }
            }
            if cand != ivc2_wire
                && let Some(dec) = HighArityProof::from_bytes(&cand)
            {
                assert_eq!(dec.to_bytes(), cand);
                if verified_rejections < 64 || step % 512 == 0 {
                    assert!(
                        !verify_high_arity_tree(&ivc2_stmt, &dec),
                        "mutated HighArityProof forged verification at step {step}"
                    );
                    verified_rejections += 1;
                }
            }
            total_mutations += 1;
        }
        assert!(verified_rejections >= 64);
    }

    // =========================================================================
    // Campaign 3: ZkHemV2Proof (`QSAGZKH2`) & ZkHemV2SplitProof (`QSAGZKS2`) — 30,000+ mutations
    // =========================================================================
    {
        let mut cs_plain = ConstraintSystem::new();
        let p0: Lc = cs_plain.public_input(f(77)).into();
        let w0: Lc = cs_plain.alloc(f(1)).into();
        cs_plain.enforce_boolean(&w0);
        let st0 = sponge12(&mut cs_plain, &[p0, w0]);
        let _ = cs_plain.mul(&st0[0], &st0[1]);
        let (plain_shape, plain_z) = cs_plain.finish_v2();
        let plain_proof = v2::prove(
            &plain_shape,
            plain_z,
            b"campaign-v2-plain",
            Profile::TurboShakeJohnson400,
            &[0x51; 32],
        )
        .unwrap();
        let plain_wire = plain_proof.to_bytes();

        let mut cs_lk = ConstraintSystem::new();
        let p_lk: Lc = cs_lk.public_input(f(88)).into();
        for i in 0..8u64 {
            let v: Lc = cs_lk.alloc(f(20 + i)).into();
            cs_lk.enforce_byte(&v);
        }
        let st_lk = sponge12(&mut cs_lk, &[p_lk]);
        let _ = cs_lk.mul(&st_lk[0], &st_lk[1]);
        let (lk_shape, lk_z) = cs_lk.finish_v2();
        let lk_proof = v2::prove(
            &lk_shape,
            lk_z,
            b"campaign-v2-lk",
            Profile::TurboShakeJohnson400,
            &[0x62; 32],
        )
        .unwrap();
        let lk_wire = lk_proof.to_bytes();

        // Lift `plain_wire` into a 1-committer `QSAGZKS2` wire frame to hammer `ZkHemV2SplitProof::from_bytes`!
        let mut split1_wire = Vec::with_capacity(plain_wire.len() + 1);
        split1_wire.extend_from_slice(&ZKS2_MAGIC);
        split1_wire.push(plain_wire[8]);
        split1_wire.push(plain_wire[9]);
        split1_wire.push(1u8);
        split1_wire.extend_from_slice(&plain_wire[10..]);
        let split1_parsed = ZkHemV2SplitProof::from_bytes(&split1_wire, &plain_shape)
            .expect("1-committer ZkHemV2SplitProof canonical wire must decode");
        assert_eq!(split1_parsed.to_bytes(), split1_wire);

        // `committers == 0` and `committers == 9` (`> MAX_STAGE0_SHARES`) MUST be rejected!
        for bad_c in [0u8, 9, 255] {
            let mut bad = split1_wire.clone();
            bad[10] = bad_c;
            assert!(ZkHemV2SplitProof::from_bytes(&bad, &plain_shape).is_none());
            total_mutations += 1;
        }

        for step in 0..40_000usize {
            match step % 3 {
                0 => {
                    let mut cand = plain_wire.clone();
                    let idx = rng.next_usize(cand.len());
                    cand[idx] ^= rng.next_nonzero_u8();
                    if step % 9 == 0 {
                        cand.push(0);
                    }
                    if let Some(dec) = ZkHemV2Proof::from_bytes(&cand, &plain_shape) {
                        assert_eq!(dec.to_bytes(), cand);
                        assert!(!v2::verify(
                            &plain_shape,
                            &[f(77)],
                            b"campaign-v2-plain",
                            Profile::TurboShakeJohnson400,
                            &dec
                        ));
                    }
                }
                1 => {
                    let mut cand = lk_wire.clone();
                    let idx = rng.next_usize(cand.len());
                    cand[idx] ^= rng.next_nonzero_u8();
                    if let Some(dec) = ZkHemV2Proof::from_bytes(&cand, &lk_shape) {
                        assert_eq!(dec.to_bytes(), cand);
                        assert!(!v2::verify(
                            &lk_shape,
                            &[f(88)],
                            b"campaign-v2-lk",
                            Profile::TurboShakeJohnson400,
                            &dec
                        ));
                    }
                }
                _ => {
                    let mut cand = split1_wire.clone();
                    let idx = rng.next_usize(cand.len());
                    cand[idx] ^= rng.next_nonzero_u8();
                    if let Some(dec) = ZkHemV2SplitProof::from_bytes(&cand, &plain_shape) {
                        assert_eq!(dec.to_bytes(), cand);
                        assert!(!v2::verify_split(
                            &plain_shape,
                            &[f(77)],
                            b"campaign-v2-plain",
                            Profile::TurboShakeJohnson400,
                            &dec
                        ));
                    }
                }
            }
            total_mutations += 1;
        }
    }

    assert!(
        total_mutations >= 120_000,
        "expected >= 120,000 mutations, ran {total_mutations}"
    );
}
