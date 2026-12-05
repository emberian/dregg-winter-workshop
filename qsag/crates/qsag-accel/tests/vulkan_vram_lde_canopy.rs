//! Differential parity, single-submission residency, audited receipt, and rejection tests
//! for VRAM-resident `coset_lde -> canopy` execution on Vulkan GPUs.

#![cfg(all(
    feature = "std",
    any(target_os = "linux", target_os = "macos"),
    target_pointer_width = "64"
))]

use qsag_accel::goldilocks::{GOLDILOCKS_PRIME, gl_pow_pub};
use qsag_accel::vulkan::{CanopyProfile, VulkanError};
use qsag_accel::{
    AccelError, BackendAttestationKey, KernelTargetArch, VerifiedKernelDigestRegistry,
    VulkanSpirvBackend,
};

fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn gl_elem(rng: &mut u64) -> u64 {
    let v = splitmix64(rng);
    if v >= GOLDILOCKS_PRIME {
        v - GOLDILOCKS_PRIME
    } else {
        v
    }
}

fn sample_base(rng: &mut u64, len: usize) -> Vec<[u64; 1]> {
    (0..len).map(|_| [gl_elem(rng)]).collect()
}

fn sample_ext(rng: &mut u64, len: usize) -> Vec<[u64; 5]> {
    (0..len)
        .map(|_| core::array::from_fn(|_| gl_elem(rng)))
        .collect()
}

fn sample_midstate(rng: &mut u64) -> [u64; 25] {
    core::array::from_fn(|_| splitmix64(rng))
}

/// Horner evaluation and the HemGl24 fiber encoding independently check every
/// output limb, including the unused heap slot zero.
fn check_public_coset<const L: usize>(
    backend: &VulkanSpirvBackend,
    coeffs: &[[u64; L]],
    n: usize,
    arity: usize,
) {
    use qsag_accel::goldilocks::{gl_add, gl_mul, goldilocks_primitive_root};
    use qsag_accel::poseidon2::{poseidon2_gl24_compress_merkle, poseidon2_gl24_hash56};

    let stage = u8::from(L == 5);
    let mut x = 7;
    let omega = goldilocks_primitive_root(n.trailing_zeros()).unwrap();
    let code: Vec<[u64; L]> = (0..n)
        .map(|_| {
            let symbol = core::array::from_fn(|i| {
                coeffs
                    .iter()
                    .rev()
                    .fold(0, |sum, c| gl_add(gl_mul(sum, x), c[i]))
            });
            x = gl_mul(x, omega);
            symbol
        })
        .collect();
    let fibers = n / arity;
    let domain = u64::from_le_bytes(*b"HQM2TREE");
    let mut heap = vec![[0; 7]; 2 * fibers];
    for i in 0..fibers {
        let mut frame = b"QSAG.HEM.QUINTIC.TREE/v2".to_vec();
        frame.extend([0, stage]);
        frame.extend((i as u32).to_le_bytes());
        for symbol in code.iter().skip(i).step_by(fibers) {
            for limb in symbol {
                frame.extend(limb.to_le_bytes());
            }
        }
        let bytes = poseidon2_gl24_hash56(domain, &frame);
        heap[fibers + i] = core::array::from_fn(|j| {
            u64::from_le_bytes(bytes[8 * j..8 * j + 8].try_into().unwrap())
        });
    }
    for i in (1..fibers).rev() {
        heap[i] =
            poseidon2_gl24_compress_merkle(&heap[2 * i], &heap[2 * i + 1], &[domain, i as u64]);
    }
    let before = backend.gpu_submission_count();
    let (actual_code, actual_heap) = backend
        .public_fp5_session()
        .coset_lde_and_canopy(coeffs, n, 7, CanopyProfile::HemGl24, stage, arity)
        .unwrap();
    assert_eq!(backend.gpu_submission_count(), before + 1);
    assert_eq!(actual_code, code);
    assert_eq!(actual_heap, heap);
}

#[test]
#[ignore = "requires a Vulkan compute device with shaderInt64"]
fn public_vram_lde_canopy_matches_cpu() {
    let backend = VulkanSpirvBackend::try_new_portability().expect("public Vulkan compute");
    let info = backend.device_info();
    eprintln!(
        "{}: default compute subgroup {:?}, audited {}",
        info.device_name(),
        info.default_compute_subgroup_size,
        backend.secret_slots_audited()
    );
    if !backend.secret_slots_audited() {
        assert!(backend.fp5_session().is_err());
        let before = backend.gpu_submission_count();
        assert!(
            backend
                .public_fp5_session()
                .canopy(
                    CanopyProfile::ZkExtension {
                        midstate: &[0; 25],
                        turbo: true
                    },
                    1,
                    1,
                    &[[0; 5]]
                )
                .is_err()
        );
        assert_eq!(backend.gpu_submission_count(), before);
    }
    let mut rng = 0x5150_CAFE;
    check_public_coset::<1>(&backend, &[], 1, 1);
    check_public_coset(&backend, &sample_base(&mut rng, 33), 512, 8);
    check_public_coset(&backend, &sample_ext(&mut rng, 33), 512, 8);
    assert_eq!(backend.cpu_fallback_count(), 0);
}

#[test]
#[ignore = "requires an audited Vulkan GPU"]
fn vram_resident_coset_lde_and_canopy_parity_and_single_submission() {
    let backend = VulkanSpirvBackend::try_new_audited().expect("audited Vulkan GPU");
    let key = BackendAttestationKey::derive(&[0x42; 32], b"vram-lde-canopy-audit");
    let anchor = [0xA5; 32];
    let mut registry = VerifiedKernelDigestRegistry::<4>::with_cpu_reference_pins();
    registry
        .register_measured_profile(
            KernelTargetArch::SpirV15,
            VulkanSpirvBackend::measure_embedded_spirv_pins(),
        )
        .unwrap();

    let mut rng = 0x5150_CAFE_BABE_1234u64;
    let midstate = sample_midstate(&mut rng);
    let shift = 7u64;

    // 1. Base-field (`L = 1`) HemTurbo + HemGl24 across edge cases including n=1 and empty coeffs.
    for &(coeff_len, n, arity) in &[(0, 1, 1), (1, 1, 1), (17, 64, 8), (512, 4096, 64)] {
        let coeffs = sample_base(&mut rng, coeff_len);
        for (label, profile_kind) in [("HemTurbo", 0u8), ("HemGl24", 1u8)] {
            let make_profile = || match profile_kind {
                0 => CanopyProfile::HemTurbo(&midstate),
                _ => CanopyProfile::HemGl24,
            };
            let plain = backend.fp5_session().unwrap();
            let before_unfused = backend.gpu_submission_count();
            let ref_code = plain.coset_lde(&coeffs, n, shift).unwrap();
            let ref_heap = plain.canopy(make_profile(), 0, arity, &ref_code).unwrap();
            assert_eq!(
                backend.gpu_submission_count(),
                before_unfused + 2,
                "unfused {label} must use 2 submissions"
            );

            let mut audited = backend.fp5_session().unwrap().with_receipts(&key, anchor);
            let before_fused = backend.gpu_submission_count();
            let (fused_code, fused_heap) = audited
                .coset_lde_and_canopy(&coeffs, n, shift, make_profile(), 0, arity)
                .unwrap();
            assert_eq!(
                backend.gpu_submission_count(),
                before_fused + 1,
                "fused {label} must stay in 1 VRAM-resident submission"
            );
            assert_eq!(fused_code, ref_code, "{label} L=1 codeword mismatch");
            assert_eq!(fused_heap, ref_heap, "{label} L=1 canopy heap mismatch");
            let receipts = audited.take_receipts();
            assert_eq!(receipts.len(), 1);
            assert_eq!(registry.verify_keyed_receipt(&receipts[0], &key), Ok(()));
        }
    }

    // 2. Quintic (`L = 5`) HemTurbo, HemGl24, ZkExtension (turbo + cshake), IvcExtension.
    for &(coeff_len, n, arity) in &[(1, 1, 1), (13, 64, 8), (256, 2048, 32)] {
        let coeffs = sample_ext(&mut rng, coeff_len);
        for kind in 0..5u8 {
            let make_profile = || match kind {
                0 => CanopyProfile::HemTurbo(&midstate),
                1 => CanopyProfile::HemGl24,
                2 => CanopyProfile::ZkExtension {
                    midstate: &midstate,
                    turbo: true,
                },
                3 => CanopyProfile::ZkExtension {
                    midstate: &midstate,
                    turbo: false,
                },
                _ => CanopyProfile::IvcExtension,
            };
            let stage = 1u8;
            let plain = backend.fp5_session().unwrap();
            let ref_code = plain.coset_lde(&coeffs, n, shift).unwrap();
            let ref_heap = plain
                .canopy(make_profile(), stage, arity, &ref_code)
                .unwrap();

            let mut audited = backend.fp5_session().unwrap().with_receipts(&key, anchor);
            let before_fused = backend.gpu_submission_count();
            let (fused_code, fused_heap) = audited
                .coset_lde_and_canopy(&coeffs, n, shift, make_profile(), stage, arity)
                .unwrap();
            assert_eq!(backend.gpu_submission_count(), before_fused + 1);
            assert_eq!(fused_code, ref_code, "L=5 profile {kind} codeword mismatch");
            assert_eq!(fused_heap, ref_heap, "L=5 profile {kind} heap mismatch");
            let receipts = audited.take_receipts();
            assert_eq!(receipts.len(), 1);
            assert_eq!(registry.verify_keyed_receipt(&receipts[0], &key), Ok(()));
        }
    }

    // 3. Fused Stage-0 (`z_code` + `r_code` + `ZkStage0` canopy) in ONE submission.
    let salt_seed = [0x1111, 0x2222, 0x3333, 0x4444];
    let nonce = [0xAAAA, 0xBBBB, 0xCCCC, 0xDDDD];
    for &(z_len, r_len, n, arity) in &[(1, 1, 1, 1), (32, 6, 64, 8), (512, 34, 4096, 64)] {
        let z_coeffs = sample_base(&mut rng, z_len);
        let r_coeffs = sample_ext(&mut rng, r_len);
        let r_shift = gl_pow_pub(shift, arity as u64);
        let fibers = n / arity;
        for turbo in [true, false] {
            let plain = backend.fp5_session().unwrap();
            let before_unfused = backend.gpu_submission_count();
            let ref_z = plain.coset_lde(&z_coeffs, n, shift).unwrap();
            let ref_r = plain.coset_lde(&r_coeffs, fibers, r_shift).unwrap();
            let ref_heap = plain
                .canopy(
                    CanopyProfile::ZkStage0 {
                        midstate: &midstate,
                        turbo,
                        salt_seed,
                        nonce,
                        mask_code: &ref_r,
                    },
                    0,
                    arity,
                    &ref_z,
                )
                .unwrap();
            assert_eq!(backend.gpu_submission_count(), before_unfused + 3);

            let mut audited = backend.fp5_session().unwrap().with_receipts(&key, anchor);
            let before_fused = backend.gpu_submission_count();
            let (fused_z, fused_r, fused_heap) = audited
                .coset_lde_stage0_and_canopy(
                    &z_coeffs, n, shift, &r_coeffs, r_shift, arity, &midstate, turbo, salt_seed,
                    nonce,
                )
                .unwrap();
            assert_eq!(
                backend.gpu_submission_count(),
                before_fused + 1,
                "Stage-0 fused pipeline must execute in 1 submission"
            );
            assert_eq!(fused_z, ref_z, "Stage-0 turbo={turbo} z_code mismatch");
            assert_eq!(fused_r, ref_r, "Stage-0 turbo={turbo} r_code mismatch");
            assert_eq!(fused_heap, ref_heap, "Stage-0 turbo={turbo} heap mismatch");
            let receipts = audited.take_receipts();
            assert_eq!(receipts.len(), 1);
            assert_eq!(registry.verify_keyed_receipt(&receipts[0], &key), Ok(()));
        }
    }

    // 4. Negative shape rejections must fail closed without dispatching to GPU.
    let session = backend.fp5_session().unwrap();
    let before_neg = backend.gpu_submission_count();
    assert_eq!(
        session.coset_lde_and_canopy(&[[1u64; 1]; 4], 3, 7, CanopyProfile::HemGl24, 0, 1),
        Err(VulkanError::Accel(AccelError::LengthOverflow))
    );
    assert_eq!(
        session.coset_lde_and_canopy(&[[1u64; 1]; 5], 4, 7, CanopyProfile::HemGl24, 0, 2),
        Err(VulkanError::Accel(AccelError::LengthOverflow))
    );
    assert_eq!(
        session.coset_lde_and_canopy(
            &[[1u64; 1]; 2],
            4,
            GOLDILOCKS_PRIME,
            CanopyProfile::HemGl24,
            0,
            2,
        ),
        Err(VulkanError::Accel(AccelError::LengthOverflow))
    );
    assert_eq!(
        session.coset_lde_and_canopy(&[[1u64; 1]; 2], 4, 7, CanopyProfile::HemGl24, 0, 128),
        Err(VulkanError::Accel(AccelError::LengthOverflow))
    );
    assert_eq!(
        session.coset_lde_stage0_and_canopy(
            &[[1u64; 1]; 4],
            8,
            7,
            &[[1u64; 5]; 3], // > fibers (8 / 4 = 2)
            49,
            4,
            &midstate,
            true,
            salt_seed,
            nonce,
        ),
        Err(VulkanError::Accel(AccelError::LengthOverflow))
    );
    assert_eq!(
        session.coset_lde_stage0_and_canopy(
            &[[1u64; 1]; 4],
            8,
            7,
            &[[1u64; 5]; 2],
            0, // zero r_shift
            4,
            &midstate,
            true,
            salt_seed,
            nonce,
        ),
        Err(VulkanError::Accel(AccelError::LengthOverflow))
    );
    assert_eq!(backend.gpu_submission_count(), before_neg);
    assert_eq!(backend.cpu_fallback_count(), 0);
}

#[test]
#[ignore = "requires an audited Vulkan GPU; microbenchmark comparing fused vs unfused LDE+Canopy"]
fn vram_resident_coset_lde_and_canopy_speedup_bench() {
    use std::time::Instant;

    fn median_ms(mut samples: Vec<f64>) -> f64 {
        samples.sort_by(f64::total_cmp);
        samples[samples.len() / 2]
    }

    const TRIALS: usize = 5;
    let backend = VulkanSpirvBackend::try_new_audited().expect("audited Vulkan GPU");
    let session = backend.fp5_session().unwrap();
    let mut rng = 0xDEAD_BEEF_1234_5678u64;
    let midstate = sample_midstate(&mut rng);
    let shift = 7u64;

    // Base L=1, n = 2^21 (16 MiB codeword, arity = 64 -> 32,768 fibers)
    let n1 = 1usize << 21;
    let c1 = sample_base(&mut rng, n1 / 4);
    // Warmup both VRAM buffers and GPU clocks
    let _ = session
        .coset_lde_and_canopy(&c1, n1, shift, CanopyProfile::HemTurbo(&midstate), 0, 64)
        .unwrap();

    for (label, is_gl) in [("L=1 n=2^21 HemTurbo", false), ("L=1 n=2^21 HemGl24", true)] {
        let prof = || {
            if is_gl {
                CanopyProfile::HemGl24
            } else {
                CanopyProfile::HemTurbo(&midstate)
            }
        };
        let mut unfused = Vec::with_capacity(TRIALS);
        let mut fused = Vec::with_capacity(TRIALS);
        for _ in 0..TRIALS {
            let t0 = Instant::now();
            let code = session.coset_lde(&c1, n1, shift).unwrap();
            let heap = session.canopy(prof(), 0, 64, &code).unwrap();
            unfused.push(t0.elapsed().as_secs_f64() * 1e3);

            let t0 = Instant::now();
            let (f_code, f_heap) = session
                .coset_lde_and_canopy(&c1, n1, shift, prof(), 0, 64)
                .unwrap();
            fused.push(t0.elapsed().as_secs_f64() * 1e3);
            assert_eq!(f_code, code);
            assert_eq!(f_heap, heap);
        }
        let u_ms = median_ms(unfused);
        let f_ms = median_ms(fused);
        println!(
            "{label}: unfused={u_ms:.2} ms (2 submits), fused_vram={f_ms:.2} ms (1 submit), speedup={:.2}x",
            u_ms / f_ms
        );
    }

    // Extension L=5, n = 2^19 (20 MiB codeword, arity = 32 -> 16,384 fibers)
    let n5 = 1usize << 19;
    let c5 = sample_ext(&mut rng, n5 / 8);
    let prof5 = || CanopyProfile::ZkExtension {
        midstate: &midstate,
        turbo: true,
    };
    let _ = session
        .coset_lde_and_canopy(&c5, n5, shift, prof5(), 1, 32)
        .unwrap();
    let mut unfused5 = Vec::with_capacity(TRIALS);
    let mut fused5 = Vec::with_capacity(TRIALS);
    for _ in 0..TRIALS {
        let t0 = Instant::now();
        let code5 = session.coset_lde(&c5, n5, shift).unwrap();
        let heap5 = session.canopy(prof5(), 1, 32, &code5).unwrap();
        unfused5.push(t0.elapsed().as_secs_f64() * 1e3);

        let t0 = Instant::now();
        let (f_code5, f_heap5) = session
            .coset_lde_and_canopy(&c5, n5, shift, prof5(), 1, 32)
            .unwrap();
        fused5.push(t0.elapsed().as_secs_f64() * 1e3);
        assert_eq!(f_code5, code5);
        assert_eq!(f_heap5, heap5);
    }
    let u5_ms = median_ms(unfused5);
    let f5_ms = median_ms(fused5);
    println!(
        "L=5 n=2^19 ZkExtension: unfused={u5_ms:.2} ms (2 submits), fused_vram={f5_ms:.2} ms (1 submit), speedup={:.2}x",
        u5_ms / f5_ms
    );

    // Stage-0 ZkStage0 fused (z_code n=2^20 + r_code fibers=2^14 + canopy)
    let n0 = 1usize << 20;
    let arity0 = 64usize;
    let fibers0 = n0 / arity0;
    let cz = sample_base(&mut rng, n0 / 4);
    let cr = sample_ext(&mut rng, fibers0 / 4);
    let r_shift = gl_pow_pub(shift, arity0 as u64);
    let salt_seed = [1, 2, 3, 4];
    let nonce = [5, 6, 7, 8];
    let _ = session
        .coset_lde_stage0_and_canopy(
            &cz, n0, shift, &cr, r_shift, arity0, &midstate, true, salt_seed, nonce,
        )
        .unwrap();
    let mut unfused0 = Vec::with_capacity(TRIALS);
    let mut fused0 = Vec::with_capacity(TRIALS);
    for _ in 0..TRIALS {
        let t0 = Instant::now();
        let uz = session.coset_lde(&cz, n0, shift).unwrap();
        let ur = session.coset_lde(&cr, fibers0, r_shift).unwrap();
        let uh = session
            .canopy(
                CanopyProfile::ZkStage0 {
                    midstate: &midstate,
                    turbo: true,
                    salt_seed,
                    nonce,
                    mask_code: &ur,
                },
                0,
                arity0,
                &uz,
            )
            .unwrap();
        unfused0.push(t0.elapsed().as_secs_f64() * 1e3);

        let t0 = Instant::now();
        let (fz, fr, fh) = session
            .coset_lde_stage0_and_canopy(
                &cz, n0, shift, &cr, r_shift, arity0, &midstate, true, salt_seed, nonce,
            )
            .unwrap();
        fused0.push(t0.elapsed().as_secs_f64() * 1e3);
        assert_eq!(fz, uz);
        assert_eq!(fr, ur);
        assert_eq!(fh, uh);
    }
    let u0_ms = median_ms(unfused0);
    let f0_ms = median_ms(fused0);
    println!(
        "ZkStage0 n=2^20: unfused={u0_ms:.2} ms (3 submits), fused_vram={f0_ms:.2} ms (1 submit), speedup={:.2}x",
        u0_ms / f0_ms
    );
}
