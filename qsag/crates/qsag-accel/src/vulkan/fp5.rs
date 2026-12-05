//! Explicit GPU jobs over packed, canonical Goldilocks limbs.
use super::*;
use crate::goldilocks::{
    GOLDILOCKS_ROOT_2_32, gl_inv_or_zero, gl_mul, gl_pow_pub, gl_reduce_u64, gl_sq,
};
use crate::poseidon2::POSEIDON2_GL24_RC;
use alloc::{vec, vec::Vec};

pub(crate) enum ComputePass {
    Dispatch {
        constants: Vec<u32>,
        groups: u32,
        base_word: usize,
        base_scale: u32,
    },
    CanonicalNtt {
        size: u32,
        inverse: bool,
    },
}

#[cfg_attr(
    not(all(
        any(target_os = "linux", target_os = "macos"),
        target_pointer_width = "64"
    )),
    allow(dead_code)
)]
pub(crate) enum FusedOp {
    Upload {
        staging_off: u64,
        dst_buf: usize,
        dst_off: u64,
        len_bytes: u64,
    },
    VramCopy {
        src_buf: usize,
        src_off: u64,
        dst_buf: usize,
        dst_off: u64,
        len_bytes: u64,
    },
    VramZero {
        dst_buf: usize,
        dst_off: u64,
        len_bytes: u64,
    },
    Dispatch {
        slot: KernelSlot,
        constants: Vec<u32>,
        groups: u32,
        base_word: usize,
        base_scale: u32,
    },
    CanonicalNtt {
        size: u32,
        inverse: bool,
    },
}

/// Customization midstate and framing for one binary Canopy.
pub enum CanopyProfile<'a> {
    HemTurbo(&'a [u64; 25]),
    HemGl24,
    IvcStage0 {
        nonce: [u64; 4],
        salts: &'a [[u64; 4]],
        mask_code: &'a [[u64; 5]],
    },
    IvcExtension,
    ZkStage0 {
        midstate: &'a [u64; 25],
        turbo: bool,
        salt_seed: [u64; 4],
        nonce: [u64; 4],
        mask_code: &'a [[u64; 5]],
    },
    ZkExtension {
        midstate: &'a [u64; 25],
        turbo: bool,
    },
}

struct ReceiptLog<'a> {
    key: &'a BackendAttestationKey,
    anchor: [u8; 32],
    entries: std::sync::Mutex<Vec<ExecutionReceipt>>,
}

/// `(codeword, canopy_heap)` returned by [`PublicVulkanFp5Session::coset_lde_and_canopy`].
pub type CodewordCanopy<const L: usize> = (Vec<[u64; L]>, Vec<[u64; 7]>);

/// `(z_code, r_code, canopy_heap)` returned by [`VulkanFp5Session::coset_lde_stage0_and_canopy`].
pub type Stage0CodewordCanopy = (Vec<[u64; 1]>, Vec<[u64; 5]>, Vec<[u64; 7]>);

/// Compute operations for public inputs using persistent device-local allocations.
pub struct PublicVulkanFp5Session<'a> {
    log: Option<ReceiptLog<'a>>,
    backend: &'a VulkanSpirvBackend,
}

/// An audited session can also process private witnesses and authenticate completed jobs.
/// Only the audited constructor can promote public compute operations to this type.
pub struct VulkanFp5Session<'a>(PublicVulkanFp5Session<'a>);

impl<'a> core::ops::Deref for VulkanFp5Session<'a> {
    type Target = PublicVulkanFp5Session<'a>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl VulkanSpirvBackend {
    /// Begin a session for coefficients, codewords and transcripts that are already public.
    pub fn public_fp5_session(&self) -> PublicVulkanFp5Session<'_> {
        PublicVulkanFp5Session {
            backend: self,
            log: None,
        }
    }

    /// Begin a quintic session after checking the loaded pipelines’ hardware telemetry.
    pub fn fp5_session(&self) -> Result<VulkanFp5Session<'_>, VulkanError> {
        self.device_info().secret_slot_audit()?;
        Ok(VulkanFp5Session(self.public_fp5_session()))
    }
}

fn count(n: usize) -> Result<u32, VulkanError> {
    u32::try_from(n).map_err(|_| AccelError::LengthOverflow.into())
}

impl<'a> VulkanFp5Session<'a> {
    /// Authenticate each successful job with this key and transcript anchor.
    pub fn with_receipts(mut self, key: &'a BackendAttestationKey, anchor: [u8; 32]) -> Self {
        self.0.log = Some(ReceiptLog {
            key,
            anchor,
            entries: Default::default(),
        });
        self
    }

    /// Drain the job receipts accumulated since the previous call.
    pub fn take_receipts(&mut self) -> Vec<ExecutionReceipt> {
        self.0.log.as_mut().map_or_else(Vec::new, |log| {
            core::mem::take(log.entries.get_mut().unwrap_or_else(|p| p.into_inner()))
        })
    }
}

impl PublicVulkanFp5Session<'_> {
    #[cfg(all(
        any(target_os = "linux", target_os = "macos"),
        target_pointer_width = "64"
    ))]
    fn record(
        &self,
        slot: KernelSlot,
        inputs: [&[u64]; 3],
        output: usize,
        out: &[u64],
        passes: &[ComputePass],
    ) -> Result<(), VulkanError> {
        let Some(log) = &self.log else { return Ok(()) };
        let mut hash = crate::sha2::Sha256Hasher::new();
        hash.update(b"QSAG.FP5.VULKAN.JOB.V1");
        hash.update(&[slot as u8, output as u8]);
        hash.update(&(passes.len() as u64).to_le_bytes());
        for pass in passes {
            match pass {
                ComputePass::Dispatch {
                    constants,
                    groups,
                    base_word,
                    base_scale,
                } => {
                    hash.update(&[0, *base_word as u8, constants.len() as u8]);
                    hash.update(&groups.to_le_bytes());
                    hash.update(&base_scale.to_le_bytes());
                    for w in constants {
                        hash.update(&w.to_le_bytes());
                    }
                }
                ComputePass::CanonicalNtt { size, inverse } => {
                    let pin = self.backend.kernel_pin(KernelSlot::GoldilocksNtt);
                    if pin != VulkanSpirvBackend::canonical_pin(KernelSlot::GoldilocksNtt) {
                        return Err(AccelError::BackendFailure.into());
                    }
                    hash.update(&[1, u8::from(*inverse)]);
                    hash.update(&pin.sha256_digest);
                    hash.update(&size.to_le_bytes());
                }
            }
        }
        for words in inputs {
            hash.update(&(words.len() as u64).to_le_bytes());
            for w in words {
                hash.update(&w.to_le_bytes());
            }
        }
        let elements = out.len();
        let descriptor = match slot {
            KernelSlot::Fp5CosetLde => BatchJobDescriptor::Fp5CosetLde { elements },
            KernelSlot::Fp5SumcheckReduce => BatchJobDescriptor::Fp5SumcheckReduce { elements },
            KernelSlot::Fp5WhirFold => BatchJobDescriptor::Fp5WhirFold { elements },
            KernelSlot::Poseidon2Gl24Merkle => BatchJobDescriptor::Poseidon2Gl24Merkle { elements },
            KernelSlot::TurboShake400Canopy => BatchJobDescriptor::TurboShake400Canopy { elements },
            _ => unreachable!(),
        };
        let mut digest = crate::sha2::Sha256Hasher::new();
        digest.update(b"QSAG.FP5.VULKAN.RESULT.V1");
        digest.update(&(elements as u64).to_le_bytes());
        for w in out {
            digest.update(&w.to_le_bytes());
        }
        let receipt = ExecutionReceipt::compute_audited(
            log.key,
            &self.backend.kernel_pin(slot),
            descriptor,
            log.anchor,
            hash.finalize(),
            digest.finalize(),
            self.backend.hardware_audit_digest(),
        )?;
        log.entries
            .lock()
            .map_err(|_| VulkanError::WorkspacePoisoned)?
            .push(receipt);
        Ok(())
    }

    #[cfg(all(
        any(target_os = "linux", target_os = "macos"),
        target_pointer_width = "64"
    ))]
    fn record_fused(
        &self,
        primary: KernelSlot,
        vram_needs_bytes: [u64; 3],
        uploads: &[&[u64]],
        ops: &[FusedOp],
        downloads: &[(usize, u64, &mut [u64])],
    ) -> Result<(), VulkanError> {
        let Some(log) = &self.log else { return Ok(()) };
        let mut hash = crate::sha2::Sha256Hasher::new();
        hash.update(b"QSAG.FP5.VULKAN.FUSED_JOB.V1");
        hash.update(&[primary as u8]);
        for n in vram_needs_bytes {
            hash.update(&n.to_le_bytes());
        }
        hash.update(&(ops.len() as u64).to_le_bytes());
        for op in ops {
            match op {
                FusedOp::Upload {
                    staging_off,
                    dst_buf,
                    dst_off,
                    len_bytes,
                } => {
                    hash.update(&[0, *dst_buf as u8]);
                    hash.update(&staging_off.to_le_bytes());
                    hash.update(&dst_off.to_le_bytes());
                    hash.update(&len_bytes.to_le_bytes());
                }
                FusedOp::VramCopy {
                    src_buf,
                    src_off,
                    dst_buf,
                    dst_off,
                    len_bytes,
                } => {
                    hash.update(&[1, *src_buf as u8, *dst_buf as u8]);
                    hash.update(&src_off.to_le_bytes());
                    hash.update(&dst_off.to_le_bytes());
                    hash.update(&len_bytes.to_le_bytes());
                }
                FusedOp::VramZero {
                    dst_buf,
                    dst_off,
                    len_bytes,
                } => {
                    hash.update(&[2, *dst_buf as u8]);
                    hash.update(&dst_off.to_le_bytes());
                    hash.update(&len_bytes.to_le_bytes());
                }
                FusedOp::Dispatch {
                    slot,
                    constants,
                    groups,
                    base_word,
                    base_scale,
                } => {
                    let pin = self.backend.kernel_pin(*slot);
                    if *slot != primary && pin != VulkanSpirvBackend::canonical_pin(*slot) {
                        return Err(AccelError::BackendFailure.into());
                    }
                    hash.update(&[3, *slot as u8, *base_word as u8, constants.len() as u8]);
                    hash.update(&pin.sha256_digest);
                    hash.update(&groups.to_le_bytes());
                    hash.update(&base_scale.to_le_bytes());
                    for w in constants {
                        hash.update(&w.to_le_bytes());
                    }
                }
                FusedOp::CanonicalNtt { size, inverse } => {
                    let pin = self.backend.kernel_pin(KernelSlot::GoldilocksNtt);
                    if pin != VulkanSpirvBackend::canonical_pin(KernelSlot::GoldilocksNtt) {
                        return Err(AccelError::BackendFailure.into());
                    }
                    hash.update(&[4, u8::from(*inverse)]);
                    hash.update(&pin.sha256_digest);
                    hash.update(&size.to_le_bytes());
                }
            }
        }
        hash.update(&(uploads.len() as u64).to_le_bytes());
        for words in uploads {
            hash.update(&(words.len() as u64).to_le_bytes());
            for w in *words {
                hash.update(&w.to_le_bytes());
            }
        }
        hash.update(&(downloads.len() as u64).to_le_bytes());
        let mut elements = 0usize;
        for (buf, off, words) in downloads {
            hash.update(&[*buf as u8]);
            hash.update(&off.to_le_bytes());
            hash.update(&(words.len() as u64).to_le_bytes());
            elements = elements
                .checked_add(words.len())
                .ok_or(AccelError::LengthOverflow)?;
        }
        let descriptor = match primary {
            KernelSlot::Fp5CosetLde => BatchJobDescriptor::Fp5CosetLde { elements },
            KernelSlot::Fp5SumcheckReduce => BatchJobDescriptor::Fp5SumcheckReduce { elements },
            KernelSlot::Fp5WhirFold => BatchJobDescriptor::Fp5WhirFold { elements },
            KernelSlot::Poseidon2Gl24Merkle => BatchJobDescriptor::Poseidon2Gl24Merkle { elements },
            KernelSlot::TurboShake400Canopy => BatchJobDescriptor::TurboShake400Canopy { elements },
            _ => unreachable!(),
        };
        let mut digest = crate::sha2::Sha256Hasher::new();
        digest.update(b"QSAG.FP5.VULKAN.FUSED_RESULT.V1");
        digest.update(&(downloads.len() as u64).to_le_bytes());
        for (_, _, words) in downloads {
            digest.update(&(words.len() as u64).to_le_bytes());
            for w in words.iter() {
                digest.update(&w.to_le_bytes());
            }
        }
        let receipt = ExecutionReceipt::compute_audited(
            log.key,
            &self.backend.kernel_pin(primary),
            descriptor,
            log.anchor,
            hash.finalize(),
            digest.finalize(),
            self.backend.hardware_audit_digest(),
        )?;
        log.entries
            .lock()
            .map_err(|_| VulkanError::WorkspacePoisoned)?
            .push(receipt);
        Ok(())
    }

    fn fused_job(
        &self,
        primary: KernelSlot,
        vram_needs_bytes: [u64; 3],
        uploads: &[&[u64]],
        ops: &[FusedOp],
        downloads: &mut [(usize, u64, &mut [u64])],
    ) -> Result<(), VulkanError> {
        #[cfg(all(
            any(target_os = "linux", target_os = "macos"),
            target_pointer_width = "64"
        ))]
        {
            super::public_slot_gate(
                self.backend.secret_slots_audited,
                self.backend.portability_public_enabled,
                primary,
            )?;
            self.backend
                .engine
                .lock()
                .map_err(|_| VulkanError::WorkspacePoisoned)?
                .exec_fp5_fused(vram_needs_bytes, uploads, ops, downloads)?;
            self.backend.gpu_submissions.fetch_add(1, Ordering::Relaxed);
            self.record_fused(primary, vram_needs_bytes, uploads, ops, downloads)
                .inspect_err(|_| {
                    for (_, _, out) in downloads.iter_mut() {
                        qsag_asm::volatile_fill(out, 0);
                    }
                })
        }
        #[cfg(not(all(
            any(target_os = "linux", target_os = "macos"),
            target_pointer_width = "64"
        )))]
        {
            let _ = (primary, vram_needs_bytes, uploads, ops, downloads);
            Err(VulkanError::UnsupportedPlatform)
        }
    }

    fn job(
        &self,
        slot: KernelSlot,
        inputs: [&[u64]; 3],
        output: usize,
        out: &mut [u64],
        passes: &[ComputePass],
    ) -> Result<(), VulkanError> {
        #[cfg(all(
            any(target_os = "linux", target_os = "macos"),
            target_pointer_width = "64"
        ))]
        {
            super::public_slot_gate(
                self.backend.secret_slots_audited,
                self.backend.portability_public_enabled,
                slot,
            )?;
            self.backend
                .engine
                .lock()
                .map_err(|_| VulkanError::WorkspacePoisoned)?
                .exec_fp5(slot, inputs, output, out, passes)?;
            self.backend.gpu_submissions.fetch_add(1, Ordering::Relaxed);
            self.record(slot, inputs, output, out, passes)
                .inspect_err(|_| qsag_asm::volatile_fill(out, 0))
        }
        #[cfg(not(all(
            any(target_os = "linux", target_os = "macos"),
            target_pointer_width = "64"
        )))]
        {
            let _ = (slot, inputs, output, out, passes);
            Err(VulkanError::UnsupportedPlatform)
        }
    }

    /// Bound allocations and all u32 shader word indices before dispatch.
    fn extent(&self, n: usize, words: usize) -> Result<(), VulkanError> {
        let bytes = n
            .checked_mul(words)
            .and_then(|v| v.checked_mul(8))
            .ok_or(AccelError::LengthOverflow)? as u64;
        let limit = self.backend.device_info().max_storage_buffer_range as u64;
        if bytes > limit {
            return Err(VulkanError::BufferExceedsMaxStorageRange {
                requested: bytes,
                limit,
            });
        }
        Ok(())
    }

    /// Evaluate one- or five-limb coefficients on shift times the canonical NTT subgroup.
    pub fn coset_lde<const L: usize>(
        &self,
        coeffs: &[[u64; L]],
        n: usize,
        shift: u64,
    ) -> Result<Vec<[u64; L]>, VulkanError> {
        self.transform(coeffs, n, shift, false)
    }

    /// Forward or normalized inverse radix-2 NTT on one or five limbs.
    pub fn ntt<const L: usize>(
        &self,
        values: &[[u64; L]],
        inverse: bool,
    ) -> Result<Vec<[u64; L]>, VulkanError> {
        self.transform(values, values.len(), 1, inverse)
    }

    fn transform<const L: usize>(
        &self,
        coeffs: &[[u64; L]],
        n: usize,
        shift: u64,
        inverse: bool,
    ) -> Result<Vec<[u64; L]>, VulkanError> {
        if !matches!(L, 1 | 5)
            || !n.is_power_of_two()
            || coeffs.len() > n
            || gl_reduce_u64(shift) == 0
        {
            return Err(AccelError::LengthOverflow.into());
        }
        self.extent(n, L)?;
        let n32 = count(n)?;
        let mut passes = Vec::with_capacity(3 * L);
        let dispatch = |limb: usize, mode: u32| ComputePass::Dispatch {
            constants: vec![
                shift as u32,
                (shift >> 32) as u32,
                n32,
                coeffs.len() as u32,
                n.trailing_zeros(),
                0,
                limb as u32,
                mode,
                0,
                0,
            ],
            groups: n32.div_ceil(256),
            base_word: 8,
            base_scale: 1,
        };
        for limb in 0..L {
            passes.push(dispatch(limb, if L == 1 { 2 } else { 3 }));
            if n32 > 1 {
                passes.push(ComputePass::CanonicalNtt { size: n32, inverse });
            }
            if L == 5 {
                passes.push(dispatch(limb, 4));
            }
        }
        let mut out = vec![[0; L]; n];
        self.job(
            KernelSlot::Fp5CosetLde,
            [&[], &[], coeffs.as_flattened()],
            usize::from(L == 5),
            out.as_flattened_mut(),
            &passes,
        )?;
        Ok(out)
    }
}

impl VulkanFp5Session<'_> {
    /// Evaluate the quadratic product sumcheck round at 0, 1, and 2.
    pub fn sumcheck_round<const L: usize>(
        &self,
        z: &[[u64; L]],
        m: &[[u64; 5]],
    ) -> Result<[[u64; 5]; 3], VulkanError> {
        if !matches!(L, 1 | 5) || z.len() != m.len() || z.is_empty() || !z.len().is_multiple_of(2) {
            return Err(AccelError::LengthOverflow.into());
        }
        self.0.extent(z.len(), 5)?;
        let n = count(z.len() / 2)?;
        let groups = n.div_ceil(256);
        let pass = ComputePass::Dispatch {
            constants: vec![0, n, 0, 0, 3, 0, 0, (L == 1) as u32, 0, 6],
            groups,
            base_word: 8,
            base_scale: 1,
        };
        let final_pass = ComputePass::Dispatch {
            constants: vec![0, groups, 0, 0, 3, 0, 0, 0, 0, 7],
            groups: 1,
            base_word: 8,
            base_scale: 1,
        };
        let mut result = [[0; 5]; 3];
        self.0.job(
            KernelSlot::Fp5SumcheckReduce,
            [z.as_flattened(), m.as_flattened(), &[]],
            2,
            result.as_flattened_mut(),
            &[pass, final_pass],
        )?;
        Ok(result)
    }

    /// Fold a complete coset codeword, pairing opposite evaluations at each challenge.
    pub fn fold_fibers(
        &self,
        code: &[[u64; 5]],
        shift: u64,
        challenges: &[[[u64; 5]; 3]],
    ) -> Result<Vec<[u64; 5]>, VulkanError> {
        let n = code
            .len()
            .checked_shr(count(challenges.len())?)
            .ok_or(AccelError::LengthOverflow)?;
        crate::fp5_batch::whir_shape(code.len(), shift, challenges.len(), n)?;
        self.0.extent(code.len(), 5)?;
        let mut out = vec![[0; 5]; n];
        self.whir_stage_fold_fp5(Fp5Table::Extension(code), shift, challenges, &mut out)?;
        Ok(out)
    }
}

impl PublicVulkanFp5Session<'_> {
    /// Build the full heap (top at index 1) in one submission. A 400-bit digest
    /// occupies seven little-endian words with zero padding in the last word.
    pub fn canopy<const L: usize>(
        &self,
        profile: CanopyProfile<'_>,
        stage: u8,
        arity: usize,
        code: &[[u64; L]],
    ) -> Result<Vec<[u64; 7]>, VulkanError> {
        let (n, slot, mut meta, passes) =
            self.canopy_setup::<L>(profile, stage, arity, code.len())?;
        let mut nodes = vec![[0; 7]; 2 * n];
        let result = self.job(
            slot,
            [code.as_flattened(), &[], &meta],
            1,
            nodes.as_flattened_mut(),
            &passes,
        );
        qsag_asm::volatile_fill(&mut meta, 0);
        result?;
        Ok(nodes)
    }

    /// Evaluate one- or five-limb coefficients on `shift` times the canonical NTT subgroup and
    /// build the full binary Canopy heap in a single VRAM-resident submission (zero PCIe
    /// codeword round-trip between `coset_lde` and `canopy`). Returns `(codeword, heap)`.
    pub fn coset_lde_and_canopy<const L: usize>(
        &self,
        coeffs: &[[u64; L]],
        n: usize,
        shift: u64,
        profile: CanopyProfile<'_>,
        stage: u8,
        arity: usize,
    ) -> Result<CodewordCanopy<L>, VulkanError> {
        if !matches!(L, 1 | 5)
            || !n.is_power_of_two()
            || coeffs.len() > n
            || gl_reduce_u64(shift) == 0
        {
            return Err(AccelError::LengthOverflow.into());
        }
        let (fibers, slot, mut meta, canopy_passes) =
            self.canopy_setup::<L>(profile, stage, arity, n)?;
        let prep = (|| -> Result<_, VulkanError> {
            let coeffs_words = coeffs
                .len()
                .checked_mul(L)
                .ok_or(AccelError::LengthOverflow)?;
            let code_words = n.checked_mul(L).ok_or(AccelError::LengthOverflow)?;
            let heap_words = fibers.checked_mul(14).ok_or(AccelError::LengthOverflow)?;
            let need_a_words = code_words.max(1);
            let need_b_words = (if L == 5 { code_words } else { 0 }).max(heap_words).max(1);
            let need_c_words = coeffs_words.max(meta.len()).max(1);
            self.extent(need_a_words, 1)?;
            self.extent(need_b_words, 1)?;
            self.extent(need_c_words, 1)?;

            let coeffs_bytes = (coeffs_words as u64)
                .checked_mul(8)
                .ok_or(AccelError::LengthOverflow)?;
            let meta_bytes = (meta.len() as u64)
                .checked_mul(8)
                .ok_or(AccelError::LengthOverflow)?;
            let code_bytes = (code_words as u64)
                .checked_mul(8)
                .ok_or(AccelError::LengthOverflow)?;
            Ok((
                need_a_words,
                need_b_words,
                need_c_words,
                coeffs_bytes,
                meta_bytes,
                code_bytes,
            ))
        })();
        let (
            need_a_words,
            need_b_words,
            need_c_words,
            coeffs_bytes,
            meta_bytes,
            code_bytes,
        ) = match prep {
            Ok(v) => v,
            Err(e) => {
                qsag_asm::volatile_fill(&mut meta, 0);
                return Err(e);
            }
        };

        let mut ops = Vec::with_capacity(3 * L + canopy_passes.len() + 4);
        if coeffs_bytes != 0 {
            ops.push(FusedOp::Upload {
                staging_off: 0,
                dst_buf: 2,
                dst_off: 0,
                len_bytes: coeffs_bytes,
            });
        }
        push_lde_fused_ops::<L>(coeffs.len(), n, shift, false, &mut ops)?;
        if L == 5 {
            // `Fp5CosetLde` scatters the five limbs into `buf_b`; move directly into `buf_a` in VRAM.
            ops.push(FusedOp::VramCopy {
                src_buf: 1,
                src_off: 0,
                dst_buf: 0,
                dst_off: 0,
                len_bytes: code_bytes,
            });
        }
        if meta_bytes != 0 {
            ops.push(FusedOp::Upload {
                staging_off: coeffs_bytes,
                dst_buf: 2,
                dst_off: 0,
                len_bytes: meta_bytes,
            });
        }
        ops.push(FusedOp::VramZero {
            dst_buf: 1,
            dst_off: 0,
            len_bytes: 56,
        });
        for pass in canopy_passes {
            if let ComputePass::Dispatch {
                constants,
                groups,
                base_word,
                base_scale,
            } = pass
            {
                ops.push(FusedOp::Dispatch {
                    slot,
                    constants,
                    groups,
                    base_word,
                    base_scale,
                });
            }
        }

        let mut nodes = vec![[0u64; 7]; 2 * fibers];
        let mut code = vec![[0u64; L]; n];
        let vram_needs = [
            (need_a_words as u64) * 8,
            (need_b_words as u64) * 8,
            (need_c_words as u64) * 8,
        ];
        let result = self.fused_job(
            slot,
            vram_needs,
            &[coeffs.as_flattened(), &meta],
            &ops,
            &mut [
                (1, 0, nodes.as_flattened_mut()),
                (0, 0, code.as_flattened_mut()),
            ],
        );
        qsag_asm::volatile_fill(&mut meta, 0);
        result?;
        Ok((code, nodes))
    }
}

impl VulkanFp5Session<'_> {
    /// Evaluate Stage-0 base coefficients (`z_code`, length `n`) and folded quintic mask
    /// coefficients (`r_code`, length `n / arity`) and build the zk-Hem v2 Stage-0 Canopy heap
    /// in a single VRAM-resident submission (zero PCIe round-trip for either codeword).
    /// Returns `(z_code, r_code, heap)`.
    #[allow(clippy::too_many_arguments)]
    pub fn coset_lde_stage0_and_canopy(
        &self,
        z_coeffs: &[[u64; 1]],
        n: usize,
        z_shift: u64,
        r_coeffs: &[[u64; 5]],
        r_shift: u64,
        arity: usize,
        midstate: &[u64; 25],
        turbo: bool,
        salt_seed: [u64; 4],
        nonce: [u64; 4],
    ) -> Result<Stage0CodewordCanopy, VulkanError> {
        if !n.is_power_of_two()
            || !arity.is_power_of_two()
            || arity > 64
            || arity > n
            || z_coeffs.len() > n
            || gl_reduce_u64(z_shift) == 0
            || gl_reduce_u64(r_shift) == 0
        {
            return Err(AccelError::LengthOverflow.into());
        }
        let fibers = n / arity;
        if r_coeffs.len() > fibers {
            return Err(AccelError::LengthOverflow.into());
        }
        let r_coeff_words = r_coeffs
            .len()
            .checked_mul(5)
            .ok_or(AccelError::LengthOverflow)?;
        let r_code_words = fibers.checked_mul(5).ok_or(AccelError::LengthOverflow)?;
        let meta_words = 33usize
            .checked_add(r_code_words)
            .ok_or(AccelError::LengthOverflow)?;
        let heap_words = fibers.checked_mul(14).ok_or(AccelError::LengthOverflow)?;
        let need_a_words = n.max(1);
        let need_b_words = heap_words.max(r_code_words).max(1);
        let need_c_words = r_coeff_words.max(z_coeffs.len()).max(meta_words).max(1);
        self.extent(need_a_words, 1)?;
        self.extent(need_b_words, 1)?;
        self.extent(need_c_words, 1)?;

        let canopy_passes = canopy_level_passes(false, false, turbo, 0, 2, 0, arity, fibers, true)?;
        let r_coeff_bytes = (r_coeff_words as u64) * 8;
        let z_coeff_bytes = (z_coeffs.len() as u64) * 8;
        let hdr_bytes = 33u64 * 8;
        let r_code_bytes = (r_code_words as u64) * 8;

        let mut ops = Vec::with_capacity(24 + canopy_passes.len());
        // 1. Compute `r_code` (`L = 5`, length `fibers`) into `buf_b[0..5*fibers]`.
        if r_coeff_bytes != 0 {
            ops.push(FusedOp::Upload {
                staging_off: 0,
                dst_buf: 2,
                dst_off: 0,
                len_bytes: r_coeff_bytes,
            });
        }
        push_lde_fused_ops::<5>(r_coeffs.len(), fibers, r_shift, false, &mut ops)?;
        // 2. Compute `z_code` (`L = 1`, length `n`) into `buf_a[0..n]` (`buf_b` is untouched).
        if z_coeff_bytes != 0 {
            ops.push(FusedOp::Upload {
                staging_off: r_coeff_bytes,
                dst_buf: 2,
                dst_off: 0,
                len_bytes: z_coeff_bytes,
            });
        }
        push_lde_fused_ops::<1>(z_coeffs.len(), n, z_shift, false, &mut ops)?;

        let mut hdr = [0u64; 33];
        hdr[..25].copy_from_slice(midstate);
        hdr[25..29].copy_from_slice(&salt_seed);
        hdr[29..33].copy_from_slice(&nonce);
        // 3. Assemble `buf_c = midstate[25] || salt_seed[4] || nonce[4] || r_code[5*fibers]` in VRAM.
        ops.push(FusedOp::Upload {
            staging_off: r_coeff_bytes + z_coeff_bytes,
            dst_buf: 2,
            dst_off: 0,
            len_bytes: hdr_bytes,
        });
        ops.push(FusedOp::VramCopy {
            src_buf: 1,
            src_off: 0,
            dst_buf: 2,
            dst_off: hdr_bytes,
            len_bytes: r_code_bytes,
        });
        // 4. Zero heap slot 0 in `buf_b` and build the Stage-0 Canopy tree in `buf_b`.
        ops.push(FusedOp::VramZero {
            dst_buf: 1,
            dst_off: 0,
            len_bytes: 56,
        });
        for pass in canopy_passes {
            if let ComputePass::Dispatch {
                constants,
                groups,
                base_word,
                base_scale,
            } = pass
            {
                ops.push(FusedOp::Dispatch {
                    slot: KernelSlot::TurboShake400Canopy,
                    constants,
                    groups,
                    base_word,
                    base_scale,
                });
            }
        }

        let mut nodes = vec![[0u64; 7]; 2 * fibers];
        let mut z_code = vec![[0u64; 1]; n];
        let mut r_code = vec![[0u64; 5]; fibers];
        let vram_needs = [
            (need_a_words as u64) * 8,
            (need_b_words as u64) * 8,
            (need_c_words as u64) * 8,
        ];
        let result = self.fused_job(
            KernelSlot::TurboShake400Canopy,
            vram_needs,
            &[r_coeffs.as_flattened(), z_coeffs.as_flattened(), &hdr],
            &ops,
            &mut [
                (1, 0, nodes.as_flattened_mut()),
                (0, 0, z_code.as_flattened_mut()),
                (2, hdr_bytes, r_code.as_flattened_mut()),
            ],
        );
        qsag_asm::volatile_fill(&mut hdr, 0);
        result?;
        Ok((z_code, r_code, nodes))
    }
}

impl PublicVulkanFp5Session<'_> {
    fn canopy_setup<const L: usize>(
        &self,
        profile: CanopyProfile<'_>,
        stage: u8,
        arity: usize,
        code_len: usize,
    ) -> Result<(usize, KernelSlot, Vec<u64>, Vec<ComputePass>), VulkanError> {
        if !matches!(L, 1 | 5)
            || !arity.is_power_of_two()
            || arity > 64
            || !code_len.is_power_of_two()
            || arity > code_len
        {
            return Err(AccelError::LengthOverflow.into());
        }
        if !matches!(profile, CanopyProfile::HemTurbo(_) | CanopyProfile::HemGl24) {
            self.backend.device_info().secret_slot_audit()?;
        }
        let n = code_len / arity;
        self.extent(n, 14)?;
        self.extent(code_len, L)?;
        let ivc = matches!(
            profile,
            CanopyProfile::IvcStage0 { .. } | CanopyProfile::IvcExtension
        );
        let gl = ivc || matches!(profile, CanopyProfile::HemGl24);
        let (slot, mut meta, mode, tag, turbo) = match profile {
            CanopyProfile::IvcStage0 {
                nonce,
                salts,
                mask_code,
            } if L == 1 && stage == 0 && salts.len() == n && mask_code.len() == n => {
                let mut meta = Vec::with_capacity(240 + 9 * n);
                meta.extend(POSEIDON2_GL24_RC);
                meta.extend(nonce);
                meta.extend_from_slice(salts.as_flattened());
                meta.extend_from_slice(mask_code.as_flattened());
                (KernelSlot::Poseidon2Gl24Merkle, meta, 2, 0, false)
            }
            CanopyProfile::IvcExtension if L == 5 && stage > 0 => (
                KernelSlot::Poseidon2Gl24Merkle,
                POSEIDON2_GL24_RC.to_vec(),
                2,
                0,
                false,
            ),
            CanopyProfile::HemGl24 => (
                KernelSlot::Poseidon2Gl24Merkle,
                POSEIDON2_GL24_RC.to_vec(),
                1,
                0,
                false,
            ),
            CanopyProfile::HemTurbo(mid) => {
                (KernelSlot::TurboShake400Canopy, mid.to_vec(), 1, 1, true)
            }
            CanopyProfile::ZkExtension { midstate, turbo } if L == 5 => (
                KernelSlot::TurboShake400Canopy,
                midstate.to_vec(),
                3,
                0,
                turbo,
            ),
            CanopyProfile::ZkStage0 {
                midstate,
                turbo,
                salt_seed,
                nonce,
                mask_code,
            } if L == 1 && stage == 0 && mask_code.len() == n => {
                let mut meta = Vec::with_capacity(33 + 5 * n);
                meta.extend_from_slice(midstate);
                meta.extend(salt_seed);
                meta.extend(nonce);
                meta.extend_from_slice(mask_code.as_flattened());
                (KernelSlot::TurboShake400Canopy, meta, 2, 0, turbo)
            }
            _ => return Err(AccelError::LengthOverflow.into()),
        };
        let passes = match canopy_level_passes(gl, ivc, turbo, tag, mode, stage, arity, n, L == 1) {
            Ok(p) => p,
            Err(e) => {
                qsag_asm::volatile_fill(&mut meta, 0);
                return Err(e);
            }
        };
        Ok((n, slot, meta, passes))
    }
}

fn push_lde_fused_ops<const L: usize>(
    coeff_len: usize,
    n: usize,
    shift: u64,
    inverse: bool,
    ops: &mut Vec<FusedOp>,
) -> Result<(), VulkanError> {
    let n32 = count(n)?;
    let dispatch = |limb: usize, mode: u32| FusedOp::Dispatch {
        slot: KernelSlot::Fp5CosetLde,
        constants: vec![
            shift as u32,
            (shift >> 32) as u32,
            n32,
            coeff_len as u32,
            n.trailing_zeros(),
            0,
            limb as u32,
            mode,
            0,
            0,
        ],
        groups: n32.div_ceil(256),
        base_word: 8,
        base_scale: 1,
    };
    for limb in 0..L {
        ops.push(dispatch(limb, if L == 1 { 2 } else { 3 }));
        if n32 > 1 {
            ops.push(FusedOp::CanonicalNtt { size: n32, inverse });
        }
        if L == 5 {
            ops.push(dispatch(limb, 4));
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn canopy_level_passes(
    gl: bool,
    ivc: bool,
    turbo: bool,
    tag: u32,
    leaf_mode: u32,
    stage: u8,
    arity: usize,
    n: usize,
    is_base: bool,
) -> Result<Vec<ComputePass>, VulkanError> {
    let mut passes = Vec::new();
    let mut width = count(n)?;
    while width > 0 {
        let leaf = width == n as u32;
        let mode = if leaf { leaf_mode } else { 0 };
        let constants = if gl {
            let domain = if ivc {
                u64::from(stage)
            } else {
                u64::from_le_bytes(*b"HQM2TREE")
            };
            vec![
                domain as u32,
                (domain >> 32) as u32,
                if ivc {
                    (n as u32 / width).trailing_zeros().saturating_sub(1)
                } else {
                    width
                },
                0,
                14 * width,
                0,
                7 * width,
                0,
                width,
                0,
                u32::from(!ivc),
                stage.into(),
                arity as u32,
                n as u32,
                u32::from(is_base),
                mode,
            ]
        } else {
            vec![
                14 * width,
                0,
                7 * width,
                0,
                width,
                0,
                width,
                tag,
                if turbo { 12 } else { 0 },
                if turbo { 7 } else { 4 },
                stage.into(),
                arity as u32,
                arity.trailing_zeros(),
                n as u32,
                u32::from(is_base),
                mode,
            ]
        };
        passes.push(ComputePass::Dispatch {
            constants,
            groups: width.div_ceil(64),
            base_word: if gl { 9 } else { 5 },
            base_scale: 64,
        });
        width /= 2;
    }
    Ok(passes)
}

#[path = "fp5_resident.rs"]
mod resident;
pub(crate) use resident::{Region, ResidentStep};
pub use resident::{RowEvaluations, WhirChallenges};
