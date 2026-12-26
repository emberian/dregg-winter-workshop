//! Hardware-native `Radix8-Ajtai-Dot4` GPU commitment over `Z_q[X] / (X^256 + 1)`
//! (`q_45 = 2^45 - 591` with `L = 6` balanced `INT8` planes, `q_49 = 2^49 - 2911` with `L = 7`).
//!
//! Provides two explicit GPU dispatch paths (zero silent fallbacks):
//! * [`Device::radix8_ajtai_commit_wmma`]: hardware `VK_KHR_cooperative_matrix` `16x16x16`
//!   `int8 x int8 -> int32` WMMA (`requiredSubgroupSize = 32` on RDNA3.5 / Tensor Cores),
//!   returning [`Error::Unsupported`] if `!self.info().has_coopmat_int8`.
//! * [`Device::radix8_ajtai_commit_packed`]: universal Vulkan 1.2 packed-`uint32` `INT8` path
//!   requiring only `shaderInt64`.
//!
//! Both paths reproduce `dsig_lattice_pcs::radix8_ajtai::Radix8AjtaiCrs::commit_matrix_i8`
//! bit for bit.

use crate::{Buffer, Device, Error, Kernel, Step, copy_bytes_to_words};

/// Supported pseudo-Mersenne moduli matching `dsig_lattice_pcs::radix8_ajtai::Radix8Modulus`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Radix8GpuModulus {
    /// `q_45 = 2^45 - 591` (`L = 6` balanced `INT8` planes).
    Q45 = 0,
    /// `q_49 = 2^49 - 2911` (`L = 7` balanced `INT8` planes).
    Q49 = 1,
}

impl Radix8GpuModulus {
    pub const fn planes(self) -> usize {
        match self {
            Self::Q45 => 6,
            Self::Q49 => 7,
        }
    }
}

/// Pre-uploaded `Radix8-Ajtai-Dot4` `[L][n_sis][k_dim]` balanced `INT8` CRS planes resident in VRAM.
pub struct GpuRadix8Crs {
    pub(crate) a_buf: Buffer,
    pub modulus: Radix8GpuModulus,
    pub n_sis: usize,
    pub k_dim: usize,
    pub num_planes: usize,
}

/// VRAM-resident `i8` weight matrix (`k_dim x n_cols`) for zero-PCIe-overhead steady-state GPU
/// commitment benchmarks and multi-layer streaming.
pub struct GpuRadix8Weights {
    pub(crate) w_buf: Buffer,
    pub k_dim: usize,
    pub n_cols: usize,
}

#[inline(always)]
fn i8_as_u8_slice(xs: &[i8]) -> &[u8] {
    // SAFETY: `i8` and `u8` have identical size (1) and alignment (1).
    unsafe { core::slice::from_raw_parts(xs.as_ptr().cast::<u8>(), xs.len()) }
}

// Signed 8-bit products accumulate in i32 in both packed and cooperative kernels.
// Match dsig_lattice_pcs::radix8_ajtai::MAX_NO_OVERFLOW_K_INT8.
const MAX_K: usize = 130_000;

impl Device {
    /// Upload pre-sliced balanced `INT8` CRS planes `[L][n_sis][k_dim]` to VRAM once.
    /// Requires `n_sis % 32 == 0` and `k_dim % 64 == 0` (always true for `256`-aligned rings).
    pub fn upload_radix8_crs(
        &self,
        modulus: Radix8GpuModulus,
        n_sis: usize,
        k_dim: usize,
        a_planes: &[i8],
    ) -> Result<GpuRadix8Crs, Error> {
        let num_planes = modulus.planes();
        if n_sis == 0 || !n_sis.is_multiple_of(32) || k_dim == 0 || k_dim > MAX_K || !k_dim.is_multiple_of(64) {
            return Err(Error::Shape(format!(
                "Radix8-Ajtai requires n_sis ({n_sis}) % 32 == 0 and k_dim ({k_dim}) a positive multiple of 64 up to {MAX_K}"
            )));
        }
        let expected = num_planes
            .checked_mul(n_sis)
            .and_then(|v| v.checked_mul(k_dim))
            .ok_or_else(|| Error::Shape("Radix8 CRS size overflow".into()))?;
        if a_planes.len() != expected {
            return Err(Error::Shape(format!(
                "a_planes len {} != expected {expected}",
                a_planes.len()
            )));
        }
        let a_buf = self.buffer(expected as u64)?;
        self.run_with(&[Step::Upload(&a_buf, i8_as_u8_slice(a_planes))], |_| ())?;
        Ok(GpuRadix8Crs {
            a_buf,
            modulus,
            n_sis,
            k_dim,
            num_planes,
        })
    }

    /// Upload a `k_dim x n_cols` signed `i8` weight/activation matrix to VRAM once.
    pub fn upload_radix8_weights(
        &self,
        k_dim: usize,
        n_cols: usize,
        w_row_major: &[i8],
    ) -> Result<GpuRadix8Weights, Error> {
        if k_dim == 0 || k_dim > MAX_K || !k_dim.is_multiple_of(64) || n_cols == 0 || !n_cols.is_multiple_of(32) {
            return Err(Error::Shape(format!(
                "Radix8 weights require k_dim ({k_dim}) a positive multiple of 64 up to {MAX_K} and n_cols ({n_cols}) % 32 == 0"
            )));
        }
        let expected = k_dim
            .checked_mul(n_cols)
            .ok_or_else(|| Error::Shape("Radix8 weights overflow".into()))?;
        if w_row_major.len() != expected {
            return Err(Error::Shape(format!(
                "w_row_major len {} != expected {expected}",
                w_row_major.len()
            )));
        }
        let w_buf = self.buffer(expected as u64)?;
        self.run_with(&[Step::Upload(&w_buf, i8_as_u8_slice(w_row_major))], |_| ())?;
        Ok(GpuRadix8Weights { w_buf, k_dim, n_cols })
    }

    fn dispatch_radix8_kernel(
        &self,
        kernel: Kernel,
        crs: &GpuRadix8Crs,
        w_row_major: &[i8],
        n_cols: usize,
    ) -> Result<Vec<u64>, Error> {
        if n_cols == 0 || !n_cols.is_multiple_of(32) {
            return Err(Error::Shape(format!("n_cols ({n_cols}) must be a positive multiple of 32")));
        }
        let w_expected = crs
            .k_dim
            .checked_mul(n_cols)
            .ok_or_else(|| Error::Shape("weight matrix size overflow".into()))?;
        if w_row_major.len() != w_expected {
            return Err(Error::Shape(format!(
                "w_row_major len {} != expected {w_expected}",
                w_row_major.len()
            )));
        }
        let out_elems = crs
            .n_sis
            .checked_mul(n_cols)
            .ok_or_else(|| Error::Shape("output size overflow".into()))?;
        let out_bytes = (out_elems as u64)
            .checked_mul(8)
            .ok_or_else(|| Error::Shape("output bytes overflow".into()))?;
        let w_buf = self.buffer(w_expected as u64)?;
        let out_buf = self.buffer(out_bytes)?;
        let (tm, tn) = match kernel {
            Kernel::Radix8AjtaiWmma => (32usize, 64usize),
            _ => (32usize, 32usize),
        };
        if !crs.n_sis.is_multiple_of(tm) || !n_cols.is_multiple_of(tn) {
            return Err(Error::Shape(format!(
                "kernel {kernel:?} requires n_sis ({}) % {tm} == 0 and n_cols ({n_cols}) % {tn} == 0",
                crs.n_sis
            )));
        }
        let groups = crate::to_u32((crs.n_sis / tm) * (n_cols / tn), "radix8 workgroups")?;
        let push = [
            crate::to_u32(crs.n_sis, "M")?,
            crate::to_u32(crs.k_dim, "K")?,
            crate::to_u32(n_cols, "N")?,
            crs.modulus as u32,
        ];
        let steps = [
            Step::Upload(&w_buf, i8_as_u8_slice(w_row_major)),
            Step::TimerStart,
            Step::Dispatch(kernel, vec![&crs.a_buf, &w_buf, &out_buf], push, groups),
            Step::TimerStop,
            Step::Download(&out_buf, 0, out_bytes),
        ];
        self.run_with(&steps, |slices| copy_bytes_to_words(slices[0]))
    }

    /// Execute `Radix8-Ajtai-Dot4` via hardware `VK_KHR_cooperative_matrix` `16x16x16`
    /// `INT8 x INT8 -> INT32` WMMA. Returns [`Error::Unsupported`] if the GPU lacks cooperative
    /// matrix INT8 support (no silent fallback).
    pub fn radix8_ajtai_commit_wmma(
        &self,
        crs: &GpuRadix8Crs,
        w_row_major: &[i8],
        n_cols: usize,
    ) -> Result<Vec<u64>, Error> {
        if !self.info().has_coopmat_int8 {
            return Err(Error::Unsupported(
                "VK_KHR_cooperative_matrix 16x16x16 int8->int32 not supported on this GPU",
            ));
        }
        self.dispatch_radix8_kernel(Kernel::Radix8AjtaiWmma, crs, w_row_major, n_cols)
    }

    /// Execute `Radix8-Ajtai-Dot4` via the universal Vulkan 1.2 packed-`INT8` kernel.
    pub fn radix8_ajtai_commit_packed(
        &self,
        crs: &GpuRadix8Crs,
        w_row_major: &[i8],
        n_cols: usize,
    ) -> Result<Vec<u64>, Error> {
        self.dispatch_radix8_kernel(Kernel::Radix8AjtaiPacked, crs, w_row_major, n_cols)
    }

    /// Execute VRAM-resident `Radix8-Ajtai-Dot4` WMMA (`A_planes` and `W` already in VRAM; output
    /// written to VRAM buffer) so GPU timestamps isolate pure compute kernel throughput.
    pub fn radix8_ajtai_commit_wmma_resident(
        &self,
        crs: &GpuRadix8Crs,
        weights: &GpuRadix8Weights,
    ) -> Result<Buffer, Error> {
        if !self.info().has_coopmat_int8 {
            return Err(Error::Unsupported(
                "VK_KHR_cooperative_matrix 16x16x16 int8->int32 not supported on this GPU",
            ));
        }
        if weights.k_dim != crs.k_dim {
            return Err(Error::Shape(format!(
                "weights k_dim {} != crs k_dim {}",
                weights.k_dim, crs.k_dim
            )));
        }
        if !crs.n_sis.is_multiple_of(32) || !weights.n_cols.is_multiple_of(64) {
            return Err(Error::Shape(format!(
                "WMMA requires n_sis ({}) % 32 == 0 and n_cols ({}) % 64 == 0",
                crs.n_sis, weights.n_cols
            )));
        }
        let out_bytes = (crs.n_sis as u64) * (weights.n_cols as u64) * 8;
        let out_buf = self.buffer(out_bytes)?;
        let groups = crate::to_u32((crs.n_sis / 32) * (weights.n_cols / 64), "radix8 workgroups")?;
        let push = [
            crate::to_u32(crs.n_sis, "M")?,
            crate::to_u32(crs.k_dim, "K")?,
            crate::to_u32(weights.n_cols, "N")?,
            crs.modulus as u32,
        ];
        let steps = [
            Step::TimerStart,
            Step::Dispatch(Kernel::Radix8AjtaiWmma, vec![&crs.a_buf, &weights.w_buf, &out_buf], push, groups),
            Step::TimerStop,
        ];
        self.run_with(&steps, |_| ())?;
        Ok(out_buf)
    }

    /// Download a VRAM-resident `[M][N]` `uint64_t` commitment buffer returned by
    /// [`Self::radix8_ajtai_commit_wmma_resident`].
    pub fn download_u64_buffer(&self, buf: &Buffer) -> Result<Vec<u64>, Error> {
        self.run_with(&[Step::Download(buf, 0, buf.size())], |slices| copy_bytes_to_words(slices[0]))
    }
}

#[cfg(test)]
const _: () = assert!(MAX_K == dsig_lattice_pcs::radix8_ajtai::MAX_NO_OVERFLOW_K_INT8);
