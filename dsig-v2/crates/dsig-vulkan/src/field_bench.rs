//! Throughput of the GPU's `GF(2^320)` product of two witness elements, measured on its own
//! (`shaders/binext_mul_bench_*.comp`, one kernel per form in [`FORMS`]).
//!
//! Element `e` of a dispatch is invocation `e mod 32` of a 32-invocation subgroup. Mode [`MulRate::Chain`]
//! gives `a[e] b[e]^reps` (a chain of reduced products); mode [`MulRate::Accumulate`] gives
//! `sum_{k < reps} a_k[e] b[e]`, with `a_k` equal to `a` except that the low 32 bits of limb 0 are
//! complemented when bit `e mod 32` of `k` is set (products added unreduced and reduced once);
//! mode [`MulRate::Shared`] gives `a[e] b[0]^reps`, a product by one element every invocation shares.
//! [`binext_mul_rate_reference`] computes each on the CPU.

use dsig_binfield::{BIN_EXT_BYTES, BinExt, GF2_64};

use crate::{Device, Error, Kernel, Step, binexts_as_bytes, copy_bytes_to_binexts, to_u32};

/// What one dispatch of the product kernel computes per element.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MulRate {
    /// `a b^reps`, each product reduced.
    Chain,
    /// `sum_k a_k b`, the products added unreduced.
    Accumulate,
    /// `a r^reps` for `r = b[0]`, one factor shared by every invocation.
    Shared,
}

/// The product forms the kernel can measure, by name: the 32-invocation subgroup-bitsliced product
/// (`include/binext_bitsliced.glsl`, every mode); one element per invocation with per-invocation
/// LDS window tables (`include/binext_tab.glsl`, two table slots an invocation and one; modes
/// [`MulRate::Chain`] and [`MulRate::Accumulate`]); and the workgroup's table of a shared factor
/// (`include/binext_ctab.glsl`, mode [`MulRate::Shared`]).
pub const FORMS: [&str; 4] = ["bitsliced", "table", "table-one-slot", "shared-table"];

const FORM_KERNELS: [(Kernel, &[MulRate]); 4] = [
    (Kernel::BinextMulBitsliced, &[MulRate::Chain, MulRate::Accumulate, MulRate::Shared]),
    (Kernel::BinextMulTable, &[MulRate::Chain, MulRate::Accumulate]),
    (Kernel::BinextMulTable1, &[MulRate::Chain, MulRate::Accumulate]),
    (Kernel::BinextMulShared, &[MulRate::Shared]),
];

/// Whether product form `form` computes `mode`.
pub fn form_runs(form: usize, mode: MulRate) -> bool {
    FORM_KERNELS.get(form).is_some_and(|(_, modes)| modes.contains(&mode))
}

impl Device {
    /// Run `reps` products per element of `a`, `b` (length a multiple of 64) with product form
    /// `form` (an index of [`FORMS`]); returns the results and the kernel's GPU time in ms.
    pub fn binext_mul_rate(&self, form: usize, mode: MulRate, a: &[BinExt], b: &[BinExt], reps: u32) -> Result<(Vec<BinExt>, f64), Error> {
        let Some(&(kernel, modes)) = FORM_KERNELS.get(form) else {
            return Err(Error::Shape(format!("product form {form}, {} exist", FORMS.len())));
        };
        if !modes.contains(&mode) {
            return Err(Error::Unsupported("this product form does not compute that mode"));
        }
        if kernel == Kernel::BinextMulBitsliced && !self.info().has_subgroup_size_control_32 {
            return Err(Error::Unsupported("VK_EXT_subgroup_size_control (compute subgroup size 32) not supported on this GPU"));
        }
        if a.len() != b.len() || a.is_empty() || !a.len().is_multiple_of(64) {
            return Err(Error::Shape(format!("{} and {} elements (want equal, a nonzero multiple of 64)", a.len(), b.len())));
        }
        let bytes = (a.len() * BIN_EXT_BYTES) as u64;
        let (ba, bb, bo) = (self.buffer(bytes)?, self.buffer(bytes)?, self.buffer(bytes)?);
        let push = [reps, mode as u32, 0, 0];
        let steps = [
            Step::Upload(&ba, binexts_as_bytes(a)),
            Step::Upload(&bb, binexts_as_bytes(b)),
            Step::TimerStart,
            Step::Dispatch(kernel, vec![&ba, &bb, &bo], push, to_u32(a.len() / 64, "workgroups")?),
            Step::TimerStop,
            Step::Download(&bo, 0, bytes),
        ];
        let out = self.run_with(&steps, |s| copy_bytes_to_binexts(s[0]))?;
        Ok((out, self.last_kernel_ms().unwrap_or(f64::NAN)))
    }
}

/// The CPU value of [`Device::binext_mul_rate`] for element `e`.
/// `b` is `b[e]` for [`MulRate::Chain`] and [`MulRate::Accumulate`], `b[0]` for [`MulRate::Shared`].
pub fn binext_mul_rate_reference(mode: MulRate, e: usize, a: BinExt, b: BinExt, reps: u32) -> BinExt {
    match mode {
        MulRate::Shared => (0..reps).fold(a, |x, _| x * b),
        MulRate::Chain => (0..reps).fold(a, |x, _| x * b),
        MulRate::Accumulate => (0..reps).fold(BinExt::ZERO, |acc, k| {
            let mut ak = a;
            if (k >> (e % 32)) & 1 == 1 {
                ak.0[0] = GF2_64(ak.0[0].0 ^ 0xFFFF_FFFF);
            }
            acc + ak * b
        }),
    }
}
