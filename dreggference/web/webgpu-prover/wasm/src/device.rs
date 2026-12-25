// SPDX-License-Identifier: AGPL-3.0-or-later
//! The browser's GPU as a [`BinCodeDevice`] and a [`PowGrindAccelerator`]. The host's side of the imports is `bridge.js`.
//!
//! An import that fails throws, so a proof the GPU could not finish ends there: nothing is computed again on the CPU.

use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

use dsig_binfield::merkle::{BinDigest, MerkleKind};
use dsig_binfield::pcs::{BinCodeDevice, CodeJob, with_code_device};
use dsig_binfield::GF2_64;
use dsig_field::keccak::keccak_p;
use dsig_field::duplex::{PowGrindAccelerator, with_pow_accelerator};

#[link(wasm_import_module = "dregg_gpu")]
unsafe extern "C" {
    #[allow(clippy::too_many_arguments)]
    fn code_and_tree(
        args: *const u32, coeffs: *const u8, coeff_bytes: usize, twiddles: *const u8, twiddle_bytes: usize, code: *mut u8, code_bytes: usize,
        nodes: *mut u8, node_bytes: usize,
    );
    fn multiply(rows: usize, inner: usize, columns: usize, limbs: usize, left: *const u8, right: *const u8, out: *mut u8);
    fn factor(rows: usize, columns: usize, matrix: *mut u8, pivots: *mut u32);
    fn grind(state: *const u64, lane: u32, rounds: u32, bits: u32) -> u64;
}

/// What the GPU's transform does in workgroup memory in its last pass, and at most in both.
const MIN_VARS: usize = 10;
const MAX_VARS: usize = 19;
/// The least grinding that goes to the GPU: a CPU does `2^14` permutations in about the time of a job's round trip.
const MIN_GRIND_BITS: u32 = 15;
/// A layer's row of the twiddle table.
const ROW: usize = 32;

#[derive(Clone, Copy, Debug)]
pub struct WebGpu {
    /// Codes of fewer elements stay on the CPU: a job's round trip takes longer than they do.
    pub least_code: usize,
    /// So do matrix jobs of fewer products.
    pub least_products: usize,
}

impl WebGpu {
    /// Every job that is faster there. The GPU's driver then sees coefficients of the committed table, which hold the witness.
    pub const ALL: Self = Self { least_code: 1 << 14, least_products: 1 << 22 };
    /// Only jobs on numbers that the proof's verifier has as well: the matrices of the check that an opening's coins hide the witness, which are functions of the
    /// transcript's challenges (`UniformPlan::general_position` reads nothing of the table), and the grinding, whose state is the transcript's. No code is made there.
    pub const PUBLIC: Self = Self { least_code: usize::MAX, ..Self::ALL };
}

/// Whether the host has a GPU for [`public_on_gpu`].
static HERE: AtomicBool = AtomicBool::new(false);

/// The host says that the imports are answered by a GPU.
#[unsafe(no_mangle)]
extern "C" fn ssq_gpu() {
    HERE.store(true, Relaxed);
}

/// Set whether [`public_on_gpu`] dispatches to the host's GPU on this warm instance.
#[allow(dead_code)]
pub fn set_gpu_active(on: bool) {
    HERE.store(on, Relaxed);
}

/// Run a prover with the jobs of [`WebGpu::PUBLIC`] on the GPU, where the host has one.
#[allow(dead_code)]
pub fn public_on_gpu<R>(f: impl FnOnce() -> R) -> R {
    if HERE.load(Relaxed) { with_webgpu(WebGpu::PUBLIC, f) } else { f() }
}

impl BinCodeDevice for WebGpu {
    fn takes(&self, code_elements: usize) -> bool {
        code_elements >= self.least_code
    }

    fn takes_products(&self, products: usize) -> bool {
        products >= self.least_products
    }

    fn product(&self, limbs: usize, inner: usize, left: &[GF2_64], right: &[GF2_64], out: &mut [GF2_64]) {
        let (rows, columns) = (left.len() / (limbs * inner), right.len() / inner);
        assert!(left.len() == rows * inner * limbs && right.len() == inner * columns && out.len() == rows * columns * limbs, "the matrices' shapes");
        // SAFETY: the host reads the factors and fills the product, of the lengths just checked, before it returns.
        unsafe { multiply(rows, inner, columns, limbs, left.as_ptr().cast(), right.as_ptr().cast(), out.as_mut_ptr().cast()) }
    }

    fn factor(&self, matrix: &mut [GF2_64], pivots: &mut [u32]) {
        let rows = matrix.len() / pivots.len();
        assert!(matrix.len() == rows * pivots.len(), "the matrix's shape");
        // SAFETY: the host overwrites the matrix and fills the pivots, of the lengths just checked, before it returns.
        unsafe { factor(rows, pivots.len(), matrix.as_mut_ptr().cast(), pivots.as_mut_ptr()) }
    }

    fn code_and_tree(&self, job: &CodeJob<'_>, code: &mut [GF2_64], nodes: &mut [BinDigest]) {
        assert!(job.hash.kind == MerkleKind::TurboShake, "the GPU's trees are TurboSHAKE256's");
        assert!((MIN_VARS..=MAX_VARS).contains(&job.vars) && job.fiber.is_power_of_two(), "a code of this shape");
        assert!(code.len() == job.columns << job.domain_vars && nodes.len() == (2 << job.domain_vars) / job.fiber, "the tables' lengths");
        let mut twiddles = vec![GF2_64::ZERO; ROW * job.vars];
        for (row, layer) in twiddles.chunks_exact_mut(ROW).zip(&job.twiddles) {
            row[..layer.len()].copy_from_slice(layer);
        }
        let args = [
            job.coeffs.len() / job.columns,
            job.columns,
            job.vars,
            job.domain_vars,
            job.fiber.trailing_zeros() as usize,
            job.tree as usize,
            job.hash.digest_bytes() / 8,
        ]
        .map(|a| a as u32);
        // SAFETY: the host reads the inputs and fills the outputs, all of the lengths given, before it returns. An element is a
        // `u64` ([`dsig_binfield::gf64::as_words`]), a digest its bytes.
        unsafe {
            code_and_tree(
                args.as_ptr(),
                job.coeffs.as_ptr().cast(),
                size_of_val(job.coeffs),
                twiddles.as_ptr().cast(),
                size_of_val(&twiddles[..]),
                code.as_mut_ptr().cast(),
                size_of_val(code),
                nodes.as_mut_ptr().cast(),
                size_of_val(nodes),
            );
        }
    }
}

impl PowGrindAccelerator for WebGpu {
    fn find_pow_nonce(&self, base: &[u64; 25], nonce_word: usize, rounds: usize, bits: u32) -> u64 {
        if bits < MIN_GRIND_BITS {
            let opens = |nonce: &u64| {
                let mut state = *base;
                state[nonce_word] ^= nonce;
                keccak_p(&mut state, rounds);
                state[0] & ((1 << bits) - 1) == 0
            };
            return (0..).find(opens).expect("a nonce");
        }
        assert!(nonce_word < 16, "a nonce that ends its block takes a second permutation");
        // SAFETY: the host reads the 200 bytes of the state before it returns.
        unsafe { grind(base.as_ptr(), nonce_word as u32, rounds as u32, bits) }
    }
}

/// Run a prover with its codes, trees and grinding on the browser's GPU.
pub fn with_webgpu<R>(gpu: WebGpu, f: impl FnOnce() -> R) -> R {
    let gpu = std::rc::Rc::new(gpu);
    with_code_device(gpu.clone(), || with_pow_accelerator(gpu, f))
}
