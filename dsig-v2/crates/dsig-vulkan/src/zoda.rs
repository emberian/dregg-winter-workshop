//! Tensor ZODA commitments on the GPU, byte for byte those of `dsig_binfield::zoda::commit_zoda`.
//!
//! The data matrix `X~` (`n_r x n_c`) crosses the bus once. On the device:
//!
//! 1. `X~` is transposed, so each column is a contiguous message; the batched Möbius transform and
//!    Lin–Chung–Han encoder (the `BinPcs` kernels, `n_c` messages in one dispatch chain) give
//!    `X_enc^T`, which is transposed back to `X_enc = G * X~` row-major and hashed by row (`rt_x`).
//! 2. The rows of `X~` are encoded the same way into `Y_enc = X~ * G'^T`, transposed to the
//!    column-major layout the prover state keeps and hashed by column (`rt_y`).
//! 3. The rows of `X_enc` (still resident) are encoded into `Z = X_enc * G'^T`, a slice of rows at
//!    a time so that `Z` never needs to fit in VRAM whole, and each slice's rows are hashed as it is
//!    made (`rt_z`). `Z` is never downloaded.
//!
//! What comes back is `X_enc`, `Y_enc` (the prover state holds both, as the CPU prover does) and the
//! leaf digests of the three trees; the host builds the trees' upper levels from those, so the
//! state answers `sample_zoda_das`, `open_zoda_mle` and the rest exactly as the CPU's does.
//!
//! No node calls this: `panzk_zkvm::solana_squared::batch` commits a batch's data with the CPU's `commit_zoda`, in a build with a GPU as well. The callers
//! are the example `zoda_gpu_bench` and the test that compares the two.
//!
//! Shapes the kernels cannot take (a whole-matrix buffer past the device's storage-buffer range,
//! no subgroup-size-32 control) are an [`Error`]; there is no CPU fallback.

use dsig_binfield::GF2_64;
use dsig_binfield::merkle::{BIN_DIGEST_BYTES, BinDigest, BinMerkleTree, DigestWidth};
use dsig_binfield::pcs::Subspaces;
use dsig_binfield::zoda::{TREE_ZODA_X, TREE_ZODA_Y, TREE_ZODA_Z, TensorZodaPlan, ZodaCommitment, ZodaProverState};

use crate::binpcs::{append_lch_fft_dispatches, append_mobius_dispatches, check_sg32, groups_capped, pack_subspaces};
use crate::{Buffer, Device, Error, Kernel, Step, copy_bytes_to_words, gf64s_as_bytes, to_u32, words_as_bytes};

/// Bytes of one ping-pong buffer of a slice of `Z` rows when the caller does not choose the slice.
const Z_SLICE_BYTES: u64 = 256 << 20;
/// Slices of `Z` recorded in one submission (each is a copy, two to four encoder passes and a leaf
/// pass: well inside the descriptor pool's sets).
const Z_SLICES_PER_JOB: usize = 64;

/// Where the time and the bus traffic of one [`commit_zoda_gpu_profiled`] went.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct ZodaGpuProfile {
    /// Device time of the timed kernels of each phase (`X`, `Y`, `Z`), from GPU timestamps.
    pub kernel_ms: [f64; 3],
    /// Wall time of each phase's submissions, uploads and downloads included.
    pub phase_ms: [f64; 3],
    /// Wall time the host spent building the trees' upper levels from the downloaded leaves.
    pub tree_ms: f64,
    pub upload_bytes: u64,
    pub download_bytes: u64,
    pub jobs: u64,
    /// Rows of `Z` encoded and hashed per slice.
    pub z_slice_rows: usize,
}

/// Commit `data` (row-major `n_r x n_c`) under `plan` on the GPU: the commitment and prover state
/// [`dsig_binfield::zoda::commit_zoda`] returns, byte for byte.
pub fn commit_zoda_gpu(
    dev: &Device,
    plan: &TensorZodaPlan,
    data: &[GF2_64],
) -> Result<(ZodaCommitment, ZodaProverState), Error> {
    commit_zoda_gpu_profiled(dev, plan, data, None).map(|(c, s, _)| (c, s))
}

/// [`commit_zoda_gpu`] with the rows of `Z` encoded `z_slice_rows` at a time (a power of two at most
/// `m_r`; `None` takes slices of about 256 MiB a buffer), and where its time went.
pub fn commit_zoda_gpu_profiled(
    dev: &Device,
    plan: &TensorZodaPlan,
    data: &[GF2_64],
    z_slice_rows: Option<usize>,
) -> Result<(ZodaCommitment, ZodaProverState, ZodaGpuProfile), Error> {
    check_sg32(dev)?;
    let canonical = plan.canonical().map_err(|e| Error::Shape(format!("ZODA plan: {e:?}")))?;
    if canonical != *plan {
        return Err(Error::Shape("ZODA plan is not the canonical plan of its parameters".into()));
    }
    let (rv, cv) = (plan.row_vars, plan.col_vars);
    let (nr, nc, mr, mc) = (plan.rows(), plan.cols(), plan.encoded_rows(), plan.encoded_cols());
    let (dr, dc) = (rv + plan.log_inv_rate_r, cv + plan.log_inv_rate_c);
    if data.len() != nr * nc {
        return Err(Error::Shape(format!("ZODA data has {} words, the plan {}", data.len(), nr * nc)));
    }
    let limit = dev.info().max_storage_buffer_range as u64;
    for (what, words) in [("X~", nr * nc), ("X_enc", mr * nc), ("Y_enc", nr * mc), ("one row of Z", mc)] {
        if words as u64 * 8 > limit {
            return Err(Error::Shape(format!(
                "ZODA {what} takes {} bytes, past the device's storage-buffer range of {limit}",
                words as u64 * 8
            )));
        }
    }
    let slice = match z_slice_rows {
        Some(s) if s == 0 || !s.is_power_of_two() || s > mr => {
            return Err(Error::Shape(format!("Z slice of {s} rows: a power of two at most {mr}")));
        }
        Some(s) if s as u64 * mc as u64 * 8 > limit => {
            return Err(Error::Shape(format!("Z slice of {s} rows passes the storage-buffer range")));
        }
        Some(s) => s,
        None => {
            let cap = Z_SLICE_BYTES.min(limit);
            let rows = (cap / (mc as u64 * 8)).max(1) as usize;
            (1usize << rows.ilog2()).min(mr)
        }
    };

    let before = dev.transfer_stats();
    let mut prof = ZodaGpuProfile { z_slice_rows: slice, ..Default::default() };
    let tw_r = pack_subspaces(&Subspaces::coset(dr, rv), rv);
    let tw_c = pack_subspaces(&Subspaces::coset(dc, cv), cv);
    let dummy = dev.buffer(16)?;
    let tw_c_buf = dev.buffer((tw_c.len() * 8) as u64)?;

    // Phase X: X~ up, columns encoded, X_enc row-major and its row leaves down.
    let t0 = std::time::Instant::now();
    let data_buf = dev.buffer((nr * nc * 8) as u64)?;
    let (x_buf, x_enc, leaves_x) = {
        let tw_r_buf = dev.buffer((tw_r.len() * 8) as u64)?;
        let cols_buf = dev.buffer((nr * nc * 8) as u64)?;
        let a = dev.buffer((mr * nc * 8) as u64)?;
        let b = dev.buffer((mr * nc * 8) as u64)?;
        let leaves = dev.buffer((mr * BIN_DIGEST_BYTES) as u64)?;
        let mut steps = vec![
            Step::Upload(&data_buf, gf64s_as_bytes(data)),
            Step::Upload(&tw_r_buf, words_as_bytes(&tw_r)),
            Step::Upload(&tw_c_buf, words_as_bytes(&tw_c)),
            Step::TimerStart,
        ];
        push_transpose(dev, &mut steps, &data_buf, &cols_buf, nr, nc)?;
        append_mobius_dispatches(dev, &mut steps, &cols_buf, &dummy, nc, rv)?;
        let in_b = append_lch_fft_dispatches(dev, &mut steps, &cols_buf, &a, Some(&b), &tw_r_buf, nc, rv, dr)?;
        let (xt, x) = if in_b { (&b, &a) } else { (&a, &b) };
        push_transpose(dev, &mut steps, xt, x, nc, mr)?;
        push_leaves(dev, &mut steps, x, &leaves, mr, nc, TREE_ZODA_X, 0)?;
        steps.push(Step::TimerStop);
        steps.push(Step::Download(x, 0, (mr * nc * 8) as u64));
        steps.push(Step::Download(&leaves, 0, (mr * BIN_DIGEST_BYTES) as u64));
        let (x_enc, leaves_x) = dev.run_with(&steps, |s| (gf64s_of_bytes(s[0]), digests_of_bytes(s[1])))?;
        drop(steps);
        prof.kernel_ms[0] = dev.last_kernel_ms().unwrap_or(0.0);
        (if in_b { a } else { b }, x_enc, leaves_x)
    };
    prof.phase_ms[0] = ms_since(t0);

    // Phase Y: rows of X~ encoded in place of X~, Y_enc column-major and its column leaves down.
    let t0 = std::time::Instant::now();
    let (y_enc_cols, leaves_y) = {
        let a = dev.buffer((nr * mc * 8) as u64)?;
        let b = dev.buffer((nr * mc * 8) as u64)?;
        let leaves = dev.buffer((mc * BIN_DIGEST_BYTES) as u64)?;
        let mut steps = vec![Step::TimerStart];
        append_mobius_dispatches(dev, &mut steps, &data_buf, &dummy, nr, cv)?;
        let in_b = append_lch_fft_dispatches(dev, &mut steps, &data_buf, &a, Some(&b), &tw_c_buf, nr, cv, dc)?;
        let (y, yt) = if in_b { (&b, &a) } else { (&a, &b) };
        push_transpose(dev, &mut steps, y, yt, nr, mc)?;
        push_leaves(dev, &mut steps, yt, &leaves, mc, nr, TREE_ZODA_Y, 0)?;
        steps.push(Step::TimerStop);
        steps.push(Step::Download(yt, 0, (nr * mc * 8) as u64));
        steps.push(Step::Download(&leaves, 0, (mc * BIN_DIGEST_BYTES) as u64));
        let out = dev.run_with(&steps, |s| (gf64s_of_bytes(s[0]), digests_of_bytes(s[1])))?;
        prof.kernel_ms[1] = dev.last_kernel_ms().unwrap_or(0.0);
        out
    };
    drop(data_buf);
    prof.phase_ms[1] = ms_since(t0);

    // Phase Z: rows of X_enc encoded a slice at a time, each slice's rows hashed as it is made.
    let t0 = std::time::Instant::now();
    let leaves_z = {
        let leaves = dev.buffer((mr * BIN_DIGEST_BYTES) as u64)?;
        let a = dev.buffer((slice * mc * 8) as u64)?;
        let b = dev.buffer((slice * mc * 8) as u64)?;
        let staged = if slice < mr { Some(dev.buffer((slice * nc * 8) as u64)?) } else { None };
        let slices = mr / slice;
        let mut got = Vec::new();
        for first in (0..slices).step_by(Z_SLICES_PER_JOB) {
            let last = (first + Z_SLICES_PER_JOB).min(slices);
            let mut steps = vec![Step::TimerStart];
            if first == 0 {
                append_mobius_dispatches(dev, &mut steps, &x_buf, &dummy, mr, cv)?;
            }
            for k in first..last {
                let src = match &staged {
                    Some(st) => {
                        let bytes = (slice * nc * 8) as u64;
                        steps.push(Step::Copy(&x_buf, k as u64 * bytes, st, 0, bytes));
                        st
                    }
                    None => &x_buf,
                };
                let in_b = append_lch_fft_dispatches(dev, &mut steps, src, &a, Some(&b), &tw_c_buf, slice, cv, dc)?;
                let z = if in_b { &b } else { &a };
                push_leaves(dev, &mut steps, z, &leaves, slice, mc, TREE_ZODA_Z, k * slice)?;
            }
            steps.push(Step::TimerStop);
            if last == slices {
                steps.push(Step::Download(&leaves, 0, (mr * BIN_DIGEST_BYTES) as u64));
            }
            got = dev.run_with(&steps, |s| s.first().map_or_else(Vec::new, |bytes| digests_of_bytes(bytes)))?;
            prof.kernel_ms[2] += dev.last_kernel_ms().unwrap_or(0.0);
        }
        got
    };
    drop(x_buf);
    prof.phase_ms[2] = ms_since(t0);
    let moved = dev.transfer_stats().since(&before);
    prof.upload_bytes = moved.upload_bytes;
    prof.download_bytes = moved.download_bytes;
    prof.jobs = moved.jobs;

    let t0 = std::time::Instant::now();
    let tree_x = BinMerkleTree::new(TREE_ZODA_X, leaves_x);
    let tree_y = BinMerkleTree::new(TREE_ZODA_Y, leaves_y);
    let tree_z = BinMerkleTree::new(TREE_ZODA_Z, leaves_z);
    prof.tree_ms = ms_since(t0);
    let (com, state) = ZodaProverState::from_parts(plan, data.to_vec(), x_enc, y_enc_cols, tree_x, tree_y, tree_z)
        .map_err(|e| Error::Shape(format!("ZODA prover state: {e:?}")))?;
    Ok((com, state, prof))
}

fn ms_since(t: std::time::Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn gf64s_of_bytes(bytes: &[u8]) -> Vec<GF2_64> {
    copy_bytes_to_words(bytes).into_iter().map(GF2_64).collect()
}

fn digests_of_bytes(bytes: &[u8]) -> Vec<BinDigest> {
    bytes.chunks_exact(BIN_DIGEST_BYTES).map(|c| c.try_into().expect("48-byte digest")).collect()
}

/// `dst` (column-major `rows x cols`, i.e. row-major `cols x rows`) from row-major `src`.
fn push_transpose<'a>(
    dev: &Device,
    steps: &mut Vec<Step<'a>>,
    src: &'a Buffer,
    dst: &'a Buffer,
    rows: usize,
    cols: usize,
) -> Result<(), Error> {
    let tiles = rows.div_ceil(32) * cols.div_ceil(32);
    steps.push(Step::Dispatch8(
        Kernel::ZodaTranspose,
        vec![src, dst],
        [to_u32(rows, "transpose rows")?, to_u32(cols, "transpose cols")?, 0, 0, 0, 0, 0, 0],
        groups_capped(dev, tiles)?,
    ));
    Ok(())
}

/// The 48-byte leaf digests of rows `first .. first + leaves` of tree `tree` (each row `leaf_words`
/// contiguous words of `rows`, row `first` at word 0) into entries `first ..` of the digest array `out`.
#[allow(clippy::too_many_arguments)]
fn push_leaves<'a>(
    dev: &Device,
    steps: &mut Vec<Step<'a>>,
    rows: &'a Buffer,
    out: &'a Buffer,
    leaves: usize,
    leaf_words: usize,
    tree: u64,
    first: usize,
) -> Result<(), Error> {
    steps.push(Step::Dispatch8(
        Kernel::BinMerkleLeaf,
        vec![rows, out],
        [
            to_u32(leaves, "leaves")?,
            to_u32(leaf_words, "leaf_words")?,
            to_u32(tree as usize, "tree")?,
            0,
            DigestWidth::W48.words() as u32,
            to_u32(first, "first leaf")?,
            to_u32(first, "first entry")?,
            0,
        ],
        groups_capped(dev, leaves.div_ceil(64))?,
    ));
    Ok(())
}
