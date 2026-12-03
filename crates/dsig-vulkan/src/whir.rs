//! Batched GPU WHIR Reed–Solomon low-degree extension (`encode` + `into_fibers`), VRAM-resident
//! fiber Merkle commitment, selective Octopus fiber openings, and `Ext5` fiber folding
//! (`fold_fiber`), bit-identical to `dsig_whir::domain` and `dsig_field::merkle`.

use dsig_field::ext5::Ext5;
use dsig_field::fp::{Fp, TWO_ADICITY};
use dsig_field::keccak::Digest;
use dsig_field::par;

use crate::merkle::{
    DIGEST_STRIDE_BYTES, GpuMerkleTree, append_merkle_dispatches, check_open_indices, octopus_sibling_nodes,
    unpack_digests,
};
use crate::{Buffer, Device, ERR_FLAG_INIT, Error, Kernel, Step, check_err_flag, copy_bytes_to_words, words_as_bytes};

/// Extra 64-bit words per ZK WHIR round-0 leaf beyond the `2^fold_k` fiber `Fp` words:
/// `tree_nonce` (4 words = 32 B) + `salt_j` (4 words = 32 B) + `mask_values[j]` (5 words = 40 B).
pub const ZK_WHIR_LEAF_OVERHEAD_WORDS: usize = 4 + 4 + 5;

/// Pack ZK WHIR round-0 Merkle leaf preimages into flat `u64` words matching
/// `dsig_whir::merkle::hash_leaf0(Some(&tree_nonce), Some(&salts[j]), fiber_j, Some(mask_values[j]))`
/// byte-for-byte: `[tree_nonce (4) | salts[j] (4) | fiber_j (width) | mask_values[j] (5)]`.
pub fn pack_zk_whir_leaf_words(
    tree_nonce: &[u8; 32],
    salts: &[[u8; 32]],
    fibers: &[u64],
    mask_values: &[Ext5],
    width: usize,
) -> Vec<u64> {
    let leaves = salts.len();
    assert_eq!(mask_values.len(), leaves, "mask_values length must match leaf count");
    assert_eq!(fibers.len(), leaves * width, "fibers length must equal leaves * width");
    let nonce_words: [u64; 4] = core::array::from_fn(|k| {
        u64::from_le_bytes(tree_nonce[8 * k..8 * k + 8].try_into().unwrap())
    });
    let leaf_words = width + ZK_WHIR_LEAF_OVERHEAD_WORDS;
    let mut rows = vec![0u64; leaves * leaf_words];
    par::for_each_aligned_chunk_mut(&mut rows, leaf_words, 64, |off, chunk| {
        let j0 = off / leaf_words;
        for (rel, row) in chunk.chunks_exact_mut(leaf_words).enumerate() {
            let j = j0 + rel;
            row[0..4].copy_from_slice(&nonce_words);
            let s = &salts[j];
            for k in 0..4 {
                row[4 + k] = u64::from_le_bytes(s[8 * k..8 * k + 8].try_into().unwrap());
            }
            row[8..8 + width].copy_from_slice(&fibers[j * width..(j + 1) * width]);
            let m = mask_values[j].0.map(Fp::value);
            row[8 + width..leaf_words].copy_from_slice(&m);
        }
    });
    rows
}

const CAP_NODES: usize = 2048;

pub(crate) fn check_whir_lde_shape(n_coeffs: usize, log_domain: usize, fold_k: usize) -> Result<(usize, usize), Error> {
    if n_coeffs == 0 {
        return Err(Error::Shape("WHIR LDE needs at least one coefficient".into()));
    }
    if log_domain > TWO_ADICITY || log_domain > 28 {
        return Err(Error::Shape(format!("log_domain {log_domain} exceeds supported GPU domain limit (28)")));
    }
    let n_domain = 1usize << log_domain;
    if n_coeffs > n_domain {
        return Err(Error::Shape(format!("{n_coeffs} coefficients exceed domain size 2^{log_domain} = {n_domain}")));
    }
    if fold_k > log_domain {
        return Err(Error::Shape(format!("fold_k {fold_k} exceeds log_domain {log_domain}")));
    }
    let fit = n_coeffs.next_power_of_two().trailing_zeros() as usize;
    let log_block = fit.min(log_domain);
    Ok((n_domain, log_block))
}

pub(crate) fn check_whir_fold_shape(total_cells: usize, log_domain: usize, fold_k: usize, r_len: usize) -> Result<usize, Error> {
    if !(1..=7).contains(&fold_k) {
        return Err(Error::Shape(format!("WHIR GPU fold requires fold_k in 1..=7, got {fold_k}")));
    }
    if r_len != fold_k {
        return Err(Error::Shape(format!("folding challenge length {r_len} != fold_k {fold_k}")));
    }
    if log_domain < fold_k || log_domain > TWO_ADICITY || log_domain > 28 {
        return Err(Error::Shape(format!("invalid (log_domain={log_domain}, fold_k={fold_k})")));
    }
    let expected = 1usize << log_domain;
    if total_cells != expected {
        return Err(Error::Shape(format!("fiber cell count {total_cells} != 2^{log_domain} = {expected}")));
    }
    Ok(1usize << (log_domain - fold_k))
}

#[inline]
fn decode_ext5_slice(bytes: &[u8]) -> Vec<Ext5> {
    assert!(bytes.len().is_multiple_of(40));
    bytes
        .chunks_exact(40)
        .map(|chunk| {
            Ext5(core::array::from_fn(|c| {
                let off = 8 * c;
                let w = u64::from_le_bytes(chunk[off..off + 8].try_into().unwrap());
                Fp::from_canonical(w).expect("device Ext5 limb is canonical")
            }))
        })
        .collect()
}

fn pack_fold_params(log_domain: usize, fold_k: usize, r: &[Ext5]) -> Vec<u64> {
    let w_inv = Fp::two_adic_generator(log_domain).inverse().value();
    let zeta_inv = Fp::two_adic_generator(fold_k).inverse().value();
    let mut out = Vec::with_capacity(2 + 5 * r.len());
    out.push(w_inv);
    out.push(zeta_inv);
    for ri in r {
        out.extend_from_slice(&ri.0.map(Fp::value));
    }
    out
}

/// A VRAM-resident WHIR Reed–Solomon fiber codeword paired with its 50-byte (`400`-bit)
/// VRAM-resident `TurboSHAKE256` Merkle tree.
pub struct GpuWhirOracle {
    /// Contiguous fiber evaluations (`2^log_domain` `Fp` or `Ext5` cells) resident in VRAM.
    fibers: Buffer,
    /// Heap-ordered 50-byte (`400`-bit) `TurboSHAKE256` Merkle tree over the `2^(log_domain - fold_k)` fibers.
    tree: GpuMerkleTree,
    log_domain: usize,
    fold_k: usize,
    is_ext: bool,
}

impl GpuWhirOracle {
    #[inline]
    pub fn root(&self) -> Digest {
        self.tree.root()
    }

    #[inline]
    pub fn num_leaves(&self) -> usize {
        self.tree.num_leaves()
    }

    /// Open `indices` (sorted, strictly increasing) from a base-field (`Fp`) WHIR oracle in a
    /// single PCIe gather submission, returning `(opened_fiber_cells, deduplicated_siblings)`.
    pub fn open_fp(&self, dev: &Device, indices: &[usize]) -> Result<(Vec<Fp>, Vec<Digest>), Error> {
        if self.is_ext {
            return Err(Error::Shape("open_fp requires base-field fibers".into()));
        }
        check_open_indices(self.num_leaves(), indices)?;
        if indices.is_empty() {
            return Ok((Vec::new(), Vec::new()));
        }
        let width = 1usize << self.fold_k;
        let fiber_bytes = (width * 8) as u64;
        let fiber_offsets: Vec<u64> = indices.iter().map(|&j| (j as u64) * fiber_bytes).collect();
        let sib_nodes = octopus_sibling_nodes(self.tree.leaves, indices);
        let sib_offsets: Vec<u64> = sib_nodes.iter().map(|&n| (n * DIGEST_STRIDE_BYTES) as u64).collect();
        let steps = [
            Step::DownloadGather(&self.fibers, &fiber_offsets, fiber_bytes),
            Step::DownloadGather(&self.tree.buffer, &sib_offsets, DIGEST_STRIDE_BYTES as u64),
        ];
        dev.run_with(&steps, |slices| {
            let words = copy_bytes_to_words(slices[0]);
            let fps = words.into_iter().map(|w| Fp::from_canonical(w).expect("device fiber word is canonical")).collect();
            let sibs = unpack_digests(slices[1]);
            (fps, sibs)
        })
    }

    /// Download all fiber words (for differential testing).
    pub fn download_words(&self, dev: &Device) -> Result<Vec<u64>, Error> {
        let words = (1usize << self.log_domain) * if self.is_ext { 5 } else { 1 };
        dev.run_with(&[Step::Download(&self.fibers, 0, (words * 8) as u64)], |slices| copy_bytes_to_words(slices[0]))
    }
}

pub(crate) fn append_whir_lde_dispatches<'a>(
    steps: &mut Vec<Step<'a>>,
    src_coeffs: &'a Buffer,
    work_code: &'a Buffer,
    dst_fibers: &'a Buffer,
    err: &'a Buffer,
    n_coeffs: usize,
    log_domain: usize,
    log_block: usize,
    fold_k: usize,
) -> Result<(), Error> {
    let n_domain = 1usize << log_domain;
    // Mode 0: canonical check + coset spread into `work_code`.
    steps.push(Step::Dispatch(
        Kernel::WhirLde,
        vec![src_coeffs, work_code, err],
        [log_domain as u32, log_block as u32, crate::to_u32(n_coeffs, "n_coeffs")?, 0],
        crate::groups64(n_domain)?,
    ));
    // Mode 1: radix-8 / radix-4 / radix-2 global DIF stages down to `log_tail <= 9`.
    let mut cur_log = log_block;
    while cur_log > 9 {
        let stages = (cur_log - 9).min(3);
        let groups = n_domain >> stages;
        steps.push(Step::Dispatch(
            Kernel::WhirLde,
            vec![src_coeffs, work_code, err],
            [log_domain as u32, cur_log as u32, stages as u32, 1],
            crate::groups64(groups)?,
        ));
        cur_log -= stages;
    }
    // Mode 2: fused shared-memory DIF tail (`1..=9` stages in 512-word workgroups).
    if cur_log >= 1 {
        let num_wgs = crate::to_u32(n_domain >> cur_log, "whir tail workgroups")?;
        steps.push(Step::Dispatch(
            Kernel::WhirLde,
            vec![src_coeffs, work_code, err],
            [log_domain as u32, cur_log as u32, 0, 2],
            num_wgs,
        ));
    }
    // Mode 3: `to_fibers` permutation from `work_code` into `dst_fibers`.
    steps.push(Step::Dispatch(
        Kernel::WhirLde,
        vec![work_code, dst_fibers, err],
        [log_domain as u32, fold_k as u32, 0, 3],
        crate::groups64(n_domain)?,
    ));
    Ok(())
}

/// A VRAM-resident zero-knowledge WHIR round-0 oracle: the fiber codeword of `Z^ = f^ + x^N B^`
/// and the 50-byte (`400`-bit) `TurboSHAKE256` Merkle tree over
/// `(tree_nonce | salt_j | Z^|fiber_j | R^(y_j))` live in VRAM, alongside the GPU-evaluated
/// mask values `R^(y_j)`.
pub struct GpuWhirZkOracle {
    pub oracle: GpuWhirOracle,
    pub mask_values: Vec<Ext5>,
}

impl GpuWhirZkOracle {
    #[inline]
    pub fn root(&self) -> Digest {
        self.oracle.root()
    }

    #[inline]
    pub fn num_leaves(&self) -> usize {
        self.oracle.num_leaves()
    }

    #[inline]
    pub fn open_fp(&self, dev: &Device, indices: &[usize]) -> Result<(Vec<Fp>, Vec<Digest>), Error> {
        self.oracle.open_fp(dev, indices)
    }
}

impl Device {
    /// Compute the WHIR Reed–Solomon LDE of `coeffs` over `2^log_domain` points in `2^fold_k`
    /// fiber order (`fold_k = 0` yields `encode(coeffs, log_domain)[bit_reverse(j, log_domain)]`)
    /// and download the canonical `u64` words.
    pub fn whir_lde_words(&self, coeffs: &[u64], log_domain: usize, fold_k: usize) -> Result<Vec<u64>, Error> {
        let (n_domain, log_block) = check_whir_lde_shape(coeffs.len(), log_domain, fold_k)?;
        let in_bytes = words_as_bytes(coeffs);
        let cbuf = self.buffer(in_bytes.len() as u64)?;
        let work = self.buffer((n_domain * 8) as u64)?;
        let fibers = self.buffer((n_domain * 8) as u64)?;
        let err = self.buffer(8)?;
        let mut steps = vec![
            Step::Upload(&cbuf, in_bytes),
            Step::Upload(&err, &ERR_FLAG_INIT),
            Step::TimerStart,
        ];
        append_whir_lde_dispatches(&mut steps, &cbuf, &work, &fibers, &err, coeffs.len(), log_domain, log_block, fold_k)?;
        steps.push(Step::TimerStop);
        steps.push(Step::Download(&err, 0, 8));
        steps.push(Step::Download(&fibers, 0, (n_domain * 8) as u64));
        self.run_with(&steps, |slices| -> Result<Vec<u64>, Error> {
            check_err_flag(slices[0])?;
            Ok(copy_bytes_to_words(slices[1]))
        })?
    }

    /// Compute the WHIR Reed–Solomon LDE of `coeffs` over `2^log_domain` points, permute into
    /// contiguous `2^fold_k`-point fibers, and build the 50-byte (`400`-bit) `TurboSHAKE256`
    /// Merkle tree **entirely in VRAM** in a single submission (downloading only the 8-byte
    /// validation flag and the Merkle upper cap), bit-identical to `dsig-whir`.
    pub fn whir_lde_commit_words(
        &self,
        coeffs: &[u64],
        log_domain: usize,
        fold_k: usize,
    ) -> Result<GpuWhirOracle, Error> {
        let (n_domain, log_block) = check_whir_lde_shape(coeffs.len(), log_domain, fold_k)?;
        let leaves = 1usize << (log_domain - fold_k);
        let leaf_words = 1usize << fold_k;
        let in_bytes = words_as_bytes(coeffs);
        let cbuf = self.buffer(in_bytes.len() as u64)?;
        let work = self.buffer((n_domain * 8) as u64)?;
        let fibers = self.buffer((n_domain * 8) as u64)?;
        let err = self.buffer(8)?;
        let node_bytes = (2 * leaves * DIGEST_STRIDE_BYTES) as u64;
        let nodes = self.buffer(node_bytes)?;
        let cap_count = (2 * leaves).min(CAP_NODES);
        let cap_bytes = (cap_count * DIGEST_STRIDE_BYTES) as u64;

        let mut steps = vec![
            Step::Upload(&cbuf, in_bytes),
            Step::Upload(&err, &ERR_FLAG_INIT),
            Step::TimerStart,
        ];
        append_whir_lde_dispatches(&mut steps, &cbuf, &work, &fibers, &err, coeffs.len(), log_domain, log_block, fold_k)?;
        append_merkle_dispatches(&mut steps, &fibers, &nodes, leaves, leaf_words)?;
        steps.push(Step::TimerStop);
        steps.push(Step::Download(&err, 0, 8));
        steps.push(Step::Download(&nodes, 0, cap_bytes));

        let cap = self.run_with(&steps, |slices| -> Result<Vec<Digest>, Error> {
            check_err_flag(slices[0])?;
            Ok(unpack_digests(slices[1]))
        })??;
        drop(steps);
        let root = cap[1];
        let tree = GpuMerkleTree { buffer: nodes, leaves, root, cap };
        Ok(GpuWhirOracle { fibers, tree, log_domain, fold_k, is_ext: false })
    }

    /// [`Self::whir_lde_commit_words`] over canonical `Fp` coefficients.
    pub fn whir_lde_commit_fp(
        &self,
        coeffs: &[Fp],
        log_domain: usize,
        fold_k: usize,
    ) -> Result<GpuWhirOracle, Error> {
        self.with_fp_words(coeffs, |words| self.whir_lde_commit_words(words, log_domain, fold_k))
    }

    /// GPU-accelerated zero-knowledge WHIR round-0 commitment: computes the Reed–Solomon LDE of
    /// `coeffs` (`c_f || B`) on GPU (keeping the `fibers` buffer in VRAM for selective opens and
    /// folds), evaluates the 5 `Fp` limbs of the `Ext5` mask polynomial `mask_coeffs` (`R^(y_j)`)
    /// via GPU `WhirLde` (`fold_k = 0`), packs the ZK leaf rows
    /// `(tree_nonce | salt_j | Z^|fiber_j | R^(y_j))` on the host, and uploads them to build a
    /// VRAM-resident 50-byte (`400`-bit) `TurboSHAKE256` [`GpuMerkleTree`], bit-identical to
    /// `dsig_whir::commit` (`zk = true`).
    ///
    /// Note: unlike non-ZK [`Self::whir_lde_commit_words`] (which hashes directly from the
    /// VRAM-resident fiber buffer with zero host bounce), ZK leaf assembly downloads the fiber
    /// codeword and mask limbs to pack `tree_nonce` + per-leaf salts on CPU before Merkle upload.
    pub fn whir_lde_commit_zk_words(
        &self,
        coeffs: &[u64],
        mask_coeffs: &[Ext5],
        log_domain: usize,
        fold_k: usize,
        tree_nonce: [u8; 32],
        salts: &[[u8; 32]],
    ) -> Result<GpuWhirZkOracle, Error> {
        let (n_domain, log_block) = check_whir_lde_shape(coeffs.len(), log_domain, fold_k)?;
        let log_leaves = log_domain - fold_k;
        let leaves = 1usize << log_leaves;
        let width = 1usize << fold_k;
        if salts.len() != leaves {
            return Err(Error::Shape(format!("ZK WHIR salts len {} != {leaves} leaves", salts.len())));
        }
        if mask_coeffs.len() > leaves {
            return Err(Error::Shape(format!("ZK WHIR mask len {} exceeds {leaves} leaves", mask_coeffs.len())));
        }

        // 1. Compute `Z^` fibers on GPU (retaining `fibers` in VRAM for selective opens & folds).
        let in_bytes = words_as_bytes(coeffs);
        let cbuf = self.buffer(in_bytes.len() as u64)?;
        let work = self.buffer((n_domain * 8) as u64)?;
        let fibers = self.buffer((n_domain * 8) as u64)?;
        let err = self.buffer(8)?;
        let mut steps = vec![
            Step::Upload(&cbuf, in_bytes),
            Step::Upload(&err, &ERR_FLAG_INIT),
            Step::TimerStart,
        ];
        append_whir_lde_dispatches(&mut steps, &cbuf, &work, &fibers, &err, coeffs.len(), log_domain, log_block, fold_k)?;
        steps.push(Step::TimerStop);
        steps.push(Step::Download(&err, 0, 8));
        steps.push(Step::Download(&fibers, 0, (n_domain * 8) as u64));
        let host_fibers = self.run_with(&steps, |slices| -> Result<Vec<u64>, Error> {
            check_err_flag(slices[0])?;
            Ok(copy_bytes_to_words(slices[1]))
        })??;
        drop(steps);
        drop(work);
        drop(cbuf);
        drop(err);

        // 2. Evaluate the 5 base limbs of `R^(y_j) = encode(&mask_coeffs, log_leaves)[bit_reverse(j)]` on GPU.
        let mask_values = if mask_coeffs.is_empty() {
            vec![Ext5::ZERO; leaves]
        } else {
            let mut limbs_out: [Vec<u64>; 5] = Default::default();
            for (c, slot) in limbs_out.iter_mut().enumerate() {
                let limb_coeffs: Vec<u64> = mask_coeffs.iter().map(|e| e.0[c].value()).collect();
                *slot = self.whir_lde_words(&limb_coeffs, log_leaves, 0)?;
            }
            par::map_range(leaves, 1 << 12, |j| {
                Ext5(core::array::from_fn(|c| {
                    Fp::from_canonical(limbs_out[c][j]).expect("device mask LDE limb is canonical")
                }))
            })
        };

        // 3. Assemble ZK leaf rows and build the 50-byte VRAM-resident Merkle tree on GPU.
        let zk_rows = pack_zk_whir_leaf_words(&tree_nonce, salts, &host_fibers, &mask_values, width);
        let tree = self.merkle_tree_resident_words(&zk_rows, width + ZK_WHIR_LEAF_OVERHEAD_WORDS)?;
        Ok(GpuWhirZkOracle {
            oracle: GpuWhirOracle { fibers, tree, log_domain, fold_k, is_ext: false },
            mask_values,
        })
    }

    /// [`Self::whir_lde_commit_zk_words`] over canonical `Fp` coefficients.
    pub fn whir_lde_commit_zk_fp(
        &self,
        coeffs: &[Fp],
        mask_coeffs: &[Ext5],
        log_domain: usize,
        fold_k: usize,
        tree_nonce: [u8; 32],
        salts: &[[u8; 32]],
    ) -> Result<GpuWhirZkOracle, Error> {
        self.with_fp_words(coeffs, |words| {
            self.whir_lde_commit_zk_words(words, mask_coeffs, log_domain, fold_k, tree_nonce, salts)
        })
    }

    /// Fold all `2^(log_domain - fold_k)` fibers of a VRAM-resident [`GpuWhirOracle`] by `r`
    /// (`r.len() == oracle.fold_k`), returning the folded `Ext5` evaluations.
    pub fn whir_fold_oracle(&self, oracle: &GpuWhirOracle, r: &[Ext5]) -> Result<Vec<Ext5>, Error> {
        let total_cells = 1usize << oracle.log_domain;
        let leaves = check_whir_fold_shape(total_cells, oracle.log_domain, oracle.fold_k, r.len())?;
        let pwords = pack_fold_params(oracle.log_domain, oracle.fold_k, r);
        let pbytes = words_as_bytes(&pwords);
        let pbuf = self.buffer(pbytes.len() as u64)?;
        let out_bytes = (leaves * 40) as u64;
        let obuf = self.buffer(out_bytes)?;
        let err = self.buffer(8)?;
        let half0 = 1usize << (oracle.fold_k - 1);
        let fibers_per_wg = 64 / half0;
        let groups = crate::to_u32(leaves.div_ceil(fibers_per_wg), "whir fold workgroups")?;
        let flags = oracle.is_ext as u32;
        let steps = [
            Step::Upload(&pbuf, pbytes),
            Step::TimerStart,
            Step::Dispatch(
                Kernel::WhirFold,
                vec![&oracle.fibers, &pbuf, &obuf, &err],
                [crate::to_u32(leaves, "leaves")?, oracle.fold_k as u32, flags, 0],
                groups,
            ),
            Step::TimerStop,
            Step::Download(&obuf, 0, out_bytes),
        ];
        self.run_with(&steps, |slices| decode_ext5_slice(slices[0]))
    }

    /// Standalone GPU WHIR fold over host `Fp` fiber words (validated `< p` on device).
    pub fn whir_fold_fp_words(&self, fibers: &[u64], log_domain: usize, fold_k: usize, r: &[Ext5]) -> Result<Vec<Ext5>, Error> {
        let leaves = check_whir_fold_shape(fibers.len(), log_domain, fold_k, r.len())?;
        let fbytes = words_as_bytes(fibers);
        let fbuf = self.buffer(fbytes.len() as u64)?;
        let pwords = pack_fold_params(log_domain, fold_k, r);
        let pbytes = words_as_bytes(&pwords);
        let pbuf = self.buffer(pbytes.len() as u64)?;
        let out_bytes = (leaves * 40) as u64;
        let obuf = self.buffer(out_bytes)?;
        let err = self.buffer(8)?;
        let half0 = 1usize << (fold_k - 1);
        let fibers_per_wg = 64 / half0;
        let groups = crate::to_u32(leaves.div_ceil(fibers_per_wg), "whir fold workgroups")?;
        let steps = [
            Step::Upload(&fbuf, fbytes),
            Step::Upload(&pbuf, pbytes),
            Step::Upload(&err, &ERR_FLAG_INIT),
            Step::TimerStart,
            Step::Dispatch(
                Kernel::WhirFold,
                vec![&fbuf, &pbuf, &obuf, &err],
                [crate::to_u32(leaves, "leaves")?, fold_k as u32, 2, 0],
                groups,
            ),
            Step::TimerStop,
            Step::Download(&err, 0, 8),
            Step::Download(&obuf, 0, out_bytes),
        ];
        self.run_with(&steps, |slices| {
            check_err_flag(slices[0])?;
            Ok(decode_ext5_slice(slices[1]))
        })?
    }

    /// Standalone GPU WHIR fold over host `Ext5` fibers.
    pub fn whir_fold_ext5(&self, fibers: &[Ext5], log_domain: usize, fold_k: usize, r: &[Ext5]) -> Result<Vec<Ext5>, Error> {
        let leaves = check_whir_fold_shape(fibers.len(), log_domain, fold_k, r.len())?;
        let mut fwords = Vec::with_capacity(fibers.len() * 5);
        for e in fibers {
            fwords.extend_from_slice(&e.0.map(Fp::value));
        }
        let fbytes = words_as_bytes(&fwords);
        let fbuf = self.buffer(fbytes.len() as u64)?;
        let pwords = pack_fold_params(log_domain, fold_k, r);
        let pbytes = words_as_bytes(&pwords);
        let pbuf = self.buffer(pbytes.len() as u64)?;
        let out_bytes = (leaves * 40) as u64;
        let obuf = self.buffer(out_bytes)?;
        let err = self.buffer(8)?;
        let half0 = 1usize << (fold_k - 1);
        let fibers_per_wg = 64 / half0;
        let groups = crate::to_u32(leaves.div_ceil(fibers_per_wg), "whir fold workgroups")?;
        let steps = [
            Step::Upload(&fbuf, fbytes),
            Step::Upload(&pbuf, pbytes),
            Step::TimerStart,
            Step::Dispatch(
                Kernel::WhirFold,
                vec![&fbuf, &pbuf, &obuf, &err],
                [crate::to_u32(leaves, "leaves")?, fold_k as u32, 1, 0],
                groups,
            ),
            Step::TimerStop,
            Step::Download(&obuf, 0, out_bytes),
        ];
        self.run_with(&steps, |slices| decode_ext5_slice(slices[0]))
    }
}
