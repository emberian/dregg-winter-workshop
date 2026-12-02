//! Batched GPU WHIR Reed–Solomon low-degree extension (`encode` + `into_fibers`), VRAM-resident
//! fiber Merkle commitment, selective Octopus fiber openings, and `Ext5` fiber folding
//! (`fold_fiber`), bit-identical to `dsig_whir::domain` and `dsig_field::merkle`.

use dsig_field::ext5::Ext5;
use dsig_field::fp::{Fp, TWO_ADICITY};
use dsig_field::keccak::Digest32;

use crate::merkle::{
    DIGEST32_STRIDE_BYTES, GpuSaltedMerkleTree, append_salted_merkle_dispatches, octopus_sibling_nodes,
    unpack_digests32,
};
use crate::{Buffer, Device, ERR_FLAG_INIT, Error, Kernel, Step, check_err_flag, copy_bytes_to_words, words_as_bytes};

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

/// A VRAM-resident WHIR Reed–Solomon fiber codeword paired with its 32-byte tree-salted,
/// index-tweaked VRAM-resident Merkle tree.
pub struct GpuWhirOracle {
    /// Contiguous fiber evaluations (`2^log_domain` `Fp` or `Ext5` cells) resident in VRAM.
    pub fibers: Buffer,
    /// Heap-ordered 32-byte salted `TurboSHAKE256` Merkle tree over the `2^(log_domain - fold_k)` fibers.
    pub tree: GpuSaltedMerkleTree,
    pub log_domain: usize,
    pub fold_k: usize,
    pub is_ext: bool,
}

impl GpuWhirOracle {
    #[inline]
    pub fn root(&self) -> Digest32 {
        self.tree.root()
    }

    #[inline]
    pub fn salt(&self) -> Digest32 {
        self.tree.salt()
    }

    #[inline]
    pub fn num_leaves(&self) -> usize {
        self.tree.num_leaves()
    }

    /// Open `indices` (sorted, strictly increasing) from a base-field (`Fp`) WHIR oracle in a
    /// single PCIe gather submission, returning `(opened_fiber_cells, deduplicated_siblings)`.
    pub fn open_fp(&self, dev: &Device, indices: &[usize]) -> Result<(Vec<Fp>, Vec<Digest32>), Error> {
        if self.is_ext {
            return Err(Error::Shape("oracle holds Ext5 fibers; use open_ext5".into()));
        }
        if indices.is_empty() {
            return Ok((Vec::new(), Vec::new()));
        }
        let width = 1usize << self.fold_k;
        let fiber_bytes = (width * 8) as u64;
        let fiber_offsets: Vec<u64> = indices.iter().map(|&j| (j as u64) * fiber_bytes).collect();
        let sib_nodes = octopus_sibling_nodes(self.tree.leaves, indices);
        let sib_offsets: Vec<u64> = sib_nodes.iter().map(|&n| (n * DIGEST32_STRIDE_BYTES) as u64).collect();
        let steps = [
            Step::DownloadGather(&self.fibers, &fiber_offsets, fiber_bytes),
            Step::DownloadGather(&self.tree.buffer, &sib_offsets, DIGEST32_STRIDE_BYTES as u64),
        ];
        dev.run_with(&steps, |slices| {
            let words = copy_bytes_to_words(slices[0]);
            let fps = words.into_iter().map(|w| Fp::from_canonical(w).expect("device fiber word is canonical")).collect();
            let sibs = unpack_digests32(slices[1]);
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

impl Device {
    /// Compute the WHIR Reed–Solomon LDE of `coeffs` over `2^log_domain` points, permute into
    /// contiguous `2^fold_k`-point fibers, and build the 32-byte tree-salted, index-tweaked
    /// `TurboSHAKE256` Merkle tree **entirely in VRAM** in a single submission (downloading only
    /// the 8-byte validation flag and the Merkle upper cap), bit-identical to `dsig-whir`.
    pub fn whir_lde_commit_words(
        &self,
        coeffs: &[u64],
        log_domain: usize,
        fold_k: usize,
        tree_salt: Digest32,
    ) -> Result<GpuWhirOracle, Error> {
        let (n_domain, log_block) = check_whir_lde_shape(coeffs.len(), log_domain, fold_k)?;
        let leaves = 1usize << (log_domain - fold_k);
        let leaf_words = 1usize << fold_k;
        let in_bytes = words_as_bytes(coeffs);
        let cbuf = self.buffer(in_bytes.len() as u64)?;
        let work = self.buffer((n_domain * 8) as u64)?;
        let fibers = self.buffer((n_domain * 8) as u64)?;
        let err = self.buffer(8)?;
        let node_bytes = (2 * leaves * DIGEST32_STRIDE_BYTES) as u64;
        let nodes = self.buffer(node_bytes)?;
        let cap_count = (2 * leaves).min(CAP_NODES);
        let cap_bytes = (cap_count * DIGEST32_STRIDE_BYTES) as u64;

        let mut steps = vec![
            Step::Upload(&cbuf, in_bytes),
            Step::Upload(&err, &ERR_FLAG_INIT),
            Step::Upload(&nodes, &tree_salt),
            Step::TimerStart,
        ];
        append_whir_lde_dispatches(&mut steps, &cbuf, &work, &fibers, &err, coeffs.len(), log_domain, log_block, fold_k)?;
        append_salted_merkle_dispatches(&mut steps, &fibers, &nodes, leaves, leaf_words)?;
        steps.push(Step::TimerStop);
        steps.push(Step::Download(&err, 0, 8));
        steps.push(Step::Download(&nodes, 0, cap_bytes));

        let cap = self.run_with(&steps, |slices| -> Result<Vec<Digest32>, Error> {
            check_err_flag(slices[0])?;
            Ok(unpack_digests32(slices[1]))
        })??;
        drop(steps);
        let root = cap[1];
        let tree = GpuSaltedMerkleTree { buffer: nodes, leaves, salt: tree_salt, root, cap };
        Ok(GpuWhirOracle { fibers, tree, log_domain, fold_k, is_ext: false })
    }

    /// [`Self::whir_lde_commit_words`] over canonical `Fp` coefficients.
    pub fn whir_lde_commit_fp(
        &self,
        coeffs: &[Fp],
        log_domain: usize,
        fold_k: usize,
        tree_salt: Digest32,
    ) -> Result<GpuWhirOracle, Error> {
        self.with_fp_words(coeffs, |words| self.whir_lde_commit_words(words, log_domain, fold_k, tree_salt))
    }

    /// GPU-accelerated round-0 commitment for a shipped non-ZK [`dsig_whir::WhirParams`], matching
    /// [`dsig_whir::commit`] bit-for-bit (`Commitment.root`) while keeping the fiber codeword and
    /// 32-byte salted Merkle tree resident in VRAM.
    pub fn commit_whir_round0(
        &self,
        params: &dsig_whir::WhirParams,
        evals: &[Fp],
    ) -> Result<(dsig_whir::Commitment, GpuWhirOracle), Error> {
        if params.zk() {
            return Err(Error::Unsupported("commit_whir_round0 currently accelerates non-ZK WHIR round 0"));
        }
        let expected = 1usize << params.num_vars();
        if evals.len() != expected {
            return Err(Error::Shape(format!("evals len {} != 2^{}", evals.len(), params.num_vars())));
        }
        let mut coeffs = evals.to_vec();
        dsig_whir::domain::mobius(&mut coeffs);
        let r0 = params.schedule.rounds[0];
        let tree_salt = dsig_whir::merkle::derive_salt0(&params.descriptor());
        let oracle = self.whir_lde_commit_fp(&coeffs, r0.log_domain, r0.fold_vars, tree_salt)?;
        let commitment = dsig_whir::Commitment { root: oracle.root(), tree_nonce: None };
        Ok((commitment, oracle))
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
