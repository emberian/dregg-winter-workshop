//! The sidecar's prime-field BaseFold commitment on the GPU ([`dsig_sidecar::accel`]), bit for
//! bit the host prover's: Montgomery products on 32-bit limbs (`shaders/include/montfp.glsl`,
//! the same fully reduced `a b R^-1 mod p` as `MontFp`), the DIF layers of the elliptic-curve FFT
//! (or circle) domain with its twiddles resident in VRAM, the leaf messages assembled from the
//! canonical bytes of the codeword, the mask codeword and the salts, and the TurboSHAKE256 tree.
//! The codewords stay on the device: a commitment downloads its root, an opening its queried
//! fibers, mask scalars and Octopus siblings.
//!
//! A codeword larger than one buffer is split into chunks of `2^25` base elements (1 GiB at
//! 256 bits, within AMDVLK's 2 GiB per allocation): every butterfly of the live layers and every
//! leaf lies inside one chunk, because a codeword of `2^live` coefficients is replicated across
//! the domain and only its `live` lowest layers run.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;
use std::time::Instant;

use dsig_sidecar::accel::{CommitJob, DeviceField, DeviceOpening};

use crate::merkle::{check_open_indices, octopus_sibling_nodes};
use crate::{Buffer, Device, Error, Kernel, Step, to_u32, words_as_bytes};

/// Base elements of one codeword buffer, log2.
const CHUNK_LOG: usize = 25;
/// Bytes of one twiddle upload job.
const UPLOAD_BYTES: usize = 256 << 20;

/// The kernels of one field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FieldKernels {
    /// 32-bit limbs per element.
    limbs32: usize,
    ops: Kernel,
    layer: Kernel,
    leaf: Kernel,
}

/// The fields the kernels are compiled for.
fn kernels_for(field: &DeviceField) -> Result<FieldKernels, Error> {
    const P25519: [u64; 4] = [0xffff_ffff_ffff_ffed, u64::MAX, u64::MAX, 0x7fff_ffff_ffff_ffff];
    if field.modulus == P25519 {
        return Ok(FieldKernels {
            limbs32: 8,
            ops: Kernel::SidecarFpOpsFp25519,
            layer: Kernel::SidecarEcfftLayerFp25519,
            leaf: Kernel::SidecarLeafFp25519,
        });
    }
    Err(Error::Unsupported("no sidecar kernels for this field (compiled: 2^255 - 19)"))
}

/// Element-wise operations of `shaders/sidecar_fp_ops.comp` on Montgomery words of `field`
/// (`a`, `b` of equal length): `op` 0 product, 1 sum, 2 difference, 3 canonical value of `a`,
/// 4 `a b^iters`. Returns the result words and the kernel time.
pub fn fp_ops(dev: &Device, field: &DeviceField, op: u32, a: &[u64], b: &[u64], iters: u32) -> Result<(Vec<u64>, f64), Error> {
    let k = kernels_for(field)?;
    let limbs = k.limbs32 / 2;
    if a.len() != b.len() || !a.len().is_multiple_of(limbs) || a.is_empty() || op > 4 {
        return Err(Error::Shape("fp_ops takes two equal whole-element word slices and op 0..=4".into()));
    }
    let n = a.len() / limbs;
    let bytes = (a.len() * 8) as u64;
    let (ba, bb, bo) = (dev.buffer(bytes)?, dev.buffer(bytes)?, dev.buffer(bytes)?);
    let out = dev.run_with(
        &[
            Step::Upload(&ba, words_as_bytes(a)),
            Step::Upload(&bb, words_as_bytes(b)),
            Step::TimerStart,
            Step::Dispatch(k.ops, vec![&ba, &bb, &bo], [to_u32(n, "elements")?, op, iters, 0], groups(dev, n)?),
            Step::TimerStop,
            Step::Download(&bo, 0, bytes),
        ],
        |s| crate::copy_bytes_to_words(s[0]),
    )?;
    Ok((out, dev.last_kernel_ms().unwrap_or(0.0)))
}

/// Workgroups of 64 for `threads` items, capped (the kernels stride over the rest).
fn groups(dev: &Device, threads: usize) -> Result<u32, Error> {
    let cap = (dev.info().max_work_group_count_x as usize).clamp(1, 65535);
    to_u32(threads.div_ceil(64).clamp(1, cap), "workgroups")
}

/// A domain's twiddles in VRAM, one buffer per layer.
struct ResidentDomain {
    log_size: usize,
    tw0: Vec<Buffer>,
    /// `None` for a symmetric domain.
    tw1: Option<Vec<Buffer>>,
}

/// What the commitments of one [`GpuBaseFold`] ran.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct BaseFoldGpuStats {
    pub commits: u64,
    /// Device time of the encodes and trees (GPU timestamps).
    pub kernel_ms: f64,
    /// Wall time of the uploads (coefficients, masks, salts, and twiddles once per domain).
    pub upload_ms: f64,
    pub upload_bytes: u64,
    pub openings: u64,
    pub open_ms: f64,
}

/// The sidecar's BaseFold kernels on one device, with each domain's twiddles uploaded once.
pub struct GpuBaseFold {
    dev: Rc<Device>,
    domains: RefCell<HashMap<usize, Rc<ResidentDomain>>>,
    stats: RefCell<BaseFoldGpuStats>,
}

/// A committed codeword in VRAM (and its mask codeword and tree).
pub struct GpuCodeword {
    dev: Rc<Device>,
    limbs32: usize,
    chunks: Vec<Buffer>,
    chunk_scalars: usize,
    slots: usize,
    fiber_log: usize,
    mask: Option<(Buffer, usize)>,
    nodes: Buffer,
    leaves: usize,
    digest_bytes: usize,
    root: Vec<u8>,
}

impl GpuBaseFold {
    pub fn new(dev: Rc<Device>) -> Self {
        Self { dev, domains: RefCell::new(HashMap::new()), stats: RefCell::new(BaseFoldGpuStats::default()) }
    }

    pub fn stats(&self) -> BaseFoldGpuStats {
        *self.stats.borrow()
    }

    fn resident_domain(&self, job: &CommitJob<'_>) -> Result<Rc<ResidentDomain>, Error> {
        if let Some(d) = self.domains.borrow().get(&job.domain.key) {
            return Ok(d.clone());
        }
        let t = Instant::now();
        let mut bytes = 0u64;
        let mut upload = |layers: &[&[u64]]| -> Result<Vec<Buffer>, Error> {
            layers
                .iter()
                .map(|w| {
                    let data = words_as_bytes(w);
                    let buf = self.dev.buffer(data.len().max(8) as u64)?;
                    for (k, part) in data.chunks(UPLOAD_BYTES).enumerate() {
                        self.dev.run_with(&[Step::UploadAt(&buf, (k * UPLOAD_BYTES) as u64, part)], |_| ())?;
                    }
                    bytes += data.len() as u64;
                    Ok(buf)
                })
                .collect()
        };
        let tw0 = upload(&job.domain.tw0)?;
        let tw1 = job.domain.tw1.as_ref().map(|t| upload(t)).transpose()?;
        let d = Rc::new(ResidentDomain { log_size: job.domain.log_size, tw0, tw1 });
        let mut st = self.stats.borrow_mut();
        st.upload_ms += t.elapsed().as_secs_f64() * 1e3;
        st.upload_bytes += bytes;
        self.domains.borrow_mut().insert(job.domain.key, d.clone());
        Ok(d)
    }

    /// The encoding of `2^live` scalars (`slots` elements each, already in `bufs` block 0 of
    /// chunk 0) replicated over `bufs` and run through layers `layer + live - 1 .. layer`.
    #[allow(clippy::too_many_arguments)]
    fn encode_steps<'a>(
        dom: &'a ResidentDomain,
        k: FieldKernels,
        dev: &Device,
        bufs: &'a [Buffer],
        chunk_scalars: usize,
        slots: usize,
        live: usize,
        layer: usize,
        steps: &mut Vec<Step<'a>>,
    ) -> Result<(), Error> {
        let block_bytes = ((slots << live) * k.limbs32 * 4) as u64;
        let chunk_bytes = ((slots * chunk_scalars) * k.limbs32 * 4) as u64;
        for (c, buf) in bufs.iter().enumerate() {
            let mut off = if c == 0 { block_bytes } else { 0 };
            while off < chunk_bytes {
                steps.push(Step::Copy(&bufs[0], 0, buf, off, block_bytes));
                off += block_bytes;
            }
        }
        for h in (0..live).rev() {
            let l = layer + h;
            let t0 = dom.tw0.get(l).ok_or_else(|| Error::Shape(format!("the domain has no twiddles at layer {l}")))?;
            let t1 = match &dom.tw1 {
                Some(t) => &t[l],
                None => t0,
            };
            let threads = (chunk_scalars / 2) * slots;
            for c in 0..bufs.len() {
                let tw_off = (c * chunk_scalars) >> (h + 1);
                let push = [h as u32, to_u32(tw_off, "twiddle offset")?, to_u32(threads, "threads")?, slots as u32, dom.tw1.is_none() as u32, 0, 0, 0];
                steps.push(Step::Dispatch8(k.layer, vec![&bufs[c], t0, t1], push, groups(dev, threads)?));
            }
        }
        Ok(())
    }

    /// Commit `job` ([`dsig_sidecar::accel::CommitJob`]).
    pub fn commit(&self, job: &CommitJob<'_>) -> Result<GpuCodeword, Error> {
        let k = kernels_for(&job.field)?;
        let limbs = k.limbs32 / 2;
        let dom = self.resident_domain(job)?;
        let shape = |s: &str| Error::Shape(format!("sidecar commit: {s}"));
        if job.layer >= dom.log_size || job.slots == 0 || !(1..=2).contains(&job.slots) {
            return Err(shape("layer or slots"));
        }
        let n_scalars = 1usize << (dom.log_size - job.layer);
        let elem_words = job.slots * limbs;
        if job.coeffs.is_empty() || !job.coeffs.len().is_multiple_of(elem_words) {
            return Err(shape("coefficients are not whole scalars"));
        }
        let c_scalars = job.coeffs.len() / elem_words;
        if !c_scalars.is_power_of_two() || c_scalars > n_scalars {
            return Err(shape("coefficient count"));
        }
        let live = c_scalars.trailing_zeros() as usize;
        let chunk_scalars = n_scalars.min((1usize << CHUNK_LOG) / job.slots);
        if live > chunk_scalars.trailing_zeros() as usize || job.fiber_log > chunk_scalars.trailing_zeros() as usize {
            return Err(shape("a block wider than one chunk"));
        }
        let leaves = n_scalars >> job.fiber_log;
        if leaves < 2 || job.digest_bytes != 32 || !job.salt_bytes.is_multiple_of(8) || job.salts.len() != leaves * job.salt_bytes {
            return Err(shape("leaves, digest width (32 bytes) or salts"));
        }
        let elem_bytes = (k.limbs32 * 4) as u64;
        let chunk_bytes = (chunk_scalars * job.slots) as u64 * elem_bytes;
        let chunks: Vec<Buffer> = (0..n_scalars / chunk_scalars).map(|_| self.dev.buffer(chunk_bytes)).collect::<Result<_, _>>()?;
        let mask = if job.mask.is_empty() {
            None
        } else {
            let mw = job.mask_slots * limbs;
            if job.mask_slots == 0 || !job.mask.len().is_multiple_of(mw) {
                return Err(shape("mask is not whole scalars"));
            }
            let m_scalars = job.mask.len() / mw;
            if !m_scalars.is_power_of_two() || m_scalars > leaves || leaves * job.mask_slots > 1 << CHUNK_LOG {
                return Err(shape("mask size"));
            }
            Some((self.dev.buffer(leaves as u64 * job.mask_slots as u64 * elem_bytes)?, m_scalars.trailing_zeros() as usize))
        };
        let salts = self.dev.buffer(job.salts.len().max(8) as u64)?;
        let digest_words = job.digest_bytes / 8;
        let nodes = self.dev.buffer((2 * leaves * digest_words * 8) as u64)?;

        let t = Instant::now();
        let mut up = vec![Step::Upload(&chunks[0], words_as_bytes(job.coeffs))];
        if let Some((m, _)) = &mask {
            up.push(Step::Upload(m, words_as_bytes(job.mask)));
        }
        if !job.salts.is_empty() {
            up.push(Step::Upload(&salts, job.salts));
        }
        self.dev.run_with(&up, |_| ())?;
        let upload_ms = t.elapsed().as_secs_f64() * 1e3;

        let mut steps = vec![Step::TimerStart];
        Self::encode_steps(&dom, k, &self.dev, &chunks, chunk_scalars, job.slots, live, job.layer, &mut steps)?;
        if let Some((m, m_live)) = &mask {
            Self::encode_steps(&dom, k, &self.dev, std::slice::from_ref(m), leaves, job.mask_slots, *m_live, job.layer + job.fiber_log, &mut steps)?;
        }
        let mask_buf = mask.as_ref().map_or(&salts, |(m, _)| m);
        let chunk_leaves = chunk_scalars >> job.fiber_log;
        for (c, buf) in chunks.iter().enumerate() {
            let push = [
                to_u32(c * chunk_leaves, "leaf offset")?,
                to_u32(chunk_leaves, "leaves")?,
                to_u32(leaves, "leaves")?,
                to_u32(job.slots << job.fiber_log, "fiber")?,
                if mask.is_some() { job.mask_slots as u32 } else { 0 },
                (job.salt_bytes / 8) as u32,
                job.prefix as u32,
                digest_words as u32,
            ];
            steps.push(Step::Dispatch8(k.leaf, vec![buf, mask_buf, &salts, &nodes], push, groups(&self.dev, chunk_leaves)?));
        }
        let mut width = leaves / 2;
        while width >= 1 {
            let push = [to_u32(width, "level")?, to_u32(width, "level")?, digest_words as u32, 0];
            steps.push(Step::Dispatch(Kernel::SidecarNode, vec![&nodes], push, groups(&self.dev, width)?));
            width /= 2;
        }
        steps.push(Step::TimerStop);
        steps.push(Step::Download(&nodes, (digest_words * 8) as u64, job.digest_bytes as u64));
        let root = self.dev.run_with(&steps, |s| s[0].to_vec())?;
        drop(steps);
        let mut st = self.stats.borrow_mut();
        st.commits += 1;
        st.kernel_ms += self.dev.last_kernel_ms().unwrap_or(0.0);
        st.upload_ms += upload_ms;
        st.upload_bytes += (job.coeffs.len() * 8 + job.mask.len() * 8 + job.salts.len()) as u64;
        drop(st);
        Ok(GpuCodeword {
            dev: self.dev.clone(),
            limbs32: k.limbs32,
            chunks,
            chunk_scalars,
            slots: job.slots,
            fiber_log: job.fiber_log,
            mask: mask.map(|(m, _)| (m, job.mask_slots)),
            nodes,
            leaves,
            digest_bytes: job.digest_bytes,
            root,
        })
    }

    /// [`GpuCodeword::open`], counted in this accelerator's stats.
    pub fn open(&self, cw: &GpuCodeword, leaves: &[usize]) -> Result<DeviceOpening, Error> {
        let t = Instant::now();
        let o = cw.open(leaves)?;
        let mut st = self.stats.borrow_mut();
        st.openings += 1;
        st.open_ms += t.elapsed().as_secs_f64() * 1e3;
        Ok(o)
    }
}

impl GpuCodeword {
    pub fn root(&self) -> &[u8] {
        &self.root
    }

    /// The fibers, mask scalars and Octopus siblings of the sorted unique `leaves`.
    pub fn open(&self, leaves: &[usize]) -> Result<DeviceOpening, Error> {
        check_open_indices(self.leaves, leaves)?;
        let elem_bytes = (self.limbs32 * 4) as u64;
        let fiber_bytes = ((self.slots << self.fiber_log) as u64) * elem_bytes;
        let chunk_leaves = self.chunk_scalars >> self.fiber_log;
        let mut per_chunk: Vec<Vec<u64>> = vec![Vec::new(); self.chunks.len()];
        for &l in leaves {
            per_chunk[l / chunk_leaves].push((l % chunk_leaves) as u64 * fiber_bytes);
        }
        let sib = octopus_sibling_nodes(self.leaves, leaves);
        let dw = (self.digest_bytes / 8 * 8) as u64;
        let sib_offsets: Vec<u64> = sib.iter().map(|&n| n as u64 * dw).collect();
        let mask_offsets: Vec<u64> = match &self.mask {
            Some((_, ms)) => leaves.iter().map(|&l| (l * ms) as u64 * elem_bytes).collect(),
            None => Vec::new(),
        };
        let mut steps: Vec<Step<'_>> = Vec::new();
        for (c, offs) in per_chunk.iter().enumerate() {
            steps.push(Step::DownloadGather(&self.chunks[c], offs, fiber_bytes));
        }
        if let Some((m, ms)) = &self.mask {
            steps.push(Step::DownloadGather(m, &mask_offsets, *ms as u64 * elem_bytes));
        }
        steps.push(Step::DownloadGather(&self.nodes, &sib_offsets, self.digest_bytes as u64));
        let nc = self.chunks.len();
        let has_mask = self.mask.is_some();
        self.dev.run_with(&steps, |s| {
            let mut fibers = Vec::with_capacity(leaves.len() * (fiber_bytes as usize / 8));
            for part in &s[..nc] {
                fibers.extend(crate::copy_bytes_to_words(part));
            }
            let mask = if has_mask { crate::copy_bytes_to_words(s[nc]) } else { Vec::new() };
            let siblings = s[nc + has_mask as usize].to_vec();
            DeviceOpening { fibers, mask, siblings }
        })
    }
}
