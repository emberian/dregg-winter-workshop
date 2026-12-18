//! The sidecar's prime-field BaseFold commitment on the GPU ([`dsig_sidecar::accel`]), bit for
//! bit the host prover's: products on 32-bit limbs (`shaders/include/montfp.glsl`) of the words
//! `MontFp` holds, in the same form on the host and the device (2^255 - 19: the canonical value,
//! reduced by the special form; BLS12-381: Montgomery form), so nothing converts at the
//! boundary; the DIF layers of the elliptic-curve FFT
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

use dsig_sidecar::PrimeField;
use dsig_sidecar::accel::{CommitBytes, CommitJob, CommitShape, DeviceField, DeviceOpening, DomainSource, DomainWords, EcfftWords, FormTerm, GkrJob, PairWeights};

use crate::merkle::{check_open_indices, octopus_sibling_nodes};
use crate::{Buffer, Device, DeviceCache, Error, Kernel, Step, to_u32, u32s_as_bytes, words_as_bytes};

/// Base elements of one codeword buffer, log2.
const CHUNK_LOG: usize = 25;
/// Bytes of one twiddle upload job.
const UPLOAD_BYTES: usize = 256 << 20;

/// The kernels of one field.
#[derive(Clone, Copy)]
struct FieldKernels {
    /// 32-bit limbs per element.
    limbs32: usize,
    ops: Kernel,
    layer: Kernel,
    /// Three layers a pass.
    radix8: Kernel,
    leaf: Kernel,
    gkr_weights: Kernel,
    gkr_phase: Kernel,
    gkr_fold: Kernel,
    gkr_eval: Kernel,
    gkr_combine: Kernel,
    ecfft_points: Kernel,
    ecfft_psi: Kernel,
    tile: Kernel,
    form_term: Kernel,
    axpy: Kernel,
    /// Base elements of one shared-memory tile of `tile`.
    tile_elems: usize,
    /// `a + b` on the host (the GKR's partial sums; the same in either form).
    add_rows: fn(&[u64], usize) -> Result<Vec<u64>, Error>,
}

/// The fields the kernels are compiled for.
fn kernels_for(field: &DeviceField) -> Result<FieldKernels, Error> {
    const P25519: [u64; 4] = [0xffff_ffff_ffff_ffed, u64::MAX, u64::MAX, 0x7fff_ffff_ffff_ffff];
    if field.modulus == P25519 {
        return Ok(FieldKernels {
            limbs32: 8,
            ops: Kernel::SidecarFpOpsFp25519,
            layer: Kernel::SidecarEcfftLayerFp25519,
            radix8: Kernel::SidecarEcfftRadix8Fp25519,
            leaf: Kernel::SidecarLeafFp25519,
            gkr_weights: Kernel::SidecarGkrWeightsFp25519,
            gkr_phase: Kernel::SidecarGkrPhaseFp25519,
            gkr_fold: Kernel::SidecarGkrFoldFp25519,
            gkr_eval: Kernel::SidecarGkrEvalFp25519,
            gkr_combine: Kernel::SidecarGkrCombineFp25519,
            ecfft_points: Kernel::SidecarEcfftPointsFp25519,
            ecfft_psi: Kernel::SidecarEcfftPsiFp25519,
            tile: Kernel::SidecarEcfftTileFp25519,
            form_term: Kernel::SidecarFormTermFp25519,
            axpy: Kernel::SidecarAxpyFp25519,
            tile_elems: 1024,
            add_rows: add_rows::<dsig_sidecar::fields::Fp25519>,
        });
    }
    const PBLS381: [u64; 6] = [
        0xb9fe_ffff_ffff_aaab,
        0x1eab_fffe_b153_ffff,
        0x6730_d2a0_f6b0_f624,
        0x6477_4b84_f385_12bf,
        0x4b1b_a7b6_434b_acd7,
        0x1a01_11ea_397f_e69a,
    ];
    if field.modulus == PBLS381 {
        return Ok(FieldKernels {
            limbs32: 12,
            ops: Kernel::SidecarFpOpsBls381,
            layer: Kernel::SidecarEcfftLayerBls381,
            radix8: Kernel::SidecarEcfftRadix8Bls381,
            leaf: Kernel::SidecarLeafBls381,
            gkr_weights: Kernel::SidecarGkrWeightsBls381,
            gkr_phase: Kernel::SidecarGkrPhaseBls381,
            gkr_fold: Kernel::SidecarGkrFoldBls381,
            gkr_eval: Kernel::SidecarGkrEvalBls381,
            gkr_combine: Kernel::SidecarGkrCombineBls381,
            ecfft_points: Kernel::SidecarEcfftPointsBls381,
            ecfft_psi: Kernel::SidecarEcfftPsiBls381,
            tile: Kernel::SidecarEcfftTileBls381,
            form_term: Kernel::SidecarFormTermBls381,
            axpy: Kernel::SidecarAxpyBls381,
            tile_elems: 512,
            add_rows: add_rows::<dsig_sidecar::fields::FpBls381>,
        });
    }
    Err(Error::Unsupported("no sidecar kernels for this field (compiled: 2^255 - 19, BLS12-381)"))
}

/// The elementwise sum of `rows` equal rows of words of `F` (either form: a sum is the same).
fn add_rows<F: PrimeField>(w: &[u64], rows: usize) -> Result<Vec<u64>, Error> {
    let elems = F::from_device_words(w).ok_or_else(|| Error::Shape("a device element not below the modulus".into()))?;
    let width = elems.len() / rows.max(1);
    let mut acc = elems[..width].to_vec();
    for row in elems[width..].chunks_exact(width.max(1)) {
        for (a, &x) in acc.iter_mut().zip(row) {
            *a = *a + x;
        }
    }
    Ok(F::device_words(&acc).expect("a device field").to_vec())
}

/// Element-wise operations of `shaders/sidecar_fp_ops.comp` on `MontFp`'s words of `field`
/// (`a`, `b` of equal length): `op` 0 product, 1 sum,
/// 2 difference, 3 canonical value of `a`, 4 `a b^iters`, 5 `a^-1`. Returns the result words and
/// the kernel time.
pub fn fp_ops(dev: &Device, field: &DeviceField, op: u32, a: &[u64], b: &[u64], iters: u32) -> Result<(Vec<u64>, f64), Error> {
    let k = kernels_for(field)?;
    let limbs = k.limbs32 / 2;
    if a.len() != b.len() || !a.len().is_multiple_of(limbs) || a.is_empty() || op > 5 {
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

/// Device bytes of making `domain` resident on a device of `info`, at the peak of
/// [`GpuBaseFold::domain`]: the two tables of `tw0` and of `tw1` (a symmetric uploaded domain has
/// no `tw1`), and while an elliptic-curve FFT domain is built, its points, `psi` scratch and
/// constants.
pub fn domain_bytes(info: &crate::DeviceInfo, field: &DeviceField, domain: &DomainWords<'_>) -> Result<u64, Error> {
    let b = |n: u64| crate::buffer_bytes(info, n);
    let eb = (kernels_for(field)?.limbs32 * 4) as u64;
    let m = domain.log_size;
    let pair = b(eb << (m - 1)) + b((eb << (m - 1)).max(eb));
    Ok(match &domain.source {
        DomainSource::Twiddles { tw1, .. } => pair * if tw1.is_some() { 2 } else { 1 },
        DomainSource::Ecfft(plan) => {
            let layers = plan.layers.max(1);
            2 * pair
                + b(2 * eb << layers)
                + b(eb << PSI_SLICE_LOG.max(layers - 1))
                + b(((plan.a2.len() + plan.steps.len()) * 8) as u64)
                + b((plan.isos.len() * 8).max(64) as u64)
        }
    })
}

/// Device bytes of committing `shape` in `field` on a device of `info`: the buffers
/// [`GpuBaseFold::commit_from`] allocates, the codeword's chunks, mask, tree and kept
/// coefficients resident after it, the salts and their stream's scratch while it runs. The
/// salts' stream may start inside a block, so its scratch is counted for one block more.
pub fn commit_bytes(info: &crate::DeviceInfo, field: &DeviceField, shape: &CommitShape) -> Result<CommitBytes, Error> {
    let b = |n: u64| crate::buffer_bytes(info, n);
    let k = kernels_for(field)?;
    let limbs = k.limbs32 / 2;
    let eb = (k.limbs32 * 4) as u64;
    if shape.layer >= shape.log_size || shape.slots == 0 {
        return Err(Error::Shape("sidecar commit: layer or slots".into()));
    }
    let n_scalars = 1usize << (shape.log_size - shape.layer);
    let chunk_scalars = n_scalars.min((1usize << CHUNK_LOG) / shape.slots);
    let leaves = (n_scalars >> shape.fiber_log) as u64;
    let chunks = (n_scalars / chunk_scalars) as u64 * b((chunk_scalars * shape.slots) as u64 * eb);
    let mask = if shape.mask_scalars > 0 { b(leaves * shape.mask_slots as u64 * eb) } else { 0 };
    let nodes = b(2 * leaves * (shape.digest_bytes / 8 * 8) as u64);
    let kept = if shape.keep_coeffs { b((shape.coeffs * shape.slots * limbs * 8) as u64) } else { 0 };
    let salt_len = leaves * shape.salt_bytes as u64;
    const RATE: u64 = 136;
    let stream = if shape.salts { b((salt_len.div_ceil(RATE) + 1) * RATE + 8) + b(32) } else { 0 };
    let resident = chunks + mask + nodes + kept;
    Ok(CommitBytes { peak: resident + b(salt_len.max(8)) + stream, resident })
}

/// Device bytes of a GKR session over `job`'s layers on a device of `info` at its peak: the
/// buffers [`GpuGkr::new`] allocates (every layer's values and the input, each layer's three wiring
/// forms and their work items, its constants, the split keys' partial sums, the weight, equality,
/// phase and fold tables), and the largest weight or equality terms
/// [`GpuGkr::weights`]/[`GpuGkr::phase2`] upload (while the table they replace is still held).
/// `job.input` is not read.
pub fn gkr_bytes(info: &crate::DeviceInfo, job: &GkrJob<'_>) -> Result<u64, Error> {
    let b = |n: u64| crate::buffer_bytes(info, n);
    let k = kernels_for(&job.field)?;
    let limbs = k.limbs32 / 2;
    let eb = (k.limbs32 * 4) as u64;
    let lc = job.log_copies;
    let d = job.layers.len();
    if d == 0 {
        return Err(Error::Shape("a GKR job needs layers".into()));
    }
    let mut total = b(eb << (job.layers[d - 1].log_in + lc));
    let mut part_slots = 1usize;
    for l in &job.layers {
        total += b(eb << (l.log_out + lc));
        for (start, groups, terms) in [(l.p1_start, l.p1_groups, l.p1_terms), (l.p2_start, l.p2_groups, l.p2_terms), (l.fw_start, l.fw_groups, l.fw_terms)] {
            total += b(((start.len() + groups.len() + terms.len()) * 4).max(16) as u64);
            let (list, _, _) = work_items(start, groups)?;
            total += b((list.len() * 4).max(16) as u64);
            part_slots = part_slots.max(list[1] as usize);
        }
        total += b(((l.coeffs.len() + l.z1.len() + l.z2.len()) * 8).max(64) as u64);
    }
    let max_out = job.layers.iter().map(|l| l.log_out).max().unwrap_or(0) + lc;
    let max_in = job.layers.iter().map(|l| l.log_in).max().unwrap_or(0) + lc;
    let (n_out, n_in) = ((1u64 << max_out) * eb, (1u64 << max_in) * eb);
    // The `lo ⊗ hi` terms of a weight or equality table over 2^max_in entries: at most two terms,
    // the low half of the point's variables in `lo`.
    let terms_words = |vars: usize| 2 * ((1u64 << (vars / 2)) + (1u64 << (vars - vars / 2))) * limbs as u64;
    // A larger table replaces `tabs` while the one it replaces is still held.
    let tabs = b(eb * 64).max(b(terms_words(max_out.max(max_in)) * 8));
    total += b(eb * (job.copies * part_slots) as u64)
        + b(n_out)
        + b(n_in)
        + 2 * tabs
        + b(n_in)
        + b((n_in / 2).max(eb))
        + b((n_in / 2).max(eb))
        + b((n_in / 4).max(eb))
        + b(eb)
        + b(eb * 3 * SUM_GROUPS as u64);
    Ok(total)
}

/// Device bytes of a pair session over `n` coefficients of `field` ([`GpuCodeword::pair`]) on a
/// device of `info` at its peak: [`GpuGkr::two_tables`]' tables, the form buffers
/// ([`FORM_PIECE`]) and a mask as long as the tables ([`GpuGkr::mask_claim`]).
pub fn pair_bytes(info: &crate::DeviceInfo, field: &DeviceField, n: usize) -> Result<u64, Error> {
    let b = |n: u64| crate::buffer_bytes(info, n);
    let k = kernels_for(field)?;
    let limbs = (k.limbs32 / 2) as u64;
    let eb = (k.limbs32 * 4) as u64;
    let bytes = eb * n as u64;
    Ok(2 * b(bytes) + 2 * b(bytes / 2) + 5 * b(eb) + b(eb * 3 * SUM_GROUPS as u64) + b(3 * FORM_PIECE as u64 * 4) + b(3 * FORM_PIECE as u64 * limbs * 8) + b(bytes))
}

/// Elements of one `psi` dispatch of the device domain build, log2 (its scratch).
const PSI_SLICE_LOG: usize = 22;

/// A domain's twiddles in VRAM: layer 0's table in one buffer, layers `1 ..` packed in a
/// second at [`layer_offset`] (each at most 2^(n-1) elements: 1 GiB at 2^26 and 256 bits).
pub struct ResidentDomain {
    log_size: usize,
    layers: usize,
    tw0: [Buffer; 2],
    /// `None` for a symmetric domain.
    tw1: Option<[Buffer; 2]>,
}

/// Element offset of layer `s >= 1`'s table in the packed buffer of a domain of `2^m` points.
fn layer_offset(m: usize, s: usize) -> usize {
    (1usize << (m - 1)) - (1usize << (m - s))
}

impl ResidentDomain {
    /// VRAM held.
    fn bytes(&self) -> u64 {
        let pair = |p: &[Buffer; 2]| p[0].capacity() + p[1].capacity();
        pair(&self.tw0) + self.tw1.as_ref().map_or(0, pair)
    }

    /// `(buffer, element offset)` of layer `s`'s table of `tw0` (`second = false`) or `tw1`.
    fn table(&self, s: usize, second: bool) -> (&Buffer, usize) {
        let pair = if second { self.tw1.as_ref().unwrap_or(&self.tw0) } else { &self.tw0 };
        if s == 0 { (&pair[0], 0) } else { (&pair[1], layer_offset(self.log_size, s)) }
    }
}

/// What the commitments of one [`GpuBaseFold`] ran.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct BaseFoldGpuStats {
    pub commits: u64,
    /// Device time of the encodes and trees (GPU timestamps), and its parts: the codeword and
    /// mask encodes, the leaves, the internal nodes.
    pub kernel_ms: f64,
    pub encode_ms: f64,
    pub leaf_ms: f64,
    pub node_ms: f64,
    /// Wall time of the coefficient, mask and salt uploads.
    pub upload_ms: f64,
    /// Wall time of making domains resident (built on the device, or uploaded), once each.
    pub domain_ms: f64,
    pub upload_bytes: u64,
    pub openings: u64,
    pub open_ms: f64,
}

/// The sidecar's BaseFold kernels on one device, with each domain's twiddles uploaded once.
pub struct GpuBaseFold {
    dev: Rc<Device>,
    /// Resident domains and the commit count at their last use.
    domains: RefCell<HashMap<(&'static str, usize), (Rc<ResidentDomain>, u64)>>,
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
    /// The field and a copy of the coefficients ([`CommitJob::keep_coeffs`]) and their count.
    field: DeviceField,
    coeffs: Option<(Buffer, usize)>,
}

impl GpuBaseFold {
    /// Whether domain `d` under `key` is the cache's alone to give back: no commitment or opening
    /// holds it, no open phase declared it ([`Device::pin`]), and no open phase is charged for it.
    fn idle(&self, key: (&'static str, usize), d: &Rc<ResidentDomain>) -> bool {
        Rc::strong_count(d) == 1 && !self.dev.is_pinned(key) && !self.dev.charged_to_open(&d.tw0[0])
    }

    /// Whether the domain under `key` is resident now.
    pub fn is_resident(&self, key: (&'static str, usize)) -> bool {
        self.domains.try_borrow().is_ok_and(|d| d.contains_key(&key))
    }
}

impl DeviceCache for GpuBaseFold {
    fn evictable(&self) -> u64 {
        let Ok(domains) = self.domains.try_borrow() else { return 0 };
        domains.iter().filter(|(k, (d, _))| self.idle(**k, d)).map(|(_, (d, _))| d.bytes()).sum()
    }

    /// Drop idle resident domains ([`Self::idle`]), least recently used first, until `need` bytes
    /// are released. Nothing while the cache is being changed (a domain being made resident
    /// asked for the memory).
    fn evict(&self, need: u64) -> u64 {
        let Ok(mut domains) = self.domains.try_borrow_mut() else { return 0 };
        let mut idle: Vec<_> = domains.iter().filter(|(k, (d, _))| self.idle(**k, d)).map(|(k, (d, used))| (*used, *k, d.bytes())).collect();
        idle.sort_unstable_by_key(|&(used, _, _)| used);
        let mut freed = 0;
        let mut dropped = Vec::new();
        for (_, key, bytes) in idle {
            if freed >= need {
                break;
            }
            dropped.extend(domains.remove(&key));
            freed += bytes;
        }
        drop(domains);
        drop(dropped);
        freed
    }
}

impl GpuBaseFold {
    /// The kernels on `dev`, registered to give idle domains back when an allocation needs the room.
    pub fn new(dev: Rc<Device>) -> Rc<Self> {
        let bf = Rc::new(Self { dev, domains: RefCell::new(HashMap::new()), stats: RefCell::new(BaseFoldGpuStats::default()) });
        let weak: std::rc::Weak<dyn DeviceCache> = Rc::downgrade(&bf) as std::rc::Weak<GpuBaseFold>;
        bf.dev.add_cache(weak);
        bf
    }

    pub fn stats(&self) -> BaseFoldGpuStats {
        *self.stats.borrow()
    }

    fn resident_domain(&self, job: &CommitJob<'_>) -> Result<Rc<ResidentDomain>, Error> {
        self.domain(&job.field, &job.domain)
    }

    /// The resident twiddles of `domain`: uploaded, or built on the device from an
    /// elliptic-curve FFT plan; once per domain.
    pub fn domain(&self, field: &DeviceField, domain: &DomainWords<'_>) -> Result<Rc<ResidentDomain>, Error> {
        let now = self.stats.borrow().commits;
        if let Some((d, used)) = self.domains.borrow_mut().get_mut(&domain.key) {
            *used = now;
            return Ok(d.clone());
        }
        let t = Instant::now();
        let mut bytes = 0u64;
        let d = match &domain.source {
            DomainSource::Twiddles { tw0, tw1 } => {
                let m = domain.log_size;
                let k = kernels_for(field)?;
                let eb = (k.limbs32 * 4) as u64;
                let mut upload = |layers: &[&[u64]]| -> Result<[Buffer; 2], Error> {
                    let pair = [self.dev.buffer(eb << (m - 1))?, self.dev.buffer((eb << (m - 1)).max(eb))?];
                    for (s, w) in layers.iter().enumerate() {
                        let data = words_as_bytes(w);
                        if data.len() as u64 != eb << (m - 1 - s) {
                            return Err(Error::Shape(format!("twiddles of layer {s}: {} bytes", data.len())));
                        }
                        let (buf, at) = if s == 0 { (&pair[0], 0) } else { (&pair[1], layer_offset(m, s) as u64 * eb) };
                        for (c, part) in data.chunks(UPLOAD_BYTES).enumerate() {
                            self.dev.run_with(&[Step::UploadAt(buf, at + (c * UPLOAD_BYTES) as u64, part)], |_| ())?;
                        }
                        bytes += data.len() as u64;
                    }
                    Ok(pair)
                };
                let layers = tw0.len();
                let tw0 = upload(tw0)?;
                let tw1 = tw1.as_ref().map(|t| upload(t)).transpose()?;
                ResidentDomain { log_size: m, layers, tw0, tw1 }
            }
            DomainSource::Ecfft(plan) => self.build_ecfft(field, domain.log_size, plan)?,
        };
        let d = Rc::new(d);
        let mut st = self.stats.borrow_mut();
        st.domain_ms += t.elapsed().as_secs_f64() * 1e3;
        st.upload_bytes += bytes;
        self.domains.borrow_mut().insert(domain.key, (d.clone(), now));
        Ok(d)
    }

    /// Resident domains held (by the cache) and their bytes.
    pub fn resident_domains(&self) -> (usize, u64) {
        let domains = self.domains.borrow();
        (domains.len(), domains.values().map(|(d, _)| d.bytes()).sum())
    }

    /// Build the elliptic-curve FFT domain of `2^m` points from its plan
    /// ([`dsig_sidecar::ecfft::DevicePlan`]): each coset by doubling its table of points, its
    /// coordinates in bit-reversed order as layer 0, each next layer by the isogeny's `psi`.
    fn build_ecfft(&self, field: &DeviceField, m: usize, plan: &EcfftWords) -> Result<ResidentDomain, Error> {
        let k = kernels_for(field)?;
        let limbs = k.limbs32 / 2;
        let eb = (k.limbs32 * 4) as u64;
        let layers = plan.layers;
        let cosets = plan.offsets.len() / (2 * limbs);
        if layers == 0 || layers > m || cosets << layers != 1usize << m || plan.steps.len() != 2 * limbs * layers || plan.isos.len() != 3 * limbs * (layers - 1) {
            return Err(Error::Shape("an ECFFT plan of another size".into()));
        }
        let packed = (eb << (m - 1)).max(eb);
        let tw0 = [self.dev.buffer(eb << (m - 1))?, self.dev.buffer(packed)?];
        let tw1 = [self.dev.buffer(eb << (m - 1))?, self.dev.buffer(packed)?];
        let pts = self.dev.buffer(2 * eb << layers)?;
        let scratch = self.dev.buffer(eb << PSI_SLICE_LOG.max(layers - 1))?;
        let mut consts = plan.a2.clone();
        consts.extend_from_slice(&plan.steps);
        let (isos, offsets) = (&plan.isos, &plan.offsets);
        let cbuf = self.dev.buffer((consts.len() * 8) as u64)?;
        let ibuf = self.dev.buffer((isos.len() * 8).max(64) as u64)?;
        let mut up = vec![Step::Upload(&cbuf, words_as_bytes(&consts))];
        if !isos.is_empty() {
            up.push(Step::Upload(&ibuf, words_as_bytes(isos)));
        }
        self.dev.run_with(&up, |_| ())?;
        let split = |count: usize| -> (usize, usize) {
            let chunk = (count / 16384).clamp(1, 64);
            (count.div_ceil(chunk), chunk)
        };
        for c in 0..cosets {
            let offset = &offsets[2 * limbs * c..2 * limbs * (c + 1)];
            let mut steps = vec![Step::Upload(&pts, words_as_bytes(offset))];
            for t in 0..layers {
                let count = 1usize << t;
                let (threads, chunk) = split(count);
                let push = [0, to_u32(count, "points")?, t as u32, to_u32(threads, "threads")?, chunk as u32, 0, 0, 0];
                steps.push(Step::Dispatch8(k.ecfft_points, vec![&pts, &scratch, &cbuf, &tw0[0], &tw1[0]], push, groups(&self.dev, threads)?));
            }

            let push = [1, layers as u32, to_u32(c << layers, "position")?, 0, 0, 0, 0, 0];
            steps.push(Step::Dispatch8(k.ecfft_points, vec![&pts, &scratch, &cbuf, &tw0[0], &tw1[0]], push, groups(&self.dev, 1 << layers)?));
            self.dev.run_with(&steps, |_| ())?;
        }
        let mut steps = Vec::new();
        for s in 0..layers - 1 {
            let n = 1usize << (m - 1 - s);
            let mut base = 0;
            while base < n {
                let len = (n - base).min(1 << PSI_SLICE_LOG);
                let (threads, chunk) = split(len);
                let (src, in_off) = if s == 0 { (&tw0[0], 0) } else { (&tw0[1], layer_offset(m, s)) };
                let push = [
                    to_u32(len, "pairs")?,
                    s as u32,
                    to_u32(threads, "threads")?,
                    chunk as u32,
                    to_u32(base, "base")?,
                    to_u32(in_off, "offset")?,
                    to_u32(layer_offset(m, s + 1), "offset")?,
                    0,
                ];
                steps.push(Step::Dispatch8(k.ecfft_psi, vec![src, &scratch, &ibuf, &tw0[1], &tw1[1]], push, groups(&self.dev, threads)?));
                base += len;
            }
        }
        if !steps.is_empty() {
            self.dev.run_with(&steps, |_| ())?;
        }
        Ok(ResidentDomain { log_size: m, layers, tw0, tw1: Some(tw1) })
    }

    /// Layer `layer`'s resident twiddles `(tw0, tw1)` of a domain already made resident (the
    /// differential tests compare them with the host's domain).
    pub fn domain_twiddles(&self, key: (&'static str, usize), layer: usize) -> Result<(Vec<u64>, Vec<u64>), Error> {
        let d = self.domains.borrow().get(&key).map(|(d, _)| d.clone()).ok_or_else(|| Error::Shape("no such resident domain".into()))?;
        if layer >= d.layers {
            return Err(Error::Shape("no such layer".into()));
        }
        let eb = (d.tw0[0].size() >> (d.log_size - 1)) as u64;
        let len = eb << (d.log_size - 1 - layer);
        let ((b0, o0), (b1, o1)) = (d.table(layer, false), d.table(layer, true));
        let (t0, t1) = self.dev.run_with(&[Step::Download(b0, o0 as u64 * eb, len), Step::Download(b1, o1 as u64 * eb, len)], |s| {
            (crate::copy_bytes_to_words(s[0]), crate::copy_bytes_to_words(s[1]))
        })?;
        Ok((t0, t1))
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
        if layer + live > dom.layers {
            return Err(Error::Shape(format!("the domain has twiddles for {} layers, not {}", dom.layers, layer + live)));
        }
        let (t0a, t0b) = (&dom.tw0[0], &dom.tw0[1]);
        let (t1a, t1b) = dom.tw1.as_ref().map_or((t0a, t0b), |t| (&t[0], &t[1]));
        let symmetric = dom.tw1.is_none() as u32;
        // The lowest layers in shared-memory tiles, the ones above three a pass, and the one or two
        // left one a pass.
        let tile_scalars = k.tile_elems / slots;
        let tiled = if chunk_scalars >= tile_scalars { live.min(tile_scalars.trailing_zeros() as usize) } else { 0 };
        let mut top = live;
        while top > tiled {
            let h = top - 1;
            let three = h >= tiled + 2;
            let (kernel, threads, pass_layer) =
                if three { (k.radix8, (chunk_scalars / 8) * slots, layer) } else { (k.layer, (chunk_scalars / 2) * slots, layer + h) };
            for (c, buf) in bufs.iter().enumerate() {
                let push = [
                    h as u32,
                    pass_layer as u32,
                    dom.log_size as u32,
                    to_u32(c * chunk_scalars, "chunk")?,
                    to_u32(threads, "threads")?,
                    slots as u32,
                    symmetric,
                    0,
                ];
                steps.push(Step::Dispatch8(kernel, vec![buf, t0a, t0b, t1a, t1b], push, groups(dev, threads)?));
            }
            top -= if three { 3 } else { 1 };
        }
        if tiled > 0 {
            let tiles = chunk_scalars / tile_scalars;
            let cap = (dev.info().max_work_group_count_x as usize).clamp(1, 65535);
            for (c, buf) in bufs.iter().enumerate() {
                let push = [
                    layer as u32,
                    tiled as u32,
                    dom.log_size as u32,
                    to_u32(c * chunk_scalars, "chunk")?,
                    to_u32(tiles, "tiles")?,
                    slots as u32,
                    symmetric,
                    0,
                ];
                steps.push(Step::Dispatch8(k.tile, vec![buf, t0a, t0b, t1a, t1b], push, to_u32(tiles.min(cap), "tiles")?));
            }
        }
        Ok(())
    }

    /// Commit `job` ([`dsig_sidecar::accel::CommitJob`]).
    pub fn commit(&self, job: &CommitJob<'_>) -> Result<GpuCodeword, Error> {
        self.commit_from(job, None)
    }

    /// [`Self::commit`] with the coefficients the first `n` elements of `src` (device form, one
    /// slot) instead of the job's, which must be empty.
    pub fn commit_from(&self, job: &CommitJob<'_>, src: Option<(&Buffer, usize)>) -> Result<GpuCodeword, Error> {
        let k = kernels_for(&job.field)?;
        let limbs = k.limbs32 / 2;
        let dom = self.resident_domain(job)?;
        let shape = |s: &str| Error::Shape(format!("sidecar commit: {s}"));
        if job.layer >= dom.log_size || job.slots == 0 || !(1..=2).contains(&job.slots) {
            return Err(shape("layer or slots"));
        }
        let n_scalars = 1usize << (dom.log_size - job.layer);
        let elem_words = job.slots * limbs;
        let c_scalars = match src {
            Some((_, n)) if job.coeffs.is_empty() && job.slots == 1 => n,
            Some(_) => return Err(shape("coefficients from the device and from the job")),
            None if job.coeffs.is_empty() || !job.coeffs.len().is_multiple_of(elem_words) => return Err(shape("coefficients are not whole scalars")),
            None => job.coeffs.len() / elem_words,
        };
        if !c_scalars.is_power_of_two() || c_scalars > n_scalars {
            return Err(shape("coefficient count"));
        }
        let live = c_scalars.trailing_zeros() as usize;
        let chunk_scalars = n_scalars.min((1usize << CHUNK_LOG) / job.slots);
        if live > chunk_scalars.trailing_zeros() as usize || job.fiber_log > chunk_scalars.trailing_zeros() as usize {
            return Err(shape("a block wider than one chunk"));
        }
        let leaves = n_scalars >> job.fiber_log;
        if leaves < 2 || job.digest_bytes != 32 || !job.salt_bytes.is_multiple_of(8) || job.salts.is_none() != (job.salt_bytes == 0) {
            return Err(shape("leaves, digest width (32 bytes) or salts"));
        }
        let salt_len = leaves * job.salt_bytes;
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
        let salts = self.dev.buffer(salt_len.max(8) as u64)?;
        // The salts' stretch of the coin stream: its whole blocks, then shifted to its first byte.
        const RATE: u64 = 136;
        let stream = job.salts.map(|st| {
            let first = st.pos / RATE;
            let blocks = (st.pos + salt_len as u64).div_ceil(RATE) - first;
            (st, first, blocks)
        });
        let (xof_scratch, xof_seed) = match &stream {
            Some((_, _, blocks)) => (Some(self.dev.buffer(blocks * RATE + 8)?), Some(self.dev.buffer(32)?)),
            None => (None, None),
        };
        let seed_bytes: Vec<u8> = stream.map(|(st, _, _)| st.seed.iter().flat_map(|w| w.to_le_bytes()).collect()).unwrap_or_default();
        let digest_words = job.digest_bytes / 8;
        let nodes = self.dev.buffer((2 * leaves * digest_words * 8) as u64)?;
        let coeff_bytes = (c_scalars * elem_words * 8) as u64;
        if job.keep_coeffs && job.slots != 1 {
            return Err(shape("kept coefficients of one slot"));
        }
        let kept = if job.keep_coeffs { Some(self.dev.buffer(coeff_bytes)?) } else { None };

        let t = Instant::now();
        let mut up = match src {
            Some((buf, _)) => vec![Step::Copy(buf, 0, &chunks[0], 0, coeff_bytes)],
            None => vec![Step::Upload(&chunks[0], words_as_bytes(job.coeffs))],
        };
        if let Some(kept) = &kept {
            up.push(Step::Copy(&chunks[0], 0, kept, 0, coeff_bytes));
        }
        if let Some((m, _)) = &mask {
            up.push(Step::Upload(m, words_as_bytes(job.mask)));
        }
        if let (Some((st, first, blocks)), Some(scratch), Some(seed)) = (stream, &xof_scratch, &xof_seed) {
            up.push(Step::Upload(seed, &seed_bytes));
            let block_push = [0, to_u32(blocks as usize, "stream blocks")?, first as u32, (first >> 32) as u32, 0, 0, 0, 0];
            up.push(Step::Dispatch8(Kernel::SidecarXof, vec![scratch, &salts, seed], block_push, groups(&self.dev, blocks as usize)?));
            let words = salt_len / 8;
            let shift_push = [1, to_u32(words, "salt words")?, 0, 0, (st.pos - first * RATE) as u32, 0, 0, 0];
            up.push(Step::Dispatch8(Kernel::SidecarXof, vec![scratch, &salts, seed], shift_push, groups(&self.dev, words)?));
        }
        self.dev.run_with(&up, |_| ())?;
        let upload_ms = t.elapsed().as_secs_f64() * 1e3;

        // Three timed jobs: the encodes, the leaves, the tree.
        let mut steps = vec![Step::TimerStart];
        Self::encode_steps(&dom, k, &self.dev, &chunks, chunk_scalars, job.slots, live, job.layer, &mut steps)?;
        if let Some((m, m_live)) = &mask {
            Self::encode_steps(&dom, k, &self.dev, std::slice::from_ref(m), leaves, job.mask_slots, *m_live, job.layer + job.fiber_log, &mut steps)?;
        }
        steps.push(Step::TimerStop);
        self.dev.run_with(&steps, |_| ())?;
        let encode_ms = self.dev.last_kernel_ms().unwrap_or(0.0);
        let mut steps = vec![Step::TimerStart];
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
        steps.push(Step::TimerStop);
        self.dev.run_with(&steps, |_| ())?;
        let leaf_ms = self.dev.last_kernel_ms().unwrap_or(0.0);
        let mut steps = vec![Step::TimerStart];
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
        let node_ms = self.dev.last_kernel_ms().unwrap_or(0.0);
        let mut st = self.stats.borrow_mut();
        st.commits += 1;
        st.kernel_ms += encode_ms + leaf_ms + node_ms;
        st.encode_ms += encode_ms;
        st.leaf_ms += leaf_ms;
        st.node_ms += node_ms;
        st.upload_ms += upload_ms;
        st.upload_bytes += (job.coeffs.len() * 8 + job.mask.len() * 8) as u64;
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
            field: job.field,
            coeffs: kept.map(|b| (b, c_scalars)),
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

    /// A sumcheck session over the kept coefficients and `weights` ([`GpuGkr::two_tables`]).
    pub fn pair(&self, weights: PairWeights<'_>) -> Result<GpuGkr, Error> {
        let (f, n) = self.coeffs.as_ref().ok_or_else(|| Error::Shape("a codeword committed without keeping its coefficients".into()))?;
        GpuGkr::two_tables(self.dev.clone(), &self.field, f, *n, weights)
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
        let o = self.dev.run_with(&steps, |s| {
            let mut fibers = Vec::with_capacity(leaves.len() * (fiber_bytes as usize / 8));
            for part in &s[..nc] {
                fibers.extend(crate::copy_bytes_to_words(part));
            }
            let mask = if has_mask { crate::copy_bytes_to_words(s[nc]) } else { Vec::new() };
            let siblings = s[nc + has_mask as usize].to_vec();
            DeviceOpening { fibers, mask, siblings }
        })?;
        Ok(DeviceOpening { fibers: o.fibers, mask: o.mask, siblings: o.siblings })
    }
}

// ------------------------------------------------------------------------------------------------
// The GKR's tables
// ------------------------------------------------------------------------------------------------

/// Workgroups of a round-sum pass (each writes three partial sums).
const SUM_GROUPS: usize = 1024;

/// Entries of one list (sparse, low or high) of a weight term that one form-term dispatch takes:
/// a pair's weights given as a form go to the device through two buffers of `3 FORM_PIECE`
/// indices and values, however many terms the form has ([`GpuGkr::form_batches`]).
const FORM_PIECE: usize = 1 << 16;

/// Form-term dispatches whose lists fit the form buffers: the index and value lists, and each
/// dispatch's push constants and thread count.
#[derive(Default)]
struct FormBatch {
    idx: Vec<u32>,
    vals: Vec<u64>,
    pushes: Vec<([u32; 8], usize)>,
}

/// One layer's wiring in VRAM.
struct GkrLayer {
    log_out: usize,
    log_in: usize,
    o1: u32,
    o2: u32,
    /// Phase 1, phase 2 and forward wiring (`start | groups | terms`) and their terms' offsets.
    wire: [(Buffer, usize); 3],
    /// Each form's work items ([`work_items`]): the list, its item count and its split keys.
    items: [(Buffer, usize, usize); 3],
    consts: Buffer,
    z1_off: usize,
    z2_off: usize,
}

/// Terms a work item of a GKR table kernel takes at most (unless one group has more).
const ITEM_TERMS: u32 = 16;

/// The work items of one wiring form (`start` over keys, `groups` as `(src, term start, term
/// count)` triples): every key with groups gets runs of consecutive groups of at most
/// [`ITEM_TERMS`] terms, so a key with thousands of terms (the constant-one wire) is spread over
/// as many threads instead of holding one. Layout: item count, slot count, `(key, g0, g1, slot)`
/// per item (slot `u32::MAX` for a key's only item, which writes the table itself), then
/// `(key, p0, p1)` per split key, whose items write partial slots `p0 .. p1` that
/// `sidecar_gkr_combine.comp` adds up. Returns the list, the item count and the split keys.
fn work_items(start: &[u32], groups: &[u32]) -> Result<(Vec<u32>, usize, usize), Error> {
    let mut items: Vec<[u32; 4]> = Vec::new();
    let mut split: Vec<[u32; 3]> = Vec::new();
    let mut slots = 0u32;
    for k in 0..start.len() - 1 {
        let (g0, g1) = (start[k] as usize, start[k + 1] as usize);
        if g0 == g1 {
            continue;
        }
        let first = items.len();
        let (mut at, mut terms) = (g0, 0u32);
        for g in g0..g1 {
            let tn = *groups.get(3 * g + 2).ok_or_else(|| Error::Shape("GKR wiring groups".into()))?;
            if terms > 0 && terms + tn > ITEM_TERMS {
                items.push([k as u32, at as u32, g as u32, 0]);
                (at, terms) = (g, 0);
            }
            terms += tn;
        }
        items.push([k as u32, at as u32, g1 as u32, 0]);
        if items.len() - first == 1 {
            items[first][3] = u32::MAX;
        } else {
            let p0 = slots;
            for it in &mut items[first..] {
                it[3] = slots;
                slots += 1;
            }
            split.push([k as u32, p0, slots]);
        }
    }
    let mut out = Vec::with_capacity(2 + 4 * items.len() + 3 * split.len());
    out.push(to_u32(items.len(), "work items")?);
    out.push(slots);
    out.extend(items.iter().flatten());
    out.extend(split.iter().flatten());
    Ok((out, items.len(), split.len()))
}

/// Where the current `v` table lives.
#[derive(Clone, Copy, PartialEq, Eq)]
enum VTable {
    Values(usize),
    Ping(usize),
}

/// What a [`GpuGkr`] ran.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct GkrGpuStats {
    pub sessions: u64,
    pub upload_ms: f64,
    pub upload_bytes: u64,
    /// Jobs (submissions) of weights, phase tables and rounds, and their wall time.
    pub jobs: u64,
    pub job_ms: f64,
    /// Wall time and device time (GPU timestamps) of the jobs by kind: weight tables, phase-1
    /// tables, phase-2 tables, round sums and folds, downloads of tables, an opening's weight
    /// terms.
    pub kind_ms: [f64; 6],
    pub kind_device_ms: [f64; 6],
    /// Device time of computing every layer's values from the input (part of `upload_ms`).
    pub eval_device_ms: f64,
}

impl GkrGpuStats {
    /// Add `o`'s counts and times.
    pub fn add(&mut self, o: &Self) {
        self.sessions += o.sessions;
        self.upload_ms += o.upload_ms;
        self.upload_bytes += o.upload_bytes;
        self.jobs += o.jobs;
        self.job_ms += o.job_ms;
        self.eval_device_ms += o.eval_device_ms;
        for k in 0..6 {
            self.kind_ms[k] += o.kind_ms[k];
            self.kind_device_ms[k] += o.kind_device_ms[k];
        }
    }
}

/// [`GkrGpuStats::kind_ms`] indices.
const JOB_WEIGHTS: usize = 0;
const JOB_PHASE1: usize = 1;
const JOB_PHASE2: usize = 2;
const JOB_ROUND: usize = 3;
const JOB_DOWNLOAD: usize = 4;
const JOB_FORM: usize = 5;

/// One GKR proof's tables on the device ([`dsig_sidecar::accel::DeviceGkr`]): every layer's
/// values and wiring resident, the phase tables and their folds in ping-pong buffers.
pub struct GpuGkr {
    dev: Rc<Device>,
    k: FieldKernels,
    copies: usize,
    log_copies: usize,
    layers: Vec<GkrLayer>,
    values: Vec<Buffer>,
    w: Buffer,
    e: Buffer,
    tabs: Buffer,
    f: [Buffer; 2],
    v: [Buffer; 2],
    cur: usize,
    vt: VTable,
    len: usize,
    r_buf: Buffer,
    partials: Buffer,
    /// The partial sums of split keys' work items (`copies` times the most slots of a form).
    part: Buffer,
    /// An opening's mask ([`Self::mask_claim`]), device form.
    mask: Option<Buffer>,
    stats: std::cell::Cell<GkrGpuStats>,
}

impl GpuGkr {
    pub fn new(dev: Rc<Device>, job: &GkrJob<'_>) -> Result<Self, Error> {
        let k = kernels_for(&job.field)?;
        let limbs = k.limbs32 / 2;
        let eb = (k.limbs32 * 4) as u64;
        let d = job.layers.len();
        if d == 0 || job.input.len() != limbs << (job.layers[d - 1].log_in + job.log_copies) {
            return Err(Error::Shape("a GKR job needs layers and an input of the last layer's size".into()));
        }
        let t = Instant::now();
        let mut bytes = 0u64;
        let mut values = Vec::with_capacity(d + 1);
        for l in &job.layers {
            values.push(dev.buffer(eb << (l.log_out + job.log_copies))?);
        }
        let input = dev.buffer(eb << (job.layers[d - 1].log_in + job.log_copies))?;
        let data = words_as_bytes(job.input);
        for (c, part) in data.chunks(UPLOAD_BYTES).enumerate() {
            dev.run_with(&[Step::UploadAt(&input, (c * UPLOAD_BYTES) as u64, part)], |_| ())?;
        }
        bytes += data.len() as u64;
        values.push(input);
        let mut layers = Vec::with_capacity(d);
        let mut part_slots = 1usize;
        for (j, l) in job.layers.iter().enumerate() {
            if j + 1 < d && job.layers[j + 1].log_out != l.log_in {
                return Err(Error::Shape(format!("GKR layer {j}: inputs differ from layer {}'s outputs", j + 1)));
            }
            let mut wire = Vec::with_capacity(3);
            let mut items = Vec::with_capacity(3);
            for (keys, start, groups, terms) in
                [(l.log_in, l.p1_start, l.p1_groups, l.p1_terms), (l.log_in, l.p2_start, l.p2_groups, l.p2_terms), (l.log_out, l.fw_start, l.fw_groups, l.fw_terms)]
            {
                if start.len() != (1usize << keys) + 1 {
                    return Err(Error::Shape(format!("GKR layer {j}: wiring keys")));
                }
                let mut all: Vec<u32> = Vec::with_capacity(start.len() + groups.len() + terms.len());
                all.extend_from_slice(start);
                all.extend_from_slice(groups);
                let terms_off = all.len();
                all.extend_from_slice(terms);
                let buf = dev.buffer((all.len() * 4).max(16) as u64)?;
                dev.run_with(&[Step::Upload(&buf, u32s_as_bytes(&all))], |_| ())?;
                bytes += (all.len() * 4) as u64;
                wire.push((buf, terms_off));
                let (list, n_items, n_split) = work_items(start, groups)?;
                let ibuf = dev.buffer((list.len() * 4).max(16) as u64)?;
                dev.run_with(&[Step::Upload(&ibuf, u32s_as_bytes(&list))], |_| ())?;
                bytes += (list.len() * 4) as u64;
                part_slots = part_slots.max(list[1] as usize);
                items.push((ibuf, n_items, n_split));
            }
            let mut consts: Vec<u64> = Vec::with_capacity(l.coeffs.len() + l.z1.len() + l.z2.len());
            consts.extend_from_slice(l.coeffs);
            let z1_off = consts.len() / limbs;
            consts.extend_from_slice(l.z1);
            let z2_off = consts.len() / limbs;
            consts.extend_from_slice(l.z2);
            let cbuf = dev.buffer((consts.len() * 8).max(64) as u64)?;
            if !consts.is_empty() {
                dev.run_with(&[Step::Upload(&cbuf, words_as_bytes(&consts))], |_| ())?;
            }
            bytes += (consts.len() * 8) as u64;
            let wire: [(Buffer, usize); 3] = wire.try_into().map_err(|_| Error::Shape("three wiring forms".into()))?;
            let items: [(Buffer, usize, usize); 3] = items.try_into().map_err(|_| Error::Shape("three wiring forms".into()))?;
            layers.push(GkrLayer { log_out: l.log_out, log_in: l.log_in, o1: l.o1, o2: l.o2, wire, items, consts: cbuf, z1_off, z2_off });
        }
        let part = dev.buffer(eb * (job.copies * part_slots) as u64)?;
        // Every layer's values from the input, top layer last.
        let mut steps = Vec::with_capacity(3 * d + 2);
        steps.push(Step::TimerStart);
        for j in (0..d).rev() {
            let l = &layers[j];
            steps.push(Step::Zero(&values[j], eb << (l.log_out + job.log_copies)));
            let push = [
                to_u32(job.copies, "copies")?,
                l.log_out as u32,
                l.log_in as u32,
                l.o1,
                l.o2,
                to_u32(l.wire[2].1, "terms")?,
                to_u32(l.z1_off, "z1")?,
                to_u32(l.z2_off, "z2")?,
            ];
            let (items, n_items, n_split) = &l.items[2];
            steps.push(Step::Dispatch8(k.gkr_eval, vec![&values[j], &values[j + 1], &l.wire[2].0, &l.consts, items, &part], push, groups(&dev, job.copies * n_items)?));
            if *n_split > 0 {
                let push = [to_u32(job.copies, "copies")?, l.log_out as u32, to_u32(*n_split, "split keys")?, 0];
                steps.push(Step::Dispatch(k.gkr_combine, vec![&values[j], items, &part], push, groups(&dev, job.copies * n_split)?));
            }
        }
        steps.push(Step::TimerStop);
        dev.run_with(&steps, |_| ())?;
        drop(steps);
        let eval_device_ms = dev.last_kernel_ms().unwrap_or(0.0);
        let max_out = layers.iter().map(|l| l.log_out).max().unwrap_or(0) + job.log_copies;
        let max_in = layers.iter().map(|l| l.log_in).max().unwrap_or(0) + job.log_copies;
        let (n_out, n_in) = ((1u64 << max_out) * eb, (1u64 << max_in) * eb);
        let stats = GkrGpuStats { sessions: 1, upload_ms: t.elapsed().as_secs_f64() * 1e3, upload_bytes: bytes, eval_device_ms, ..Default::default() };
        Ok(Self {
            k,
            copies: job.copies,
            log_copies: job.log_copies,
            layers,
            values,
            w: dev.buffer(n_out)?,
            e: dev.buffer(n_in)?,
            tabs: dev.buffer(eb * 64)?,
            // A phase writes `f[0]` (`n_in` entries); each fold halves the tables into the other
            // buffer, `v` first from the layer's values into `v[0]`.
            f: [dev.buffer(n_in)?, dev.buffer((n_in / 2).max(eb))?],
            v: [dev.buffer((n_in / 2).max(eb))?, dev.buffer((n_in / 4).max(eb))?],
            cur: 0,
            vt: VTable::Values(0),
            len: 0,
            r_buf: dev.buffer(eb)?,
            partials: dev.buffer(eb * 3 * SUM_GROUPS as u64)?,
            part,
            mask: None,
            stats: std::cell::Cell::new(stats),
            dev,
        })
    }

    pub fn stats(&self) -> GkrGpuStats {
        self.stats.get()
    }

    fn eb(&self) -> usize {
        self.k.limbs32 * 4
    }

    /// One job of `kind`, counted and timed on the device.
    fn run<'a, R>(&self, kind: usize, mut steps: Vec<Step<'a>>, f: impl FnOnce(&[&[u8]]) -> R) -> Result<R, Error> {
        let t = Instant::now();
        steps.insert(0, Step::TimerStart);
        steps.push(Step::TimerStop);
        let out = self.dev.run_with(&steps, f)?;
        let ms = t.elapsed().as_secs_f64() * 1e3;
        let mut st = self.stats.get();
        st.jobs += 1;
        st.job_ms += ms;
        st.kind_ms[kind] += ms;
        st.kind_device_ms[kind] += self.dev.last_kernel_ms().unwrap_or(0.0);
        self.stats.set(st);
        Ok(out)
    }

    /// Upload the terms of a `lo ⊗ hi` table into `tabs` (growing it as needed).
    fn put_terms(&mut self, log_lo: usize, n: usize, terms: &[(&[u64], &[u64])]) -> Result<Vec<u64>, Error> {
        let limbs = self.k.limbs32 / 2;
        let (lo_len, hi_len) = (1usize << log_lo, n >> log_lo);
        if terms.is_empty() || terms.len() > 2 || n >> log_lo << log_lo != n {
            return Err(Error::Shape("one or two lo/hi terms over the table".into()));
        }
        let mut all = Vec::with_capacity(terms.len() * (lo_len + hi_len) * limbs);
        for (lo, hi) in terms {
            if lo.len() != lo_len * limbs || hi.len() != hi_len * limbs {
                return Err(Error::Shape(format!("lo/hi terms of {} and {} words, want {} and {}", lo.len(), hi.len(), lo_len * limbs, hi_len * limbs)));
            }
            all.extend_from_slice(lo);
            all.extend_from_slice(hi);
        }
        if (self.tabs.size() as usize) < all.len() * 8 {
            self.tabs = self.dev.buffer((all.len() * 8) as u64)?;
        }
        Ok(all)
    }

    fn table_steps<'a>(&'a self, dst: &'a Buffer, log_lo: usize, n: usize, terms: usize, all: &'a [u64], steps: &mut Vec<Step<'a>>) -> Result<(), Error> {
        steps.push(Step::Upload(&self.tabs, words_as_bytes(all)));
        let push = [to_u32(n, "table")?, log_lo as u32, terms as u32, to_u32(n >> log_lo, "hi")?];
        steps.push(Step::Dispatch(self.k.gkr_weights, vec![dst, &self.tabs], push, groups(&self.dev, n)?));
        Ok(())
    }

    /// Layer `j`'s output weights from `lo ⊗ hi` terms.
    pub fn weights(&mut self, j: usize, log_lo: usize, terms: &[(&[u64], &[u64])]) -> Result<(), Error> {
        let n = 1usize << (self.layers.get(j).ok_or_else(|| Error::Shape("GKR layer".into()))?.log_out + self.log_copies);
        let all = self.put_terms(log_lo, n, terms)?;
        let mut steps = Vec::new();
        self.table_steps(&self.w, log_lo, n, terms.len(), &all, &mut steps)?;
        self.run(JOB_WEIGHTS, steps, |_| ())?;
        Ok(())
    }

    fn phase_steps<'a>(&'a self, j: usize, phase: usize, x: &'a Buffer, steps: &mut Vec<Step<'a>>) -> Result<(), Error> {
        let l = &self.layers[j];
        let n_in = 1usize << (l.log_in + self.log_copies);
        steps.push(Step::Zero(&self.f[0], (n_in * self.eb()) as u64));
        let (wire, terms_off) = &l.wire[phase];
        let push = [
            to_u32(self.copies, "copies")?,
            l.log_out as u32,
            l.log_in as u32,
            l.o1,
            l.o2,
            to_u32(*terms_off, "terms")?,
            to_u32(l.z1_off, "z1")?,
            to_u32(l.z2_off, "z2")?,
        ];
        let (items, n_items, n_split) = &l.items[phase];
        steps.push(Step::Dispatch8(self.k.gkr_phase, vec![&self.f[0], &self.w, x, wire, &l.consts, items, &self.part], push, groups(&self.dev, self.copies * n_items)?));
        if *n_split > 0 {
            let push = [to_u32(self.copies, "copies")?, l.log_in as u32, to_u32(*n_split, "split keys")?, 0];
            steps.push(Step::Dispatch(self.k.gkr_combine, vec![&self.f[0], items, &self.part], push, groups(&self.dev, self.copies * n_split)?));
        }
        Ok(())
    }

    /// `f = A_j`, `v = V_{j+1}`.
    pub fn phase1(&mut self, j: usize) -> Result<(), Error> {
        let l = self.layers.get(j).ok_or_else(|| Error::Shape("GKR layer".into()))?;
        let n_in = 1usize << (l.log_in + self.log_copies);
        let mut steps = Vec::new();
        self.phase_steps(j, 0, &self.values[j + 1], &mut steps)?;
        self.run(JOB_PHASE1, steps, |_| ())?;
        (self.cur, self.vt, self.len) = (0, VTable::Values(j + 1), n_in);
        Ok(())
    }

    /// `f = H_j` from the equality table's terms, `v = V_{j+1}`.
    pub fn phase2(&mut self, j: usize, log_lo: usize, eq: &[(&[u64], &[u64])]) -> Result<(), Error> {
        let l = self.layers.get(j).ok_or_else(|| Error::Shape("GKR layer".into()))?;
        let n_in = 1usize << (l.log_in + self.log_copies);
        let all = self.put_terms(log_lo, n_in, eq)?;
        let mut steps = Vec::new();
        self.table_steps(&self.e, log_lo, n_in, eq.len(), &all, &mut steps)?;
        self.phase_steps(j, 1, &self.e, &mut steps)?;
        self.run(JOB_PHASE2, steps, |_| ())?;
        (self.cur, self.vt, self.len) = (0, VTable::Values(j + 1), n_in);
        Ok(())
    }

    /// A session over two tables only (no layers): `f` the first `n` elements of `f_src` (copied
    /// on the device), `v` the `weights`: given, or the sum of the terms
    /// ([`dsig_sidecar::accel::FormTerm`]) built on the device one term a dispatch.
    pub fn two_tables(dev: Rc<Device>, field: &DeviceField, f_src: &Buffer, n: usize, weights: PairWeights<'_>) -> Result<Self, Error> {
        let k = kernels_for(field)?;
        let limbs = k.limbs32 / 2;
        let eb = (k.limbs32 * 4) as u64;
        let bytes = eb * n as u64;
        if n < 2 || !n.is_power_of_two() || f_src.size() < bytes || matches!(weights, PairWeights::Dense(v) if v.len() != n * limbs) {
            return Err(Error::Shape("a pair session takes two tables of one power-of-two length".into()));
        }
        let t = Instant::now();
        let (f0, v0) = (dev.buffer(bytes)?, dev.buffer(bytes)?);
        dev.run_with(&[Step::Copy(f_src, 0, &f0, 0, bytes)], |_| ())?;
        let mut up = 0;
        let mut form: Option<Vec<FormBatch>> = None;
        match weights {
            PairWeights::Dense(v) => {
                for (c, part) in words_as_bytes(v).chunks(UPLOAD_BYTES).enumerate() {
                    dev.run_with(&[Step::UploadAt(&v0, (c * UPLOAD_BYTES) as u64, part)], |_| ())?;
                }
                up = bytes;
            }
            PairWeights::Form(terms) => {
                dev.run_with(&[Step::Zero(&v0, bytes)], |_| ())?;
                form = Some(Self::form_batches(terms, n, limbs)?);
            }
        }
        let stats = GkrGpuStats { sessions: 1, upload_ms: t.elapsed().as_secs_f64() * 1e3, upload_bytes: up, ..Default::default() };
        let s = Self {
            k,
            copies: 0,
            log_copies: 0,
            layers: Vec::new(),
            values: Vec::new(),
            w: dev.buffer(eb)?,
            e: dev.buffer(eb)?,
            tabs: dev.buffer(eb)?,
            f: [f0, dev.buffer(bytes / 2)?],
            v: [v0, dev.buffer(bytes / 2)?],
            cur: 0,
            vt: VTable::Ping(0),
            len: n,
            r_buf: dev.buffer(eb)?,
            partials: dev.buffer(eb * 3 * SUM_GROUPS as u64)?,
            part: dev.buffer(eb)?,
            mask: None,
            stats: std::cell::Cell::new(stats),
            dev,
        };
        if let Some(batches) = form.filter(|b| !b.is_empty()) {
            // Every batch through the same two buffers ([`FORM_PIECE`]).
            let ib = s.dev.buffer(3 * FORM_PIECE as u64 * 4)?;
            let vb = s.dev.buffer(3 * FORM_PIECE as u64 * limbs as u64 * 8)?;
            for b in &batches {
                let mut first = vec![Step::Upload(&ib, u32s_as_bytes(&b.idx)), Step::Upload(&vb, words_as_bytes(&b.vals))];
                for (k, part) in b.pushes.chunks(512).enumerate() {
                    let mut steps = if k == 0 { std::mem::take(&mut first) } else { Vec::with_capacity(part.len()) };
                    for (push, items) in part {
                        steps.push(Step::Dispatch8(s.k.form_term, vec![&s.v[0], &ib, &vb], *push, groups(&s.dev, *items)?));
                    }
                    s.run(JOB_FORM, steps, |_| ())?;
                }
            }
        }
        Ok(s)
    }

    /// The dispatches of `terms` over a table of `n` entries, in batches whose index and value
    /// lists fit the two buffers of [`FORM_PIECE`]: a term's sparse, low and high lists are cut into
    /// pieces of at most `FORM_PIECE` entries, and each choice of one piece of each is a dispatch
    /// (`shaders/sidecar_form_term.comp`) adding its share of the term's entries.
    fn form_batches(terms: &[FormTerm], n: usize, limbs: usize) -> Result<Vec<FormBatch>, Error> {
        let mut batches = vec![FormBatch::default()];
        for t in terms {
            let (ns, nl, nh) = (t.sparse_idx.len(), t.lo_idx.len(), t.hi_idx.len());
            if ns == 0 || nl == 0 || nh == 0 || t.sparse_val.len() != ns * limbs || t.lo_val.len() != nl * limbs || t.hi_val.len() != nh * limbs {
                return Err(Error::Shape("a weight term's lists".into()));
            }
            let max = |v: &[u32]| v.iter().max().copied().unwrap_or(0) as usize;
            if max(&t.sparse_idx) + ((max(&t.lo_idx) | max(&t.hi_idx)) << t.low_bits) >= n || max(&t.sparse_idx) >= 1 << t.low_bits {
                return Err(Error::Shape("a weight term past the table".into()));
            }
            let pieces = |len: usize| (0..len.div_ceil(FORM_PIECE)).map(move |p| p * FORM_PIECE..((p + 1) * FORM_PIECE).min(len));
            for s in pieces(ns) {
                for l in pieces(nl) {
                    for h in pieces(nh) {
                        let entries = s.len() + l.len() + h.len();
                        if batches.last().is_some_and(|b| b.idx.len() + entries > 3 * FORM_PIECE) {
                            batches.push(FormBatch::default());
                        }
                        let b = batches.last_mut().expect("a batch");
                        let items = s.len() * l.len() * h.len();
                        let push = [
                            to_u32(s.len(), "sparse")?,
                            to_u32(l.len(), "low half")?,
                            to_u32(h.len(), "high half")?,
                            t.low_bits as u32,
                            to_u32(b.idx.len(), "index")?,
                            to_u32(b.vals.len() / limbs, "value")?,
                            0,
                            0,
                        ];
                        b.idx.extend_from_slice(&t.sparse_idx[s.clone()]);
                        b.idx.extend_from_slice(&t.lo_idx[l.clone()]);
                        b.idx.extend_from_slice(&t.hi_idx[h.clone()]);
                        b.vals.extend_from_slice(&t.sparse_val[s.start * limbs..s.end * limbs]);
                        b.vals.extend_from_slice(&t.lo_val[l.start * limbs..l.end * limbs]);
                        b.vals.extend_from_slice(&t.hi_val[h.start * limbs..h.end * limbs]);
                        b.pushes.push((push, items));
                    }
                }
            }
        }
        batches.retain(|b| !b.pushes.is_empty());
        Ok(batches)
    }

    /// The current `f` and `v` tables, MontFp's words.
    pub fn tables(&self) -> Result<(Vec<u64>, Vec<u64>), Error> {
        let bytes = (self.eb() * self.len) as u64;
        let read = |s: &[&[u8]]| (crate::copy_bytes_to_words(s[0]), crate::copy_bytes_to_words(s[1]));
        self.run(JOB_DOWNLOAD, vec![Step::Download(&self.f[self.cur], 0, bytes), Step::Download(self.v_buf(), 0, bytes)], read)
    }

    /// The current `f` table and its length.
    pub fn f_table(&self) -> (&Buffer, usize) {
        (&self.f[self.cur], self.len)
    }

    /// `Σ mask[i] v[i]` over the current tables (`mask` MontFp's words, as long as they are),
    /// the mask kept for [`Self::add_mask`]; MontFp's words of the sum.
    pub fn mask_claim(&mut self, mask: &[u64]) -> Result<Vec<u64>, Error> {
        let limbs = self.k.limbs32 / 2;
        if self.len < 2 || mask.len() != self.len * limbs {
            return Err(Error::Shape("a mask as long as the tables".into()));
        }
        let eb = self.eb() as u64;
        let m = self.dev.buffer(eb * self.len as u64)?;
        let g = self.sum_groups(self.len / 2);
        let mut steps = vec![Step::Upload(&m, words_as_bytes(mask))];
        steps.push(Step::Dispatch(
            self.k.gkr_fold,
            vec![&m, self.v_buf(), &self.f[1 - self.cur], &self.v[0], &self.r_buf, &self.partials],
            [0, to_u32(self.len, "len")?, 0, 0],
            g as u32,
        ));
        steps.push(Step::Download(&self.partials, 0, 3 * eb * g as u64));
        let bytes = self.run(JOB_ROUND, steps, |s| s[0].to_vec())?;
        let sums = self.reduce(&bytes, g)?;
        self.mask = Some(m);
        (self.k.add_rows)(&sums[..2 * limbs], 2)
    }

    /// `f += beta mask` (`beta` MontFp's words).
    pub fn add_mask(&mut self, beta: &[u64]) -> Result<(), Error> {
        let m = self.mask.as_ref().ok_or_else(|| Error::Shape("a mask before adding it".into()))?;
        let steps = vec![
            Step::Upload(&self.r_buf, words_as_bytes(beta)),
            Step::Dispatch(self.k.axpy, vec![&self.f[self.cur], m, &self.r_buf], [to_u32(self.len, "len")?, 0, 0, 0], groups(&self.dev, self.len)?),
        ];
        self.run(JOB_ROUND, steps, |_| ())
    }

    fn v_buf(&self) -> &Buffer {
        match self.vt {
            VTable::Values(j) => &self.values[j],
            VTable::Ping(i) => &self.v[i],
        }
    }

    /// Add the groups' partial sums.
    fn reduce(&self, bytes: &[u8], groups: usize) -> Result<Vec<u64>, Error> {
        let words = crate::copy_bytes_to_words(bytes);
        let w3 = 3 * self.k.limbs32 / 2;
        (self.k.add_rows)(&words[..groups * w3], groups)
    }

    fn sum_groups(&self, pairs: usize) -> usize {
        pairs.div_ceil(64).clamp(1, SUM_GROUPS)
    }

    /// The round sums of the current tables.
    pub fn sums(&mut self) -> Result<Vec<u64>, Error> {
        if self.len < 2 {
            return Err(Error::Shape("round sums need a pair".into()));
        }
        let g = self.sum_groups(self.len / 2);
        let eb = self.eb() as u64;
        let bytes = self.run(
            JOB_ROUND,
            vec![
                Step::Dispatch(self.k.gkr_fold, vec![&self.f[self.cur], self.v_buf(), &self.f[1 - self.cur], &self.v[0], &self.r_buf, &self.partials], [0, to_u32(self.len, "len")?, 0, 0], g as u32),
                Step::Download(&self.partials, 0, 3 * eb * g as u64),
            ],
            |s| s[0].to_vec(),
        )?;
        self.reduce(&bytes, g)
    }

    /// Fold both tables by `r`; the folded tables' round sums (empty when one entry is left).
    pub fn fold_sums(&mut self, r: &[u64]) -> Result<Vec<u64>, Error> {
        if self.len < 2 || r.len() != self.k.limbs32 / 2 {
            return Err(Error::Shape("a fold needs a pair and one element".into()));
        }
        let len2 = self.len / 2;
        let g = if len2 >= 2 { self.sum_groups(len2 / 2) } else { 1 };
        let eb = self.eb() as u64;
        let next = 1 - self.cur;
        let v_out = match self.vt {
            VTable::Ping(i) => 1 - i,
            VTable::Values(_) => 0,
        };
        let mut steps = vec![
            Step::Upload(&self.r_buf, words_as_bytes(r)),
            Step::Dispatch(self.k.gkr_fold, vec![&self.f[self.cur], self.v_buf(), &self.f[next], &self.v[v_out], &self.r_buf, &self.partials], [1, to_u32(len2, "len")?, 0, 0], g as u32),
        ];
        if len2 >= 2 {
            steps.push(Step::Download(&self.partials, 0, 3 * eb * g as u64));
        }
        let bytes = self.run(JOB_ROUND, steps, |s| s.first().map(|b| b.to_vec()).unwrap_or_default())?;
        (self.cur, self.vt, self.len) = (next, VTable::Ping(v_out), len2);
        if len2 >= 2 { self.reduce(&bytes, g) } else { Ok(Vec::new()) }
    }

    /// `V_0`, the output layer's values.
    pub fn outputs(&self) -> Result<Vec<u64>, Error> {
        let b = &self.values[0];
        self.run(JOB_DOWNLOAD, vec![Step::Download(b, 0, b.size())], |s| crate::copy_bytes_to_words(s[0]))
    }
}
