//! One unmasked Stage-0 oracle and a sequence of affine-folded quintic oracles.
//! Query positions are drawn only after the next root and OOD values (or final
//! polynomial) have been absorbed. The transcript determines every payload length.
use super::tree::Hash;
use super::*;
use crate::field::GoldilocksOps as _;
use crate::zk_hem::v2::hash::{CanopyTree, verify_canopy};

enum Codeword {
    Base(Vec<F>),
    Extension(Vec<E>),
    #[cfg(feature = "vulkan")]
    BaseWords(Vec<[u64; 1]>),
    #[cfg(feature = "vulkan")]
    ExtensionWords(Vec<[u64; 5]>),
}

impl Codeword {
    fn write_symbols_into(&self, dims: &pcs::StageDims, j: usize, dst: &mut [u8]) {
        let arity = dims.arity();
        match self {
            Self::Base(v) => {
                debug_assert_eq!(dst.len(), 8 * arity);
                for (t, chunk) in dst.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                    *chunk = v[j + t * dims.fibers].to_le_bytes();
                }
            }
            Self::Extension(v) => {
                debug_assert_eq!(dst.len(), 40 * arity);
                for (t, chunk) in dst.as_chunks_mut::<40>().0.iter_mut().enumerate() {
                    *chunk = v[j + t * dims.fibers].to_le_bytes();
                }
            }
            #[cfg(feature = "vulkan")]
            Self::BaseWords(v) => {
                debug_assert_eq!(dst.len(), 8 * arity);
                for (t, chunk) in dst.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                    *chunk = F::from_u64_reduced(v[j + t * dims.fibers][0]).to_le_bytes();
                }
            }
            #[cfg(feature = "vulkan")]
            Self::ExtensionWords(v) => {
                debug_assert_eq!(dst.len(), 40 * arity);
                for (t, chunk) in dst.as_chunks_mut::<40>().0.iter_mut().enumerate() {
                    *chunk = E(v[j + t * dims.fibers].map(F::from_u64_reduced)).to_le_bytes();
                }
            }
        }
    }

    fn symbols(&self, dims: &pcs::StageDims, j: usize) -> Vec<u8> {
        let width = dims.arity()
            * match self {
                Self::Base(_) => 8,
                Self::Extension(_) => 40,
                #[cfg(feature = "vulkan")]
                Self::BaseWords(_) => 8,
                #[cfg(feature = "vulkan")]
                Self::ExtensionWords(_) => 40,
            };
        let mut bytes = vec![0u8; width];
        self.write_symbols_into(dims, j, &mut bytes);
        bytes
    }
}

struct Oracle<const N: usize> {
    code: Codeword,
    tree: CanopyTree<N>,
}

fn commit_cpu<const N: usize>(
    hash: impl Hash<N>,
    stage: usize,
    d: &pcs::StageDims,
    code: Codeword,
) -> Oracle<N> {
    let mut leaves = vec![[0; N]; d.fibers];
    let width = d.arity() * if stage == 0 { 8 } else { 40 };
    {
        let _p = crate::profile::span("hqm2_leaf_hash");
        pcs::par_chunks_mut(&mut leaves, |off, part| {
            let mut raw_bufs = vec![0u8; 8 * width];
            let mut pos = 0usize;
            while pos < part.len() {
                let take = (part.len() - pos).min(8);
                for k in 0..take {
                    let dst = &mut raw_bufs[k * width..(k + 1) * width];
                    code.write_symbols_into(d, off + pos + k, dst);
                }
                let mut items = [(0usize, [].as_slice()); 8];
                for k in 0..take {
                    items[k] = (off + pos + k, &raw_bufs[k * width..(k + 1) * width]);
                }
                hash.leaves_batch(stage, &items[..take], &mut part[pos..pos + take]);
                pos += take;
            }
        });
    }
    let tree = {
        let _p = crate::profile::span("hqm2_tree_build");
        CanopyTree::build(hash, stage as u8, leaves)
    };
    Oracle { code, tree }
}

fn decode_fiber_into(stage: usize, mut raw: &[u8], out: &mut [E]) -> Option<()> {
    for slot in out.iter_mut() {
        *slot = if stage == 0 {
            let bytes = raw.split_off(..8)?;
            E::from_base(F::from_u64_reduced(
                qsag_whir_verified::decode_canonical_u64_at(bytes, 0)?,
            ))
        } else {
            read_e(&mut raw)?
        };
    }
    Some(())
}

type Shifts = Vec<(F, E)>;

fn indices(ch: &mut Transcript, d: &pcs::StageDims) -> Vec<usize> {
    ch.squeeze_distinct_indices(b"QUERY", d.fibers, d.queries)
}

fn answer<const N: usize>(
    oracle: &Oracle<N>,
    stage: usize,
    d: &pcs::StageDims,
    chals: &[[E; 3]],
    ch: &mut Transcript,
    out: &mut Vec<u8>,
) -> Shifts {
    let idx = indices(ch, d);
    let mut shifts = Vec::with_capacity(idx.len());
    let mut fiber_buf = [E::ZERO; 64];
    let arity = d.arity();
    let mut x0s = Vec::with_capacity(idx.len());
    for &j in &idx {
        x0s.push(d.fiber_base(j));
    }
    let mut x0_invs = vec![F::ZERO; idx.len()];
    pcs::batch_invert_goldilocks(&x0s, &mut x0_invs);
    for (k, &j) in idx.iter().enumerate() {
        let bytes = oracle.code.symbols(d, j);
        decode_fiber_into(stage, &bytes, &mut fiber_buf[..arity])
            .expect("encoded canonical symbols");
        shifts.push(pcs::fold_fiber_slice(
            &mut fiber_buf[..arity],
            x0s[k],
            x0_invs[k],
            chals,
        ));
        out.extend(bytes);
    }
    for sibling in oracle.tree.open(&idx) {
        out.extend_from_slice(&sibling);
    }
    shifts
}

fn check<const N: usize, H: Hash<N> + Send + Sync + 'static>(
    h: H,
    root: &[u8; N],
    stage: usize,
    d: &pcs::StageDims,
    chals: &[[E; 3]],
    idx: &[usize],
    payload_arc: &alloc::sync::Arc<Vec<u8>>,
    input: &mut &[u8],
) -> Option<Shifts> {
    let q = idx.len();
    let arity = d.arity();
    let width = arity * if stage == 0 { 8 } else { 40 };
    #[cfg_attr(not(feature = "std"), allow(unused_variables))]
    let sym_offset = payload_arc.len().checked_sub(input.len())?;
    let (split, end) = {
        let _p = crate::profile::span("hqm2_opening_bounds");
        let siblings_count =
            qsag_whir_verified::compute_steiner_multiproof_siblings(d.log_leaves() as u32, idx)?;
        let split = q.checked_mul(width)?;
        let path_bytes = siblings_count.checked_mul(N)?;
        let end = split.checked_add(path_bytes)?;
        if end > input.len() {
            return None;
        }
        (split, end)
    };
    let (symbols, path) = input.split_off(..end)?.split_at(split);
    let (siblings, tail) = path.as_chunks::<N>();
    if !tail.is_empty() {
        return None;
    }

    // Precompute fiber bases `x0_k` and batch-invert all of them with a single Goldilocks inv.
    let g = F::two_adic_generator(d.log_domain);
    let mut x0s = Vec::with_capacity(q);
    if let Some(&first) = idx.first() {
        let mut cur = d.fiber_base(first);
        let mut prev = first;
        x0s.push(cur);
        for &j in &idx[1..] {
            cur = cur.const_mul(g.pow((j - prev) as u64));
            prev = j;
            x0s.push(cur);
        }
    }
    let mut x0_invs = vec![F::ZERO; q];
    pcs::batch_invert_goldilocks(&x0s, &mut x0_invs);

    // Parallelize SIMD leaf hashing + fiber folding across idle persistent pool workers when
    // verifying large query bursts (e.g. Stage 0 has 267 fibers of arity 64).
    #[cfg(feature = "std")]
    let (leaves, shifts) = {
        let sub_workers = crate::pool::available_sub_workers();
        if sub_workers > 1 && q >= 64 {
            let chunk_q = q.div_ceil(sub_workers).max(16).div_ceil(4) * 4;
            let num_chunks = q.div_ceil(chunk_q);
            let payload_shared = alloc::sync::Arc::clone(payload_arc);
            let idx_shared: alloc::sync::Arc<[usize]> = idx.into();
            let x0s_shared: alloc::sync::Arc<[F]> = x0s.into();
            let x0_invs_shared: alloc::sync::Arc<[F]> = x0_invs.into();
            let chals_shared: alloc::sync::Arc<[[E; 3]]> = chals.into();
            let parts: Vec<Option<(Vec<(usize, [u8; N])>, Shifts)>> =
                crate::pool::map_indices(num_chunks, 1, move |c| {
                    let start = c * chunk_q;
                    let stop = (start + chunk_q).min(q);
                    let len = stop - start;
                    let syms = &payload_shared[sym_offset + start * width..sym_offset + stop * width];
                    let mut leaf_items = Vec::with_capacity(len);
                    for (local_k, bytes) in syms.chunks_exact(width).enumerate() {
                        leaf_items.push((idx_shared[start + local_k], bytes));
                    }
                    let mut digests = vec![[0u8; N]; len];
                    h.leaves_batch(stage, &leaf_items, &mut digests);
                    let mut part_leaves = Vec::with_capacity(len);
                    for (local_k, digest) in digests.into_iter().enumerate() {
                        part_leaves.push((idx_shared[start + local_k], digest));
                    }
                    let mut part_shifts = Vec::with_capacity(len);
                    if stage == 0 {
                        let mut base_buf = [F::ZERO; 64];
                        for (local_k, bytes) in syms.chunks_exact(width).enumerate() {
                            for (slot, chunk) in base_buf[..arity]
                                .iter_mut()
                                .zip(bytes.as_chunks::<8>().0)
                            {
                                *slot = F::from_canonical_u64(u64::from_le_bytes(*chunk))?;
                            }
                            let k = start + local_k;
                            part_shifts.push(pcs::fold_fiber_base_slice(
                                &base_buf[..arity],
                                x0s_shared[k],
                                x0_invs_shared[k],
                                &chals_shared,
                            ));
                        }
                    } else {
                        let mut fiber_buf = [E::ZERO; 64];
                        for (local_k, bytes) in syms.chunks_exact(width).enumerate() {
                            decode_fiber_into(stage, bytes, &mut fiber_buf[..arity])?;
                            let k = start + local_k;
                            part_shifts.push(pcs::fold_fiber_slice(
                                &mut fiber_buf[..arity],
                                x0s_shared[k],
                                x0_invs_shared[k],
                                &chals_shared,
                            ));
                        }
                    }
                    Some((part_leaves, part_shifts))
                });
            let mut leaves = Vec::with_capacity(q);
            let mut shifts = Vec::with_capacity(q);
            for part in parts {
                let (pl, ps) = part?;
                leaves.extend(pl);
                shifts.extend(ps);
            }
            (leaves, shifts)
        } else {
            let leaves = {
                let _p = crate::profile::span("hqm2_leaves_batch");
                let mut leaf_items: Vec<(usize, &[u8])> = Vec::with_capacity(q);
                for (&j, bytes) in idx.iter().zip(symbols.chunks_exact(width)) {
                    leaf_items.push((j, bytes));
                }
                let mut digests = vec![[0u8; N]; q];
                h.leaves_batch(stage, &leaf_items, &mut digests);
                let mut leaves: Vec<(usize, [u8; N])> = Vec::with_capacity(q);
                for (&j, digest) in idx.iter().zip(digests) {
                    leaves.push((j, digest));
                }
                leaves
            };
            let _p = crate::profile::span("hqm2_fold_fibers");
            let mut shifts = Vec::with_capacity(q);
            if stage == 0 {
                let mut base_buf = [F::ZERO; 64];
                for (k, bytes) in symbols.chunks_exact(width).enumerate() {
                    for (slot, chunk) in base_buf[..arity]
                        .iter_mut()
                        .zip(bytes.as_chunks::<8>().0)
                    {
                        *slot = F::from_canonical_u64(u64::from_le_bytes(*chunk))?;
                    }
                    shifts.push(pcs::fold_fiber_base_slice(
                        &base_buf[..arity],
                        x0s[k],
                        x0_invs[k],
                        chals,
                    ));
                }
            } else {
                let mut fiber_buf = [E::ZERO; 64];
                for (k, bytes) in symbols.chunks_exact(width).enumerate() {
                    decode_fiber_into(stage, bytes, &mut fiber_buf[..arity])?;
                    shifts.push(pcs::fold_fiber_slice(
                        &mut fiber_buf[..arity],
                        x0s[k],
                        x0_invs[k],
                        chals,
                    ));
                }
            }
            (leaves, shifts)
        }
    };

    #[cfg(not(feature = "std"))]
    let (leaves, shifts) = {
        let mut leaf_items: Vec<(usize, &[u8])> = Vec::with_capacity(q);
        for (&j, bytes) in idx.iter().zip(symbols.chunks_exact(width)) {
            leaf_items.push((j, bytes));
        }
        let mut digests = vec![[0u8; N]; q];
        h.leaves_batch(stage, &leaf_items, &mut digests);
        let mut leaves: Vec<(usize, [u8; N])> = Vec::with_capacity(q);
        for (&j, digest) in idx.iter().zip(digests) {
            leaves.push((j, digest));
        }
        let mut shifts = Vec::with_capacity(q);
        if stage == 0 {
            let mut base_buf = [F::ZERO; 64];
            for (k, bytes) in symbols.chunks_exact(width).enumerate() {
                for (slot, chunk) in base_buf[..arity]
                    .iter_mut()
                    .zip(bytes.as_chunks::<8>().0)
                {
                    *slot = F::from_canonical_u64(u64::from_le_bytes(*chunk))?;
                }
                shifts.push(pcs::fold_fiber_base_slice(
                    &base_buf[..arity],
                    x0s[k],
                    x0_invs[k],
                    chals,
                ));
            }
        } else {
            let mut fiber_buf = [E::ZERO; 64];
            for (k, bytes) in symbols.chunks_exact(width).enumerate() {
                decode_fiber_into(stage, bytes, &mut fiber_buf[..arity])?;
                shifts.push(pcs::fold_fiber_slice(
                    &mut fiber_buf[..arity],
                    x0s[k],
                    x0_invs[k],
                    chals,
                ));
            }
        }
        (leaves, shifts)
    };

    // Verify the Steiner-pruned Canopy multiproof (SIMD-batched per Merkle level).
    {
        let _p = crate::profile::span("hqm2_verify_canopy");
        if !verify_canopy(h, stage as u8, d.log_leaves(), root, &leaves, siblings) {
            return None;
        }
    }
    Some(shifts)
}

fn ood_points<const K: usize>(ch: &mut Transcript) -> [E; K] {
    core::array::from_fn(|_| ch.squeeze_fp5(b"OOD_POINT"))
}

fn first_claim(ch: &mut Transcript, points: [E; 5], values: &[E; 5], claim: &mut E) -> Vec<(E, E)> {
    ch.absorb_fp5_slice(b"FIRST_OOD", values);
    points
        .into_iter()
        .zip(values)
        .map(|(p, &v)| {
            let w = ch.squeeze_fp5(b"OOD_WEIGHT");
            *claim += w * v;
            (w, p)
        })
        .collect()
}

fn tensor(point: &[E]) -> Vec<E> {
    let mut kernel = vec![E::ONE; 1 << point.len()];
    for (i, &r) in point.iter().enumerate() {
        let (lo, hi) = kernel[..2 << i].split_at_mut(1 << i);
        for (&x, y) in lo.iter().zip(hi) {
            *y = x * r;
        }
    }
    kernel
}

fn fold<T: pcs::Coef>(
    coeffs: &[T],
    state: &mut pcs::Folding,
    step_vars: usize,
    ch: &mut Transcript,
    out: &mut Vec<u8>,
) -> (Vec<E>, Vec<[E; 3]>) {
    let mut poly = Vec::new();
    let mut challenges = Vec::with_capacity(step_vars);
    for i in 0..step_vars {
        let result = if i == 0 {
            pcs::prove_fold(coeffs, state, 0, ch)
        } else {
            pcs::prove_fold(&poly, state, 0, ch)
        };
        let (next, values, chal) = result.expect("public folds have no mask-rank guard");
        write_es(out, &values);
        challenges.push(chal);
        poly = next;
    }
    (poly, challenges)
}

pub(super) fn prove<const N: usize>(
    hash: impl Hash<N>,
    mut st: Statement,
    rows: Vec<[F; NUM_TRACE_COLS]>,
    #[cfg(feature = "vulkan")] gpu: Option<&qsag_accel::vulkan::PublicVulkanFp5Session<'_>>,
) -> Result<Vec<u8>, Error> {
    let coeffs = {
        let _p = crate::profile::span("hqm2_monomial");
        crate::pcs::hypercube_to_monomial_coeffs(rows.as_flattened())
    };
    let d0 = st.dims[0];
    #[cfg(feature = "vulkan")]
    let mut oracle = match gpu {
        Some(gpu) => {
            let (code, tree) = crate::vulkan::commit_base_words(
                gpu,
                hash,
                &coeffs,
                d0.log_domain,
                hash.gpu_profile(),
                0,
                d0.arity(),
            )
            .map_err(Error::Vulkan)?;
            Oracle {
                code: Codeword::BaseWords(code),
                tree,
            }
        }
        None => commit_cpu(
            hash,
            0,
            &d0,
            Codeword::Base(pcs::encode_base(&coeffs, d0.log_domain)),
        ),
    };
    #[cfg(not(feature = "vulkan"))]
    let mut oracle = {
        let code = {
            let _p = crate::profile::span("hqm2_encode0");
            Codeword::Base(pcs::encode_base(&coeffs, d0.log_domain))
        };
        let _p = crate::profile::span("hqm2_commit0");
        commit_cpu(hash, 0, &d0, code)
    };
    let root = oracle.tree.root();
    let mut out = root.to_vec();
    st.transcript.absorb(b"ROOT", &root);
    let (point, mut claim) = {
        let _p = crate::profile::span("hqm2_rows_prove");
        rows::prove(&mut st, rows, &mut out).ok_or(Error::InconsistentTrace)?
    };
    let ch = &mut st.transcript;
    let points = ood_points(ch);
    let values = pcs::eval_poly(&coeffs, points);
    write_es(&mut out, &values);
    let terms = first_claim(ch, points, &values, &mut claim);
    let mut kernel = tensor(&point);
    pcs::add_points(&mut kernel, &terms);
    let mut state = pcs::Folding {
        kernel,
        points: terms,
        claim,
    };
    let (mut poly, mut challenges) = {
        let _p = crate::profile::span("hqm2_fold0");
        fold(&coeffs, &mut state, d0.step_vars, ch, &mut out)
    };
    drop(coeffs);
    for (i, d) in st.dims.iter().enumerate().skip(1) {
        #[cfg(feature = "vulkan")]
        let next = match gpu {
            Some(gpu) => {
                let (code, tree) = crate::vulkan::commit_ext_words(
                    gpu,
                    hash,
                    &poly,
                    d.log_domain,
                    F::NON_RESIDUE,
                    hash.gpu_profile(),
                    i as u8,
                    d.arity(),
                )
                .map_err(Error::Vulkan)?;
                Oracle {
                    code: Codeword::ExtensionWords(code),
                    tree,
                }
            }
            None => {
                let code = {
                    let _p = crate::profile::span("hqm2_encode_stage");
                    Codeword::Extension(pcs::encode_ext(&poly, d.log_domain))
                };
                let _p = crate::profile::span("hqm2_commit_stage");
                commit_cpu(hash, i, d, code)
            }
        };
        #[cfg(not(feature = "vulkan"))]
        let next = {
            let code = {
                let _p = crate::profile::span("hqm2_encode_stage");
                Codeword::Extension(pcs::encode_ext(&poly, d.log_domain))
            };
            let _p = crate::profile::span("hqm2_commit_stage");
            commit_cpu(hash, i, d, code)
        };
        let root = next.tree.root();
        out.extend_from_slice(&root);
        ch.absorb(b"ROOT", &root);
        let points = ood_points(ch);
        let values = pcs::eval_poly(&poly, points);
        write_es(&mut out, &values);
        ch.absorb_fp5_slice(b"OOD_EVAL", &values);
        let shifts = {
            let _p = crate::profile::span("hqm2_answer");
            answer(&oracle, i - 1, &st.dims[i - 1], &challenges, ch, &mut out)
        };
        oracle = next;
        let (terms, delta) = pcs::stage_claims(points, &values, &shifts, ch);
        pcs::add_points(&mut state.kernel, &terms);
        state.points.extend(terms);
        state.claim += delta;
        let folded = {
            let _p = crate::profile::span("hqm2_fold_stage");
            fold(&poly, &mut state, d.step_vars, ch, &mut out)
        };
        poly = folded.0;
        challenges = folded.1;
    }
    let last = st.dims.len() - 1;
    write_es(&mut out, &poly);
    ch.absorb_fp5_slice(b"FINAL_POLY", &poly);
    {
        let _p = crate::profile::span("hqm2_answer_final");
        answer(&oracle, last, &st.dims[last], &challenges, ch, &mut out);
    }
    if ch.exhausted() {
        return Err(Error::TranscriptLimit);
    }
    Ok(out)
}

pub(super) fn verify<const N: usize, H: Hash<N> + Send + Sync + 'static>(
    hash: H,
    mut st: Statement,
    payload_arc: &alloc::sync::Arc<Vec<u8>>,
) -> Option<()> {
    let mut input: &[u8] = payload_arc.as_slice();
    let mut root = take(&mut input).filter(H::canonical)?;
    st.transcript.absorb(b"ROOT", &root);
    let ((point, mut claim), _row_terminal) = {
        let _p = crate::profile::span("hqm2_rows_verify");
        rows::verify(&mut st, &mut input)?
    };
    let row_len = point.len().checked_sub(crate::trace::LOG_TRACE_COLS)?;
    if row_len > 20 || !(3..=4).contains(&st.dims.len()) {
        return None;
    }
    let terms = [pcs::TensorTerm {
        weight: E::ONE,
        point,
    }];
    let mut kernel = pcs::KernelTerms::new(&terms);
    let ch = &mut st.transcript;
    let points = ood_points(ch);
    kernel.points = first_claim(ch, points, &read_es(&mut input)?, &mut claim);
    let mut challenges = Vec::new();
    let mut folded_sum = 0u32;
    for (i, d) in st.dims.iter().enumerate() {
        if !(1..=6).contains(&d.step_vars) {
            return None;
        }
        folded_sum += d.step_vars as u32;
        if i > 0 {
            let next = take(&mut input).filter(H::canonical)?;
            ch.absorb(b"ROOT", &next);
            let points = ood_points(ch);
            let values = read_es(&mut input)?;
            ch.absorb_fp5_slice(b"OOD_EVAL", &values);
            let idx = indices(ch, &st.dims[i - 1]);
            let shifts = check(
                hash,
                &root,
                i - 1,
                &st.dims[i - 1],
                &challenges,
                &idx,
                payload_arc,
                &mut input,
            )?;
            let (terms, delta) = pcs::stage_claims(points, &values, &shifts, ch);
            kernel.points.extend(terms);
            claim += delta;
            root = next;
        }
        challenges.clear();
        let stage_bytes = input.split_off(..200 * d.step_vars)?;
        for bytes in stage_bytes.as_chunks::<200>().0 {
            let mut round = bytes.as_slice();
            let chal = pcs::verify_fold(&read_es(&mut round)?, &mut claim, &mut kernel, ch);
            challenges.push(chal);
        }
    }
    let last = st.dims.len() - 1;
    let d = &st.dims[last];
    let early_stop_vars = d.vars.checked_sub(d.step_vars)?;
    if early_stop_vars > 8
        || !qsag_whir_verified::verify_quintic_schedule_envelope(
            row_len as u32 + 8,
            early_stop_vars as u32,
            folded_sum,
            st.dims.len() as u32,
        )
    {
        return None;
    }
    let final_len = (1 << early_stop_vars) + 2;
    let poly = (0..final_len)
        .map(|_| read_e(&mut input))
        .collect::<Option<Vec<_>>>()?;
    {
        let _p = crate::profile::span("hqm2_kernel_apply");
        if !qsag_whir_verified::verify_ood_pin_eq_fp5(
            kernel.apply(&poly).to_verified(),
            claim.to_verified(),
        ) {
            return None;
        }
    }
    ch.absorb_fp5_slice(b"FINAL_POLY", &poly);
    let idx = indices(ch, d);
    let shifts = check(hash, &root, last, d, &challenges, &idx, payload_arc, &mut input)?;
    let _p = crate::profile::span("hqm2_final_pins");
    (!ch.exhausted() && input.is_empty() && pcs::verify_at_base_pins(&poly, &shifts)).then_some(())
}
