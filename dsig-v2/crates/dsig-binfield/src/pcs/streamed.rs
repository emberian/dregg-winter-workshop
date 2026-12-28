//! A streamed commitment for a table the caller can pack again.
//!
//! Keep the tree from height 6 up. Each group of 64 leaves is itself a
//! contiguous additive FFT domain, so one evaluation per group recovers
//! both the requested fiber and every sibling below the retained tree.
//! The hash addresses always refer to the whole original tree.

use super::*;

#[path = "streamed_merged.rs"]
pub(super) mod merged;

const OMIT: usize = 6;
const PART_BITS: usize = 23;

// Large tiled CPU proofs can reconstruct the bottom six levels from
// coefficients. The L1 root has 2^24 leaves: retain 24 MiB of digests
// instead of 1,536 MiB. Smaller codes and device states stay resident.
fn can_stream(params: &BinPcsParams) -> bool {
    let k = params.fold_schedule[0];
    let height = params.word_vars + params.log_inv_rate - k;
    if params.word_vars < PART_BITS || k + OMIT > 12 || keeps_code(params) {
        return false;
    }
    match params.encoding {
        OpeningEncoding::CanopyPaths => !params.uses_keccak_merkle() && params.canopy_depth(height) + OMIT <= height,
        OpeningEncoding::Merged => params.uses_keccak_merkle() && k == 5,
    }
}

/// Commit a temporary copy of a packed table. When the result is set aside
/// ([`BinProverState::is_aside`]), the scratch now holds coefficients. Restore
/// the original table before opening. Otherwise the scratch is unchanged.
pub fn commit_repackable(params: &BinPcsParams, scratch: &mut [u64]) -> (BinCommitment, BinProverState) {
    if !can_stream(params) {
        return commit(params, scratch);
    }
    // A single transform buffer now holds two of the former parts.
    let state = commit_at(params, scratch, (PART_BITS + 1).min(params.word_vars));
    (state.commitment.clone(), state)
}

fn commit_at(params: &BinPcsParams, scratch: &mut [u64], part_bits: usize) -> BinProverState {
    assert_eq!(scratch.len(), 1 << params.word_vars);
    // SAFETY: GF2_64 is repr(transparent) over u64 with no invalid bit patterns.
    let coeffs = unsafe { core::slice::from_raw_parts_mut(scratch.as_mut_ptr().cast::<GF2_64>(), scratch.len()) };
    mobius_gf64(coeffs);
    let height = params.word_vars + params.log_inv_rate - params.fold_schedule[0];
    let n = 1usize << (height - OMIT);
    let mut nodes = vec![[0; BIN_DIGEST_BYTES]; 2 * n];
    // Each code part reads the same low coefficient indices in bit-reversed
    // order. Pay for that permutation once up front and undo it afterwards
    // to leave the caller's scratch in coefficient order.
    reverse_blocks(coeffs, part_bits);
    let mut encoder = PartEncoder::with_parts(params, part_bits);
    let roots_per_part = 1 << (part_bits - params.fold_schedule[0] - OMIT);
    let mut trace = PhaseTrace::start();
    for (part, roots) in nodes[n..].chunks_exact_mut(roots_per_part).enumerate() {
        reduce_part(params, &mut encoder, coeffs, part, roots);
        trace.lap(format_args!("commit: part {part} encoded and reduced"));
    }
    reverse_blocks(coeffs, part_bits);
    let tree = BinMerkleTree::build_with(0, nodes, n, |level, index, children, parents| {
        params.merkle_hash().hash_nodes_batch(0, level + OMIT as u32, index, children, parents)
    });
    BinProverState {
        params: params.clone(),
        commitment: BinCommitment { root: tree.root() },
        coeffs: Buf::empty(),
        code0: Buf::empty(),
        code_parts: Vec::new(),
        tree0: Some(tree),
        accel: None,
    }
}

/// The full subtree of an aligned run starting at leaf `first`.
fn subtree(params: &BinPcsParams, first: usize, code: &[GF2_64]) -> BinMerkleTree {
    let k = params.fold_schedule[0];
    let n = code.len() >> k;
    debug_assert!(n.is_power_of_two() && first.is_multiple_of(n));
    let hash = params.merkle_hash();
    let mut nodes = vec![[0; BIN_DIGEST_BYTES]; 2 * n];
    hash.hash_leaves_gf64_at(0, first, code, 1 << k, &mut nodes[n..]);
    BinMerkleTree::build_with(0, nodes, n, |level, offset, children, parents| {
        hash.hash_nodes_batch(0, level, (first >> level) as u64 + offset, children, parents)
    })
}

fn reverse_blocks(coeffs: &mut [GF2_64], p: usize) {
    assert!(coeffs.len().is_multiple_of(1 << p));
    for block in coeffs.chunks_exact_mut(1 << p) {
        let reversed = bit_reversed(block);
        block.copy_from_slice(&reversed);
    }
}

/// Run all but the last (up to six) layers in independent blocks. At
/// this boundary the next butterfly reads halves of exactly one block.
/// Reversal of the low p bits commutes with the weighted sum over high
/// bits, so every summand is a contiguous slice at the same offset.
fn reduce_part(params: &BinPcsParams, encoder: &mut PartEncoder, coeffs: &[GF2_64], part: usize, roots: &mut [BinDigest]) {
    let p = encoder.p;
    let weights = encoder.prepare(part);
    let luts = &encoder.luts;
    let n = 1 << p;
    let size = 1 << FFT_CACHE_BITS;
    let low = p - FFT_CACHE_BITS;
    let last = low.min(FFT_TILE_LAYERS);
    let block = 1 << (p - last);
    assert_eq!(coeffs.len(), weights.len() * n);
    assert!(low - last <= FFT_TILE_LAYERS);
    let code = arena::fill_aligned(n, GF2_64::ZERO, block, 1, |off, dst| {
        let mut a = vec![GF2_64::ZERO; size];
        let mut b = vec![GF2_64::ZERO; size];
        let mut work = vec![GF2_64::ZERO; block];
        for (i, out) in dst.chunks_exact_mut(block).enumerate() {
            for (j, row) in work.chunks_exact_mut(size).enumerate() {
                let at = off + i * block + j * size;
                row.copy_from_slice(&coeffs[at..at + size]);
                for (src, &weight) in coeffs.chunks_exact(n).zip(&weights).skip(1) {
                    crate::clmul::gf64_mul_add_slice(row, &src[at..at + size], weight);
                }
                fft_cache_block(row, 0, p, p, low, luts, &mut a, &mut b);
                row.copy_from_slice(&a);
            }
            if low == last {
                out.copy_from_slice(&work);
            } else {
                fft_pass(&work, out, 0, p, low, low - last, luts, None);
            }
        }
    });
    dsig_field::traffic::pass::<GF2_64>(n, weights.len(), 1);

    // The last pass emits whole groups of 64 leaves. Hash and reduce them
    // here, retaining only the roots and never allocating the final code.
    // Each level uses absolute addresses in the original tree.
    let k = params.fold_schedule[0];
    let hash = params.merkle_hash();
    // Two full six-layer FFT tiles keep even the last hash level batched.
    let tile = 2 * (FFT_TILE_ROW << FFT_TILE_LAYERS);
    let leaves = tile >> k;
    let group = leaves >> OMIT;
    assert_eq!(roots.len(), n >> (k + OMIT));
    par::for_each_aligned_chunk_mut(roots, group, 1, |off, dst| {
        let mut values = vec![GF2_64::ZERO; tile];
        let mut nodes = vec![[0; BIN_DIGEST_BYTES]; 2 * leaves];
        for (i, out) in dst.chunks_exact_mut(group).enumerate() {
            let at = (off + i * group) << (k + OMIT);
            fft_pass(&code, &mut values, at, p, last, last, luts, None);
            let first = (part << (p - k)) + (at >> k);
            hash.hash_leaves_gf64_at(0, first, &values, 1 << k, &mut nodes[leaves..]);
            for level in 1..=OMIT {
                let len = leaves >> level;
                let (top, bottom) = nodes.split_at_mut(2 * len);
                hash.hash_nodes_batch(0, level as u32, (first >> level) as u64, &bottom[..2 * len], &mut top[len..]);
            }
            out.copy_from_slice(&nodes[group..2 * group]);
        }
    });
    dsig_field::traffic::pass::<GF2_64>(n, 1, 0);
}

fn append_roots(params: &BinPcsParams, coeffs: &[GF2_64], part_bits: usize, omit: usize, roots: &mut Vec<BinDigest>) {
    let k = params.fold_schedule[0];
    let mut encoder = PartEncoder::with_parts(params, part_bits);
    let mut trace = PhaseTrace::start();
    for part in 0..1usize << (params.word_vars + params.log_inv_rate - part_bits) {
        let code = encoder.encode(coeffs, part, None);
        let tree = subtree(params, part << (part_bits - k), &code);
        roots.extend_from_slice(tree.level(part_bits - k - omit));
        trace.lap(format_args!("commit: part {part} encoded and reduced"));
    }
}

/// Encode the first folded polynomial directly into the retained extension
/// code. Each limb uses a transform of only the polynomial's own padded
/// length on successive cosets. At m=20 this takes 16 MiB per FFT buffer,
/// and no additional full set of limb codes is resident.
pub(super) fn encode_folded<E: ChallengeField>(params: &BinPcsParams, subs: &Subspaces, step: usize, low: &[E], high: E) -> Vec<E> {
    let m = params.word_vars - step;
    let vars = m + 1;
    let n = 1usize << vars;
    let mut out = vec![E::ZERO; 1 << (m + params.log_inv_rate)];
    let mut luts: Vec<_> = (0..vars).map(|s| subs.byte_luts(step + s)).collect();
    // The high coefficient is at 2^m, index 1 after bit reversal.
    for limb in 0..E::WORDS {
        let row = par::map_range(n, 1 << 14, |i| {
            if i == 1 {
                high.words()[limb]
            } else if i & 1 == 0 {
                low[i.reverse_bits() >> (usize::BITS as usize - vars)].words()[limb]
            } else {
                GF2_64::ZERO
            }
        });
        for (part, dst) in out.chunks_exact_mut(n).enumerate() {
            set_fft_part(subs, step, &mut luts, vars, part);
            let code = additive_fft_luts(&row, vars, &luts, 0);
            par::for_each_chunk_mut(dst, 1 << 12, |off, chunk| {
                for (o, &x) in chunk.iter_mut().zip(&code[off..]) {
                    o.words_mut()[limb] = x;
                }
            });
            dsig_field::traffic::stream(n * 8, n * 8);
        }
    }
    out
}

/// A caller requesting a deeper auxiliary canopy than we kept can still
/// export it, regenerating the code a part at a time.
pub(super) fn canopy(state: &BinProverState, tree: &BinMerkleTree, depth: usize) -> Vec<BinDigest> {
    let p = &state.params;
    let height = p.word_vars + p.log_inv_rate - p.fold_schedule[0];
    let depth = depth.min(height);
    if depth <= tree.num_leaves().ilog2() as usize {
        tree.level(depth).to_vec()
    } else {
        let mut level = Vec::with_capacity(1 << depth);
        append_roots(p, &state.coeffs, PART_BITS.min(p.word_vars), height - depth, &mut level);
        level
    }
}

pub(super) fn paths<E: ChallengeField>(state: &BinProverState, tree: &BinMerkleTree, drawn: &[usize], depth: usize) -> TreeOpening<E> {
    let params = &state.params;
    let k = params.fold_schedule[0];
    let queries: Vec<_> = drawn.iter().map(|&q| q >> OMIT).collect();
    let mut blocks = vec![GF2_64::ZERO; queries.len() << (k + OMIT)];
    encode_fibers(params, &state.coeffs, &queries, &mut blocks, k + OMIT);
    let mut base_fibers = Vec::with_capacity(drawn.len() << k);
    let height = params.word_vars + params.log_inv_rate - k;
    let mut siblings = Vec::with_capacity(drawn.len() * (height - depth));
    for (&q, block) in drawn.iter().zip(blocks.chunks_exact(1 << (k + OMIT))) {
        let group = q >> OMIT;
        let local = q - (group << OMIT);
        let lower = subtree(params, group << OMIT, block);
        base_fibers.extend_from_slice(&block[local << k..(local + 1) << k]);
        siblings.extend(lower.path(local, 0));
        siblings.extend(tree.path(group, depth));
    }
    TreeOpening { base_fibers, ext_fibers: Vec::new(), siblings }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn regenerated_paths_match_the_full_tree_and_transcript() {
        for k in [5, 6] {
            compare_paths(k, 17);
        }
    }

    #[test]
    fn streamed_high_coefficients_match_the_full_tree_and_transcript() {
        // Four coefficient blocks per part. Both the folded weights and
        // the shifted FFT tables change between successive parts.
        compare_paths(6, 19);
    }

    #[test]
    fn streamed_last_part_matches_two_separately_hashed_halves() {
        // A nonzero coset and absolute tree addresses, using the production
        // block sizes. The reference keeps each half's entire code and tree.
        let params = BinPcsParams::new_with_schedule(31, 4, vec![6, 5, 4, 3], 7, BinTarget::Common128, 0)
            .unwrap().with_encoding(OpeningEncoding::CanopyPaths);
        let p = PART_BITS + 1;
        let k = params.fold_schedule[0];
        let part = (1 << (params.word_vars + params.log_inv_rate - p)) - 1;
        let mut rng = SplitMix64::new(0xbadcafe);
        let mut coeffs: Vec<_> = (0..1 << params.word_vars).map(|_| GF2_64(rng.next_u64())).collect();
        let mut halves = PartEncoder::with_parts(&params, p - 1);
        let mut expected = Vec::new();
        for i in [2 * part, 2 * part + 1] {
            let code = halves.encode(&coeffs, i, None);
            let tree = subtree(&params, i << (p - 1 - k), &code);
            expected.extend_from_slice(tree.level(p - 1 - k - OMIT));
        }
        let mut combined = PartEncoder::with_parts(&params, p);
        let mut roots = vec![[0; BIN_DIGEST_BYTES]; expected.len()];
        reverse_blocks(&mut coeffs, p);
        reduce_part(&params, &mut combined, &coeffs, part, &mut roots);
        assert!(roots == expected, "the retained subtrees differ");
    }

    fn compare_paths(k: usize, m: usize) {
        let params = BinPcsParams::new_with_schedule(m + 6, 3, vec![k, m - 7 - k], 7, BinTarget::Common128, 0)
            .unwrap().with_encoding(OpeningEncoding::CanopyPaths);
        let mut rng = SplitMix64::new(0xfeed);
        let words: Vec<_> = (0..1 << params.word_vars).map(|_| rng.next_u64()).collect();
        let (root, full) = commit(&params, &words);
        let mut scratch = words.clone();
        let mut short = commit_at(&params, &mut scratch, 17);
        assert_eq!(scratch, crate::gf64::as_words(&full.coeffs));
        assert_eq!(short.commitment(), &root);
        assert!(short.is_aside());
        short.restore(arena::map(words.len(), 1 << 12, |i| GF2_64(words[i])));
        let height = params.stage_leaf_bits()[0];
        for depth in [0, height - OMIT, height - 1] {
            assert_eq!(short.stage0_canopy(depth), full.stage0_canopy(depth));
        }
        let part = 1 << (17 - k);
        let edges = [(1 << height) - 1, 63, 64, 0, 65, part - 1, part, part + 63, part + 64];
        let positions: [usize; 55] = core::array::from_fn(|i| edges[i % edges.len()]);
        let paths = |state| canopy_path_openings::<BinExt192>(&params, state, &[], &positions);
        assert_eq!(paths(&short), paths(&full));
        let point: Vec<_> = (0..params.bit_vars).map(|_| BinExt192([(); 3].map(|_| GF2_64(rng.next_u64())))).collect();
        let claims = [(point.clone(), crate::poly::mle_eval_bits(&words, &point))];
        let transcript = || BinTranscript::new(b"streamed-paths");
        let prove = |state| {
            let mut t = transcript();
            let proof = open(&params, state, &claims, &mut t).unwrap();
            (proof, t.device_duplex())
        };
        let (mut proof, after) = prove(&short);
        let (want, expected) = prove(&full);
        assert_eq!(proof.to_bytes(), want.to_bytes());
        assert_eq!(after, expected);
        verify(&params, &root, &claims, &proof, &mut transcript()).unwrap();
        proof.openings[0].siblings[0][0] ^= 1;
        assert!(verify(&params, &root, &claims, &proof, &mut transcript()).is_err());
    }
}
