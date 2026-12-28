//! Open a sorted set of stage-zero queries from the retained tree and
//! the packed table. The verifier expects one merged frontier, ordered
//! by height and then by position, including below the retained leaves.

use super::*;

pub(in crate::pcs) fn opening<E: ChallengeField>(state: &BinProverState, tree: &BinMerkleTree, queries: &[usize]) -> TreeOpening<E> {
    let params = &state.params;
    let k = params.fold_schedule[0];
    assert_eq!(tree.num_leaves() << OMIT, 1 << (params.word_vars + params.log_inv_rate - k), "retained stage-zero tree");
    debug_assert!(queries.windows(2).all(|w| w[0] < w[1]));

    // Reconstruct each touched subtree once, even for adjacent queries.
    let mut groups: Vec<_> = queries.iter().map(|q| q >> OMIT).collect();
    groups.dedup();
    let mut blocks = vec![GF2_64::ZERO; groups.len() << (k + OMIT)];
    encode_fibers(params, &state.coeffs, &groups, &mut blocks, k + OMIT);
    let mut base_fibers = Vec::with_capacity(queries.len() << k);
    let mut levels: [Vec<BinDigest>; OMIT] = core::array::from_fn(|_| Vec::new());
    let chunks = queries.chunk_by(|a, b| a >> OMIT == b >> OMIT);
    for (chunk, block) in chunks.zip(blocks.chunks_exact(1 << (k + OMIT))) {
        let first = (chunk[0] >> OMIT) << OMIT;
        let lower = subtree(params, first, block);
        for &q in chunk {
            let off = (q - first) << k;
            base_fibers.extend_from_slice(&block[off..off + (1 << k)]);
        }
        // At each height, queries under one parent are consecutive. Its
        // sibling digest is needed exactly when only one child was queried.
        for (h, siblings) in levels.iter_mut().enumerate() {
            let row = lower.level(OMIT - h);
            for family in chunk.chunk_by(|a, b| a >> (h + 1) == b >> (h + 1)) {
                let child = family[0] >> h;
                if family[family.len() - 1] >> h == child {
                    siblings.push(row[(child ^ 1) - (first >> h)]);
                }
            }
        }
    }
    let mut siblings: Vec<_> = levels.into_iter().flatten().collect();
    siblings.extend(tree.open(&groups));
    TreeOpening { base_fibers, ext_fibers: Vec::new(), siblings }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn l1_root_streams_but_smaller_rooms_keep_their_code() {
        let root = BinPcsParams::new_with_schedule(31, 4, vec![5, 4, 4, 3, 3], 6, BinTarget::Everyday80, 20).unwrap();
        let small = BinPcsParams::new_with_schedule(30, 4, vec![5, 4, 3, 3, 3], 6, BinTarget::Everyday80, 20).unwrap();
        assert!(!can_stream(&root));
        assert!(can_stream(&root.with_keccak_merkle()));
        assert!(!can_stream(&small.with_keccak_merkle()));
    }

    #[test]
    fn merged_keccak_frontier_and_proof_match_the_full_tree() {
        // Two coefficient blocks per part, several parts across the code.
        let p = BinPcsParams::new_with_schedule(24, 4, vec![5, 4, 3], 6, BinTarget::Everyday80, 0).unwrap().with_keccak_merkle();
        let mut rng = SplitMix64::new(1921);
        let words: Vec<_> = (0..1 << p.word_vars).map(|_| rng.next_u64()).collect();
        let (root, full) = commit(&p, &words);
        let mut scratch = words.clone();
        let mut short = commit_at(&p, &mut scratch, 17);
        assert_eq!(short.commitment(), &root);
        assert_eq!(short.tree0.as_ref().unwrap().num_leaves() << OMIT, full.tree0.as_ref().unwrap().num_leaves());
        assert!(short.is_aside());
        short.restore(arena::map(words.len(), 1 << 12, |i| GF2_64(words[i])));
        let part = 1 << (17 - p.fold_schedule[0]);
        let last = (1 << p.stage_leaf_bits()[0]) - 1;
        // Sibling pairs, a complete subtree, a part boundary and a lone leaf.
        let mut positions = vec![0, 1, 2, 5, 31, 32, 63];
        positions.extend(64..128);
        positions.extend([part - 1, part, part + 63, last]);
        assert_eq!(short.open_stage0::<BinExt192>(&positions), full.open_stage0(&positions));
        let point: Vec<_> = (0..p.bit_vars).map(|_| BinExt192([(); 3].map(|_| GF2_64(rng.next_u64())))).collect();
        let claims = [(point.clone(), crate::poly::mle_eval_bits(&words, &point))];
        let transcript = || BinTranscript::new_evm(b"streamed-merged");
        let prove = |state: &BinProverState| {
            let mut t = transcript();
            let proof = open(&p, state, &claims, &mut t).unwrap();
            (proof, [(); 4].map(|_| t.draw_word()))
        };
        let (mut proof, next) = prove(&short);
        let (reference, expected) = prove(&full);
        assert_eq!(proof.to_bytes(), reference.to_bytes());
        assert_eq!(next, expected);
        verify(&p, &root, &claims, &proof, &mut transcript()).unwrap();
        proof.openings[0].siblings[0][0] ^= 1;
        assert!(verify(&p, &root, &claims, &proof, &mut transcript()).is_err());
    }
}
