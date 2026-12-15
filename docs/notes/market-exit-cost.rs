// Local cost probe. Fixed public fixture keys and deterministic tapes only.
// See market-exit-cost.md for the two alternative histories.
use dreggference_wire::{pool_spend::QuadStep, pool5::*};
use dsig_solana_wire::{
    keccak::HostKeccak256, pcs::SolanaSecurityTier, prover::*, slab::*, wire::*, wprg::VkView,
};
use std::time::Instant;

fn account(vk_payload: &[u8], p: &ProvedSlab) -> ([usize; 5], usize, usize) {
    let vk = VkView::parse(vk_payload).unwrap();
    let tier = p.security_tier;
    let offset = stage_payload_off_for_tier(tier).unwrap();
    let tail = vk.wprg.scratch_tail_bytes_for_tier(tier);
    let len = p.proof_bytes.len();
    let mut stage = vec![0; slab_stage_size(tier, 0, len, tail).unwrap()];
    stage[..8].copy_from_slice(STAGE_MAGIC);
    stage[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(&p.vk_digest);
    stage[STAGE_STATEMENTS_ROOT..STAGE_TIER].copy_from_slice(&p.statements_root);
    stage[STAGE_TIER] = tier;
    stage[STAGE_PHASE] = PHASE_FROZEN;
    stage[STAGE_PROOF_LEN..STAGE_WRITTEN].copy_from_slice(&(len as u32).to_le_bytes());
    stage[STAGE_BATCH_COUNT..STAGE_RESERVED].copy_from_slice(&p.batch_count.to_le_bytes());
    stage[STAGE_TAIL_LEN..STAGE_MERKLE_LVL].copy_from_slice(&(tail as u32).to_le_bytes());
    stage[offset..offset + len].copy_from_slice(&p.proof_bytes);
    let mut sizes = [0; 5];
    let (field, hash) = match p.tier().unwrap() {
        SolanaSecurityTier::Everyday80 => (24, 32),
        SolanaSecurityTier::Standard128 => (40, 48),
        _ => unreachable!(),
    };
    let mut active = 0;
    let mut prev = 0;
    for count in 1..=25000 {
        let index = match stage[STAGE_CRANK_STEP] {
            STEP_TREE0_LEAVES => 1,
            STEP_TREE0_MERKLE => 2,
            STEP_INNER_TREES => 3,
            _ => 0,
        };
        let tree = stage[STAGE_TREE_CURSOR];
        let done = verify_crank_step(&HostKeccak256, &vk, &mut stage, 0).unwrap();
        let pos = u32::from_le_bytes(
            stage[STAGE_PROOF_CURSOR..STAGE_PROOF_CURSOR + 4]
                .try_into()
                .unwrap(),
        ) as usize;
        sizes[index] += pos.checked_sub(prev).unwrap();
        // Each new folded index selects a four-element fiber. Every old
        // index supplies exactly one known element. Others come off wire.
        let next = u16::from_le_bytes(
            stage[STAGE_ACTIVE_COUNT..STAGE_ACTIVE_COUNT + 2]
                .try_into()
                .unwrap(),
        ) as usize;
        // Count once at the end of each tree, even if no queries merged.
        if index != 3 {
            active = next;
        } else if tree != stage[STAGE_TREE_CURSOR] || stage[STAGE_CRANK_STEP] != STEP_INNER_TREES {
            sizes[4] += (4 * next - active) * field;
            active = next;
        }
        prev = pos;
        if done {
            assert_eq!(pos, len);
            assert_eq!(stage[STAGE_PHASE], PHASE_VERIFIED);
            sizes[3] -= sizes[4];
            assert_eq!(sizes[2] % hash, 0);
            assert_eq!(sizes[3] % hash, 0);
            assert_eq!(sizes.iter().sum::<usize>(), len);
            return (sizes, count, stage.len());
        }
    }
    panic!("unfinished verifier")
}

fn main() {
    let raw = std::fs::read(
        std::env::args()
            .nth(1)
            .expect("pass uncompressed pool5_spend_d12.wprg"),
    )
    .unwrap();
    let (vk, digest) = encode_vk_payload(&raw, &[], &[]);
    let view = VkView::parse(&vk).unwrap();
    assert_eq!(
        (view.wprg.num_words, view.wprg.num_and_rows),
        (11992, 12078)
    );
    let sk = [43; 32];
    let guardian = [0; 32];
    let owner = pool5_owner_root(&pool5_pk_prf(&sk), &guardian);
    let asset = [9; 32];
    let notes = [1, 2].map(|salt| DrgPool5Note::standard(asset, 4, owner, [salt; 24]));
    let binding = pool5_spend_binding(&[1; 32], &[3; 32], &owner, &[91; 32], 0, &[0; 32]);
    println!(
        "tier,trial,branch,payout,proof_B,prefix_B,leaves_B,paths_B,inner_paths_B,inner_values_B,cranks,stage_B,prove_ms,verify_ms"
    );
    for tier in [
        SolanaSecurityTier::Everyday80,
        SolanaSecurityTier::Standard128,
    ] {
        for trial in 0..3u8 {
            let mut tree = SparsePool5Tree::new(12).unwrap();
            for note in notes {
                tree.insert(note.commitment()).unwrap();
            }
            let mut combined = None;
            for (branch, ids) in [("combined", [0, 1]), ("first", [0, 2]), ("second", [1, 2])] {
                let ins = ids.map(|i| Pool5InputWitness {
                    note: if i == 2 {
                        DrgPool5Note::standard([0; 32], 0, owner, [33 + ids[0]; 24])
                    } else {
                        notes[i as usize]
                    },
                    is_dummy: i == 2,
                    leaf_idx: if i == 2 { 0 } else { i as u64 },
                    sk_spend: sk,
                    guardian_policy_root: guardian,
                    path: if i == 2 {
                        vec![
                            QuadStep {
                                position: 0,
                                siblings: [[0; 32]; 3]
                            };
                            12
                        ]
                    } else {
                        tree.opening(i as u32).unwrap().0
                    },
                });
                let tag = ids[0] + ids[1];
                let wit = Pool5SpendWitness {
                    depth: 12,
                    pool_root: tree.root(),
                    pool_scope: pool5_scope(&[1; 32], &[2; 32], &[3; 32]),
                    tx_asset_id: asset,
                    in_notes: ins,
                    out_notes: [5, 6, 7]
                        .map(|k| DrgPool5Note::standard(asset, 0, owner, [k + tag * 3; 24])),
                    pub_out: if branch == "combined" { 8 } else { 4 },
                    reveal_pub_asset_when_zero: false,
                    binding,
                };
                let (stmt, trace) = wit.build_statement_and_trace().unwrap();
                assert_eq!(
                    (stmt.pool_root, stmt.pub_out, stmt.pub_asset, stmt.binding),
                    (tree.root(), wit.pub_out, asset, binding)
                );
                if branch == "combined" {
                    assert_ne!(stmt.nf0, stmt.nf1);
                    combined = Some([stmt.nf0, stmt.nf1]);
                } else {
                    assert_eq!(stmt.nf0, combined.unwrap()[ids[0] as usize]);
                }
                let words: Vec<_> = stmt
                    .public_words()
                    .into_iter()
                    .enumerate()
                    .map(|(i, w)| (i as u16, w))
                    .collect();
                let start = Instant::now();
                let p = prove_solana_slab_with_tier(
                    &vk,
                    &trace,
                    &words,
                    tier,
                    &[tag + trial * 3 + tier.tag() * 16; 32],
                );
                let prove = start.elapsed().as_millis();
                assert_eq!(
                    (p.vk_digest, p.statements_root, p.security_tier),
                    (digest, stmt.statements_root(), tier.tag())
                );
                let start = Instant::now();
                let ([prefix, leaves, paths, inner, values], calls, stage) = account(&vk, &p);
                let verify = start.elapsed().as_millis();
                println!(
                    "{tier:?},{trial},{branch},{},{},{prefix},{leaves},{paths},{inner},{values},{calls},{stage},{prove},{verify}",
                    stmt.pub_out,
                    p.proof_bytes.len()
                );
                if branch == "first" {
                    for cm in stmt.cm_out {
                        tree.insert(cm).unwrap();
                    }
                    assert_ne!(tree.root(), stmt.pool_root);
                }
            }
        }
    }
}
