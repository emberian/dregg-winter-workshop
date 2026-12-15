//! Proof measurements of the EVM-vault JoinSplit `pool5JoinSplitEvmCircuit d` (`KECCAK256` notes
//! and tree, three outputs with the relayer fee as the shielded `cm_out[2]`), proved and then
//! verified by the cranked `#![no_std]` slab verifier under `Everyday80`, `EvmUnique80`,
//! `EvmJohnson128` and `EvmJohnson106`.
//!
//! Every honest proof is followed by tampers that must be refused:
//! * bit flips in the proof (header root, then one per verifier phase's proof region);
//! * statements that differ from the proved one, each re-rooted so the claim is consistent:
//!   swapped nullifiers, `pub_out + 1`, another pool root, another fee note `cm_out[2]`, a public
//!   asset on a private transfer, another recipient;
//! * the other depth's VK, and a wrong pinned VK digest;
//! * witnesses that lie (wrong leaf index, wrong sibling, wrong input amount, fee note `+ 1`): the
//!   prover either refuses or emits a proof the verifier rejects.
//!
//! ```text
//! cargo run --release -p dreggference-wire --features std --example evm_joinsplit_keccak256 -- [d ...]
//! cargo run --release -p dreggference-wire --features opcount --example evm_joinsplit_keccak256 -- [d ...]
//! ```

use std::time::Instant;

use dreggference_wire::pool5::{pool5_owner_root, pool5_pk_prf};
use dreggference_wire::pool5_joinsplit_evm::*;
use dreggference_wire::pool_spend::QuadStep;
use dsig_solana_wire::keccak::{host_keccak256, Digest, HostKeccak256, Keccak256Oracle};
use dsig_solana_wire::pcs::{BaseFoldParams, SolanaSecurityTier};
use dsig_solana_wire::prover::prove_solana_slab_with_tier;
use dsig_solana_wire::slab::{verify_crank_step, PROOF_HEADER_BYTES};
use dsig_solana_wire::wire::*;
use dsig_solana_wire::wprg::VkView;

const TIERS: [SolanaSecurityTier; 4] = [
    SolanaSecurityTier::Everyday80,
    SolanaSecurityTier::EvmUnique80,
    SolanaSecurityTier::EvmJohnson128,
    SolanaSecurityTier::EvmJohnson106,
];

#[derive(Default)]
struct CountingKeccak {
    calls: std::cell::Cell<u64>,
    words: std::cell::Cell<u64>,
}

impl Keccak256Oracle for CountingKeccak {
    fn keccak256(&self, data: &[u8]) -> Digest {
        self.calls.set(self.calls.get() + 1);
        self.words.set(self.words.get() + data.len().div_ceil(32) as u64);
        HostKeccak256.keccak256(data)
    }
    fn keccak256_slices(&self, slices: &[&[u8]]) -> Digest {
        let n: usize = slices.iter().map(|s| s.len()).sum();
        self.calls.set(self.calls.get() + 1);
        self.words.set(self.words.get() + n.div_ceil(32) as u64);
        HostKeccak256.keccak256_slices(slices)
    }
}

#[cfg(feature = "opcount")]
fn ops() -> (u64, u64, u64) {
    dsig_solana_wire::field::opcount::snapshot()
}
#[cfg(not(feature = "opcount"))]
fn ops() -> (u64, u64, u64) {
    (0, 0, 0)
}

struct Work {
    verify_ms: f64,
    keccak_calls: u64,
    keccak_words: u64,
    gf64_mul: u64,
    ext3_mul: u64,
    /// Proof cursor at each step transition.
    cursors: Vec<usize>,
}

/// Crank the verifier to completion; `Err((step, code))` names the step that refused.
fn crank(vk_payload: &[u8], vk_digest: &Digest, root: &Digest, tier: u8, proof: &[u8], count: bool)
    -> Result<Work, (u8, u32)> {
    let vk = VkView::parse(vk_payload).ok_or((0, ERR_INVALID_VK))?;
    let payload_off = stage_payload_off_for_tier(tier).expect("known tier");
    let tail_len = vk.wprg.scratch_tail_bytes_for_tier(tier);
    let mut stage = vec![0u8; payload_off + proof.len() + tail_len];
    stage[0..8].copy_from_slice(STAGE_MAGIC);
    stage[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(vk_digest);
    stage[STAGE_STATEMENTS_ROOT..STAGE_TIER].copy_from_slice(root);
    stage[STAGE_TIER] = tier;
    stage[STAGE_PHASE] = PHASE_FROZEN;
    stage[STAGE_PROOF_LEN..STAGE_WRITTEN].copy_from_slice(&(proof.len() as u32).to_le_bytes());
    stage[STAGE_BATCH_COUNT..STAGE_RESERVED].copy_from_slice(&1u16.to_le_bytes());
    stage[STAGE_TAIL_LEN..STAGE_MERKLE_LVL].copy_from_slice(&(tail_len as u32).to_le_bytes());
    stage[payload_off..payload_off + proof.len()].copy_from_slice(proof);
    let h = CountingKeccak::default();
    #[cfg(feature = "opcount")]
    {
        dsig_solana_wire::field::opcount::reset();
        dsig_solana_wire::field::opcount::enable(count);
    }
    let _ = count;
    let o0 = ops();
    let mut cursors = Vec::new();
    let t0 = Instant::now();
    let mut n = 0usize;
    loop {
        let step = stage[STAGE_CRANK_STEP];
        let done = verify_crank_step(&h, &vk, &mut stage, 0).map_err(|e| (step, e))?;
        if stage[STAGE_CRANK_STEP] != step || done {
            cursors.push(u32::from_le_bytes(stage[STAGE_PROOF_CURSOR..STAGE_PROOF_CURSOR + 4].try_into().unwrap()) as usize);
        }
        if done {
            break;
        }
        n += 1;
        assert!(n < 100_000, "verifier did not terminate");
    }
    let verify_ms = t0.elapsed().as_secs_f64() * 1e3;
    let o1 = ops();
    #[cfg(feature = "opcount")]
    dsig_solana_wire::field::opcount::enable(false);
    Ok(Work {
        verify_ms,
        keccak_calls: h.calls.get(),
        keccak_words: h.words.get(),
        gf64_mul: o1.0 - o0.0,
        ext3_mul: o1.2 - o0.2,
        cursors,
    })
}

/// Rewrite public words inside the proof and return it with the forged statement's root.
fn forge_pub(proof: &[u8], edits: &[(usize, u64)]) -> (Vec<u8>, Digest) {
    let mut p = proof.to_vec();
    let total = u16::from_le_bytes([p[10], p[11]]) as usize;
    let blk = PROOF_HEADER_BYTES;
    for &(widx, val) in edits {
        let at = blk + 2 + 10 * widx;
        assert_eq!(u16::from_le_bytes([p[at], p[at + 1]]) as usize, widx);
        p[at + 2..at + 10].copy_from_slice(&val.to_le_bytes());
    }
    let mut root_buf = vec![1u8, 0u8];
    root_buf.extend_from_slice(&host_keccak256(&p[blk..blk + total]));
    let root = host_keccak256(&root_buf);
    (p, root)
}

fn word_edits(from: &Pool5JoinSplitEvmPublic, to: &Pool5JoinSplitEvmPublic) -> Vec<(usize, u64)> {
    let (a, b) = (from.public_words(), to.public_words());
    (0..POOL5_JS_EVM_PUB_WORDS).filter(|&i| a[i] != b[i]).map(|i| (i, b[i])).collect()
}

const SK: [u8; 32] = [0x41; 32];
const GUARD: [u8; 32] = [0x52; 32];

/// Two real notes (`7e20 + 5e20` wei, both above `2^64`) at leaves 1 and 2 of a depth-`d` vault
/// tree, spent into a recipient note, change, and a shielded relayer fee note.
fn witness(depth: usize, pub_out: u128) -> Pool5JoinSplitEvmWitness {
    let owner = pool5_owner_root(&pool5_pk_prf(&SK), &GUARD);
    let asset = address_word(&[0xA0; 20]);
    let n0 = EvmNote::standard(asset, 700_000_000_000_000_000_000, owner, [0x11; 24]);
    let n1 = EvmNote::standard(asset, 500_000_000_000_000_000_000, owner, [0x22; 24]);
    let (root, paths) = evm_tree_paths(depth, &[[0x99; 32], n0.commitment(), n1.commitment()]);
    let input = |note: EvmNote, idx: u64, path: Vec<QuadStep>| Pool5JoinSplitEvmInput {
        is_dummy: false,
        sk_spend: SK,
        guardian_policy_root: GUARD,
        note,
        leaf_idx: idx,
        path,
    };
    let fee = 3_000_000_000_000_000;
    let change = 150_000_000_000_000_000_000;
    Pool5JoinSplitEvmWitness {
        depth,
        pool_scope: evm_pool_scope(1, &[0x77; 20], &[0x01; 32]),
        pool_root: root,
        tx_asset: asset,
        inputs: [input(n0, 1, paths[1].clone()), input(n1, 2, paths[2].clone())],
        outputs: [
            EvmNote::standard(asset, n0.amount + n1.amount - change - fee - pub_out, [0xB0; 32], [0x33; 24]),
            EvmNote::standard(asset, change, owner, [0x44; 24]),
            EvmNote::standard(asset, fee, [0xC0; 32], [0x55; 24]),
        ],
        pub_out,
        recipient: [0xDD; 20],
        memo_hash: [0xEE; 32],
    }
}

fn pub_words(stmt: &Pool5JoinSplitEvmPublic) -> Vec<(u16, u64)> {
    stmt.public_words().iter().enumerate().map(|(i, &w)| (i as u16, w)).collect()
}

/// Prove a lying witness; `true` when no accepted proof comes out.
fn lie_refused(vk: &[u8], wit: &Pool5JoinSplitEvmWitness, tier: SolanaSecurityTier) -> &'static str {
    let (stmt, trace) = wit.trace_unchecked();
    let pw = pub_words(&stmt);
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let r = std::panic::catch_unwind(|| prove_solana_slab_with_tier(vk, &trace, &pw, tier, &[9u8; 32]));
    std::panic::set_hook(prev);
    match r {
        Err(_) => "prover refused",
        Ok(p) => {
            assert!(
                dsig_solana_wire::prover::verify_solana_slab_host(vk, &p).is_err(),
                "a lying witness produced an accepted proof"
            );
            "proof rejected"
        }
    }
}

fn main() {
    let depths: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().expect("depth")).collect();
    let depths = if depths.is_empty() { vec![2, 6] } else { depths };
    println!("| d | tier | queries | words | VK B | proof B | prove ms | verify ms | Keccak calls | Keccak words | GF(2^64) mul | Ext3 mul | tampers refused |");
    println!("|---|---|---|---|---|---|---|---|---|---|---|---|---|");
    for &d in &depths {
        let (vk, vk_digest) = pool5_js_evm_vk(d).expect("embedded depth (2 or 6)").clone();
        let other = if d == 2 { 6 } else { 2 };
        let (other_vk, other_digest) = pool5_js_evm_vk(other).unwrap().clone();
        let wit = witness(d, 0);
        let (stmt, _, trace) = wit.build_statement_and_trace().expect("valid spend");
        let pw = pub_words(&stmt);
        let words = VkView::parse(&vk).unwrap().wprg.num_words;
        for tier in TIERS {
            let t = tier.tag();
            let t0 = Instant::now();
            let proved = prove_solana_slab_with_tier(&vk, &trace, &pw, tier, &[t; 32]);
            let prove_ms = t0.elapsed().as_secs_f64() * 1e3;
            assert_eq!(proved.statements_root, stmt.statements_root());
            let proof = &proved.proof_bytes;
            let root = proved.statements_root;
            let w = crank(&vk, &vk_digest, &root, t, proof, true)
                .unwrap_or_else(|(s, e)| panic!("d={d} {}: honest proof rejected at step {s} (err {e})", tier.name()));
            let mut refused: Vec<String> = Vec::new();

            // Bit flips: the header root and one byte in every phase's proof region.
            let pub_len = u16::from_le_bytes([proof[10], proof[11]]) as usize;
            let mut pts = vec![12usize];
            let mut start = PROOF_HEADER_BYTES + pub_len;
            for &end in &w.cursors {
                if end > start {
                    pts.push(start + (end - start) / 2);
                    start = end;
                }
            }
            for at in pts {
                let mut bad = proof.clone();
                bad[at] ^= 1;
                let (s, e) = crank(&vk, &vk_digest, &root, t, &bad, false)
                    .err()
                    .unwrap_or_else(|| panic!("d={d} {}: bit flip at {at} accepted", tier.name()));
                refused.push(format!("bitflip@{at}: step {s} err {e}"));
            }

            // Re-rooted statements of other spends.
            let mut swapped = stmt;
            (swapped.nf0, swapped.nf1) = (stmt.nf1, stmt.nf0);
            let mut other_fee = stmt;
            other_fee.cm_out[2] = EvmNote { amount: wit.outputs[2].amount + 1, ..wit.outputs[2] }.commitment();
            let forged = [
                ("nullifier_swap", swapped),
                ("pub_out_plus_1", Pool5JoinSplitEvmPublic { pub_out: stmt.pub_out + 1, ..stmt }),
                ("other_pool_root", Pool5JoinSplitEvmPublic { pool_root: [0x5A; 32], ..stmt }),
                ("fee_note_plus_1", other_fee),
                ("asset_on_private_transfer", Pool5JoinSplitEvmPublic { pub_asset: wit.tx_asset, ..stmt }),
                ("other_recipient", Pool5JoinSplitEvmPublic { recipient: [0xEE; 20], ..stmt }),
            ];
            for (what, f) in forged {
                let (bad, bad_root) = forge_pub(proof, &word_edits(&stmt, &f));
                assert_eq!(bad_root, f.statements_root());
                let (s, e) = crank(&vk, &vk_digest, &bad_root, t, &bad, false)
                    .err()
                    .unwrap_or_else(|| panic!("d={d} {}: forged {what} accepted", tier.name()));
                refused.push(format!("{what}: step {s} err {e}"));
            }
            let (s, e) = crank(&other_vk, &other_digest, &root, t, proof, false)
                .err()
                .unwrap_or_else(|| panic!("d={d} {}: wrong VK accepted", tier.name()));
            refused.push(format!("other_depth_vk: step {s} err {e}"));
            let mut dd = vk_digest;
            dd[0] ^= 1;
            let (s, e) = crank(&vk, &dd, &root, t, proof, false)
                .err()
                .unwrap_or_else(|| panic!("d={d} {}: wrong VK digest accepted", tier.name()));
            refused.push(format!("wrong_vk_digest: step {s} err {e}"));

            // Lying witnesses.
            if matches!(tier, SolanaSecurityTier::EvmJohnson128 | SolanaSecurityTier::EvmJohnson106) {
                let mut leaf = wit.clone();
                leaf.inputs[0].leaf_idx = 0;
                let mut sib = wit.clone();
                sib.inputs[1].path[d - 1].siblings[2][0] ^= 1;
                let mut amt = wit.clone();
                amt.inputs[0].note.amount += 5;
                amt.outputs[0].amount += 5;
                let mut fee = wit.clone();
                fee.outputs[2].amount += 1;
                for (what, lie) in [("wrong_leaf", leaf), ("wrong_sibling", sib), ("wrong_amount", amt), ("fee_plus_1", fee)] {
                    refused.push(format!("{what}: {}", lie_refused(&vk, &lie, tier)));
                }
            }

            let params = BaseFoldParams::for_tier(tier, VkView::parse(&vk).unwrap().wprg.word_vars_for_tier(t)).unwrap();
            let counted = cfg!(feature = "opcount");
            println!(
                "| {d} | {} | {} | {words} | {} | {} | {:.1} | {:.1} | {} | {} | {} | {} | {} |",
                tier.name(), params.queries, vk.len(), proof.len(), prove_ms, w.verify_ms,
                w.keccak_calls, w.keccak_words,
                if counted { w.gf64_mul.to_string() } else { "-".into() },
                if counted { w.ext3_mul.to_string() } else { "-".into() },
                refused.len()
            );
            for r in &refused {
                eprintln!("  d={d} {}: refused {r}", tier.name());
            }
        }
    }
}
