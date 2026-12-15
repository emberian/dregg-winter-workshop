//! A `Pool5JoinSplit` proof (depth 12) of a statement an EVM `DreggFiJoinSplitVault` can execute:
//! its `pool_root` is the root the vault reaches after two native-ETH deposits, its
//! `pool_scope` / `target_chain_scope` is the vault's scope, and the recipient and relayer are
//! EVM addresses. Also writes the `Pool5JoinSplit` VK payloads the Foundry tests read.
//!
//! ```text
//! cargo run --release -p dreggference-wire --features std --example evm_vault_fixture -- <out_dir>
//! ```
//!
//! Vault deployment the statement is bound to: chain id `1`, vault address
//! `0x523Fd488046d39D5c5dA8614EAcE40C5064aba17`, `poolId = keccak256("dreggfi.joinsplit.pool.v1")`,
//! `pool_scope = keccak256("DRGPOOL5/EVM/SCOPE/v1" || u64_be(chainId) || vault || poolId)`.
//! A 20-byte address `a` is the 32-byte value `[0; 12] || a`; native ETH is asset `[0; 32]`.
//!
//! Files (lower-case hex, no `0x`):
//! * `pool5_joinsplit_d12_<tier>_vault.{proof,pubio}.hex` and `.json` (deposits, statement,
//!   digests) for `EvmJohnson128` and `EvmUnique80`;
//! * `pool5_joinsplit_d{2,12,16}.vk.bin`: `encode_vk_payload(gunzip(artifacts/...wprg.gz), [], [])`.

use std::fmt::Write as _;

use dreggference_wire::pool5::{pool5_owner_root, pool5_pk_prf, DrgPool5Note, SparsePool5Tree};
use dreggference_wire::pool5_joinsplit::{
    pool5_joinsplit_vk, synthesize_pool5_joinsplit_witness, Pool5JoinSplitInput,
    Pool5JoinSplitRelayerTerms, Pool5JoinSplitWitness,
};
use dsig_solana_wire::keccak::{host_keccak256, Digest, HostKeccak256};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::prover::prove_solana_slab_with_tier;
use dsig_solana_wire::slab::{verify_crank_step, PROOF_HEADER_BYTES};
use dsig_solana_wire::wire::*;
use dsig_solana_wire::wprg::VkView;

const DEPTH: usize = 12;
const CHAIN_ID: u64 = 1;
const VAULT: [u8; 20] = [
    0x52, 0x3F, 0xd4, 0x88, 0x04, 0x6d, 0x39, 0xD5, 0xc5, 0xdA, 0x86, 0x14, 0xEA, 0xcE, 0x40, 0xC5, 0x06, 0x4a,
    0xba, 0x17,
];

fn hex(b: &[u8]) -> String {
    let mut s = String::with_capacity(2 * b.len());
    for x in b {
        write!(s, "{x:02x}").unwrap();
    }
    s
}

fn addr32(a: u64) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[24..].copy_from_slice(&a.to_be_bytes());
    out
}

/// Run the cranked `#![no_std]` verifier to completion.
fn verify(vk_payload: &[u8], vk_digest: &Digest, root: &Digest, tier: u8, proof: &[u8]) -> Result<(), u32> {
    let vk = VkView::parse(vk_payload).ok_or(ERR_INVALID_VK)?;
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
    for _ in 0..100_000 {
        if verify_crank_step(&HostKeccak256, &vk, &mut stage, 0)? {
            return Ok(());
        }
    }
    panic!("verifier did not terminate");
}

fn main() {
    let out_dir = std::path::PathBuf::from(std::env::args().nth(1).expect("usage: evm_vault_fixture <out_dir>"));
    std::fs::create_dir_all(&out_dir).unwrap();
    for d in [2usize, 12, 16] {
        let (payload, _) = pool5_joinsplit_vk(d).expect("embedded VK");
        std::fs::write(out_dir.join(format!("pool5_joinsplit_d{d}.vk.bin")), payload).unwrap();
    }

    let pool_id = host_keccak256(b"dreggfi.joinsplit.pool.v1");
    let mut scope_pre = Vec::new();
    scope_pre.extend_from_slice(b"DRGPOOL5/EVM/SCOPE/v1");
    scope_pre.extend_from_slice(&CHAIN_ID.to_be_bytes());
    scope_pre.extend_from_slice(&VAULT);
    scope_pre.extend_from_slice(&pool_id);
    let pool_scope = host_keccak256(&scope_pre);
    let memo_hash = host_keccak256(b"dreggfi.joinsplit.memo.v1");
    let recipient = addr32(0x0B0B);
    let relayer = addr32(0x0FEE);
    let eth = [0u8; 32];

    let sk = [0x41u8; 32];
    let guard = [0x52u8; 32];
    let owner = pool5_owner_root(&pool5_pk_prf(&sk), &guard);
    // A note of someone else, deposited first in the `vault3` variant: the spent notes are then
    // leaves 1 and 2 and the outputs land at leaves 3 (a parent's fourth child) and 4.
    let filler = DrgPool5Note::standard(
        eth,
        250_000_000_000_000_000,
        pool5_owner_root(&pool5_pk_prf(&[0x61; 32]), &[0x62; 32]),
        [0x55; 24],
    );
    for (suffix, prefix) in [("vault", vec![]), ("vault3", vec![filler])] {
        make(&out_dir, suffix, &prefix, owner, sk, guard, pool_scope, pool_id, recipient, relayer, memo_hash);
    }
}

#[allow(clippy::too_many_arguments)]
fn make(
    out_dir: &std::path::Path,
    suffix: &str,
    prefix: &[DrgPool5Note],
    owner: [u8; 32],
    sk: [u8; 32],
    guard: [u8; 32],
    pool_scope: [u8; 32],
    pool_id: [u8; 32],
    recipient: [u8; 32],
    relayer: [u8; 32],
    memo_hash: [u8; 32],
) {
    let eth = [0u8; 32];
    let n0 = DrgPool5Note::standard(eth, 700_000_000_000_000_000, owner, [0x11; 24]);
    let n1 = DrgPool5Note::standard(eth, 500_000_000_000_000_000, owner, [0x22; 24]);
    let mut tree = SparsePool5Tree::new(DEPTH).expect("depth 12 tree");
    let mut deposits: Vec<DrgPool5Note> = prefix.to_vec();
    deposits.push(n0);
    deposits.push(n1);
    for d in &deposits {
        tree.insert(d.commitment()).unwrap();
    }
    let i0 = prefix.len() as u64;
    let pool_root = tree.root();
    let path0 = tree.opening(i0 as u32).unwrap().0;
    let path1 = tree.opening(i0 as u32 + 1).unwrap().0;

    let input = |note: DrgPool5Note, idx: u64, path, salt: u8| Pool5JoinSplitInput {
        is_dummy: false,
        sk_spend: sk,
        guardian_policy_root: guard,
        note,
        leaf_idx: idx,
        path,
        bus_salt: [salt; 32],
    };
    let wit = Pool5JoinSplitWitness {
        depth: DEPTH,
        pool_root,
        pool_scope,
        tx_asset_id: eth,
        inputs: [input(n0, i0, path0, 0xA1), input(n1, i0 + 1, path1, 0xA2)],
        out_note0: DrgPool5Note::standard(eth, 600_000_000_000_000_000, owner, [0x33; 24]),
        out_note1: DrgPool5Note::standard(eth, 100_000_000_000_000_000, owner, [0x44; 24]),
        relayer_terms: Pool5JoinSplitRelayerTerms {
            recipient,
            relayer,
            relayer_fee: 10_000_000_000_000_000,
            public_withdraw_amount: 490_000_000_000_000_000,
            target_chain_scope: pool_scope,
            memo_hash,
        },
    };
    let (stmt, _notes, trace) = synthesize_pool5_joinsplit_witness(&wit).expect("valid joinsplit");
    let (vk_payload, vk_digest) = pool5_joinsplit_vk(DEPTH).expect("embedded VK").clone();
    let pub_words: Vec<(u16, u64)> = stmt.public_words().iter().enumerate().map(|(i, &w)| (i as u16, w)).collect();
    assert_eq!(stmt.statements_root(), {
        let mut b = vec![1u8, 0];
        b.extend_from_slice(&host_keccak256(&stmt.public_io()));
        host_keccak256(&b)
    });

    for tier in [SolanaSecurityTier::EvmJohnson128, SolanaSecurityTier::EvmUnique80] {
        let mut entropy = [0u8; 32];
        entropy[0] = tier.tag();
        entropy[1..].copy_from_slice(&host_keccak256(format!("pool5_joinsplit_d12_{suffix}").as_bytes())[..31]);
        let proved = prove_solana_slab_with_tier(&vk_payload, &trace, &pub_words, tier, &entropy);
        assert_eq!(proved.vk_digest, vk_digest);
        assert_eq!(proved.statements_root, stmt.statements_root());
        let proof = &proved.proof_bytes;
        verify(&vk_payload, &vk_digest, &proved.statements_root, tier.tag(), proof)
            .unwrap_or_else(|e| panic!("honest proof rejected (err {e})"));
        let mut bad = proof.clone();
        let mid = proof.len() / 2;
        bad[mid] ^= 1;
        assert!(verify(&vk_payload, &vk_digest, &proved.statements_root, tier.tag(), &bad).is_err());

        let pub_len = u16::from_le_bytes([proof[10], proof[11]]) as usize;
        let pub_io = &proof[PROOF_HEADER_BYTES..PROOF_HEADER_BYTES + pub_len];
        assert_eq!(pub_io, &stmt.public_io()[..]);
        let base = format!("pool5_joinsplit_d12_{}_{suffix}", tier.name().to_ascii_lowercase());
        std::fs::write(out_dir.join(format!("{base}.proof.hex")), hex(proof)).unwrap();
        std::fs::write(out_dir.join(format!("{base}.pubio.hex")), hex(pub_io)).unwrap();
        let dep = |n: &DrgPool5Note, idx: usize| {
            format!(
                "{{\"asset\":\"{}\",\"amount\":{},\"owner_root\":\"{}\",\"app_tag\":\"{}\",\"salt\":\"{}\",\"cm\":\"{}\",\"leaf_index\":{}}}",
                hex(&n.asset_id), n.amount, hex(&n.owner_root), hex(&n.app_tag), hex(&n.salt), hex(&n.commitment()), idx
            )
        };
        let deps: Vec<String> = deposits.iter().enumerate().map(|(i, n)| dep(n, i)).collect();
        let json = format!(
            "{{\n  \"circuit\":\"pool5_joinsplit_d12\",\n  \"tier\":\"{}\",\n  \"tier_tag\":{},\n  \"vk_digest\":\"{}\",\n  \"statements_root\":\"{}\",\n  \"proof_bytes\":{},\n  \"vk_payload_bytes\":{},\n  \"chain_id\":{},\n  \"vault\":\"{}\",\n  \"pool_id\":\"{}\",\n  \"pool_scope\":\"{}\",\n  \"pool_root\":\"{}\",\n  \"owner_root\":\"{}\",\n  \"deposit_count\":{},\n  \"deposits\":[{}],\n  \"nf0\":\"{}\",\n  \"nf1\":\"{}\",\n  \"cm_out0\":\"{}\",\n  \"cm_out1\":\"{}\",\n  \"pub_asset\":\"{}\",\n  \"public_withdraw_amount\":{},\n  \"relayer_fee\":{},\n  \"recipient\":\"{}\",\n  \"relayer\":\"{}\",\n  \"memo_hash\":\"{}\",\n  \"relayer_recipient_binding\":\"{}\",\n  \"poi_link_commit0\":\"{}\",\n  \"poi_link_commit1\":\"{}\"\n}}\n",
            tier.name(), tier.tag(), hex(&vk_digest), hex(&proved.statements_root), proof.len(), vk_payload.len(),
            CHAIN_ID, hex(&VAULT), hex(&pool_id), hex(&pool_scope), hex(&pool_root), hex(&owner),
            deposits.len(), deps.join(","),
            hex(&stmt.nf0), hex(&stmt.nf1), hex(&stmt.cm_out0), hex(&stmt.cm_out1), hex(&stmt.pub_asset),
            stmt.public_withdraw_amount, stmt.relayer_fee, hex(&recipient), hex(&relayer), hex(&memo_hash),
            hex(&stmt.relayer_recipient_binding), hex(&stmt.poi_link_commit0), hex(&stmt.poi_link_commit1)
        );
        std::fs::write(out_dir.join(format!("{base}.json")), json).unwrap();
        eprintln!("{base}: proof {} B, statements root {}", proof.len(), hex(&proved.statements_root));
    }
}
