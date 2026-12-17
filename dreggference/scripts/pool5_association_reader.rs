// Offline comparison only. No daemon route, changes to relay policy or RPC.
// Compile via scripts/check-pool5-association-reader --pair-lab.
use super::*;
use dsig_binfield::BinZkProfile;
use dsig_slab::slab_circuit::{verify_slab_circuit_batch, SlabBatchItem, SlabBatchProof};
use dsig_slab::zk::ZkPcsMode;
use panzk_zkvm::pool5_joinsplit_poi::loaded_poi_circuit;
use std::time::Instant;

const PROFILE: BinZkProfile = BinZkProfile::Qrom148;
const DOMAIN: &[u8] = b"DWW/Pool5/PoI/SLB1/D6/both/qrom148/v1";
const DEPTH: usize = 6;
type Hash = [u8; 32];

// This sidecar redundantly echoes five public values. A real protocol can
// omit all five. Never use the echoes to construct the verification query.
fn unpack<'a>(mut input: &'a [u8], expected: &[Hash; 5]) -> Option<&'a [u8]> {
    fn take<'a>(input: &mut &'a [u8]) -> Option<&'a [u8]> {
        let (len, tail) = input.split_at_checked(4)?;
        let (data, rest) =
            tail.split_at_checked(u32::from_le_bytes(len.try_into().ok()?) as usize)?;
        *input = rest;
        Some(data)
    }
    for want in expected {
        if take(&mut input)? != want {
            return None;
        }
    }
    let raw = take(&mut input)?;
    (input.is_empty() && !raw.is_empty()).then_some(raw)
}

fn verify(query: [Hash; 5], profile: BinZkProfile, proof: &SlabBatchProof) -> bool {
    let [scope, clean, gap, a, b] = query;
    if a == b {
        return false;
    }
    let words = [a, b].map(|link| {
        Pool5PoiPublic {
            pool_scope: scope,
            clean_assoc_root: clean,
            bad_gap_root: gap,
            poi_link_commit: link,
            bus_schema: POOL5_POI_BUS_SCHEMA_V1,
            mode: PoiMode::Both,
        }
        .public_words()
    });
    let circuit = loaded_poi_circuit(DEPTH).unwrap();
    let items = words.each_ref().map(|pub_io| SlabBatchItem {
        circuit,
        pub_io,
        context: DOMAIN,
    });
    verify_slab_circuit_batch(&items, profile, ZkPcsMode::Uniform, proof).is_ok()
}

pub(super) fn run(dir: &std::path::Path) {
    let read = |name: &str| std::fs::read(dir.join(name)).unwrap();
    let pins = read("fixture-pins");
    assert_eq!(pins.len(), 96);
    let pin = |i| -> Hash { pins[i..i + 32].try_into().unwrap() };
    let metadata = read("metadata");
    let meta: Value = serde_json::from_slice(&metadata).unwrap();
    assert!(meta.get("association_proofs").is_none());
    assert_eq!(meta["poi_mode"], "Both");
    assert_eq!(meta["settlement_mode"], "direct_l1");
    assert_eq!(meta["output_tree"], "pool5_l1");
    let spend = read("spend");
    let req = parse_joinsplit_request(&meta, Some(&spend)).unwrap();
    let ctx = JoinSplitContext {
        settlement: JoinSplitSettlement::DirectL1,
        input_tree: LeafTree::Pool5L1,
        pool_scope: fixture_scope(),
        relayer: [7; 32],
        min_tier: SolanaSecurityTier::Everyday80,
        roots: (pin(32), pin(64)),
        poi_depth: DEPTH,
    };
    assert_eq!(req.depth, 12);
    assert_eq!(req.stmt.pool_root, pin(0));
    assert_eq!(ctx.pool_scope, req.stmt.pool_scope);
    assert_eq!(req.declared_input_tree, Some(ctx.input_tree));
    assert_eq!(req.tier.tag(), ctx.min_tier.tag());
    assert_eq!(req.recipient, ctx.relayer);
    assert_eq!(req.stmt.public_withdraw_amount, 0);
    assert_eq!(req.stmt.relayer_fee, fixture_fee(&meta));
    let left = read("memo0");
    let right = read("memo1");
    assert!(v3_envelope(&left, TREE_POOL5_L1, 0).is_some());
    assert!(v3_envelope(&right, TREE_POOL5_L1, 1).is_some());
    assert_eq!(pool5_joinsplit_memo_hash(&[&left, &right]), req.memo_hash);
    let pair = read("pair");
    let data = pair.as_slice();
    let t = Instant::now();
    let terms = Pool5JoinSplitRelayerTerms {
        recipient: req.recipient,
        relayer: ctx.relayer,
        relayer_fee: req.stmt.relayer_fee,
        public_withdraw_amount: req.stmt.public_withdraw_amount,
        target_chain_scope: req.target_chain_scope.unwrap_or(ctx.pool_scope),
        memo_hash: req.memo_hash,
    };
    assert_ne!(terms.recipient, [0; 32]);
    assert_eq!(terms.target_chain_scope, ctx.pool_scope);
    verify_pool5_joinsplit_sbf(
        req.depth,
        Pool5JoinSplitForm::Flat,
        &req.stmt,
        &terms,
        ctx.min_tier,
        &req.proved,
    )
    .unwrap();
    let js = t.elapsed();
    let query = [
        ctx.pool_scope,
        ctx.roots.0,
        ctx.roots.1,
        req.stmt.poi_link_commit0,
        req.stmt.poi_link_commit1,
    ];
    let bytes = unpack(data, &query).unwrap();
    let proof = SlabBatchProof::from_wire_bytes(bytes).unwrap();
    assert_eq!(proof.members.len(), 2);
    assert_eq!(proof.opening.profile(), PROFILE);
    assert!(verify(query, PROFILE, &proof));
    let elapsed = t.elapsed();
    println!(
        "LAB D12 verification {js:?}, Qrom148 Uniform D6 pair {:?}, total {elapsed:?}",
        elapsed - js
    );
    println!(
        "LAB spend {} + memos {} + pair {} = {} raw bytes, metadata {} and sidecar overhead {} additional",
        spend.len(),left.len()+right.len(),bytes.len(),spend.len()+left.len()+right.len()+bytes.len(),metadata.len(),data.len()-bytes.len()
    );

    // These tests change the actual verification query after the transport
    // checks. A successful refusal must come from the native batch receiver.
    for i in 0..query.len() {
        let mut changed = query;
        changed[i][0] ^= 1;
        assert!(unpack(data, &changed).is_none());
        assert!(!verify(changed, PROFILE, &proof));
    }
    let mut swapped = query;
    swapped.swap(3, 4);
    assert!(!verify(swapped, PROFILE, &proof));
    assert!(!verify(query, BinZkProfile::Standard128, &proof));
    assert!(unpack(&data[..data.len() - 1], &query).is_none());
    assert!(unpack(&[data, &[0u8]].concat(), &query).is_none());
    println!("LAB changed scope, policy roots, either link, order, profile and framing refused.");
}
