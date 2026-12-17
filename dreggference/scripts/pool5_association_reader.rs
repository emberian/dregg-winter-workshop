// Offline exercise of the shared receiver, with fixture pins in place of
// live daemon state. No RPC or on-chain effect is performed here.
use super::*;
use joinsplit_wire::Evidence;
use std::time::Instant;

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

// Keep the historical sidecar as a comparison. The actual request.pair route
// receives no echoed five-word prefix, JSON request or independent PoI files.
fn sidecar(dir: &std::path::Path, ctx: &JoinSplitContext) -> (Value, Vec<u8>, Vec<u8>) {
    let read = |name: &str| std::fs::read(dir.join(name)).unwrap();
    let mut body: Value = serde_json::from_slice(&read("metadata")).unwrap();
    body["association_profile"] = json!(joinsplit_pair::PROFILE_NAME);
    body["drgdisc3_memos"] = json!([BASE64.encode(read("memo0")), BASE64.encode(read("memo1"))]);
    let spend = read("spend");
    let req = parse_joinsplit_request(&body, Some(&spend)).unwrap();
    let expected = [
        ctx.pool_scope,
        ctx.roots.0,
        ctx.roots.1,
        req.stmt.poi_link_commit0,
        req.stmt.poi_link_commit1,
    ];
    let data = read("pair");
    let raw = unpack(&data, &expected).unwrap();
    assert!(unpack(&data[..data.len() - 1], &expected).is_none());
    assert!(unpack(&[&data[..], &[0u8]].concat(), &expected).is_none());
    (body, spend, raw.to_vec())
}

fn frame(bytes: &[u8], enabled: bool) -> (Value, Vec<u8>, Vec<u8>) {
    use joinsplit_wire::decode_pair;
    assert!(decode_pair(bytes, false).is_err());
    assert!(joinsplit_wire::decode(bytes).is_err());
    let (body, spend, evidence) = decode_pair(bytes, enabled).unwrap();
    let Evidence::Pair(pair) = evidence else {
        panic!("wrong evidence route")
    };
    let mut malformed = bytes.to_vec();
    for at in [0, 7, 8, 27, 28, bytes.len() - 1] {
        assert!(decode_pair(&bytes[..at], true).is_err());
    }
    malformed.push(0);
    assert!(decode_pair(&malformed, true).is_err());
    malformed.pop();
    for start in (8..28).step_by(4) {
        for n in [0u32, u32::MAX] {
            malformed[start..start + 4].copy_from_slice(&n.to_le_bytes());
            assert!(decode_pair(&malformed, true).is_err());
        }
        malformed[start..start + 4].copy_from_slice(&bytes[start..start + 4]);
    }
    let len = u32::from_le_bytes(bytes[8..12].try_into().unwrap()) as usize;
    let metadata: Value = serde_json::from_slice(&bytes[28..28 + len]).unwrap();
    for (key, value) in [
        ("poi_mode", json!("CleanInclusion")),
        ("settlement_mode", json!("layerless_spine")),
        ("input_tree", json!("layerless_spine")),
        ("association_profile", json!("unknown")),
        ("association_proofs", json!([])),
        ("drgdisc3_memos", json!([])),
    ] {
        let mut changed = metadata.clone();
        changed[key] = value;
        let meta = serde_json::to_vec(&changed).unwrap();
        let mut edited = bytes[..28].to_vec();
        edited[8..12].copy_from_slice(&(meta.len() as u32).to_le_bytes());
        edited.extend_from_slice(&meta);
        edited.extend_from_slice(&bytes[28 + len..]);
        assert!(decode_pair(&edited, true).is_err(), "{key}");
    }
    (body, spend.to_vec(), pair.to_vec())
}

pub(super) fn run(dir: &std::path::Path, wire: bool) {
    let mode = Some(joinsplit_pair::WIRE);
    assert!(!joinsplit_pair::enabled(None, 12, 6, true).unwrap());
    assert!(joinsplit_pair::enabled(Some("1"), 12, 6, true).is_err());
    assert!(joinsplit_pair::enabled(mode, 12, 6, false).is_err());
    assert!(joinsplit_pair::enabled(mode, 16, 6, true).is_err());
    assert!(joinsplit_pair::enabled(mode, 12, 12, true).is_err());
    let pins = std::fs::read(dir.join("fixture-pins")).unwrap();
    assert_eq!(pins.len(), 96);
    let pin = |i| -> Hash { pins[i..i + 32].try_into().unwrap() };
    // The direct Chrome DRGJSP01 fixture uses the full daemon's public
    // relayer. The archived sidecar and the synthetic supplier keep [7;32].
    let relayer = if wire && std::env::args().any(|a| a == "--chrome-wallet") {
        hex_decode_fixed("ea4a6c63e29c520abef5507b132ec5f9954776aebebe7b92421eea691446d22c")
            .unwrap()
    } else {
        [7; 32]
    };
    let context = || JoinSplitContext {
        pair_enabled: joinsplit_pair::enabled(mode, 12, 6, true).unwrap(),
        settlement: JoinSplitSettlement::DirectL1,
        input_tree: LeafTree::Pool5L1,
        pool_scope: fixture_scope(),
        relayer,
        min_tier: SolanaSecurityTier::Everyday80,
        roots: (pin(32), pin(64)),
        poi_depth: 6,
    };
    let ctx = context();
    let (body, spend, pair) = if wire {
        let bytes = std::fs::read(dir.join("request.pair")).unwrap();
        println!("DRGJSP01 request {} bytes", bytes.len());
        frame(&bytes, ctx.pair_enabled)
    } else {
        sidecar(dir, &ctx)
    };
    let mut req = parse_joinsplit_request(&body, Some(&spend)).unwrap();
    assert_eq!(req.stmt.pool_root, pin(0));
    assert_eq!(req.stmt.pool_scope, ctx.pool_scope);
    assert_eq!(req.stmt.public_withdraw_amount, 0);
    assert_eq!(req.stmt.relayer_fee, fixture_fee(&body));
    assert_eq!(req.recipient, ctx.relayer);
    assert_eq!(req.tier.tag(), ctx.min_tier.tag());
    assert_eq!(body["settlement_mode"], "direct_l1");
    assert_eq!(body["output_tree"], "pool5_l1");
    let memos: Vec<_> = body["drgdisc3_memos"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .map(|(i, s)| {
            let raw = BASE64.decode(s.as_str().unwrap()).unwrap();
            assert!(v3_envelope(&raw, TREE_POOL5_L1, i as u8).is_some());
            raw
        })
        .collect();
    assert_eq!(memos.len(), 2);
    assert_eq!(
        pool5_joinsplit_memo_hash(&[&memos[0], &memos[1]]),
        req.memo_hash
    );
    let verify = |p: &JoinSplitContext, r: &JoinSplitRequest, b: &Value| {
        verify_joinsplit_request(p, r, b, Some(Evidence::Pair(&pair)))
    };
    let start = Instant::now();
    verify(&ctx, &req, &body).unwrap();
    println!(
        "D12 Flat + D6 Qrom148 Uniform passed in {:?}, excluding framing",
        start.elapsed()
    );
    let delivery = memos[0].len() + memos[1].len();
    println!(
        "Spend {} + memos {} + pair {} = {} raw bytes",
        spend.len(),
        delivery,
        pair.len(),
        spend.len() + delivery + pair.len()
    );

    // The policy guard runs after proof verification, and again after staging.
    assert!(same_joinsplit_policy(&context(), &ctx));
    let mut changed = context();
    changed.pair_enabled = false;
    assert!(!same_joinsplit_policy(&changed, &ctx));
    assert!(verify(&changed, &req, &body).is_err());
    let mut changed = context();
    changed.min_tier = SolanaSecurityTier::Standard128;
    assert!(!same_joinsplit_policy(&changed, &ctx));
    assert!(verify(&changed, &req, &body).is_err());
    assert!(verify_joinsplit_request(&ctx, &req, &body, None).is_err());
    let mut altered = body.clone();
    altered["association_profile"] = json!("SLB1-Standard128");
    assert!(verify(&ctx, &req, &altered).is_err());

    let mut altered = body.clone();
    altered["relayer_fee"] = json!(req.stmt.relayer_fee.wrapping_add(1));
    assert!(verify(&ctx, &req, &altered).is_err());

    // A canonical, decodable SLB1 is insufficient. Both members must
    // contribute to this ordered pair under the pinned verification policy.
    let mut decoded = dsig_slab::slab_circuit::SlabBatchProof::from_wire_bytes(&pair).unwrap();
    decoded.members.swap(0, 1);
    assert!(joinsplit_pair::verify(&ctx, &req, &decoded.to_wire_bytes()).is_err());
    decoded.members.pop();
    assert_eq!(
        joinsplit_pair::verify(&ctx, &req, &decoded.to_wire_bytes()),
        Err("expected two Qrom148 members")
    );

    // Re-run the actual paired verifier, isolating its statement binding
    // from the unrelated refusal that a changed JoinSplit would trigger.
    let rejected = |p: &JoinSplitContext, r: &JoinSplitRequest| {
        assert!(joinsplit_pair::verify(p, r, &pair).is_err())
    };
    for change in 0..6 {
        let mut changed = context();
        match change {
            0 => changed.pool_scope[0] ^= 1,
            1 => changed.roots.0[0] ^= 1,
            2 => changed.roots.1[0] ^= 1,
            3 => changed.poi_depth = 12,
            4 => changed.settlement = JoinSplitSettlement::LayerlessSpine,
            _ => changed.input_tree = LeafTree::LayerlessSpine,
        }
        assert!(!same_joinsplit_policy(&changed, &ctx));
        rejected(&changed, &req);
    }
    let mut wrong = context();
    wrong.relayer[0] ^= 1;
    assert!(!same_joinsplit_policy(&wrong, &ctx));
    req.stmt.poi_link_commit0[0] ^= 1;
    rejected(&ctx, &req);
    req.stmt.poi_link_commit0[0] ^= 1;
    req.stmt.poi_link_commit1[0] ^= 1;
    rejected(&ctx, &req);
    req.stmt.poi_link_commit1[0] ^= 1;
    std::mem::swap(
        &mut req.stmt.poi_link_commit0,
        &mut req.stmt.poi_link_commit1,
    );
    rejected(&ctx, &req);
    req.stmt.poi_link_commit0 = req.stmt.poi_link_commit1;
    rejected(&ctx, &req);
    println!("Operator, tier, roots, scope, order, links, depth, route, profile and framing controls passed.");
}
