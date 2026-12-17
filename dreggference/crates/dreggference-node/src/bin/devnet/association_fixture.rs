//! The daemon's JoinSplit receiver on requests that the browser vault produced.
//!
//! `tests/fixtures/pool5-association` holds the output of
//! `scripts/check-pool5-association-wire --fixture DIR`: the real `dreggfi_vault.wasm` proves a
//! D12 JoinSplit with its two Qrom128 association proofs over a synthetic post-claim history and
//! encodes the request as JSON (`request.json`) and as a DRGJSB01 frame (`request.bin`).
//! `fixture-pins` holds the pool root, clean association root and bad-deposit gap root.
//!
//! `POOL5_ASSOCIATION_FIXTURE=DIR` points the tests at a fresh fixture instead, and
//! `POOL5_ASSOCIATION_CHROME=1` pins the local Chrome wallet's scope and accepts its declared
//! relayer fee. The policy below is the fixed public fixture policy; no live daemon state, RPC or
//! on-chain effect is involved.
use super::*;

fn fixture_dir() -> PathBuf {
    std::env::var_os("POOL5_ASSOCIATION_FIXTURE")
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/pool5-association"))
}

fn chrome_wallet() -> bool {
    std::env::var_os("POOL5_ASSOCIATION_CHROME").is_some()
}

fn fixture_scope() -> [u8; 32] {
    if chrome_wallet() {
        hex_decode_fixed("704a8d9fd26d31b68595ca13470485450f9576e586709dfe8016873750bd6034").unwrap()
    } else {
        pool5_scope(&[1; 32], &[2; 32], &[3; 32])
    }
}

fn fixture_fee(body: &Value) -> u64 {
    let fee = getu64_field(body, "relayer_fee").unwrap();
    if !chrome_wallet() {
        assert_eq!(fee, 0);
    }
    fee
}

fn read_pins(dir: &Path) -> Vec<u8> {
    let pins = fs::read(dir.join("fixture-pins")).unwrap();
    assert_eq!(pins.len(), 96);
    pins
}

fn pin(pins: &[u8], i: usize) -> [u8; 32] {
    pins[i..i + 32].try_into().unwrap()
}

fn checked_memos(body: &Value, memo_hash: [u8; 32]) {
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
    assert_eq!(pool5_joinsplit_memo_hash(&[&memos[0], &memos[1]]), memo_hash);
}

/// Both encodings decode to the same proofs and verify under the fixture policy; the frame
/// decoder accepts only exact lengths; swapped or repeated association proofs, another
/// association profile and changed policy roots are refused.
#[test]
fn browser_joinsplit_request_verifies_on_the_native_receiver() {
    let dir = fixture_dir();
    let json_bytes = fs::read(dir.join("request.json")).unwrap();
    let frame = fs::read(dir.join("request.bin")).unwrap();
    let body: Value = serde_json::from_slice(&json_bytes).unwrap();
    let (meta, [js, p0, p1]) = joinsplit_wire::decode(&frame).unwrap();
    for at in [0, 7, 8, 31, 32, frame.len() - 1] {
        assert!(joinsplit_wire::decode(&frame[..at]).is_err());
    }
    let mut malformed = frame.clone();
    malformed.push(0);
    assert!(joinsplit_wire::decode(&malformed).is_err());
    malformed.pop();
    for start in (8..32).step_by(4) {
        for n in [0u32, u32::MAX] {
            malformed[start..start + 4].copy_from_slice(&n.to_le_bytes());
            assert!(joinsplit_wire::decode(&malformed).is_err());
        }
        malformed[start..start + 4].copy_from_slice(&frame[start..start + 4]);
    }
    let req = parse_joinsplit_request(&body, None).unwrap();
    let other = parse_joinsplit_request(&meta, Some(js)).unwrap();
    assert_eq!(req.proved.proof_bytes, js);
    for (i, proof) in [p0, p1].iter().enumerate() {
        let encoded = body["association_proofs"][i]["proof_bytes"].as_str().unwrap();
        assert_eq!(BASE64.decode(encoded).unwrap(), *proof);
    }
    assert_eq!(body["drgdisc3_memos"], meta["drgdisc3_memos"]);

    let pins = read_pins(&dir);
    let ctx = JoinSplitContext {
        #[cfg(feature = "pool5-pair-lab")]
        pair_enabled: true,
        settlement: JoinSplitSettlement::DirectL1,
        input_tree: LeafTree::Pool5L1,
        pool_scope: fixture_scope(),
        relayer: [7; 32],
        min_tier: SolanaSecurityTier::Everyday80,
        roots: (pin(&pins, 32), pin(&pins, 64)),
        poi_depth: 6,
    };
    for (r, b, parts) in [
        (&req, &body, None),
        (&other, &meta, Some(joinsplit_wire::Evidence::Independent([p0, p1]))),
    ] {
        assert_eq!(r.depth, 12);
        assert_eq!(r.stmt.public_withdraw_amount, 0);
        assert_eq!(r.stmt.relayer_fee, fixture_fee(b));
        assert_ne!(r.stmt.poi_link_commit0, r.stmt.poi_link_commit1);
        assert_eq!(r.tier.tag(), ctx.min_tier.tag());
        assert_eq!(r.declared_input_tree, Some(ctx.input_tree));
        assert_eq!(r.stmt.pool_root, pin(&pins, 0));
        assert_eq!(r.stmt.pool_scope, ctx.pool_scope);
        assert_eq!(r.recipient, ctx.relayer);
        assert_eq!(b["settlement_mode"], "direct_l1");
        assert_eq!(b["output_tree"], "pool5_l1");
        checked_memos(b, r.memo_hash);
        verify_joinsplit_request(&ctx, r, b, parts).unwrap();
    }

    let refuses = |policy: &JoinSplitContext, proofs, expected: &str| {
        let (code, message) = verify_joinsplit_request(
            policy,
            &other,
            &meta,
            Some(joinsplit_wire::Evidence::Independent(proofs)),
        )
        .unwrap_err();
        assert_eq!(code, 400);
        assert!(message["error"].as_str().unwrap().contains(expected), "{message}");
    };
    refuses(&ctx, [p1, p0], "PoI #0 verification failed");
    refuses(&ctx, [p0, p0], "PoI #1 verification failed");
    let mut changed = meta.clone();
    changed["association_proofs"][1]["profile"] = json!("Fast128");
    let (_, err) = verify_joinsplit_request(
        &ctx,
        &other,
        &changed,
        Some(joinsplit_wire::Evidence::Independent([p0, p1])),
    )
    .unwrap_err();
    assert!(err["error"].as_str().unwrap().contains("Qrom128"));
    let mut fresh = ctx;
    fresh.roots.0[0] ^= 1;
    refuses(&fresh, [p0, p1], "clean_assoc_root mismatch");
    fresh.roots.0[0] ^= 1;
    fresh.roots.1[0] ^= 1;
    refuses(&fresh, [p0, p1], "bad_gap_root mismatch");
}

/// The experimental D6 Uniform association pair (`joinsplit_pair`) on a fixture from
/// `scripts/check-pool5-association-wire --fixture DIR --pair-lab`, which needs the lab
/// `dreggfi_vault.wasm`. `POOL5_ASSOCIATION_PAIR=DIR` names that fixture; the Chrome wallet's
/// DRGJSP01 frame is read from `DIR/request.pair`.
#[cfg(feature = "pool5-pair-lab")]
mod pair {
    use super::*;
    use joinsplit_wire::Evidence;

    type Hash = [u8; 32];

    fn pair_dir() -> PathBuf {
        PathBuf::from(
            std::env::var_os("POOL5_ASSOCIATION_PAIR")
                .expect("POOL5_ASSOCIATION_PAIR names a --pair-lab fixture directory"),
        )
    }

    // The historical sidecar redundantly echoes five public values. A receiver never uses the
    // echoes to construct the verification query.
    fn unpack<'a>(mut input: &'a [u8], expected: &[Hash; 5]) -> Option<&'a [u8]> {
        fn take<'a>(input: &mut &'a [u8]) -> Option<&'a [u8]> {
            let (len, tail) = input.split_at_checked(4)?;
            let (data, rest) = tail.split_at_checked(u32::from_le_bytes(len.try_into().ok()?) as usize)?;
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

    /// The receiver's inputs for the sidecar route: the public JoinSplit metadata with its
    /// spend proof in binary, both envelopes and the pair, and neither MVH1 association proof.
    fn sidecar(dir: &Path, ctx: &JoinSplitContext) -> (Value, Vec<u8>, Vec<u8>) {
        let mut body: Value = serde_json::from_slice(&fs::read(dir.join("request.json")).unwrap()).unwrap();
        let object = body.as_object_mut().unwrap();
        object.remove("association_proofs");
        let memos = object.remove("drgdisc3_memos").unwrap();
        let join = object.get_mut("joinsplit").unwrap().as_object_mut().unwrap();
        let spend = BASE64.decode(join.remove("proof_bytes").unwrap().as_str().unwrap()).unwrap();
        join.insert("proof_encoding".into(), json!("binary"));
        body["association_profile"] = json!(joinsplit_pair::PROFILE_NAME);
        body["drgdisc3_memos"] = memos;
        let req = parse_joinsplit_request(&body, Some(&spend)).unwrap();
        let expected = [ctx.pool_scope, ctx.roots.0, ctx.roots.1, req.stmt.poi_link_commit0, req.stmt.poi_link_commit1];
        let data = fs::read(dir.join("pair.bin")).unwrap();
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
        let Evidence::Pair(pair) = evidence else { panic!("wrong evidence route") };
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

    fn run(dir: &Path, wire: bool) {
        let mode = Some(joinsplit_pair::WIRE);
        assert!(!joinsplit_pair::enabled(None, 12, 6, true).unwrap());
        assert!(joinsplit_pair::enabled(Some("1"), 12, 6, true).is_err());
        assert!(joinsplit_pair::enabled(mode, 12, 6, false).is_err());
        assert!(joinsplit_pair::enabled(mode, 16, 6, true).is_err());
        assert!(joinsplit_pair::enabled(mode, 12, 12, true).is_err());
        let pins = read_pins(dir);
        // The Chrome DRGJSP01 fixture uses the full daemon's public relayer; the synthetic
        // supplier keeps [7; 32].
        let relayer = if wire && chrome_wallet() {
            hex_decode_fixed("ea4a6c63e29c520abef5507b132ec5f9954776aebebe7b92421eea691446d22c").unwrap()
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
            roots: (pin(&pins, 32), pin(&pins, 64)),
            poi_depth: 6,
        };
        let ctx = context();
        let (body, spend, pair) = if wire {
            frame(&fs::read(dir.join("request.pair")).unwrap(), ctx.pair_enabled)
        } else {
            sidecar(dir, &ctx)
        };
        let mut req = parse_joinsplit_request(&body, Some(&spend)).unwrap();
        assert_eq!(req.stmt.pool_root, pin(&pins, 0));
        assert_eq!(req.stmt.pool_scope, ctx.pool_scope);
        assert_eq!(req.stmt.public_withdraw_amount, 0);
        assert_eq!(req.stmt.relayer_fee, fixture_fee(&body));
        assert_eq!(req.recipient, ctx.relayer);
        assert_eq!(req.tier.tag(), ctx.min_tier.tag());
        assert_eq!(body["settlement_mode"], "direct_l1");
        assert_eq!(body["output_tree"], "pool5_l1");
        checked_memos(&body, req.memo_hash);
        let verify = |p: &JoinSplitContext, r: &JoinSplitRequest, b: &Value| {
            verify_joinsplit_request(p, r, b, Some(Evidence::Pair(&pair)))
        };
        verify(&ctx, &req, &body).unwrap();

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

        // A canonical, decodable SLB1 is insufficient. Both members must contribute to this
        // ordered pair under the pinned verification policy.
        let mut decoded = dsig_slab::slab_circuit::SlabBatchProof::from_wire_bytes(&pair).unwrap();
        decoded.members.swap(0, 1);
        assert!(joinsplit_pair::verify(&ctx, &req, &decoded.to_wire_bytes()).is_err());
        decoded.members.pop();
        assert_eq!(
            joinsplit_pair::verify(&ctx, &req, &decoded.to_wire_bytes()),
            Err("expected two Qrom148 members")
        );

        // The paired verifier's statement binding, apart from any JoinSplit refusal.
        let rejected = |p: &JoinSplitContext, r: &JoinSplitRequest| assert!(joinsplit_pair::verify(p, r, &pair).is_err());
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
        std::mem::swap(&mut req.stmt.poi_link_commit0, &mut req.stmt.poi_link_commit1);
        rejected(&ctx, &req);
        req.stmt.poi_link_commit0 = req.stmt.poi_link_commit1;
        rejected(&ctx, &req);
    }

    #[test]
    #[ignore = "set POOL5_ASSOCIATION_PAIR to a --pair-lab fixture directory"]
    fn pair_sidecar_verifies_under_the_pinned_policy() {
        run(&pair_dir(), false)
    }

    #[test]
    #[ignore = "set POOL5_ASSOCIATION_PAIR to a directory holding the Chrome wallet's request.pair"]
    fn pair_frame_verifies_under_the_pinned_policy() {
        run(&pair_dir(), true)
    }
}
