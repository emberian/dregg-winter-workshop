//! Optional operator-pinned host policy. The on-chain receipt still covers
//! only the ordinary D12 JoinSplit. Neither a peer nor a proof chooses the
//! association circuit, challenge profile, context, roots or number of slots.
use super::{JoinSplitContext, JoinSplitRequest, JoinSplitSettlement, LeafTree};
use dreggference_wire::pool5_joinsplit::POOL5_POI_BUS_SCHEMA_V1;
use dsig_binfield::BinZkProfile;
use dsig_slab::slab_circuit::{verify_slab_circuit_batch, SlabBatchItem, SlabBatchProof};
use dsig_slab::zk::ZkPcsMode;
use panzk_zkvm::pool5_joinsplit_poi::{loaded_poi_circuit, PoiMode, Pool5PoiPublic};

pub(super) const PROFILE_NAME: &str = "SLB1-D6-Both-Qrom148-Uniform-v1";
pub(super) const WIRE: &str = "DRGJSP01";
const DEPTH: usize = 6;
const PROFILE: BinZkProfile = BinZkProfile::Qrom148;
const DOMAIN: &[u8] = b"DWW/Pool5/PoI/SLB1/D6/both/qrom148/v1";

pub(super) fn enabled(
    operator: Option<&str>,
    depth: usize,
    poi_depth: usize,
    registered: bool,
) -> Result<bool, String> {
    match operator {
        None => Ok(false),
        Some(WIRE) if depth == 12 && poi_depth == DEPTH && registered => Ok(true),
        Some(WIRE) => {
            Err("paired admission requires a registered D12 direct VK and D6 policy".into())
        }
        Some(_) => Err("unexpected DREGGFI_JOINSPLIT_PAIR_WIRE setting".into()),
    }
}

pub(super) fn verify(
    ctx: &JoinSplitContext,
    req: &JoinSplitRequest,
    bytes: &[u8],
) -> Result<(), &'static str> {
    if !ctx.pair_enabled
        || ctx.settlement != JoinSplitSettlement::DirectL1
        || ctx.input_tree != LeafTree::Pool5L1
        || req.declared_input_tree != Some(ctx.input_tree)
        || req.depth != 12
        || ctx.poi_depth != DEPTH
        || ctx.pool_scope != req.stmt.pool_scope
    {
        return Err("paired admission requires enabled D12 direct_l1 with D6 policy");
    }
    let links = [req.stmt.poi_link_commit0, req.stmt.poi_link_commit1];
    if links[0] == links[1] {
        return Err("expected two distinct association links");
    }
    let proof = SlabBatchProof::from_wire_bytes(bytes).map_err(|_| "invalid SLB1 frame")?;
    if proof.members.len() != 2 || proof.opening.profile() != PROFILE {
        return Err("expected two Qrom148 members");
    }
    let words = links.map(|link| {
        Pool5PoiPublic {
            pool_scope: ctx.pool_scope,
            clean_assoc_root: ctx.roots.0,
            bad_gap_root: ctx.roots.1,
            poi_link_commit: link,
            bus_schema: POOL5_POI_BUS_SCHEMA_V1,
            mode: PoiMode::Both,
        }
        .public_words()
    });
    let circuit = loaded_poi_circuit(DEPTH).map_err(|_| "missing D6 association circuit")?;
    let items = words.each_ref().map(|pub_io| SlabBatchItem {
        circuit,
        pub_io,
        context: DOMAIN,
    });
    verify_slab_circuit_batch(&items, PROFILE, ZkPcsMode::Uniform, &proof)
        .map_err(|_| "paired association proof did not verify")
}

#[cfg(all(test, feature = "litesvm-harness"))]
#[path = "paired_sbf.rs"]
mod paired_sbf;

/// Use a local bank loaded with both Solana programs.
#[cfg(all(test, feature = "litesvm-harness"))]
mod rehearsal {
    use super::super::*;

    #[test]
    #[ignore = "set DREGG_PAIR_CAPTURE to the --pair-wire-only Chrome directory"]
    fn paired_browser_capture_survives_mirror_restart() {
        let dir = std::path::PathBuf::from(std::env::var_os("DREGG_PAIR_CAPTURE").unwrap());
        let read = |name: &str| std::fs::read(dir.join(name)).unwrap();
        let frame = read("request.pair");
        assert!(joinsplit_wire::decode_pair(&frame, false).is_err());
        let (body, js, evidence) = joinsplit_wire::decode_pair(&frame, true).unwrap();
        let route = JoinSplitSettlement::DirectL1;
        let (req, envelopes) = parse_relay_request(&body, route, Some(js)).unwrap();
        let (tmp, state) = tests::test_daemon_state();
        let fixture = read("fixture-leaves");
        assert_eq!(fixture.len(), 32);
        let expected = read("fixture-pins");
        assert_eq!(expected.len(), 96);
        {
            let mut st = state.lock().unwrap();
            st.cfg.pool_scope_hex =
                "704a8d9fd26d31b68595ca13470485450f9576e586709dfe8016873750bd6034".into();
            st.relayer = Keypair::new_from_array([7; 32]);
            st.cfg.relayer_pubkey = st.relayer.pubkey().to_string();
            st.record_leaf(fixture.try_into().unwrap()).unwrap();
            assert_eq!(st.tree.root(), expected[..32]);
            let (clean, gap) = st.association_roots_of(LeafTree::Pool5L1);
            assert_eq!(clean, expected[32..64]);
            assert_eq!(gap, expected[64..]);
            st.min_tier = SolanaSecurityTier::Everyday80;
            st.pair_enabled = true;
            let current = joinsplit_context(&st, &req, route).unwrap();
            st.pair_enabled = false;
            assert_eq!(
                recheck_joinsplit(&st, &req, route, &current).unwrap_err().0,
                409
            );
            st.pair_enabled = true;
        }
        let (mut st, source) =
            verify_before_settlement(&state, &req, &body, route, Some(evidence)).unwrap();
        let mut bank = super::paired_sbf::Bank::funded(&read("deposit.note"), req.stmt.pool_scope);
        let (root, signature) = bank.execute(&req, 1);
        assert_eq!(root.as_slice(), read("committed-root"));
        let (status, response) =
            publish_confirmed_joinsplit(&mut st, route, source, &req.stmt, envelopes, &signature);
        assert_eq!(status, 200, "{response}");
        assert_eq!(response["output_tree_root"], hex_encode(&root));
        assert_eq!(response["out0_leaf_index"], "1");
        assert_eq!(response["out1_leaf_index"], "2");
        assert_eq!(joinsplit_context(&st, &req, route).err().unwrap().0, 409);
        let cfg = st.cfg.clone();
        drop(st);
        drop(state);
        let ledger = load_persisted_ledger_strict(tmp.path()).unwrap();
        let mut onion = OnionBlindRelayerIngress::new(777);
        let rebuilt = rebuild_state_from_ledger(&cfg, &ledger, &mut onion).unwrap();
        assert_eq!(rebuilt.tree.root(), root);
        assert_eq!(rebuilt.spent_nullifiers.len(), 2);
        for marker in [req.stmt.nf0, req.stmt.nf1] {
            assert!(rebuilt.spent_nullifiers.contains(&marker));
        }
        let stored = ledger.leaves[1].discovery_v3.as_ref().unwrap();
        assert_eq!(json!(stored.memos), body["drgdisc3_memos"]);
    }
}

#[cfg(all(test, feature = "litesvm-harness"))]
#[path = "paired_session.rs"]
mod paired_session;
