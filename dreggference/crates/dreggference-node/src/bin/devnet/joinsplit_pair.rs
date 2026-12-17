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
