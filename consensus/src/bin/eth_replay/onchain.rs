//! The fill adapter's binary encoding of a checked capture, with the hash
//! to curve hints its on-chain BLS check takes
//! (dreggference/crates/dreggference-fill-adapter/src/light.rs). A capture
//! is checked here first under the same anchor; the encoding carries no
//! trust input. The adapter checks every field again.
use super::{
    array, bytes, checked, header, keyroot, number, pair, payload_leaves, tree, versioned, word,
    Anchor, Check, Fork, Network, Value, Word,
};
use dreggference_sync_bls::{hints, HINT_BYTES};

/// The tag the adapter reads before a step (`LIGHT_TAG`).
const TAG: &[u8; 8] = b"DRGXLU01";

/// What one advance needs: the update bytes to stage, the committees to
/// seal (current, then next for a handoff) and the block it finalizes.
pub struct Advance {
    pub update: Vec<u8>,
    pub committees: Vec<Vec<u8>>,
    pub block: Word,
}

fn kind(fork: Fork) -> u8 {
    match fork {
        Fork::Fulu => 0,
        Fork::Gloas => 1,
    }
}

/// slot and proposer little-endian, then parent, state and body roots.
fn header_bytes(h: &Value) -> Check<Vec<u8>> {
    let b = &h["beacon"];
    let mut out = Vec::with_capacity(112);
    out.extend(number(&b["slot"])?.to_le_bytes());
    out.extend(number(&b["proposer_index"])?.to_le_bytes());
    for field in ["parent_root", "state_root", "body_root"] {
        out.extend(word(&b[field])?);
    }
    Ok(out)
}

fn path(v: &Value) -> Check<Vec<u8>> {
    let mut out = Vec::new();
    for s in array(v)? {
        out.extend(word(s)?);
    }
    Ok(out)
}

/// The execution block hash of a header and its branch to the body root.
/// Under Fulu the leaf sits at index 12 of the 32-leaf payload tree below
/// the payload's own branch.
fn execution(h: &Value, fork: Fork) -> Check<Vec<u8>> {
    let mut out = Vec::new();
    match fork {
        Fork::Gloas => {
            out.extend(word(&h["execution_block_hash"])?);
            out.extend(path(&h["execution_branch"])?);
        }
        Fork::Fulu => {
            let mut level = payload_leaves(&h["execution"])?;
            level.resize(32, [0; 32]);
            out.extend(level[12]);
            let mut index = 12;
            while level.len() > 1 {
                out.extend(level[index ^ 1]);
                level = level.chunks_exact(2).map(|p| pair(p[0], p[1])).collect();
                index /= 2;
            }
            out.extend(path(&h["execution_branch"])?);
        }
    }
    Ok(out)
}

/// The 512 keys as affine big-endian points, then the compressed aggregate
/// key: the content of a sealed committee account.
pub fn committee(c: &Value) -> Check<Vec<u8>> {
    let keys = array(&c["pubkeys"])?;
    super::require(keys.len() == 512, "committee size")?;
    let mut out = Vec::with_capacity(512 * 96 + 48);
    for k in keys {
        let key = blst::min_pk::PublicKey::from_bytes(&bytes(k, 48)?).map_err(|_| "public key")?;
        out.extend(key.serialize());
    }
    out.extend(bytes(&c["aggregate_pubkey"], 48)?);
    Ok(out)
}

fn committee_root(c: &Value) -> Check<Word> {
    let keys = array(&c["pubkeys"])?
        .iter()
        .map(|k| bytes(k, 48))
        .collect::<Check<Vec<_>>>()?;
    Ok(pair(
        tree(keys.iter().map(|k| keyroot(k)).collect()),
        keyroot(&bytes(&c["aggregate_pubkey"], 48)?),
    ))
}

fn step(w: &Value, network: Network, rotate: bool, out: &mut Vec<u8>) -> Check<()> {
    let fork = network.fork;
    let d = &w["data"];
    let a = &d["attested_header"];
    let f = &d["finalized_header"];
    out.extend(header_bytes(a)?);
    out.extend(execution(a, fork)?);
    out.extend(header_bytes(f)?);
    out.extend(execution(f, fork)?);
    out.extend(path(&d["finality_branch"])?);
    if rotate {
        out.extend(committee_root(&d["next_sync_committee"])?);
        out.extend(path(&d["next_sync_committee_branch"])?);
    }
    out.extend(bytes(&d["sync_aggregate"]["sync_committee_bits"], 64)?);
    out.extend(bytes(&d["sync_aggregate"]["sync_committee_signature"], 96)?);
    out.extend(number(&d["signature_slot"])?.to_le_bytes());
    let mut version = [0; 32];
    version[..4].copy_from_slice(&network.version);
    let fork_root = pair(version, network.genesis);
    let mut domain = [0; 32];
    domain[0] = 7;
    domain[4..].copy_from_slice(&fork_root[..28]);
    let message = pair(header(a, fork)?, domain);
    let h: [u8; HINT_BYTES] = hints(&message);
    out.extend(h);
    Ok(())
}

/// Encode a capture `{bootstrap, update?, finality}` that checks under
/// `pin` for the adapter's op 12.
pub fn advance(pin: Anchor, evidence: &[u8]) -> Check<Advance> {
    let d: Value = serde_json::from_slice(evidence).map_err(|_| "update JSON")?;
    let (first, last) = checked(pin, &d)?;
    let network = pin.network;
    let mut update = TAG.to_vec();
    let mut committees = vec![committee(
        &versioned(&d["bootstrap"], network.fork)?["current_sync_committee"],
    )?];
    match &first {
        Some(_) => {
            update.push(1);
            step(&d["update"], network, true, &mut update)?;
            step(&d["finality"], network, false, &mut update)?;
            committees.push(committee(&d["update"]["data"]["next_sync_committee"])?);
        }
        None => {
            update.push(0);
            step(&d["finality"], network, false, &mut update)?;
        }
    }
    Ok(Advance {
        update,
        committees,
        block: last.block,
    })
}

/// The adapter's op 9 data for a head anchored at this bootstrap: lane
/// (Spine, chain id, vault, code hash), the anchor header, its committee
/// root and branch, the genesis validators root, the observation slot,
/// window and fork slot, the signing version and the layout.
pub fn anchor(lane: &[u8; 92], bootstrap: &Value, pin: Anchor) -> Check<Vec<u8>> {
    let network = pin.network;
    let b = versioned(bootstrap, network.fork)?;
    super::require(header(&b["header"], network.fork)? == pin.beacon, "anchor")?;
    super::require(number(&b["header"]["beacon"]["slot"])? == pin.slot, "slot")?;
    let mut out = lane.to_vec();
    out.extend(header_bytes(&b["header"])?);
    out.extend(committee_root(&b["current_sync_committee"])?);
    out.extend(path(&b["current_sync_committee_branch"])?);
    out.extend(network.genesis);
    out.extend(pin.observed.to_be_bytes());
    out.extend(network.window.to_be_bytes());
    out.extend(network.fork_slot.to_be_bytes());
    out.extend(network.version);
    out.push(kind(network.fork));
    Ok(out)
}
