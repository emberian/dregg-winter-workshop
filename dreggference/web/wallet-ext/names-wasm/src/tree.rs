// SPDX-License-Identifier: AGPL-3.0-or-later
//! Paths of names, and receipts of look-ups, for a page: `oblivious_naming::{tree, receipt}` in JSON. A 64-bit number is a decimal string.
use oblivious_naming::{
    frame::Frame,
    living::{NameLocator, RoutedCapSlot},
    receipt::{Answer, Named, Receipt},
    remote::active::Records,
    tree::{self, Directory, End, Place, Start, Stopped},
};
use serde::Deserialize;
use serde_json::{Value, json};

use super::bytes;
use super::v2::{Ready, described};

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(super) struct WalkInput {
    /// The mounts to go through, and the slot at the end, or none for the record.
    #[serde(default)]
    path: Vec<String>,
    #[serde(default)]
    slot: String,
    /// The batch that the directory's account was read after, and its opening there.
    batch: String,
    opening: String,
}

/// A slot that the owner of a record puts in it.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase", tag = "slot", deny_unknown_fields)]
pub(super) enum SlotInput {
    Mount { segment: String, child: String, path: String, operations: String },
    Agent { agent: String, verifier: String, operations: String },
    Custody { charter: String, digest: String },
    Chain { chain: String, scheme: String, address: String, verifier: String },
    Guard { commitment: String },
}

impl SlotInput {
    pub(super) fn read(&self) -> Result<RoutedCapSlot, String> {
        let n = |s: &str| s.parse::<u64>().map_err(|_| "Not a number of 64 bits.".to_string());
        Ok(match self {
            Self::Mount { segment, child, path, operations } => RoutedCapSlot::SubDirectoryMount {
                segment: segment.clone(), child_owner_root: bytes("the child", child)?, child_path: path.clone(), attenuated_ops_mask: n(operations)?,
            },
            Self::Agent { agent, verifier, operations } => {
                RoutedCapSlot::AgentSoonPort { agent_home: bytes("the agent", agent)?, constraint_book_vk: bytes("the agent's key", verifier)?, ops_mask: n(operations)? }
            }
            Self::Custody { charter, digest } => RoutedCapSlot::WalletAuthority { charter_home: bytes("the charter", charter)?, charter_digest: bytes("the charter's digest", digest)? },
            Self::Chain { chain, scheme, address, verifier } => RoutedCapSlot::ExternalChainVoucher {
                chain_id: n(chain)?, scheme_tag: scheme.parse().map_err(|_| "Not a scheme.")?, external_addr: bytes("the address", address)?, vk_digest: bytes("the key", verifier)?,
            },
            Self::Guard { commitment } => RoutedCapSlot::AnonymousGuardianSchedule { commitment_bytes: bytes("the commitment", commitment)? },
        })
    }
}

const LIES: &str = "The node's directory of names does not check.";

fn kind(s: &RoutedCapSlot) -> &'static str {
    match s {
        RoutedCapSlot::ShieldedPay { .. } => "pay",
        RoutedCapSlot::WalletAuthority { .. } => "custody",
        RoutedCapSlot::ExternalChainVoucher { .. } => "chain",
        RoutedCapSlot::AgentSoonPort { .. } => "agent",
        RoutedCapSlot::AnonymousGuardianSchedule { .. } => "guard",
        RoutedCapSlot::SubDirectoryMount { .. } => "mount",
    }
}

/// One slot, with what the path allows there (`"0"`: nothing).
fn slot(p: &Place, s: &RoutedCapSlot) -> Value {
    let mut v = described(s);
    v["slot"] = json!(kind(s));
    v["allowed"] = json!(p.allows(s).to_string());
    v
}

fn place(p: &Place) -> Value {
    let to = |name| match p.slot(name) {
        Some((RoutedCapSlot::ExternalChainVoucher { external_addr, .. }, _)) => Some(hex::encode(external_addr)),
        _ => None,
    };
    let payment = match p.slot("pay") {
        Some((RoutedCapSlot::ShieldedPay { address, .. }, _)) => Some(hex::encode(address.0)),
        _ => None,
    };
    json!({
        "key": hex::encode(p.key), "slotIndex": p.slot_idx.to_string(), "mode": p.mode, "owner": hex::encode(p.owner), "sequence": p.seq.to_string(), "expiry": p.expiry.to_string(),
        "authority": p.authority.to_string(), "slots": p.record.slots.iter().map(|s| slot(p, s)).collect::<Vec<_>>(),
        "solana": to("sol"), "account": to("account"), "payment": payment,
    })
}

fn stopped(s: &Stopped) -> Value {
    let why = match s.why {
        End::Absent => "absent",
        End::Lapsed => "lapsed",
        End::Unreadable => "unreadable",
        End::NoMount => "noMount",
        End::NotAllowed => "notAllowed",
    };
    json!({ "at": s.at, "why": why })
}

/// Of a name without a path: whose record the directory has and its number, or that it has none. Nothing where the record is over or does not read.
pub(super) type Holder = Option<Option<([u8; 32], u64)>>;

pub(super) fn walk(input: &WalkInput, from: &Ready, records: &Records, frame: &Frame) -> Result<(Value, Vec<u8>, Holder), String> {
    let (t, mut places) = (&from.target, vec![]);
    let mut row = |key: &[u8; 50]| {
        let p = records.place(key)?;
        let row = oblivious_naming::vpir::opened(records.preimage(), key, &p)?.map(<[u8]>::to_vec);
        places.push(p);
        Ok(row)
    };
    let mut dir = Directory { scope: t.scope, slot: records.slot(), row: &mut row };
    let got = tree::walk(&mut dir, &Start { mode: t.mode, key: from.name_key, sealed_under: &from.key }, &input.path).map_err(|_| LIES)?;
    let asked = || from.evaluation.as_ref().map(|e| e.asked.clone()).ok_or(LIES);
    let named = match &t.named {
        None => Named::Key { mode: t.mode, key: from.name_key },
        Some(NameLocator::ScopedPublic { owner_root, path }) => Named::Own { owner: *owner_root, path: path.clone() },
        Some(NameLocator::GlobalHandle { handle }) => Named::Handle { handle: handle.clone(), asked: asked()? },
        Some(NameLocator::WebAttested { origin, handle }) => Named::Web { origin: origin.clone(), handle: handle.clone(), asked: asked()? },
        Some(NameLocator::ScopedSecret { .. }) => return Err(LIES.into()),
    };
    // A secret name shows by its key, and what is under it stays with whoever has the secret.
    let alone = t.named.is_none();
    places.truncate(if alone { 1 } else { places.len() });
    let receipt = Receipt {
        instance: t.instance,
        batch: input.batch.parse().map_err(|_| LIES)?,
        opening: hex::decode(&input.opening).map_err(|_| LIES)?,
        frame: frame.clone(),
        preimage: *records.preimage(),
        named,
        path: if alone { vec![] } else { input.path.clone() },
        slot: if alone { String::new() } else { input.slot.clone() },
        places,
    };
    let (shown, holder) = match &got {
        Ok(l) => {
            let p = l.last().expect("the first one");
            let end = (!input.slot.is_empty()).then(|| p.slot(&input.slot).map(|(s, _)| slot(p, s)));
            // What somebody calls themselves is theirs to say of the name that was asked for, and of no other on the way.
            let label = p.record.edge_label.as_ref().filter(|_| l.len() == 1);
            (json!({ "step": "walked", "root": hex::encode(l[0].owner), "place": place(p), "end": end, "edgeLabel": label }), Some(Some((p.owner, p.seq))))
        }
        Err(s) => (json!({ "step": "walked", "ended": stopped(s) }), matches!(s.why, End::Absent).then_some(None)),
    };
    Ok((shown, receipt.to_bytes(), holder.filter(|_| input.path.is_empty())))
}

/// What the receipt `b` shows under `header`.
pub(super) fn check(header: &[u8; dsig_solana_wire::bridge_vault::HEADER_BYTES], b: &[u8]) -> Result<Value, String> {
    let r = Receipt::from_bytes(b).map_err(|_| "This is not a receipt of a look-up.")?;
    let c = r.check(header).map_err(|e| match e {
        oblivious_naming::NamingError::PirDecodeFailed(why) => format!("The receipt does not check: {why}."),
        _ => "The receipt does not check.".into(),
    })?;
    let name = match &r.named {
        Named::Key { key, .. } => json!({ "key": hex::encode(key) }),
        Named::Own { owner, path } => json!({ "owner": hex::encode(owner), "path": path }),
        Named::Handle { handle, .. } => json!({ "handle": handle }),
        Named::Web { origin, handle, .. } => json!({ "origin": origin, "handle": handle }),
    };
    let mut v = json!({
        "instance": hex::encode(r.instance), "batch": c.batch.to_string(), "header": hex::encode(c.header), "state": hex::encode(c.state), "directorySlot": c.slot.to_string(),
        "name": name, "path": r.path, "slot": r.slot,
    });
    match &c.answer {
        Answer::Record { place: p, slot: s } => {
            // Show only the particular delegation used at each parent, never its other slots.
            let mut mounts = Vec::with_capacity(c.parents.len());
            for (parent, segment) in c.parents.iter().zip(&r.path) {
                let m = parent.record.find_mount(segment).ok_or(LIES)?;
                mounts.push(json!({
                    "segment": segment, "owner": hex::encode(parent.owner), "key": hex::encode(parent.key),
                    "sequence": parent.seq.to_string(), "expiry": parent.expiry.to_string(), "authority": parent.authority.to_string(),
                    "child": hex::encode(m.child), "path": m.path, "operations": m.mask.to_string(),
                }));
            }
            v["mounts"] = json!(mounts);
            v["place"] = place(p);
            v["end"] = json!(s.as_ref().map(|(s, _)| slot(p, s)));
        }
        Answer::Ended(s) => v["ended"] = stopped(s),
        Answer::Entry(e) => {
            v["entry"] = json!(e.as_ref().map(|e| json!({
                "owner": hex::encode(e.owner), "sequence": e.seq.to_string(), "expiry": e.expiry.to_string(), "sealed": hex::encode(e.sealed) })));
        }
    }
    Ok(v)
}
