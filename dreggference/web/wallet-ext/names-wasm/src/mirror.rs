// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private payment operations loaded only for split-key wallets. The
//! authority is a 104-byte binary job scoped to one vault and epoch. Never
//! serialize the detection seed into a request or return it to a page.
use super::{codec, mirror_engine::shielded_note::{self as notes, sync}};
use dreggference_wire::pool5::DrgPool5Note;
use dsig_realcrypto::{mlkem_diversified::{Address, ADDRESS_BYTES}, pq_multikey_fmd::{MultiKeyFmdPublicKey, MultiKeyFmdSecret}};
use serde_json::{Value, json};
use zeroize::Zeroizing;

fn raw(v: &Value) -> Option<Vec<u8>> { codec::decode(v.as_str()?).ok() }
fn word<const N: usize>(v: &Value) -> Option<[u8;N]> { raw(v)?.try_into().ok() }
fn num(v: &Value) -> Option<u64> { v.as_str()?.parse().ok() }
fn index(v: &Value) -> Option<usize> { v.as_u64()?.try_into().ok() }

struct Grant<'a> {
    vault: &'a [u8;32],
    epoch: u64,
    pin: &'a [u8;32],
    seed: &'a [u8;32],
}

impl<'a> Grant<'a> {
    fn read(b: &'a [u8]) -> Option<Self> {
        let (vault, b) = b.split_first_chunk()?;
        let (epoch, b) = b.split_first_chunk()?;
        let (pin, b) = b.split_first_chunk()?;
        Some(Self { vault, epoch: u64::from_le_bytes(*epoch), pin, seed: b.try_into().ok()? })
    }

    fn secret(&self, n: usize) -> Option<MultiKeyFmdSecret> {
        if !(2..=32).contains(&n) { return None; }
        MultiKeyFmdSecret::from_seed(self.seed, &vec![3;n])
    }

    fn plan(&self, a: &Value) -> Option<(Value, Vec<u8>)> {
        let hashes = |l: &Value| l.as_array()?.iter().map(word::<32>).collect::<Option<Vec<_>>>();
        let leaves = hashes(&a["leaves"])?;
        let spent = hashes(&a["spent"])?;
        let entries = a["records"].as_array()?.iter().map(|r| {
            let leaf = num(&r["leafIndex"])?;
            let cm = word(&r["commitment"])?;
            if leaves.get(usize::try_from(leaf).ok()?) != Some(&cm) { return None; }
            let memo = if r["sealed"].is_null() { None } else { Some(raw(&r["sealed"])?) };
            sync::Entry::new(&cm, leaf, &raw(&r["ciphertext"])?, &word(&r["body"])?, memo.as_deref())
        }).collect::<Option<Vec<_>>>()?;
        if sync::snapshot(self.vault,self.epoch,num(&a["seq"])?,&leaves,&spent,&entries) != *self.pin { return None; }
        let replies = a["replies"].as_array()?.iter().map(raw).collect::<Option<Vec<_>>>()?;
        let key = self.secret(replies.len())?;
        let wires: Vec<_> = replies.iter().map(Vec::as_slice).collect();
        let picks = sync::candidates(&key, *self.pin, self.vault, self.epoch, &entries, &wires)?;
        let pk = key.public_key();
        let full = sync::address(&Address([0; ADDRESS_BYTES]), self.vault, self.epoch, &pk);
        let suffix = codec::encode(&full[ADDRESS_BYTES..]);
        Some((json!({"indices":picks,"suffix":suffix}),entries.into_iter().flat_map(|e| e.row).collect()))
    }
}

fn memo(a: &Value) -> Option<Value> {
    use dreggference_wire::pool5_discovery::{frame_v3, v3_plaintext};
    use panzk_passkey::prf_custody::{PrfDirectoryEntry, compute_owner_root, seal_note_discovery_with_host_entropy};
    let entry = PrfDirectoryEntry { pk_prf: word(&a["pkPrf"])?, dir_id: word(&a["dir"])?, ek_1024: word(&a["ek"])? };
    entry.verify().ok()?;
    let pk = MultiKeyFmdPublicKey::from_bytes(&raw(&a["public"])?, &word(&a["pin"])?)?;
    let read = |n: &Value| DrgPool5Note::from_preimage(&word(n)?);
    let [first,second] = a["notes"].as_array()?.as_slice() else { return None };
    let pair = [read(first)?,read(second)?];
    let slot: u8 = index(&a["slot"])?.try_into().ok()?;
    let tree: u8 = index(&a["tree"])?.try_into().ok()?;
    if pair.get(slot as usize)?.owner_root != compute_owner_root(&entry.pk_prf, &word(&a["guardian"])?) { return None; }
    let scope = word(&a["scope"])?;
    let pt = v3_plaintext(&scope,&pair,tree,slot)?;
    let env = seal_note_discovery_with_host_entropy(&entry.ek_1024,&entry.dir_id,&pt,&word(&a["random"])?).ok()?.encode().ok()?;
    let frame = frame_v3(&env,tree,slot)?;
    let tag = sync::flag(&pk,&scope,num(&a["epoch"])?,&frame,&pt);
    Some(json!([codec::encode(frame),codec::encode(tag)]))
}

fn deposit(a: &Value) -> Option<Vec<u8>> {
    let paid = &a["paid"];
    let r = &paid["record"];
    let note = DrgPool5Note::standard(notes::note_asset(num(&a["asset"])?), num(&paid["amount"])?,
        word(&paid["owner"])?,word(&paid["salt"])?);
    let record = notes::NoteRecord { cm: word(&r["commitment"])?, body: word(&r["body"])?, kem: Box::new(word(&r["ciphertext"])?) };
    if note.commitment() != record.cm { return None; }
    let address = [&[0;ADDRESS_BYTES][..], &raw(&a["suffix"])?].concat();
    let (_, Some((context, pk))) = sync::recipient(&address)? else { return None };
    Some(sync::tagged(&record, &note, &pk, context[8..40].try_into().ok()?, u64::from_le_bytes(context[40..].try_into().ok()?)))
}

pub fn dispatch(action: &Value, job: &[u8]) -> Option<(Value, Vec<u8>)> {
    let map = action.as_object()?;
    if map.len() != 1 { return None; }
    let (name, a) = map.iter().next()?;
    match name.as_str() {
        "plan" => Grant::read(job)?.plan(a),
        "capability" => {
            let g = Grant::read(job)?;
            let key = g.secret(index(&a["mirrors"])?)?.detection_key(index(&a["index"])?)?;
            Some((Value::Null,[&g.epoch.to_le_bytes()[..],&key.to_bytes()[..]].concat()))
        }
        "pay" => {
            let note = &a["note"];
            let seed = Zeroizing::new(word(&a["random"])?);
            let (_, r, wire) = sync::payment(&raw(&a["address"])?,num(&note["asset"])?,num(&note["amount"])?,&seed)?;
            Some((json!({"commitment":codec::encode(r.cm),"leafIndex":"0","body":codec::encode(r.body),
                "ciphertext":codec::encode(wire),"sealed":null}),vec![]))
        }
        "memo" => Some((memo(a)?,vec![])),
        "deposit" => Some((Value::Null,deposit(a)?)),
        _ => None,
    }
}
