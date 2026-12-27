// SPDX-License-Identifier: AGPL-3.0-or-later
//! A member signs its own complete archive at the certified tip. Servers
//! never sign roots supplied over the wire. The filter process is provisioned
//! with one capability out of band, with no view key or directory pin.
use super::*;
use dsig_realcrypto::mlkem_diversified::CT_BYTES;
use dsig_realcrypto::pq_multikey_fmd::{MAX_SERVERS, ServerDetectionKey, payment_digest};
use oblivious_naming::remote::notes::{
    BUCKET_ROW_BYTES, CompactTable, NoteSketch, NoteServer, TagStream, TagStreamEntry, bucket_snapshot, encode_bucket_rows, encode_tag_stream,
};
use panzk_zkvm::solana_squared::shielded_note::sync;
use zeroize::Zeroizing;

pub(crate) const WITNESS: &str = "/sync/witness";
enum Request {
    Filter(usize, u64),
    Tags(u64),
    Read(u64),
    Packed(u64, bool),
    Probe(u64),
    Attest,
    Geometry,
    BucketsRoot,
    BucketsTable(u64),
    BucketsRead(u64),
    Root,
    Sign,
}

fn parse_path(path: &str, post: bool) -> Option<Request> {
    let raw = path.strip_prefix("/sync/")?;
    let num = |s: &str| s.parse::<u64>().ok().filter(|n| n.to_string() == s);
    match (post, raw.split('/').collect::<Vec<_>>().as_slice()) {
        (false, ["fmd", m, e]) => {
            let i = usize::try_from(num(m)?).ok()?;
            if i >= MAX_SERVERS { return None; }
            Some(Request::Filter(i, num(e)?))
        }
        (false, ["tags", e]) => Some(Request::Tags(num(e)?)),
        (false, ["root"] | ["v2", "root"]) => Some(Request::Root),
        (true, ["vpir", "v2", e]) => Some(Request::Packed(num(e)?, false)),
        (true, ["vpir", "v2-wide", e]) => Some(Request::Packed(num(e)?, true)),
        (true, ["probe", e]) => Some(Request::Probe(num(e)?)),
        (true, ["witness"]) => Some(Request::Attest),
        (true, ["vpir", e]) => Some(Request::Read(num(e)?)),
        (false, ["buckets", "root"]) => Some(Request::BucketsRoot),
        (false, ["buckets", "table", e]) => Some(Request::BucketsTable(num(e)?)),
        (true, ["buckets", "vpir", e]) => Some(Request::BucketsRead(num(e)?)),
        (false, ["witness"]) => Some(Request::Sign),
        _ => None,
    }
}

pub(crate) fn public(path: &str, post: bool) -> bool {
    path != WITNESS && parse_path(path, post).is_some()
}

fn archive(vault: [u8; 32], v: Value, paths: bool) -> Result<(u64, u64, [u8; 32], Vec<sync::Entry>, Vec<TagStreamEntry>), String> {
    if v["whole"] != true { return Err("incomplete payment archive".into()); }
    let t: crate::note_history::Told = serde_json::from_value(v).map_err(|e| e.to_string())?;
    let hash = |s: &String| crate::config::decode_hex_exact::<32>("note archive", s);
    let leaves = t.leaves.iter().map(hash).collect::<Result<Vec<_>,_>>()?;
    let spent = t.spent.iter().map(|(s, _)| hash(s)).collect::<Result<Vec<_>,_>>()?;
    let mut entries = Vec::with_capacity(t.records.len());
    let mut tags = Vec::with_capacity(t.records.len());
    for r in t.records {
        let cm = hash(&r.commitment_hex)?;
        if leaves.get(r.leaf_index as usize) != Some(&cm) || !r.sized() { return Err("misplaced payment".into()); }
        let bytes = hex::decode(r.ciphertext_hex).map_err(|e| e.to_string())?;
        let body: [u8; 40] = crate::config::decode_hex_exact("note body", &r.body_hex)?;
        let sealed = r.sealed_hex.map(hex::decode).transpose().map_err(|e| e.to_string())?;
        let base = *sync::kem(&bytes).ok_or("invalid payment")?;
        let sidecar = bytes[CT_BYTES..].to_vec();
        let payment = if sidecar.is_empty() {
            [0u8; 32]
        } else {
            let tag_vault: &[u8; 32] = sidecar.get(8..40).and_then(|s| s.try_into().ok()).ok_or("invalid payment")?;
            let tag_epoch = u64::from_le_bytes(sidecar.get(40..48).and_then(|s| s.try_into().ok()).ok_or("invalid payment")?);
            payment_digest(tag_vault, tag_epoch, &[&base[..], &body].concat())
        };
        entries.push(sync::Entry::new(&cm, r.leaf_index, &bytes, &body, sealed.as_deref()).ok_or("invalid payment")?);
        tags.push(TagStreamEntry { leaf_index: r.leaf_index, cm, payment, sidecar });
    }
    let pin = sync::snapshot(&vault, t.epoch, t.seq, &leaves, &spent, &entries);
    if paths { sync::with_paths(&mut entries, &leaves).ok_or("missing note path")?; }
    Ok((t.epoch, t.seq, pin, entries, tags))
}

struct BucketArchive {
    first_epoch: u64,
    epoch: u64,
    seq: u64,
    pin: [u8; 32],
    rows: Vec<Vec<u8>>,
    offsets: Vec<u32>,
    notes_hex: String,
    account: Value,
}

fn bucket_archive(vault: [u8; 32], v: Value) -> Result<BucketArchive, String> {
    let parse_u64 = |k: &str| v[k].as_str().and_then(|s| s.parse::<u64>().ok()).ok_or_else(|| format!("missing {k}"));
    let first_epoch = parse_u64("first_epoch")?;
    let epoch = parse_u64("epoch")?;
    let seq = v["account"]["seq"].as_str().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
    let notes_hex = v["notes_hex"].as_str().ok_or("missing notes_hex")?.to_string();
    let notes_bytes = hex::decode(&notes_hex).map_err(|e| e.to_string())?;
    let raw_buckets = v["buckets"].as_array().ok_or("missing buckets")?;
    let mut buckets = Vec::with_capacity(raw_buckets.len());
    for bucket in raw_buckets {
        let items = bucket.as_array().ok_or("invalid bucket")?;
        let mut list = Vec::with_capacity(items.len());
        for item in items {
            let s = item.as_str().ok_or("invalid nullifier")?;
            list.push(crate::config::decode_hex_exact::<32>("nullifier", s)?);
        }
        buckets.push(list);
    }
    let (rows, offsets) = encode_bucket_rows(first_epoch, &buckets);
    let pin = bucket_snapshot(&vault, first_epoch, epoch, seq, &notes_bytes, &rows);
    Ok(BucketArchive { first_epoch, epoch, seq, pin, rows, offsets, notes_hex, account: v["account"].clone() })
}

fn filter(m: usize, epoch: u64, root: [u8; 32], entries: &[sync::Entry]) -> Result<Vec<u8>, String> {
    // One fixed file per independent operator. The path never comes from HTTP.
    let file = std::env::var_os("SSQ_FMD_CAPABILITY").ok_or("no detection key")?;
    let raw = Zeroizing::new(std::fs::read(file).map_err(|_| "cannot load detection key")?);
    let bytes = raw.strip_prefix(&epoch.to_le_bytes()).ok_or("wrong detection epoch")?;
    let key = ServerDetectionKey::from_bytes(bytes).ok_or("invalid detection key")?;
    if key.to_bytes()[9] as usize != m { return Err("another mirror".into()); }
    Ok(sync::pack(&key, &sync::filter(&key, root, entries)))
}

// Bounded, per-vault relay of public ciphertexts between the two paid
// requests. Eviction can only fail a read. No client key or challenge here.
struct PendingRead {
    at: Instant,
    pin: [u8; 32],
    id: [u8; 32],
    query: Vec<u8>,
    reply: Vec<u8>,
}

#[derive(Default)]
pub(crate) struct PendingReads(Mutex<VecDeque<PendingRead>>);

impl PendingReads {
    fn remember(&self, entry: PendingRead) {
        let mut q = self.0.lock().unwrap_or_else(|p| p.into_inner());
        if q.len() >= 16 { q.pop_front(); }
        q.push_back(entry);
    }

    fn take(&self, pin: &[u8; 32], id: &[u8; 32]) -> Option<PendingRead> {
        let mut q = self.0.lock().ok()?;
        q.retain(|p| p.at.elapsed() < Duration::from_secs(120));
        let pos = q.iter().position(|p| &p.pin == pin && &p.id == id)?;
        q.remove(pos)
    }
}

// This is a separate opt-in profile. Bound CPU and working memory even on
// the committee listener, which has no access to the wallet's relay pass.
static PACKED_SLOT: tokio::sync::Semaphore = tokio::sync::Semaphore::const_new(1);

impl Server {
    pub(super) async fn sync_request(&self, method: &Method, path: &str, query: Option<&str>, body: Vec<u8>) -> Reply {
        let post = method == Method::POST;
        let Some(request) = parse_path(path, post).filter(|_| query.is_none() && (post || (method == Method::GET && body.is_empty()))) else {
            return refuse(StatusCode::NOT_FOUND, "unknown sync request");
        };
        let bad = |e: String| refuse(StatusCode::BAD_REQUEST, &e);
        let vault = self.vault;
        let request = match request {
            Request::Attest if body.len() == 16 && body.starts_with(b"SSQPIRS2") => Request::Geometry,
            r => r,
        };
        let compact = matches!(request, Request::Packed(_, _) | Request::Probe(_) | Request::Attest | Request::Geometry);
        if matches!(request, Request::Attest | Request::Geometry) && !matches!(self.role, RoleKind::Committee) {
            return refuse(StatusCode::NOT_FOUND, "not a read witness");
        }
        if matches!(request, Request::BucketsRoot | Request::BucketsTable(_) | Request::BucketsRead(_)) {
            let raw = match self.asks(RpcRequest::GetPoolBuckets { from: 0, to: u64::MAX }).await {
                Ok(v) => v,
                Err(e) => return bad(e),
            };
            let b = match aside(move || bucket_archive(vault, raw)).await {
                Ok(Ok(x)) => x,
                Ok(Err(e)) => return bad(e),
                Err(r) => return r,
            };
            return match request {
                Request::BucketsRoot => answer(RpcResponse::Ok(json!({
                    "first_epoch": b.first_epoch.to_string(),
                    "epoch": b.epoch.to_string(),
                    "seq": b.seq.to_string(),
                    "pin": hex::encode(b.pin),
                    "row_width": BUCKET_ROW_BYTES,
                    "row_count": b.rows.len(),
                    "offsets": b.offsets,
                    "notes_hex": b.notes_hex,
                    "account": b.account,
                }))),
                Request::BucketsTable(e) if e == b.epoch => octets(b.rows.into_iter().flatten().collect()),
                Request::BucketsRead(e) if e == b.epoch => aside(move || {
                    NoteServer::new(&b.pin, &b.rows)
                        .and_then(|server| server.answer(&body))
                        .map_err(|_| "invalid encrypted bucket query".to_string())
                })
                .await
                .map_or_else(|r| r, |r| r.map_or_else(bad, octets)),
                _ => refuse(StatusCode::CONFLICT, "no such bucket snapshot"),
            };
        }
        let paths = matches!(request, Request::Packed(_, _) | Request::Attest);
        let permit = if paths {
            let Ok(p) = PACKED_SLOT.try_acquire() else {
                return refuse(StatusCode::SERVICE_UNAVAILABLE, "packed reader busy");
            };
            Some(p)
        } else { None };
        if matches!(request, Request::Probe(_)) && body.len() != 64 {
            return bad("invalid challenge".into());
        }
        let raw = match self.asks(RpcRequest::GetNoteHistory { had: [0; 3] }).await { Ok(v) => v, Err(e) => return bad(e) };
        let (epoch, seq, root, entries, tags) = match aside(move || archive(vault, raw, paths)).await {
            Ok(Ok(x)) => x, Ok(Err(e)) => return bad(e), Err(r) => return r,
        };
        let descriptor = NoteSketch::descriptor(&vault,epoch,seq,&root,entries.len(),sync::PATH_WIDTH);
        if matches!(request, Request::Geometry) {
            let minute = u64::from_le_bytes(*body.last_chunk::<8>().expect("geometry length"));
            return self.solana.sign_projection(&descriptor,minute).map_or_else(bad,octets);
        }
        if compact {
            let Ok(sketch) = NoteSketch::new(&root, entries.len(), sync::PATH_WIDTH) else {
                return bad("invalid archive geometry".into());
            };
            if let Request::Probe(e) = request {
                if e != epoch || body.len() != 64 { return bad("invalid challenge".into()); }
                let (id, coins) = body.split_first_chunk::<32>().unwrap();
                let coins = coins.first_chunk::<32>().unwrap();
                let Some(saved) = self.solana.pending_reads.take(&root, id) else {
                    return bad("stale or unknown encrypted query".into());
                };
                let Ok(statement) = sketch.project(id, coins, &saved.reply) else {
                    return bad("invalid saved answer".into());
                };
                let mut forward = saved.query;
                forward.extend(coins);
                return match self.solana.projection_witnesses(&statement, forward).await {
                    Ok(hex) => octets(hex::decode(hex).expect("locally encoded certificate")),
                    Err(e) => bad(e),
                };
            }
            if matches!(request, Request::Attest) && body.len() == sketch.query_len() + 40 {
                let signed = aside(move || {
                    let _permit = permit;
                    let (query, tail) = body.split_at(sketch.query_len());
                    let minute = u64::from_le_bytes(*tail.last_chunk::<8>()?);
                    if minute.abs_diff(crate::l1_snapshot::now()/60) > 1 { return None; }
                    let rows = entries.into_iter().map(|e| e.row).collect::<Vec<_>>();
                    let statement = CompactTable::new(&root, &rows).ok()?.attest(query, tail.first_chunk::<32>()?).ok()?;
                    Some((statement, minute))
                }).await;
                return match signed {
                    Ok(Some((statement, minute))) => self.solana.sign_projection(&statement, minute).map_or_else(bad, octets),
                    Ok(None) => bad("invalid projection request".into()),
                    Err(r) => r,
                };
            }
            if !matches!(request, Request::Packed(e, wide) if e == epoch && wide == sketch.wide()) || body.len() != sketch.query_len() {
                return bad("invalid packed read".into());
            }
            let desk = self.solana.clone();
            return aside(move || {
                let _permit = permit;
                let rows = entries.into_iter().map(|e| e.row).collect::<Vec<_>>();
                let (id, reply) = CompactTable::new(&root, &rows).and_then(|t| t.answer(&body))
                    .map_err(|_| "invalid packed query".to_string())?;
                desk.pending_reads.remember(PendingRead { at: Instant::now(), pin: root, id, query: body, reply: reply.clone() });
                Ok(reply)
            }).await.map_or_else(|r| r, |r: Result<Vec<u8>, String>| r.map_or_else(bad, octets));
        }
        match request {
            Request::Sign if self.role == RoleKind::Committee => self.solana.sign_notes(&root).map_or_else(bad, octets),
            Request::Root => match self.solana.note_witnesses(&root).await {
                Ok(w) => {
                    let mut result = json!({"epoch": epoch.to_string(), "seq": seq.to_string(), "pin": hex::encode(root), "certificate": w});
                    if let Ok(cert) = self.solana.projection_witnesses(&descriptor, b"SSQPIRS2".to_vec()).await {
                        result["packed_certificate"] = json!(cert);
                        result["row_count"] = json!(entries.len());
                        result["path_width"] = json!(sync::PATH_WIDTH);
                        // Only the shared account opening and its preimage
                        // cross the wire. Do not send the bucket list or
                        // the per-epoch offsets to a position reader.
                        if let Ok(b) = self.asks(RpcRequest::GetPoolBuckets { from: epoch, to: epoch }).await {
                            result["packed_opening"] = json!({
                                "account_hex": b["account"]["account_hex"],
                                "opening_hex": b["account"]["opening_hex"],
                                "notes_hex": b["notes_hex"],
                            });
                        }
                    }
                    answer(RpcResponse::Ok(result))
                }
                Err(e) => bad(e),
            },
            Request::Tags(e) if e == epoch => aside(move || {
                encode_tag_stream(&TagStream { vault, epoch, seq, pin: root, entries: tags })
            }).await.map_or_else(|r| r, octets),
            Request::Filter(i, e) if e == epoch => aside(move || filter(i, epoch, root, &entries)).await
                .map_or_else(|r| r, |r| r.map_or_else(bad, octets)),
            Request::Read(e) if e == epoch => aside(move || {
                let rows = entries.into_iter().map(|x| x.row).collect::<Vec<_>>();
                NoteServer::new(&root, &rows).and_then(|server| server.answer(&body))
                    .map_err(|_| "invalid encrypted query".to_string())
            }).await.map_or_else(|r| r, |r| r.map_or_else(bad, octets)),
            _ => refuse(StatusCode::CONFLICT, "no such snapshot"),
        }
    }
}
