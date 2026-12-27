// SPDX-License-Identifier: AGPL-3.0-or-later
//! A member signs its own complete archive at the certified tip. Servers
//! never sign roots supplied over the wire. The filter process is provisioned
//! with one capability out of band, with no view key or directory pin.
use super::*;
use dsig_realcrypto::pq_multikey_fmd::{MAX_SERVERS, ServerDetectionKey};
use oblivious_naming::remote::notes::NoteServer;
use panzk_zkvm::solana_squared::shielded_note::sync;
use zeroize::Zeroizing;

pub(crate) const WITNESS: &str = "/sync/witness";
enum Request { Filter(usize, u64), Read(u64), Root, Sign }

fn parse_path(path: &str, post: bool) -> Option<Request> {
    let raw = path.strip_prefix("/sync/")?;
    let num = |s: &str| s.parse::<u64>().ok().filter(|n| n.to_string() == s);
    match (post, raw.split('/').collect::<Vec<_>>().as_slice()) {
        (false, ["fmd", m, e]) => {
            let i = usize::try_from(num(m)?).ok()?;
            if i >= MAX_SERVERS { return None; }
            Some(Request::Filter(i, num(e)?))
        }
        (false, ["root"]) => Some(Request::Root),
        (true, ["vpir", e]) => Some(Request::Read(num(e)?)),
        (false, ["witness"]) => Some(Request::Sign),
        _ => None,
    }
}

pub(crate) fn public(path: &str, post: bool) -> bool {
    path != WITNESS && parse_path(path, post).is_some()
}

fn archive(vault: [u8; 32], v: Value) -> Result<(u64, u64, [u8; 32], Vec<sync::Entry>), String> {
    if v["whole"] != true { return Err("incomplete payment archive".into()); }
    let t: crate::note_history::Told = serde_json::from_value(v).map_err(|e| e.to_string())?;
    let hash = |s: &String| crate::config::decode_hex_exact::<32>("note archive", s);
    let leaves = t.leaves.iter().map(hash).collect::<Result<Vec<_>,_>>()?;
    let spent = t.spent.iter().map(|(s, _)| hash(s)).collect::<Result<Vec<_>,_>>()?;
    let mut entries = Vec::with_capacity(t.records.len());
    for r in t.records {
        let cm = hash(&r.commitment_hex)?;
        if leaves.get(r.leaf_index as usize) != Some(&cm) || !r.sized() { return Err("misplaced payment".into()); }
        let bytes = hex::decode(r.ciphertext_hex).map_err(|e| e.to_string())?;
        let sealed = r.sealed_hex.map(hex::decode).transpose().map_err(|e| e.to_string())?;
        entries.push(sync::Entry::new(&cm, r.leaf_index, &bytes,
            &crate::config::decode_hex_exact("note body", &r.body_hex)?, sealed.as_deref()).ok_or("invalid payment")?);
    }
    Ok((t.epoch, t.seq, sync::snapshot(&vault, t.epoch, t.seq, &leaves, &spent, &entries), entries))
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

impl Server {
    pub(super) async fn sync_request(&self, method: &Method, path: &str, query: Option<&str>, body: Vec<u8>) -> Reply {
        let post = method == Method::POST;
        let Some(request) = parse_path(path, post).filter(|_| query.is_none() && (post || (method == Method::GET && body.is_empty()))) else {
            return refuse(StatusCode::NOT_FOUND, "unknown sync request");
        };
        let bad = |e: String| refuse(StatusCode::BAD_REQUEST, &e);
        let raw = match self.asks(RpcRequest::GetNoteHistory { had: [0; 3] }).await { Ok(v) => v, Err(e) => return bad(e) };
        let vault = self.vault;
        let (epoch, seq, root, entries) = match aside(move || archive(vault, raw)).await {
            Ok(Ok(x)) => x, Ok(Err(e)) => return bad(e), Err(r) => return r,
        };
        match request {
            Request::Sign if self.role == RoleKind::Committee => self.solana.sign_notes(&root).map_or_else(bad, octets),
            Request::Root => match self.solana.note_witnesses(&root).await {
                Ok(w) => answer(RpcResponse::Ok(json!({"epoch": epoch.to_string(), "seq": seq.to_string(), "pin": hex::encode(root), "certificate": w}))),
                Err(e) => bad(e),
            },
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
