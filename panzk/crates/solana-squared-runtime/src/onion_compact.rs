// SPDX-License-Identifier: AGPL-3.0-or-later
//! One circuit per RPC. The configured next address is local to a relay.
//! The gateway has the three public keys and three independently funded
//! one-use allowances. Each relay checks only its own pass and payment.
use super::*;
use dregg_onion::{
    conveyor::CellClass,
    hornet::{AffineBackwardPacket, AffineSurbMode, ClientCircuit, CompactForwardPacket,
        RelayNode, RelayOnionPublicKey, TickDedupSet, HOPS},
    relay_pay::{CircuitHopPayer, HopPayOpen, HopPayer, RelayBandwidthGate, RelayPayTerms},
    stamps::{EpochPass, PqMintPublicKey, RelayStampVerifier, StampTier, TierMintKeys},
    wallet,
};
use std::{fs, io::{Read, Write}, net::TcpStream as Socket, path::PathBuf, sync::mpsc};
use zeroize::Zeroizing;
pub(super) const MAGIC: &[u8; 8] = b"SSQHOR03";
const MODE: AffineSurbMode = AffineSurbMode::DualMac;
const MAX_FRAME: usize = 24 << 20;
const CLASS: CellClass = CellClass::Stamped512KiB;

type ResultOf<T> = Result<T, String>;
fn reason(e: impl std::fmt::Display) -> String { e.to_string() }
fn config<T: serde::de::DeserializeOwned>(path: &Path) -> ResultOf<T> {
    let text = Zeroizing::new(fs::read_to_string(path).map_err(reason)?);
    toml::from_str(&text).map_err(|_| "bad compact route or allowance file".into())
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Route {
    middle_key_hex: String,
    cohort: u32,
    credentials: PathBuf,
    /// Optional independent local gateways for discovery, surfaced only to the local wallet.
    #[serde(default)]
    pub(super) sync_mirrors: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Station {
    hop: u32,
    epoch: u64,
    mint: String,
    allowances: PathBuf,
}



fn timeout(s: &Socket) -> ResultOf<()> {
    s.set_read_timeout(Some(ANSWER_TIMEOUT + READ_TIMEOUT)).map_err(reason)?;
    s.set_write_timeout(Some(READ_TIMEOUT)).map_err(reason)
}

fn send(s: &mut Socket, b: &[u8]) -> ResultOf<()> {
    if b.len() > MAX_FRAME { return Err("oversized circuit frame".into()); }
    s.write_all(&(b.len() as u32).to_le_bytes()).and_then(|_| s.write_all(b)).map_err(reason)
}

fn recv(s: &mut Socket, max: usize) -> ResultOf<Vec<u8>> {
    let mut len = [0; 4];
    s.read_exact(&mut len).map_err(reason)?;
    let n = u32::from_le_bytes(len) as usize;
    if n > max { return Err("oversized circuit frame".into()); }
    let mut out = vec![0; n];
    s.read_exact(&mut out).map_err(reason)?;
    Ok(out)
}

fn take_cell(s: &mut Socket) -> ResultOf<AffineBackwardPacket> {
    let mut b = [0; wallet::WIRE];
    s.read_exact(&mut b).map_err(reason)?;
    AffineBackwardPacket::from_wire(MODE, &b).map_err(reason)
}

fn terms() -> RelayPayTerms { RelayPayTerms::new(CLASS, 1, 1).expect("one tick") }

/// Claim one pre-funded circuit by exclusive creation before revealing
/// anything. A failed circuit never releases its three credentials again.
fn reserve(dir: &Path) -> ResultOf<PathBuf> {
    for item in fs::read_dir(dir).map_err(reason)? {
        let p = item.map_err(reason)?.path();
        if p.is_dir() && fs::File::create_new(p.join("used")).is_ok() { return Ok(p); }
    }
    Err("no unused three-hop credentials".into())
}

fn allowance(secret: &[u8], session: [u8; 32]) -> ResultOf<HopPayer> {
    let [tab, id, chain, seed]: &[[u8; 32]; 4] = secret.as_chunks::<32>().0.try_into().map_err(|_| "invalid allowance")?;
    if secret.len() != 128 { return Err("invalid allowance".into()); }
    HopPayer::new(session, terms(), *tab, *id, *chain, 1, *seed).map_err(reason)
}

impl OnionClient {
    /// Pin the middle key and the directory of independently issued passes
    /// in addition to the two endpoint keys and worker in the route.
    pub fn with_compact_route(route: OnionRoute, file: &Path) -> ResultOf<Self> {
        let mut client = Self::new(route)?;
        client.compact = Some(config(file)?);
        Ok(client)
    }
}

// Only public RPC types and archive geometry affect ticket counts.
pub(super) fn geometry(req: &OnionRequest, ordinary: usize) -> (usize, u32) {
    let wide = req.target.starts_with("/sync/vpir/v2-wide/");
    let packed = wide || req.target.starts_with("/sync/vpir/v2/");
    let probe = req.target.starts_with("/sync/probe/");
    let count = if wide { 4096 }
        else if req.target.starts_with("/sync/vpir/") || req.target.starts_with("/sync/buckets/vpir/") { 256 }
        else if req.target.starts_with("/sync/buckets/table/") || req.target.starts_with("/sync/tags/") { 4096 }
        else if req.target.starts_with("/sync/") || req.post { 64 } else { 4096 };
    let least = if packed { 256 << 10 } else if probe || req.target == "/sync/v2/root" { 1024 } else { ordinary };
    (least, count)
}

impl Route {
    pub(super) fn load() -> ResultOf<Option<Self>> {
        std::env::var_os("SSQ_COMPACT_ROUTE").map(|p| config(Path::new(&p))).transpose()
    }

    pub(super) fn call(&self, client: &OnionClient, req: &OnionRequest) -> ResultOf<(u16, Vec<u8>)> {
        let (status, body) = self.page(client, req, 0)?;
        if status != 0 { return Ok((status, body)); }
        // A read can span several independently paid circuits. Never repeat a
        // submission. Each page commits to the same complete encrypted archive.
        if req.post { return Err("cannot repeat a submission".into()); }
        let (hash, size, first) = parse_page(&body)?;
        let mut result = first.to_vec();
        while result.len() < size {
            let (status, page) = self.page(client, req, result.len())?;
            let (pin, total, part) = parse_page(&page)?;
            if status != 0 || pin != hash || size != total { return Err("the archive changed during the read".into()); }
            result.extend(part);
        }
        if result.len() != size || blake3::hash(&result).as_bytes() != hash { return Err("incomplete archive".into()); }
        Ok((200, result))
    }

    fn page(&self, client: &OnionClient, req: &OnionRequest, offset: usize) -> ResultOf<(u16, Vec<u8>)> {
        let middle = public_key("middle_key_hex", &self.middle_key_hex)?;
        let keys = [&client.ingress, &middle, &client.egress].map(|pk| RelayOnionPublicKey {
            mlkem768_ek: pk.mlkem768_ek, decaf448_pk: pk.decaf448_pk.clone(),
        });
        let mut used = std::collections::HashSet::from([client.node.ek_hash()]);
        let mut points = vec![&client.node.decaf448_pk];
        for key in &keys {
            if !used.insert(key.ek_hash()) || points.contains(&&key.decaf448_pk) {
                return Err("each participant needs an independent hybrid key".into());
            }
            points.push(&key.decaf448_pk);
        }
        let dir = reserve(&self.credentials)?;
        let pass = |i| EpochPass::from_bytes(&fs::read(dir.join(format!("{i}.pass"))).map_err(reason)?).map_err(reason);
        let passes = [pass(1)?, pass(2)?, pass(3)?];
        let (least, count) = geometry(req, client.request_min);
        let pending = ClientCircuit::build_pq_setup([1,2,3], &keys, 4, self.cohort, 0, count, Some(&passes)).map_err(reason)?;
        let sessions = pending.pay_sessions();
        let payer = |i: usize| allowance(&Zeroizing::new(fs::read(dir.join(format!("{}.pay", i+1))).map_err(reason)?), sessions[i]);
        let mut pay = CircuitHopPayer::new([payer(0)?, payer(1)?, payer(2)?]).map_err(reason)?;
        let ticks = pay.on_cell_sent(CLASS).map_err(reason)?.map(|x| x.expect("one per circuit"));
        let mut s = Socket::connect(&client.route.ingress_addr).map_err(reason)?;
        timeout(&s)?;
        send(&mut s, &pending.paid_cell(&ticks).map_err(reason)?)?;
        let circuit = pending.finalize_nested_with_worker_key(&recv(&mut s, 4096)?, crate::cli::fresh_secret()?).map_err(reason)?;
        let mut body = req.encode(now(), least)?;
        body.extend((offset as u32).to_le_bytes());
        let (packet, waiting) = wallet::request(&circuit, &client.node, &body).map_err(reason)?;
        send(&mut s, &packet.to_wire())?;
        let packets = (0..count).map(|_| take_cell(&mut s)).collect::<Result<Vec<_>,_>>()?;
        let plain = waiting.finish(&circuit, &packets).map_err(reason)?;
        let mut fields = Fields(&plain);
        let status = u16::from_le_bytes(fields.array().ok_or("missing reply status")?);
        let body = fields.body().ok_or("missing reply body")?;
        if !fields.0.is_empty() { return Err("trailing response data".into()); }
        Ok((status, body.to_vec()))
    }
}

type Mix = mpsc::SyncSender<(Socket, Vec<u8>, mpsc::Sender<ResultOf<Socket>>)>;

fn mixer() -> Mix {
    let (tx, rx) = mpsc::sync_channel::<(Socket, Vec<u8>, mpsc::Sender<ResultOf<Socket>>)>(128);
    std::thread::spawn(move || {
        while let Ok(item) = rx.recv() {
            let mut cohort = vec![item];
            let close = std::time::Instant::now() + Duration::from_millis(40);
            while cohort.len() < 128 {
                match rx.recv_timeout(close.saturating_duration_since(std::time::Instant::now())) {
                    Ok(x) => cohort.push(x), Err(_) => break,
                }
            }
            // Keep public cohort IDs and size classes separate. Every
            // compact packet carries the authenticated cohort in bytes 8..12.
            cohort.sort_by_key(|(_, packet, _)| (packet[8..12].to_vec(), packet.len()));
            for group in cohort.chunk_by_mut(|(_, a, _), (_, b, _)| a.len() == b.len() && a[8..12] == b[8..12]) {
                wallet::shuffle(group);
            }
            for (mut socket, packet, ret) in cohort {
                let _ = ret.send(send(&mut socket, &packet).map(|_| socket));
            }
        }
    });
    tx
}

struct Relay {
    station: Station,
    key: WorkerKeypair,
    verifier: Mutex<RelayStampVerifier>,
    next: String,
    mix: Option<Mix>,
}

impl Relay {
    fn serve(&self, mut from: Socket) -> ResultOf<()> {
        timeout(&from)?;
        let hop = self.station.hop;
        let relay = RelayNode::with_epoch_key(hop, &self.key);
        let setup = recv(&mut from, MAX_FRAME)?;
        let turn = relay.paid_hop((hop - 1) as u8, &setup, &mut *self.verifier.lock().map_err(|_| "stamp verifier")?).map_err(reason)?;
        let meta = turn.meta;
        if meta.t_start != 0 || meta.t_end > 4096 || meta.prev_hop_id != hop-1 || meta.next_hop_id != hop+1 {
            return Err("wrong route".into());
        }
        let tab = hex::encode(&turn.tick[40..72]);
        let raw = fs::read(self.station.allowances.join(format!("{tab}.open"))).map_err(reason)?;
        let [tab_id, allowance_id, chain_id, pay_root]: &[[u8;32];4] = raw.as_chunks::<32>().0.try_into().map_err(|_| "bad tab")?;
        if raw.len() != 128 { return Err("bad tab".into()); }
        let open = HopPayOpen { tab_id: *tab_id, allowance_id: *allowance_id, chain_id: *chain_id, pay_root: *pay_root, max_ticks: 1 };
        let mut gate = RelayBandwidthGate::new(terms(), open.verifier(1,1).map_err(reason)?);
        gate.apply_tick(&turn.tick[32..]).map_err(reason)?;
        gate.admit_cell(CLASS).map_err(reason)?;
        let mut spent = fs::File::create_new(self.station.allowances.join(format!("{tab}.voucher"))).map_err(reason)?;
        spent.write_all(&gate.settlement_wire().ok_or("unpaid")?).and_then(|_| spent.sync_all()).map_err(reason)?;
        let mut next = Socket::connect(&self.next).map_err(reason)?;
        timeout(&next)?;
        let response = if hop < HOPS as u32 {
            send(&mut next, &turn.next_cell)?;
            recv(&mut next, 4096)?
        } else { Vec::new() };
        send(&mut from, &turn.seal_reply(&response).map_err(reason)?)?;
        let mut wire = recv(&mut from, MAX_FRAME)?;
        let mut seen = TickDedupSet::with_capacity(4);
        if relay.process_compact_forward_wire(&mut wire, &mut seen).map_err(reason)? != hop+1 { return Err("unexpected next hop".into()); }
        if let Some(mix) = &self.mix {
            let (tx, rx) = mpsc::channel();
            mix.try_send((next, wire, tx)).map_err(|_| "middle cohort full")?;
            next = rx.recv_timeout(READ_TIMEOUT).map_err(reason)??;
        } else if hop == 3 {
            let pkt = CompactForwardPacket::from_wire(&wire).map_err(reason)?;
            next.write_all(MAGIC).and_then(|_| next.write_all(&pkt.cohort_id.to_le_bytes())).map_err(reason)?;
            send(&mut next, &pkt.payload)?;
        } else { send(&mut next, &wire)?; }
        for i in 0..meta.t_end {
            let mut packet = take_cell(&mut next)?;
            if packet.tick_id != u64::from(i) { return Err("out of order reply".into()); }
            seen.reset_tick();
            if relay.process_affine_backward_in_place_dedup(&mut packet, &mut seen).map_err(reason)? != hop-1 {
                return Err("unexpected return hop".into());
            }
            from.write_all(&packet.to_wire()).map_err(reason)?;
        }
        Ok(())
    }
}

pub(crate) fn run(path: &Path, key: WorkerKeypair, listener: std::net::TcpListener, next: &[String]) -> ResultOf<()> {
    let station: Station = config(path)?;
    if !(1..=3).contains(&station.hop) || next.len() != 1 { return Err("one next address and a hop from 1 to 3 required".into()); }
    let mint = PqMintPublicKey::from_bytes(hex::decode(&station.mint).map_err(reason)?.try_into().map_err(|_| "bad mint")?).map_err(reason)?;
    let keys = TierMintKeys::single(StampTier::ConveyorEpochPass, mint);
    let verifier = Mutex::new(RelayStampVerifier::new(station.hop, station.epoch, keys, 128, 1 << 20));
    let mix = (station.hop == 2).then(mixer);
    let relay = Arc::new(Relay { station, key, verifier, next: next[0].clone(), mix });
    let slots = Arc::new(Semaphore::new(128));
    for socket in listener.incoming() {
        let socket = socket.map_err(reason)?;
        let Ok(slot) = slots.clone().try_acquire_owned() else { continue };
        let relay = relay.clone();
        std::thread::spawn(move || { let _permit = slot; let _ = relay.serve(socket); });
    }
    Ok(())
}

fn parse_page(bytes: &[u8]) -> ResultOf<(&[u8;32], usize, &[u8])> {
    let (hash, rest) = bytes.split_first_chunk::<32>().ok_or("missing archive digest")?;
    let (size, data) = rest.split_first_chunk::<4>().ok_or("missing archive length")?;
    let n = u32::from_le_bytes(*size) as usize;
    if data.is_empty() || n > MAX_ANSWER || data.len() > n { return Err("invalid archive page".into()); }
    Ok((hash, n, data))
}

fn response(status: u16, body: &[u8], capacity: usize, post: bool, offset: usize) -> Option<Vec<u8>> {
    let frame = |code: u16, b: &[u8]| [&code.to_le_bytes()[..], &(b.len() as u32).to_le_bytes(), b].concat();
    if offset == 0 && body.len() + 6 <= capacity { return Some(frame(status, body)); }
    if post || status != 200 || body.len() > MAX_ANSWER || offset >= body.len() {
        return Some(frame(502, b"response exceeds ticket capacity"));
    }
    let n = capacity.checked_sub(42)?;
    if n == 0 || offset % n != 0 { return None; }
    let part = &body[offset..body.len().min(offset+n)];
    Some(frame(0, &[&blake3::hash(body).as_bytes()[..], &(body.len() as u32).to_le_bytes(), part].concat()))
}

impl Listener {
    pub(super) async fn compact(&self, mut conn: TcpStream) -> Option<()> {
        let read = async {
            let cohort = conn.read_u32_le().await.ok()?;
            let n = conn.read_u32_le().await.ok()? as usize;
            if n > MAX_FRAME { return None; }
            let mut sealed = vec![0; n];
            conn.read_exact(&mut sealed).await.ok()?;
            let id = *blake3::hash(&sealed).as_bytes();
            let (plain, tickets) = wallet::open(&self.key, 0, cohort, &sealed).ok()?;
            let (request, offset) = plain.split_last_chunk::<4>()?;
            let (stamp, req) = OnionRequest::decode(request, self.epoch.as_deref())?;
            let offset = u32::from_le_bytes(*offset) as usize;
            if req.post && offset != 0 { return None; }
            Some((id, stamp, req, tickets, offset))
        };
        let (id, stamp, req, tickets, offset) = tokio::time::timeout(READ_TIMEOUT, read).await.ok()??;
        self.seen.lock().ok()?.admit(id, stamp, now()).ok()?;
        let post = req.post;
        let reply = self.server.answer_onion(conn.peer_addr().ok()?.ip(), req).await;
        let status = reply.status().as_u16();
        let body = reply.into_body().collect().await.ok()?.to_bytes();
        let bytes = response(status, &body, tickets.capacity(), post, offset)?;
        let cells = tokio::task::spawn_blocking(move || tickets.reply(&bytes)).await.ok()?.ok()?;
        tokio::time::timeout(READ_TIMEOUT, async {
            for cell in cells { conn.write_all(&cell.to_wire()).await.ok()?; }
            Some(())
        }).await.ok()?
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dregg_onion::stamps::{PqStampMint, StampMsg};
    use dreggference_wire::pool5::{pool5_pk_prf, SparsePool5Tree, POOL5_QUAD_DEPTH};
    use dsig_binfield::BinZkProfile;
    use dsig_realcrypto::mlkem_diversified::{Wallet, CT_BYTES};
    use oblivious_naming::remote::notes::{NoteServer, NoteRead, READS};
    use panzk_zkvm::solana_squared::shielded_note::{self as notes, sync};
    use panzk_zkvm::solana_squared::shielded_amm::Spend;
    use std::net::TcpListener as Bind;

    #[test]
    fn packed_sync_wire_budget() {
        use oblivious_naming::remote::{KEY_BYTES, notes::NoteSketch};
        let worker = WorkerKeypair::from_seed(&[19;32]);
        let sketch = NoteSketch::new(&[1;32], 1000, sync::PATH_WIDTH).unwrap();
        let packet = |path: &str, n: usize, reply: usize| {
            let req = OnionRequest { post: true, target: path.into(), body: vec![0;n] };
            let (least, count) = geometry(&req, LEAST_REQUEST);
            let mut frame = req.encode(1, least).unwrap();
            frame.extend(0u32.to_le_bytes());
            let relays = [RelayNode::new(1),RelayNode::new(2),RelayNode::new(3)];
            let circuit = ClientCircuit::setup(&relays, 4, 7, 0, count).unwrap();
            let wire = wallet::request(&circuit, &worker.public, &frame).unwrap().0.to_wire();
            assert!(reply + 6 <= count as usize * wallet::CAPACITY);
            eprintln!("{path} payload={n} padded={} forward={} return_cells={count} reverse={}",
                frame.len()-4, wire.len(), count as usize * wallet::WIRE);
            wire.len()
        };
        let old = packet("/sync/vpir/1", KEY_BYTES + 116000, READS * (sync::WIDTH*8).div_ceil(7)*58/8);
        let query = packet("/sync/vpir/v2/1", sketch.query_len(), sketch.reply_len());
        let probe = packet("/sync/probe/1", 64, 4096);
        let wide = NoteSketch::new(&[1;32], 1025, sync::PATH_WIDTH).unwrap();
        let req = OnionRequest { post: true, target: wide.read_path(1), body: vec![] };
        assert_eq!(geometry(&req, LEAST_REQUEST), (256 << 10, 4096));
        assert!(wide.reply_len()+6 <= 4096*wallet::CAPACITY);
        assert_eq!((old,query,probe), (4266268,334108,19996));
        assert!((query + probe)*12 < old);
    }

    #[test]
    fn pages_cover_an_archive_but_never_repeat_a_spend() {
        let body = vec![42; 20000];
        let mut result = vec![];
        while result.len() < body.len() {
            let page = response(200, &body, 1980, false, result.len()).unwrap();
            let (pin, len, piece) = parse_page(&page[6..]).unwrap();
            assert_eq!(len, body.len());
            assert_eq!(pin, blake3::hash(&body).as_bytes());
            result.extend_from_slice(piece);
        }
        assert_eq!(result, body);
        assert_eq!(&response(200, &body, 1980, true, 0).unwrap()[..2], &502u16.to_le_bytes());
    }

    #[test]
    fn fresh_phone_recovers_and_sends_a_proved_renewal() {
        let (vault, epoch, sk, view) = ([8;32], 11, [10;32], [9;32]);
        let seed = || sync::schedule(&sk, &vault, epoch, &[3;4]).unwrap();
        let address = || Wallet::from_seed(&view, &pool5_pk_prf(&sk));
        let to = address().address(&address().index(&[5;8]));
        let destination = sync::address(&to, &vault, epoch, &seed().public_key());
        let (paid, r, wire) = sync::payment(&destination, 0, 50000, &[1;32]).unwrap();
        let other = sync::schedule(&[0x66;32], &vault, epoch, &[3;4]).unwrap();
        let unrelated = sync::address(&to, &vault, epoch, &other.public_key());
        let (_, alien, foreign) = sync::payment(&unrelated, 0, 100, &[2;32]).unwrap();
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        let mut entries = Vec::new();
        let mut leaves = Vec::new();
        for i in 0..1000u64 {
            let (cm, ct, body) = if i == 317 { (r.cm, &wire, r.body) } else {
                let mut cm = alien.cm;
                cm[..8].copy_from_slice(&i.to_le_bytes());
                (cm, &foreign, alien.body)
            };
            tree.insert(cm).unwrap();
            leaves.push(cm);
            entries.push(sync::Entry::new(&cm, i, ct, &body, None).unwrap());
        }
        let root = sync::snapshot(&vault, epoch, 20, &leaves, &[], &entries);
        let device = seed();
        let mut mirrors: Vec<_> = device.detection_keys().iter()
            .map(|k| sync::pack(k, &sync::filter(k, root, &entries))).collect();
        assert!(mirrors.iter().all(|b| b.len() == 169));
        let find = |m: &[Vec<u8>]| sync::candidates(&device, root, &vault, epoch, &entries,
            &m.iter().map(Vec::as_slice).collect::<Vec<_>>());
        let picks = find(&mirrors).unwrap();
        assert_eq!(picks, [317]);
        mirrors[1][41 + 317 / 8] ^= 1 << (317 % 8);
        assert!(find(&mirrors).is_none());
        let rows: Vec<_> = entries.into_iter().map(|e| e.row).collect();
        let mut wrong = rows.clone();
        wrong[23][40] ^= 1;
        let bad = NoteServer::new(&root, &wrong).unwrap();
        let select = std::array::from_fn::<_, READS, _>(|i| picks.get(i).copied().unwrap_or(0));
        let (q, pending) = NoteRead::ask(&root, &rows, &select, &[3;32]).unwrap();
        assert!(matches!(pending.finish(&bad.answer(&q).unwrap()), Err(oblivious_naming::NamingError::PirSketchRejected(_))));
        let (q, pending) = NoteRead::ask(&root, &rows, &select, &[4;32]).unwrap();
        let reply = NoteServer::new(&root, &rows).unwrap().answer(&q).unwrap();
        println!("1000 rows of {} bytes: query {}, answer {}", sync::WIDTH, q.len(), reply.len());
        let recovered = pending.finish(&reply).unwrap();
        let mut b = Fields(&recovered[0]);
        let cm = b.array().unwrap();
        let at = u64::from_le_bytes(b.array().unwrap());
        let note = notes::NoteRecord { cm, kem: Box::new(b.array::<CT_BYTES>().unwrap()), body: b.array().unwrap() };
        let owned = note.open(&address(), &sk).unwrap();
        assert_eq!(owned.note, paid);
        let scope = [27;32];
        let binding = notes::renew_binding(&scope);
        let (kept, rec) = notes::pay_to(&to, 0, 40000, &[8;32]).unwrap();
        let outputs = notes::renew_notes(&owned, 40000, (kept.owner_root, kept.salt), (paid.owner_root, [9;24])).unwrap();
        let renewal = notes::Spending::new(scope, binding, &owned, at as u32, &tree, outputs, 0).unwrap();
        let profile = BinZkProfile::Standard128;
        let spend = renewal.prove(profile, [42;32]).unwrap();
        let body = serde_json::json!({"spend":hex::encode(spend.to_bytes()), "kept":{
            "commitment":hex::encode(rec.cm), "body":hex::encode(rec.body), "ciphertext":hex::encode(&*rec.kem), "leafIndex":"0", "sealed":null}});
        let req = OnionRequest { target: "/renew".into(), post: true, body: serde_json::to_vec(&body).unwrap() };
        let worker = WorkerKeypair::from_seed(&[29;32]);
        let door = Bind::bind("127.0.0.1:0").unwrap();
        let node_addr = door.local_addr().unwrap().to_string();
        let node_key_hex = public_hex(&worker.public);
        let expected = tree.root();
        let receiver = std::thread::spawn(move || {
            let (mut conn, _) = door.accept().unwrap();
            let mut head = [0;12];
            conn.read_exact(&mut head).unwrap();
            assert_eq!(&head[..8], MAGIC);
            let (plain, tickets) = wallet::open(&worker, 0, 7, &recv(&mut conn, MAX_FRAME).unwrap()).unwrap();
            let (request, offset) = plain.split_last_chunk::<4>().unwrap();
            assert_eq!(*offset, [0;4]);
            let (_, req) = OnionRequest::decode(request, None).unwrap();
            assert_eq!(req.target, "/renew");
            let v: serde_json::Value = serde_json::from_slice(&req.body).unwrap();
            let spend = Spend::from_bytes(&hex::decode(v["spend"].as_str().unwrap()).unwrap()).unwrap();
            assert_eq!(spend.anchor, expected);
            spend.check(&scope, 0, &binding, profile).unwrap();
            for cell in tickets.reply(&[200,0,2,0,0,0,b'o',b'k']).unwrap() {
                assert_eq!(cell.to_wire().len(), 2156);
                conn.write_all(&cell.to_wire()).unwrap();
            }
        });
        let dir = tempfile::tempdir().unwrap();
        let creds = dir.path().join("one");
        fs::create_dir(&creds).unwrap();
        let mut next = node_addr.clone();
        let mut relays = Vec::new();
        let mut keys = Vec::new();
        for i in (1..=3u8).rev() {
            let mint = PqStampMint::keygen_from_seed([50+i;32]);
            let tier = StampTier::ConveyorEpochPass;
            let pass = mint.issue_epoch_pass(&StampMsg::random(epoch, i.into(), tier)).unwrap();
            fs::write(creds.join(format!("{i}.pass")), pass.to_bytes()).unwrap();
            let secret = [[i;32],[i+3;32],[i+6;32],[i+9;32]].concat();
            fs::write(creds.join(format!("{i}.pay")), &secret).unwrap();
            let a = allowance(&secret, [0;32]).unwrap().open();
            fs::write(dir.path().join(format!("{}.open",hex::encode(a.tab_id))),
                [a.tab_id,a.allowance_id,a.chain_id,a.pay_root].concat()).unwrap();
            let station = Station { hop: i.into(), epoch, mint: String::new(), allowances: dir.path().to_owned() };
            let verifier = Mutex::new(RelayStampVerifier::new(i.into(), epoch, TierMintKeys::single(tier, mint.public_key().clone()), 16, 64));
            let key = WorkerKeypair::from_seed(&[i;32]);
            keys.push(public_hex(&key.public));
            let listener = Bind::bind("127.0.0.1:0").unwrap();
            let relay = Relay { station, key, verifier, next, mix: (i==2).then(mixer) };
            next = listener.local_addr().unwrap().to_string();
            relays.push(std::thread::spawn(move || relay.serve(listener.accept().unwrap().0).unwrap()));
        }
        let mut c = OnionClient::new(OnionRoute { ingress_addr: next, ingress_key_hex: keys[2].clone(),
            egress_addr: String::new(), egress_key_hex: keys[0].clone(), node_addr, node_key_hex }).unwrap();
        c.compact = Some(Route { middle_key_hex: keys[1].clone(), cohort: 7, credentials: dir.path().to_owned(), sync_mirrors: vec![] });
        assert_eq!(c.call(&req).unwrap(), (200, b"ok".to_vec()));
        for t in relays { t.join().unwrap(); }
        receiver.join().unwrap();
        assert!(reserve(dir.path()).is_err());
    }
}
