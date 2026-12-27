// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real light-client ingress. The process that answers a private read also
//! hands the proved renewal to the sequencer. Observe the nullifier afterwards.
use super::*;
use dregg_onion::conveyor::CellClass;
use dregg_onion::hornet::WorkerKeypair;
use dregg_onion::relay_pay::{HopPayer, RelayPayTerms};
use dregg_onion::stamps::{PqStampMint, StampMsg, StampTier};
use oblivious_naming::remote::notes::{NoteRead, NoteSketch, NoteTarget, READS};
use panzk_zkvm::solana_squared::shielded_note::{renew_binding, renew_notes, sync};
use solana_squared_node::onion::{OnionClient, OnionRequest, OnionRoute, public_hex};
use std::{fs, net::TcpListener, process::{Child, Command}};

struct Hops(Vec<Child>);
impl Drop for Hops {
    fn drop(&mut self) {
        for child in &mut self.0 { let _ = child.kill(); let _ = child.wait(); }
    }
}

fn provision(dir: &Path, addr: &str, key: &str, base: u8, turns: u8) -> (Hops, OnionClient) {
    let mut next = addr.to_owned();
    let mut hops = Hops(Vec::new());
    let credentials = dir.join("tickets");
    fs::create_dir(&credentials).unwrap();
    let keys = [1u8,2,3].map(|i| public_hex(&WorkerKeypair::from_seed(&[base+i;32]).public));
    for i in (1..=3u8).rev() {
        let seed = dir.join(format!("relay-{i}.key"));
        fs::write(&seed, [base+i;32]).unwrap();
        let mint = PqStampMint::keygen_from_seed([base+20+i;32]);
        let payments = dir.join(format!("allowances-{i}"));
        fs::create_dir(&payments).unwrap();
        for turn in 0..turns {
            let path = credentials.join(format!("{turn}"));
            fs::create_dir_all(&path).unwrap();
            let pass = mint.issue_epoch_pass(&StampMsg::random(7, i.into(), StampTier::ConveyorEpochPass)).unwrap();
            fs::write(path.join(format!("{i}.pass")), pass.to_bytes()).unwrap();
            let n = base+turn*16+i;
            let [tab,id,chain,secret] = [n,n+3,n+6,n+9].map(|x| [x;32]);
            let terms = RelayPayTerms::new(CellClass::Stamped512KiB,1,1).unwrap();
            let open = HopPayer::new([0;32],terms,tab,id,chain,1,secret).unwrap().open();
            fs::write(path.join(format!("{i}.pay")), [tab,id,chain,secret].concat()).unwrap();
            fs::write(payments.join(format!("{}.open",hex::encode(tab))), [tab,id,chain,open.pay_root].concat()).unwrap();
        }
        let config = dir.join(format!("station-{i}.toml"));
        fs::write(&config, format!("hop={i}\nepoch=7\nmint={:?}\nallowances={:?}\n", hex::encode(mint.public_key().as_bytes()), payments)).unwrap();
        let addr = TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap();
        let child = Command::new(env!("CARGO_BIN_EXE_solana-squared"))
            .env("SSQ_COMPACT_RELAY",config)
            .args(["onion-relay","--key-file"]).arg(&seed)
            .args(["--bind-addr",&addr.to_string(),"--next",&next]).spawn().unwrap();
        hops.0.push(child);
        let start = Instant::now();
        while std::net::TcpStream::connect(addr).is_err() {
            assert!(start.elapsed() < Duration::from_secs(30));
            std::thread::sleep(Duration::from_millis(20));
        }
        next = addr.to_string();
    }
    let config = dir.join("compact.toml");
    fs::write(&config, format!("middle_key_hex={:?}\ncohort=7\ncredentials={:?}\n", keys[1], credentials)).unwrap();
    let route = OnionRoute {
        ingress_addr: next, ingress_key_hex: keys[0].clone(), egress_addr: String::new(), egress_key_hex: keys[2].clone(),
        node_addr: addr.to_owned(), node_key_hex: key.to_owned(),
    };
    (hops, OnionClient::with_compact_route(route, &config).unwrap())
}

/// A clean light node follows the ledger independently. It receives just one
/// detection capability and has its own worker key and three paid stations.
fn mirror(n: &Net, seq: u64, index: usize, epoch: u64, capability: &[u8]) -> Vec<u8> {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let base = 64 * (index as u8 + 1);
    let seed = [base+4; 32];
    let key = public_hex(&WorkerKeypair::from_seed(&seed).public);
    let cap = dir.join("capability");
    fs::write(&cap, [&epoch.to_le_bytes()[..], capability].concat()).unwrap();
    let worker = dir.join("worker.key");
    fs::write(&worker, seed).unwrap();
    let free = || TcpListener::bind("127.0.0.1:0").unwrap();
    let (http, onion) = (free(), free());
    let url = format!("http://{}/state", http.local_addr().unwrap());
    let addr = onion.local_addr().unwrap().to_string();
    let path = dir.join("mirror.toml");
    RoleConfig {
        bind_addr: http.local_addr().unwrap().to_string(),
        wal_dir: dir.join("wal"),
        onion_bind_addr: Some(addr.clone()),
        onion_key_file: Some(worker),
        relayer: None,
        ..RoleConfig::load(n.of.dir.join("light-client.toml")).unwrap()
    }.save(&path).unwrap();
    drop((http, onion));
    let mut node = Hops(vec![Command::new(env!("CARGO_BIN_EXE_solana-squared"))
        .env("SSQ_FMD_CAPABILITY", cap).args(["node", "--config"]).arg(path).spawn().unwrap()]);
    until("mirror following the certified tip", || {
        assert!(node.0[0].try_wait().unwrap().is_none(), "mirror stopped");
        let state: Value = serde_json::from_reader(ureq::get(&url).call().ok()?.into_reader()).ok()?;
        (num(&state["ok"]["batches"]) == seq).then_some(())
    });
    let (_stations, client) = provision(dir, &addr, &key, base, 2);
    let filter = |m: usize| client.call(&OnionRequest {
        post: false, target: format!("/sync/fmd/{m}/{epoch}"), body: vec![],
    }).unwrap();
    assert_ne!(filter((index+1)%3).0, 200, "one worker must never serve a second mirror");
    let (status, bits) = filter(index);
    assert_eq!(status, 200, "{}", String::from_utf8_lossy(&bits));
    bits
}

/// First read of a known payment. The fixture has a sender receipt for the first
/// position only. This helper has no Net handle, archive, tree or expected cm.
/// Pin the shared shielded account directly against the settled state.
fn recover_position(call: &impl Fn(&str, Vec<u8>) -> Vec<u8>, tip: &L1VaultSnapshot,
                    anchor: &[u8; light::ANCHOR_BYTES], vault: [u8;32], notes: &Root,
                    epoch: u64, row: usize, leaf: u64) -> Vec<u8> {
    let get = |path: &str| -> Value {
        let v: Value = serde_json::from_slice(&call(path, vec![])).unwrap();
        v["ok"].clone()
    };
    let cert = get("/sync/v2/root");
    let account = &cert["packed_opening"];
    let bytes = unhex(&account["account_hex"]);
    let mut rest = &bytes[..];
    let value = Account::read(&mut rest).filter(|_| rest.is_empty()).unwrap();
    let opening = AccountOpening::from_bytes(&unhex(&account["opening_hex"])).unwrap();
    assert_eq!(wide(&opening.root(notes, &value).unwrap()).as_slice(), tip.state.as_slice());
    let commitment = step::narrow(&value.as_vk().unwrap().commitment).unwrap();
    let (pool, _) = sync::anchored_roots(&unhex(&account["notes_hex"]), &commitment).unwrap();
    assert!(sync::anchored_roots(&unhex(&account["notes_hex"]), &[0;4]).is_none());
    let pin: [u8;32] = unhex(&cert["pin"]).try_into().unwrap();
    assert_eq!((num(&cert["epoch"]), num(&cert["seq"])), (epoch, tip.seq));
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs();
    assert_eq!(light::note_archive(anchor, now, &unhex(&cert["certificate"]),
        |minute| sync::witness(&pin, minute)), Some(vault));
    let picks = [row; READS];
    let targets = [NoteTarget { row, leaf, cm: None, envelope: None }; READS];
    let description = unhex(&cert["packed_certificate"]);
    let size = num(&cert["row_count"]) as usize;
    let describe = |count| NoteSketch::from_certificate(&vault, epoch, tip.seq,
        &pin, count, num(&cert["path_width"]) as usize, |d|
            light::note_archive(anchor, now, &description, |minute| NoteSketch::witness(d, minute)) == Some(vault));
    assert!(describe(size+1).is_err());
    let sketch = describe(size).unwrap();
    let (q, pending) = NoteRead::ask_from_sketch(&sketch, &picks, &[83; 32]).unwrap();
    let response = call(&sketch.read_path(epoch), q);
    let (challenge, fixed) = pending.fix(&response).unwrap();
    let proof = call(&format!("/sync/probe/{epoch}"), challenge.to_vec());
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs();
    let got = fixed.finish(&pool, &targets, |statement| light::note_archive(anchor, now, &proof,
        |minute| NoteSketch::witness(statement, minute)) == Some(vault)).unwrap();
    for opened in &got { sync::anchored(opened, &pool).unwrap(); }
    let mut bad = got[0].clone();
    bad[32] ^= 1;
    assert!(sync::anchored(&bad, &pool).is_none());
    assert!(light::note_archive(anchor, now, &proof, |minute| sync::witness(&pin, minute)).is_none());
    // Corrupt only the data delivered to this reader. The collector
    // still obtains a genuine certificate on the unmodified answer.
    let (q, pending) = NoteRead::ask_from_sketch(&sketch, &picks, &[84;32]).unwrap();
    let mut altered = call(&sketch.read_path(epoch), q);
    *altered.last_mut().unwrap() ^= 1;
    let (wrong, fixed) = pending.fix(&altered).unwrap();
    let honest = call(&format!("/sync/probe/{epoch}"), wrong.to_vec());
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs();
    let result = fixed.finish(&pool, &targets, |statement|
        light::note_archive(anchor, now, &honest, |minute| NoteSketch::witness(statement, minute)) == Some(vault));
    assert!(matches!(result, Err(oblivious_naming::NamingError::PirSketchRejected(_))));
    eprintln!("packed read passed through onion, reply={} challenge={} certificate={}", response.len(), challenge.len(), proof.len());
    got[0][..sync::WIDTH].to_vec()
}

#[test]
fn certified_read_and_renew_over_three_relays() {
    let n = Net::up(L1ExecutionKind::in_room(step::closed::mosaic::ROOM));
    assert_eq!(n.status()["settled_by"], "proof");
    let dir = tempfile::tempdir().unwrap();
    let door = &n.m().relays.as_ref().unwrap().door;
    let (_hops, client) = provision(dir.path(), &door.addr, &door.key_hex, 0, if std::env::var_os("SSQ_PROVE_INTERSECTION").is_some() { 12 } else { 9 });
    let call = |path: &str, body: Vec<u8>| {
        let (status, data) = client.call(&OnionRequest { post: !body.is_empty(), target: path.into(), body }).unwrap();
        assert_eq!(status, 200, "{path}: {}", String::from_utf8_lossy(&data));
        data
    };
    let env = PoolEnv::of(n.m()).unwrap().unwrap();
    assert!(env.shielded.on_l1(), "the vault must check the shielded leg");
    let payer = user(51);
    let from = account_of(&payer);
    n.open_account(&payer);
    n.deposit(&address_of(&from), 200_000_000);
    let sk = [99;32];
    let fresh = || Wallet::from_seed(&[33;32], &pool5_pk_prf(&sk));
    let vault = n.vault();
    let epoch = env.shielded.epoch(n.still().1);
    let secret = || sync::schedule(&sk, &vault, epoch, &[3;3]).unwrap();
    let to = fresh().address(&fresh().index(&[19;8]));
    let address = sync::address(&to, &vault, epoch, &secret().public_key());
    let amount = 100_000_000;
    let fee = 5_000;
    let (note, rec, ct) = sync::payment(&address, NATIVE, amount, &[5;32]).unwrap();
    let record = solana_squared_node::wire::ShieldedRecordWire {
        commitment_hex: hex::encode(rec.cm), leaf_index: 0, ciphertext_hex: hex::encode(&ct),
        body_hex: hex::encode(rec.body), sealed_hex: None,
    };
    n.act(|slot| {
        let account = n.shown(&from);
        let tx = tx_of(&amm::shield_salt(&[note], account.nonce), &[], [from, env.notes].into_iter());
        let msg = n.leg(&tx, &from, &account, &vk_of(&VkDesc::Signer(addr(&payer))), &COMMITMENT,
            Moves::lamports(-((amount + fee) as i64)), account.nonce, slot);
        MempoolAction::Shield {
            from, from_new_commitment: COMMITMENT, fee, records: vec![record.clone()],
            notes: vec![solana_squared_node::wire::PaidNote { asset: NATIVE, amount, owner_hex: hex::encode(note.owner_root), salt_hex: hex::encode(note.salt) }],
            auth_hex: hex::encode(payer.sign(&wide(&msg)).to_bytes()), signer_pubkey_hex: Some(hex::encode(addr(&payer))),
        }
    });
    n.settled_root();
    let recovered = recover_position(&call, &n.see(), &n.m().handoff().unwrap().to_bytes(), vault,
        &env.notes, epoch, 0, 0);
    {
        let bytes = &recovered;
        let end = 40 + dsig_realcrypto::mlkem_diversified::CT_BYTES;
        let record = NoteRecord { cm: bytes[..32].try_into().unwrap(), kem: Box::new(bytes[40..end].try_into().unwrap()),
            body: bytes[end..end+40].try_into().unwrap() };
        assert_eq!(record.open(&fresh(), &sk).unwrap().note.amount, amount);
    }
    if std::env::var_os("SSQ_PROVE_INTERSECTION").is_some() {
        use panzk_zkvm::sem_vm::SemVmProgram;
        use panzk_zkvm::solana_squared::{global_nullifiers::GlobalVerifier, oblivious_frontier::{
            Anchor, Append, proof::{FilterBook, FilteredStep},
        }};
        use solana_squared_runtime::onion::discovery::{Evidence, Segment};

        // Simulate the three independent producers using the sender's
        // actual transaction. Only the receipts, prefix and public delta
        // are passed to the wallet. No /state call has been made yet.
        let roster = n.m().handoff().unwrap();
        let tip = n.see();
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        let old = Anchor { root: tree.root(), next: 0, global: GlobalVerifier::new() };
        let (i,pool) = tree.insert(rec.cm).unwrap();
        let delta = Append { cm: rec.cm, path: tree.opening(i).unwrap().0 };
        let entry = sync::Entry::new(&rec.cm,i.into(),&ct,&rec.body,None).unwrap();
        let prefix = sync::snapshot_prefix(&vault,epoch,tip.seq,&[rec.cm],&[],
            std::slice::from_ref(&entry),0).unwrap();
        let programs = ["SSQ_FILTER0_BOOK","SSQ_FILTER_BOOK","SSQ_FILTER2_BOOK"].map(|var|
            SemVmProgram::from_lean_state_book_bytes(&fs::read(std::env::var_os(var).unwrap()).unwrap()).unwrap());
        let keys = secret().detection_keys();
        let books = programs.iter().zip(&keys).map(|(b,k)|
            FilterBook::pinned(b,b.book_digest(),k).unwrap()).collect::<Vec<_>>();
        let proofs = books.iter().zip(&keys).enumerate().map(|(j,(book,key))|
            entry.prove_filter(book,&old,&prefix,&delta,key,[41+j as u8;32]).unwrap()).collect::<Vec<_>>();
        let envelope = proofs[0].2.envelope;
        let archive = proofs[0].1;
        assert!(proofs.iter().all(|(a,p,r)| a.root == pool && *p == archive && r.envelope == envelope));
        let replies = proofs.iter().map(|(_,_,r)| (r.binding,r.proof.as_slice())).collect::<Vec<_>>();
        let steps = [FilteredStep { cm: rec.cm, envelope, pool, archive, replies: &replies }];

        // Establish the wallet's endpoint from L1, independently of the
        // receipts. Check the genesis nullifier state and one new record.
        let reply: Value = serde_json::from_slice(&call("/sync/v2/root", vec![])).unwrap();
        let cert = &reply["ok"];
        let account = &cert["packed_opening"];
        let bytes = unhex(&account["account_hex"]);
        let mut rest = &bytes[..];
        let value = Account::read(&mut rest).filter(|_| rest.is_empty()).unwrap();
        let path = AccountOpening::from_bytes(&unhex(&account["opening_hex"])).unwrap();
        assert_eq!(wide(&path.root(&env.notes,&value).unwrap()).as_slice(),tip.state.as_slice());
        let c = step::narrow(&value.as_vk().unwrap().commitment).unwrap();
        let (root,gnf) = sync::anchored_roots(&unhex(&account["notes_hex"]),&c).unwrap();
        assert_eq!(gnf,old.global.commitment());
        let end = Anchor { root,next:1,global:old.global.clone() };
        let segment = Segment { old: &old,tip:&end,old_records:0,records:1,
            pin:unhex(&cert["pin"]).try_into().unwrap(),epoch,seq:tip.seq,roster:&roster,books:&books };
        let evidence = Evidence { prefix,archive_certificate:&unhex(&cert["certificate"]),
            geometry_certificate:&unhex(&cert["packed_certificate"]),filters:&steps,
            appends:std::slice::from_ref(&delta),spends:&[] };
        let found = client.discover_segment(&segment,evidence,&secret(),&[],1).unwrap();
        assert_eq!(found.candidates.len(),1);
        assert_eq!(&found.candidates[0][..sync::WIDTH],recovered.as_slice());
        eprintln!("three detector receipts to three-hop PIR passed before /state");
    }
    // The remainder exercises legacy discovery, parity and renewal.
    let state: Value = serde_json::from_slice(&call("/state", vec![])).unwrap();
    let state = &state["ok"];
    let of = &state["of"];
    let digest = |v: &Value| <[u8;32]>::try_from(unhex(v)).unwrap();
    let leaves: Vec<_> = of["leaves"].as_array().unwrap().iter().map(digest).collect();
    let spent: Vec<_> = of["spent"].as_array().unwrap().iter().map(digest).collect();
    let entries = of["records"].as_array().unwrap().iter().map(|v| {
        sync::Entry::new(&digest(&v["commitment"]), num(&v["leafIndex"]), &unhex(&v["ciphertext"]),
            &unhex(&v["body"]).try_into().unwrap(), None).unwrap()
    }).collect::<Vec<_>>();
    let replies: Vec<_> = secret().detection_keys().iter().enumerate()
        .map(|(i, k)| mirror(&n, num(&state["batches"]), i, epoch, &k.to_bytes()[..])).collect();
    let root: Value = serde_json::from_slice(&call("/sync/root", vec![])).unwrap();
    let cert = &root["ok"];
    let pin = sync::snapshot(&vault, epoch, num(&state["batches"]), &leaves, &spent, &entries);
    assert_eq!(digest(&cert["pin"]), pin);
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs();
    assert_eq!(light::note_archive(&n.m().handoff().unwrap().to_bytes(), now, &unhex(&cert["certificate"]),
        |minute| sync::witness(&pin, minute)), Some(vault));
    let selected = sync::candidates(&secret(), pin, &vault, epoch, &entries, &replies.iter().map(Vec::as_slice).collect::<Vec<_>>()).unwrap();
    assert_eq!(selected.len(), 1);
    let rows: Vec<_> = entries.into_iter().map(|e| e.row).collect();
    let picks: [usize; READS] = std::array::from_fn(|i| selected.get(i).copied().unwrap_or(0));
    let (wire, read) = NoteRead::ask(&pin, &rows, &picks, &[39;32]).unwrap();
    let reply = call(&format!("/sync/vpir/{epoch}"), wire);
    assert_eq!(reply.len(), (READS * (sync::WIDTH*8).div_ceil(7) * 58).div_ceil(8));
    let row = &read.finish(&reply).unwrap()[0];
    assert_eq!(&recovered, row);
    let cm = row[..32].try_into().unwrap();
    let at = u64::from_le_bytes(row[32..40].try_into().unwrap()) as u32;
    let end = 40 + dsig_realcrypto::mlkem_diversified::CT_BYTES;
    let record = NoteRecord { cm, kem: Box::new(row[40..end].try_into().unwrap()), body: row[end..end+40].try_into().unwrap() };
    let owned = record.open(&fresh(), &sk).unwrap();
    assert_eq!(owned.note.amount, amount);
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    for cm in leaves { tree.insert(cm).unwrap(); }
    let scope = amm::scope(&n.inst, &env.notes);
    let (next, kept) = amm::pay_to(&to, NATIVE, amount, &[35;32]).unwrap();
    let (none, rest) = amm::pay_to(&to, NATIVE, 0, &[!35; 32]).unwrap();
    let made = renew_notes(&owned, amount, (next.owner_root, next.salt), (none.owner_root, none.salt)).unwrap();
    let proof = Spending::new(scope, renew_binding(&scope), &owned, at, &tree, made, 0).unwrap()
        .prove_for(n.m().bin_profile(), [36;32], env.shielded.on_l1()).unwrap();
    let request = json!({"spend": hex::encode(proof.to_bytes()), "kept":record_json(&kept), "rest":record_json(&rest)});
    let before = n.settled_root();
    let reply: Value = serde_json::from_slice(&call("/renew", serde_json::to_vec(&request).unwrap())).unwrap();
    assert_eq!(reply["ok"]["commitment"], hex::encode(next.commitment()));
    assert_ne!(n.settled_root(), before);
    assert!(n.get("/state")["of"]["spent"].as_array().unwrap().contains(&json!(hex::encode(proof.nullifiers[0]))));
}

#[test]
fn proof_settled_cohort_syncs_and_spends_via_split_key_fmd_vpir_and_two_hop_onion() {
    use oblivious_naming::remote::notes::{
        BUCKET_ROW_BYTES, bucket_snapshot, decode_buckets_from_rows, decode_tag_stream,
    };
    use panzk_zkvm::solana_squared::global_nullifiers::GlobalSync;
    use panzk_zkvm::solana_squared::shielded_note::nullifiers_commitment_of_shown;
    use solana_squared_node::onion::spawn_relay;

    let n = Net::up(L1ExecutionKind::in_room(step::closed::mosaic::ROOM));
    assert_eq!(n.status()["settled_by"], "proof");
    let net_json = n.get("/network");
    assert_eq!(net_json["relays"]["hops"], 2, "proof-settled cohort must advertise >= 2 relays in /network");
    let env = PoolEnv::of(n.m()).unwrap().unwrap();
    assert!(env.shielded.on_l1(), "vault must verify the shielded leg");

    // Record every wire frame arriving at the node's onion door to assert zero cleartext leakage.
    let door = &n.m().relays.as_ref().unwrap().door;
    let door_addr: std::net::SocketAddr = door.addr.parse().unwrap();
    let tap_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let tap_addr = tap_listener.local_addr().unwrap();
    let observed_wires: std::sync::Arc<std::sync::Mutex<Vec<Vec<u8>>>> = Default::default();
    let wires_out = observed_wires.clone();
    std::thread::spawn(move || {
        use std::io::{Read as _, Write as _};
        let header_len = 8 + dregg_onion::hornet::SETUP_CAPSULE_LEN + 4;
        for mut from in tap_listener.incoming().flatten() {
            let wires = wires_out.clone();
            std::thread::spawn(move || {
                let mut buf = vec![0u8; header_len];
                if from.read_exact(&mut buf).is_err() { return; }
                let len = u32::from_le_bytes(buf[header_len - 4..].try_into().unwrap()) as usize;
                buf.resize(header_len + len, 0);
                if from.read_exact(&mut buf[header_len..]).is_err() { return; }
                wires.lock().unwrap().push(buf.clone());
                let Ok(mut node) = std::net::TcpStream::connect(door_addr) else { return; };
                if node.write_all(&buf).is_err() { return; }
                let _ = std::io::copy(&mut node, &mut from);
            });
        }
    });

    // Spawn 2-hop ML-KEM/Decaf448 dregg-onion relays to the primary node through the tap.
    let bind = || TcpListener::bind("127.0.0.1:0").unwrap();
    let (k1, k2) = (WorkerKeypair::from_seed(&[0x91; 32]), WorkerKeypair::from_seed(&[0x92; 32]));
    let (h1, h2) = (public_hex(&k1.public), public_hex(&k2.public));
    let _egress = spawn_relay(k2, bind(), vec![tap_addr.to_string()], std::slice::from_ref(&h1)).unwrap();
    let _ingress = spawn_relay(k1, bind(), vec![_egress.local_addr().to_string()], &[]).unwrap();
    let primary_route = OnionRoute {
        ingress_addr: _ingress.local_addr().to_string(),
        ingress_key_hex: h1,
        egress_addr: _egress.local_addr().to_string(),
        egress_key_hex: h2,
        node_addr: tap_addr.to_string(),
        node_key_hex: door.key_hex.clone(),
    };
    let client = OnionClient::new(primary_route).unwrap();
    let call = |path: &str, body: Vec<u8>| {
        assert!(!path.starts_with("/light/notes") && !path.starts_with("/pool/buckets"), "cleartext sync path forbidden: {path}");
        let input = body.len();
        let (status, data) = client.call(&OnionRequest { post: !body.is_empty(), target: path.into(), body }).unwrap();
        assert_eq!(status, 200, "{path}: {}", String::from_utf8_lossy(&data));
        if path.starts_with("/sync/vpir/") || path.starts_with("/sync/probe/") {
            let forward = observed_wires.lock().unwrap().last().unwrap().len();
            eprintln!("two-hop {path} payload={input} egress_to_worker={forward}");
            if path.starts_with("/sync/vpir/v2/") { assert!(forward < 270_000); }
            if path.starts_with("/sync/probe/") { assert!(forward < 4_096); }
        }
        data
    };

    // Fund and shield a split-key FMD-tagged DRGPOOL5 note, settled by L1 proof.
    let payer = user(52);
    let from = account_of(&payer);
    n.open_account(&payer);
    n.deposit(&address_of(&from), 200_000_000);
    let sk = [0x61; 32];
    let fresh = || Wallet::from_seed(&[0x62; 32], &pool5_pk_prf(&sk));
    let vault = n.vault();
    let epoch = env.shielded.epoch(n.still().1);
    let secret = || sync::schedule(&sk, &vault, epoch, &[3; 3]).unwrap();
    let to = fresh().address(&fresh().index(&[21; 8]));
    let address = sync::address(&to, &vault, epoch, &secret().public_key());
    let amount = 80_000_000;
    let fee = 5_000;
    let (note, rec, ct) = sync::payment(&address, NATIVE, amount, &[6; 32]).unwrap();
    let record = solana_squared_node::wire::ShieldedRecordWire {
        commitment_hex: hex::encode(rec.cm), leaf_index: 0, ciphertext_hex: hex::encode(ct),
        body_hex: hex::encode(rec.body), sealed_hex: None,
    };
    n.act(|slot| {
        let account = n.shown(&from);
        let tx = tx_of(&amm::shield_salt(&[note], account.nonce), &[], [from, env.notes].into_iter());
        let msg = n.leg(&tx, &from, &account, &vk_of(&VkDesc::Signer(addr(&payer))), &COMMITMENT,
            Moves::lamports(-((amount + fee) as i64)), account.nonce, slot);
        MempoolAction::Shield {
            from, from_new_commitment: COMMITMENT, fee, records: vec![record.clone()],
            notes: vec![solana_squared_node::wire::PaidNote { asset: NATIVE, amount, owner_hex: hex::encode(note.owner_root), salt_hex: hex::encode(note.salt) }],
            auth_hex: hex::encode(payer.sign(&wide(&msg)).to_bytes()), signer_pubkey_hex: Some(hex::encode(addr(&payer))),
        }
    });
    n.settled_root();

    // Sync strictly via 2-hop onion: /state, /sync/root, compact /sync/tags/<epoch>, independent 2-hop FMD mirrors,
    // active 4-probe vPIR notes (/sync/vpir/<epoch>), and active 4-probe vPIR nullifier buckets (/sync/buckets/*).
    let recovered = recover_position(&call, &n.see(), &n.m().handoff().unwrap().to_bytes(), vault,
        &env.notes, epoch, 0, 0);
    {
        let bytes = &recovered;
        let end = 40 + dsig_realcrypto::mlkem_diversified::CT_BYTES;
        let record = NoteRecord { cm: bytes[..32].try_into().unwrap(), kem: Box::new(bytes[40..end].try_into().unwrap()),
            body: bytes[end..end+40].try_into().unwrap() };
        assert_eq!(record.open(&fresh(), &sk).unwrap().note.amount, amount);
    }
    // The remainder exercises legacy discovery, parity and renewal.
    let state: Value = serde_json::from_slice(&call("/state", vec![])).unwrap();
    let state = &state["ok"];
    let of = &state["of"];
    let digest = |v: &Value| <[u8; 32]>::try_from(unhex(v)).unwrap();
    let leaves: Vec<_> = of["leaves"].as_array().unwrap().iter().map(digest).collect();
    let spent: Vec<_> = of["spent"].as_array().unwrap().iter().map(digest).collect();
    let entries = of["records"].as_array().unwrap().iter().map(|v| {
        sync::Entry::new(&digest(&v["commitment"]), num(&v["leafIndex"]), &unhex(&v["ciphertext"]),
            &unhex(&v["body"]).try_into().unwrap(), None).unwrap()
    }).collect::<Vec<_>>();
    let root_resp: Value = serde_json::from_slice(&call("/sync/root", vec![])).unwrap();
    let cert = &root_resp["ok"];
    let pin = sync::snapshot(&vault, epoch, num(&state["batches"]), &leaves, &spent, &entries);
    assert_eq!(digest(&cert["pin"]), pin);
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs();
    assert_eq!(light::note_archive(&n.m().handoff().unwrap().to_bytes(), now, &unhex(&cert["certificate"]),
        |minute| sync::witness(&pin, minute)), Some(vault));

    // Verify compact FMD tag stream (`/sync/tags/<epoch>`) binds cleanly to `pin` without full ML-KEM bodies.
    let tag_bytes = call(&format!("/sync/tags/{epoch}"), vec![]);
    let tag_stream = decode_tag_stream(&tag_bytes).expect("valid compact FMD tag stream");
    assert_eq!((tag_stream.vault, tag_stream.epoch, tag_stream.pin, tag_stream.entries.len()), (vault, epoch, pin, entries.len()));

    // Query 3 independent FMD mirrors, each over its own 2-hop dregg-onion circuit with ONLY its own 75 B subkey!
    let replies: Vec<Vec<u8>> = secret().detection_keys().iter().enumerate().map(|(i, k)| {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let seed = [0xa0 + i as u8; 32];
        let worker_key = public_hex(&WorkerKeypair::from_seed(&seed).public);
        let cap = dir.join("capability");
        fs::write(&cap, [&epoch.to_le_bytes()[..], &k.to_bytes()[..]].concat()).unwrap();
        let worker = dir.join("worker.key");
        fs::write(&worker, seed).unwrap();
        let (http_sock, onion_sock) = (bind(), bind());
        let state_url = format!("http://{}/state", http_sock.local_addr().unwrap());
        let onion_addr = onion_sock.local_addr().unwrap().to_string();
        let cfg_path = dir.join("mirror.toml");
        RoleConfig {
            bind_addr: http_sock.local_addr().unwrap().to_string(),
            wal_dir: dir.join("wal"),
            onion_bind_addr: Some(onion_addr.clone()),
            onion_key_file: Some(worker),
            relayer: None,
            ..RoleConfig::load(n.of.dir.join("light-client.toml")).unwrap()
        }.save(&cfg_path).unwrap();
        drop((http_sock, onion_sock));
        let mut child = Hops(vec![Command::new(env!("CARGO_BIN_EXE_solana-squared"))
            .env("SSQ_FMD_CAPABILITY", cap).args(["node", "--config"]).arg(cfg_path).spawn().unwrap()]);
        until("2-hop FMD mirror at tip", || {
            assert!(child.0[0].try_wait().unwrap().is_none(), "mirror exited");
            let st: Value = serde_json::from_reader(ureq::get(&state_url).call().ok()?.into_reader()).ok()?;
            (num(&st["ok"]["batches"]) == num(&state["batches"])).then_some(())
        });
        let (rk1, rk2) = (WorkerKeypair::from_seed(&[0xb0 + i as u8; 32]), WorkerKeypair::from_seed(&[0xc0 + i as u8; 32]));
        let (rh1, rh2) = (public_hex(&rk1.public), public_hex(&rk2.public));
        let _re = spawn_relay(rk2, bind(), vec![onion_addr.clone()], std::slice::from_ref(&rh1)).unwrap();
        let _ri = spawn_relay(rk1, bind(), vec![_re.local_addr().to_string()], &[]).unwrap();
        let mc = OnionClient::new(OnionRoute {
            ingress_addr: _ri.local_addr().to_string(),
            ingress_key_hex: rh1,
            egress_addr: _re.local_addr().to_string(),
            egress_key_hex: rh2,
            node_addr: onion_addr,
            node_key_hex: worker_key,
        }).unwrap();
        assert_ne!(mc.call(&OnionRequest { post: false, target: format!("/sync/fmd/{}/{epoch}", (i + 1) % 3), body: vec![] }).unwrap().0, 200);
        let (st, bits) = mc.call(&OnionRequest { post: false, target: format!("/sync/fmd/{i}/{epoch}"), body: vec![] }).unwrap();
        assert_eq!(st, 200);
        bits
    }).collect();

    let selected = sync::candidates(&secret(), pin, &vault, epoch, &entries, &replies.iter().map(Vec::as_slice).collect::<Vec<_>>()).unwrap();
    assert_eq!(selected.len(), 1);
    let rows: Vec<_> = entries.into_iter().map(|e| e.row).collect();
    let picks: [usize; READS] = std::array::from_fn(|i| selected.get(i).copied().unwrap_or(0));
    let (wire, read) = NoteRead::ask(&pin, &rows, &picks, &[41; 32]).unwrap();
    let reply = call(&format!("/sync/vpir/{epoch}"), wire);
    let row = &read.finish(&reply).unwrap()[0];
    assert_eq!(&recovered, row);
    let cm = row[..32].try_into().unwrap();
    let at = u64::from_le_bytes(row[32..40].try_into().unwrap()) as u32;
    let end = 40 + dsig_realcrypto::mlkem_diversified::CT_BYTES;
    let record = NoteRecord { cm, kem: Box::new(row[40..end].try_into().unwrap()), body: row[end..end + 40].try_into().unwrap() };
    let owned = record.open(&fresh(), &sk).unwrap();
    assert_eq!(owned.note.amount, amount);

    // Retrieve nullifier buckets via active 4-probe vPIR (`/sync/buckets/*`) and verify with ObliviousSync!
    let broot: Value = serde_json::from_slice(&call("/sync/buckets/root", vec![])).unwrap();
    let broot = &broot["ok"];
    let first_epoch = num(&broot["first_epoch"]);
    let b_epoch = num(&broot["epoch"]);
    let b_seq = num(&broot["seq"]);
    let b_pin = digest(&broot["pin"]);
    let notes_bytes = unhex(&broot["notes_hex"]);
    let table_bytes = call(&format!("/sync/buckets/table/{b_epoch}"), vec![]);
    assert_eq!(table_bytes.len() % BUCKET_ROW_BYTES, 0);
    let bucket_rows: Vec<Vec<u8>> = table_bytes.chunks_exact(BUCKET_ROW_BYTES).map(<[u8]>::to_vec).collect();
    assert_eq!(bucket_snapshot(&vault, first_epoch, b_epoch, b_seq, &notes_bytes, &bucket_rows), b_pin);
    let bpicks: [usize; READS] = std::array::from_fn(|i| if i < bucket_rows.len() { i } else { 0 });
    let (bwire, bread) = NoteRead::ask(&b_pin, &bucket_rows, &bpicks, &[43; 32]).unwrap();
    let breply = call(&format!("/sync/buckets/vpir/{b_epoch}"), bwire);
    let bdecoded = bread.finish(&breply).unwrap();
    let brefs: Vec<&[u8]> = bdecoded[..bucket_rows.len()].iter().map(Vec::as_slice).collect();
    let buckets = decode_buckets_from_rows(first_epoch, b_epoch, &brefs).expect("canonical vPIR buckets");
    let acct_cm_bytes = unhex(&broot["account"]["commitment_hex"]);
    let acct_words = panzk_zkvm::solana_squared::shielded_note::words(acct_cm_bytes.first_chunk::<32>().unwrap());
    let nf_state = nullifiers_commitment_of_shown(&notes_bytes, &acct_words).expect("certified bucket root");
    let mut oblivious = GlobalSync::starting(first_epoch);
    oblivious.absorb(&buckets, &nf_state).expect("GlobalSync verifies vPIR buckets");
    let scope = amm::scope(&n.inst, &env.notes);
    let nf0 = dreggference_wire::pool5::pool5_nullifier(&sk, &cm, u64::from(at), &scope);
    assert!(oblivious.has_history_for_key(&nf0), "note must be unspent in verified vPIR nullifier ladder");

    // Prove and spend (`/renew`) through the 2-hop onion gateway and wait for L1 proof settlement.
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    for leaf in leaves { tree.insert(leaf).unwrap(); }
    let (next, kept) = amm::pay_to(&to, NATIVE, amount, &[45; 32]).unwrap();
    let (none, rest) = amm::pay_to(&to, NATIVE, 0, &[!45; 32]).unwrap();
    let made = renew_notes(&owned, amount, (next.owner_root, next.salt), (none.owner_root, none.salt)).unwrap();
    let proof = Spending::new(scope, renew_binding(&scope), &owned, at, &tree, made, 0).unwrap()
        .prove_for(n.m().bin_profile(), [46; 32], env.shielded.on_l1()).unwrap();
    let request = json!({"spend": hex::encode(proof.to_bytes()), "kept": record_json(&kept), "rest": record_json(&rest)});
    let before = n.settled_root();
    let renew_resp: Value = serde_json::from_slice(&call("/renew", serde_json::to_vec(&request).unwrap())).unwrap();
    assert_eq!(renew_resp["ok"]["commitment"], hex::encode(next.commitment()));
    assert_ne!(n.settled_root(), before);
    assert!(n.get("/state")["of"]["spent"].as_array().unwrap().contains(&json!(hex::encode(proof.nullifiers[0]))));

    // Assert every wire frame seen by the egress tap was encrypted & padded (zero plaintext keywords).
    let seen = observed_wires.lock().unwrap();
    assert!(seen.len() >= 8, "expected all sync + vPIR + spend calls to traverse 2-hop onion, got {}", seen.len());
    let cm_hex = hex::encode(cm);
    let nf_hex = hex::encode(proof.nullifiers[0]);
    for wire in seen.iter() {
        for forbidden in [b"/renew".as_slice(), b"/sync/vpir", b"/sync/probe", b"/sync/buckets", b"/light/notes", b"/pool/buckets", cm_hex.as_bytes(), nf_hex.as_bytes()] {
            assert!(!wire.windows(forbidden.len()).any(|w| w == forbidden), "plaintext leaked across egress relay");
        }
    }
}

fn record_json(r: &NoteRecord) -> Value { super::record(r) }
