// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real light-client ingress. The process that answers a private read also
//! hands the proved renewal to the sequencer. Observe the nullifier afterwards.
use super::*;
use dregg_onion::conveyor::CellClass;
use dregg_onion::hornet::WorkerKeypair;
use dregg_onion::relay_pay::{HopPayer, RelayPayTerms};
use dregg_onion::stamps::{PqStampMint, StampMsg, StampTier};
use oblivious_naming::remote::notes::{NoteRead, READS};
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

#[test]
fn certified_read_and_renew_over_three_relays() {
    let n = Net::up(L1ExecutionKind::in_room(step::closed::mosaic::ROOM));
    assert_eq!(n.status()["settled_by"], "proof");
    let dir = tempfile::tempdir().unwrap();
    let door = &n.m().relays.as_ref().unwrap().door;
    let (_hops, client) = provision(dir.path(), &door.addr, &door.key_hex, 0, 4);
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
    let made = renew_notes(&owned, amount, (next.owner_root, next.salt), (next.owner_root, [73;24])).unwrap();
    let proof = Spending::new(scope, renew_binding(&scope), &owned, at, &tree, made, 0).unwrap()
        .prove_for(n.m().bin_profile(), [36;32], env.shielded.on_l1()).unwrap();
    let request = json!({"spend": hex::encode(proof.to_bytes()), "kept":record_json(&kept)});
    let before = n.settled_root();
    let reply: Value = serde_json::from_slice(&call("/renew", serde_json::to_vec(&request).unwrap())).unwrap();
    assert_eq!(reply["ok"]["commitment"], hex::encode(next.commitment()));
    assert_ne!(n.settled_root(), before);
    assert!(n.get("/state")["of"]["spent"].as_array().unwrap().contains(&json!(hex::encode(proof.nullifiers[0]))));
}

fn record_json(r: &NoteRecord) -> Value { super::record(r) }
