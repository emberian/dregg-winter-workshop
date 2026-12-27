// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent HTTP seats follow the same certified ledger from their own
//! WALs. Disposable keys on a local network only.
use super::*;
use base64::{Engine as _, engine::general_purpose::STANDARD as B64};
use panzk_zkvm::zktls_oracle::tests::session::{profile_get, profile_pins};
use dsig_field::keccak::digest50_framed;
use dsig_realcrypto::mlkem1024::MlKem1024DecapsKey;
use oblivious_naming::silent_preonboard::*;
use oblivious_naming::toprf::*;
use oblivious_naming::vpir::*;
use oblivious_naming::{
    ledger,
    living::{LivingPrincipalRecord, NameLocator},
    remote::compact,
    DirectoryRoot,
};
use pqtr_sched::{Commitment, Kind, Master, Slot, Tag};
use solana_squared_node::book::custody;
use solana_squared_node::names::v2::{
    self as directory, registration_message, Approval, Gift, Hash, Lock, Op, Pins, Schedule, Setup,
};
use solana_squared_node::names_desk::v2::Share;
use solana_squared_node::net::{spawn_daemon_with_local_names, Daemon};
use std::fs;
use std::net::TcpStream;
use std::io::Write as _;
const SOL: u64 = 1_000_000_000;

fn sig(sk: &SigningKey, msg: &[u8]) -> String {
    hex::encode(sk.sign(msg).to_bytes())
}
fn pk(sk: &SigningKey) -> Hash {
    sk.verifying_key().to_bytes()
}
type Owner = ml_dsa::ExpandedSigningKey<ml_dsa::MlDsa44>;
fn principal(n: u8) -> Owner {
    Owner::from_seed(&ml_dsa::Seed::from([n; 32]))
}
fn owner_pin(sk: &Owner) -> Hash {
    oblivious_naming::principal_pin(sk.verifying_key().encode().as_slice())
}
fn owner_sig(sk: &Owner, msg: &[u8], ctx: &[u8]) -> String {
    let mut bytes = sk.verifying_key().encode().as_slice().to_vec();
    bytes.extend_from_slice(sk.sign_deterministic(msg, ctx).unwrap().encode().as_slice());
    hex::encode(bytes)
}

fn signing_key(seed: u8) -> ml_dsa::ExpandedSigningKey<ml_dsa::MlDsa65> {
    ml_dsa::ExpandedSigningKey::from_seed(&ml_dsa::Seed::from([seed; 32]))
}

fn attest(seed: u8, ctx: &[u8], value: &[u8]) -> Vec<u8> {
    let framed = dsig_realcrypto::mldsa65::format_message(value, ctx).unwrap();
    signing_key(seed)
        .sign_internal(&[&framed], &ml_dsa::B32::from([7; 32]))
        .encode()
        .to_vec()
}

struct Seats<'a> {
    n: &'a Net,
    servers: Vec<Daemon>,
    params: ToprfPublicParams,
    routes: std::cell::RefCell<Vec<String>>,
}
impl Seats<'_> {
    fn call(&self, i: usize, path: &str, body: Option<&[u8]>, status: u16) -> Vec<u8> {
        self.routes.borrow_mut().push(path.to_owned());
        let url = format!("http://{}/names/v2{path}", self.servers[i].addr);
        let (code, res) = http(
            if body.is_some() { "POST" } else { "GET" },
            &url,
            &[("Authorization", &self.n.bearer)],
            body,
        );
        let mut raw = Vec::new();
        res.into_reader().read_to_end(&mut raw).unwrap();
        assert_eq!(
            code,
            status,
            "{path}: {}",
            String::from_utf8_lossy(&raw[..raw.len().min(256)])
        );
        raw
    }
    fn wait(&self) {
        let next = self.n.still().0;
        for s in &self.servers {
            until("directory responder to replay certified batch", || {
                let v = ask("GET", &format!("http://{}/state", s.addr), None).ok()?;
                (num(&v["batches"]) == next).then_some(())
            });
        }
    }
    fn try_submit(&self, op: Op) -> Result<(), String> {
        let v = self.n.post("/names/v2/submit", &serde_json::to_value(op).unwrap())?;
        let seq = num(&v["seq"]);
        until("directory operation on L1", || (self.n.see().seq > seq).then_some(()));
        self.wait();
        Ok(())
    }
    #[track_caller]
    fn submit(&self, op: Op) {
        self.try_submit(op).unwrap();
    }
    fn pins(&self) -> Pins {
        let v: Value = serde_json::from_slice(&self.call(0, "", None, 200)).unwrap();
        let v = &v["ok"];
        let root = DirectoryRoot::from_bytes(&unhex(&v["root_hex"])).unwrap();
        let chain = unhex(&v["letters_chain_hex"]).try_into().unwrap();
        let digest = ledger::names(&root, &chain, num(&v["letters"]));
        let state = ledger::state(
            &digest,
            &unhex(&v["studio_hex"]).try_into().unwrap(),
            &unhex(&v["doors_hex"]).try_into().unwrap(),
        );
        let certified = self.n.shown(&key_of(&ledger::ACCOUNT));
        assert_eq!(state, certified.account.as_vk().unwrap().commitment[..32]);
        let meta = &v["v2"];
        assert_eq!(unhex(&meta["preimage"]).len(), 397);
        let scope = solana_squared_node::names::Names::scope(&self.n.inst);
        assert_eq!(root.directory_scope, scope);
        let pins = Pins::read(meta, &scope, &chain).unwrap();
        assert_eq!(pins.committee, *self.params.key_commit());
        let mut wrong = meta.clone();
        wrong["dirStateCommit"] = json!(hex::encode([0; 50]));
        assert!(Pins::read(&wrong, &scope, &chain).is_err());
        pins
    }
    fn keys(&self, pins: &Pins, locator: &NameLocator, id: u8) -> ToprfUnblindedKeys {
        let (domain, input) = locator.toprf_scope_and_input().unwrap();
        // Registration and lookup must agree across overlapping quorums.
        let quorum = if id % 2 == 1 { [0, 2] } else { [1, 2] };
        let owner = [id;32];
        let mask = quorum.iter().fold(0u16, |q,i| q | (1 << i));
        let body = [&pins.committee[..], &mask.to_le_bytes(), &RateToken::owner(&owner)].concat();
        let grant = self.call(0,"/ticket",Some(&body),200);
        assert!(RateToken::claimed([id+1;32],self.params.epoch(),&quorum,&grant).is_err());
        let ticket = RateToken::claimed(owner,self.params.epoch(),&quorum,&grant).unwrap();
        let (req, client) =
            ToprfClient::blind_deterministic(&self.params, &domain, &input, ticket, &[id + 40; 32]).unwrap();
        let wire = req.to_bytes();
        let path = |state| format!("/toprf/{}/{}", hex::encode(pins.committee), hex::encode(state));
        let route = path(pins.directory);
        if id == 1 {
            // Expect a final status without sending any bytes of the body.
            // Racing a large upload against an early refusal can yield EPIPE.
            let addr = self.servers[0].addr;
            for (auth, len, status) in [
                (String::new(), wire.len(), 404),
                (format!("Authorization: {}\r\n", self.n.bearer), MAX_REQUEST_BYTES + 1, 413),
            ] {
                let mut socket = TcpStream::connect(addr).unwrap();
                socket.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
                write!(socket, "POST /names/v2{route} HTTP/1.1\r\nHost: {addr}\r\n{auth}Content-Length: {len}\r\nExpect: 100-continue\r\nConnection: close\r\n\r\n").unwrap();
                let mut first = [0; 12];
                socket.read_exact(&mut first).unwrap();
                assert_eq!(&first, format!("HTTP/1.1 {status}").as_bytes());
            }
            self.call(0, &path([0; 50]), Some(&wire), 400);
            let mut corrupt = wire.clone();
            *corrupt.last_mut().unwrap() ^= 1;
            self.call(2, &route, Some(&corrupt), 400);
            self.call(1, &route, Some(&wire), 400);
        }
        let post = |id: u16, bytes: &[u8]| {
            let b = [&pins.committee[..], &[id as u8,0],bytes].concat();
            self.call(0,"/blind-eval",Some(&b),200)
        };
        let mut shares = vec![];
        for i in quorum {
            let response = post(i,&wire);
            let part = ToprfSeatShare::read_shares(&response).unwrap();
            assert_eq!(part.len(), 1);
            assert_eq!(part[0].seat_id, i);
            println!("seat {i}, request {} B, response {} B", wire.len(), response.len());
            shares.extend(part);
        }
        self.call(usize::from(quorum[0]), &route, Some(&wire), 400);
        assert!(ToprfClient::unblind(&self.params, &client, &quorum, &shares[..1]).is_err());
        // A share that came through the gateway, moved by 2^63 in every coefficient: its proof
        // refuses it and the refusal names its seat.
        let mut moved = shares.iter().flat_map(|s| ToprfSeatShare::read_shares(&s.to_bytes()).unwrap()).collect::<Vec<_>>();
        for y in &mut moved[1].y {
            *y = y.wrapping_add(1 << 63);
        }
        assert!(matches!(
            ToprfClient::unblind(&self.params, &client, &quorum, &moved),
            Err(ToprfError::CorruptSeatShare { seat_id, .. }) if seat_id == quorum[1]
        ));
        let mut keys = ToprfClient::unblind(&self.params, &client, &quorum, &shares).unwrap();
        if let Some(token) = keys.global.as_mut() {
            let proof = token.prove_issuance(&self.params,&client,&input,&shares,&[id+70;32]).unwrap();
            let replies = quorum.into_iter().flat_map(|i| post(i,&proof)).collect::<Vec<_>>();
            token.accept_issuance(&self.params,&replies).unwrap();
        }
        keys
    }
    fn read(&self, locator: &NameLocator, id: u8) -> LivingPrincipalRecord {
        let pins = self.pins();
        let scope = pins.root.directory_scope;
        self.routes.borrow_mut().clear();
        let descriptor = self.call(1, "/snapshot", None, 200);
        let records = compact::read(&descriptor, &pins.descriptor, &pins.root, &pins.directory).unwrap();
        let keys = self.keys(&pins, locator, id);
        let path = format!("/ask/{}", hex::encode(pins.descriptor));
        let (wire, q) = records.ask(&keys.name_key, &[id + 80; 32]).unwrap();
        let response = self.call(2, &path, Some(&wire), 200);
        // The sidecar must arrive in the same private reply. No lookup by
        // a clear blob digest, even for the longer graduated record.
        let routes = self.routes.borrow();
        assert_eq!(routes.iter().filter(|p| *p == &path).count(), 1);
        assert!(!routes.iter().any(|p| p.contains("blob")), "{routes:?}");
        let raw = q.finish(&response).unwrap().unwrap();
        let (row, blob) = raw.split_at(COMPACT_RECORD_ROW_BYTES);
        let header = CompactRecordHeaderRow::from_bytes(row).unwrap();
        assert_eq!(header.name_key, keys.name_key);
        if matches!(locator, NameLocator::WebAttested { .. }) {
            assert!(!blob.is_empty(), "recover the sidecar through the third PIR table");
        }
        assert_eq!(VPIR_ACTIVE_PROBES, 4);
        header.open_living(blob, &keys.k_enc, &scope).unwrap()
    }
}
#[test]
fn multi_seat_directory_graduation_and_recovery_require_web_registration() {
    let n = Net::with(|o| {
        // One minute on local L1. The policy proof is checked again by
        // three independent readers alongside the committee and gateway.
        o.lease_slots = 300;
        o.pool = true;
        o.relays = Some(0);
    });
    let rt = tokio::runtime::Runtime::new().unwrap();
    let committee = ToprfCommitteeSetup::deal_deterministic(7, 2, 3, &[42; 32]).unwrap();
    let mint = RateIssuer::new([52; 32]);
    let scope = solana_squared_node::names::Names::scope(&n.inst);
    let auth = n.key("authority.key");
    let tag = Tag::new(
        Kind::OwnChain,
        Slot {
            chain_id: 42,
            epoch: 7,
            round: 0,
            outcome: 0,
        },
    );
    let mut servers = Vec::new();
    let listeners = (0..3).map(|_| std::net::TcpListener::bind("127.0.0.1:0").unwrap()).collect::<Vec<_>>();
    let addresses = listeners.iter().map(|s| s.local_addr().unwrap()).collect::<Vec<_>>();
    drop(listeners);
    let mut schedules = Vec::new();
    let mut members = Vec::new();
    let mut published = Vec::new();
    let mut verifier_keys = Vec::new();
    for i in 0..3 {
        let mut cfg = RoleConfig::load(n.of.dir.join("light-client.toml")).unwrap();
        cfg.bind_addr = addresses[i].to_string();
        cfg.wal_dir = n.of.dir.join(format!("reader-{i}"));
        cfg.onion_bind_addr = None;
        cfg.onion_key_file = None;
        cfg.relayer = None;
        let dir = cfg.wal_dir.join("names-v2");
        fs::create_dir_all(&dir).unwrap();
        if i == 0 {
            let routes = addresses.iter().map(|a| format!("http://{a}")).collect::<Vec<_>>();
            fs::write(dir.join("seats.json"),serde_json::to_vec(&routes).unwrap()).unwrap();
            fs::write(dir.join("rate.key"),[52u8;32]).unwrap();
        }
        fs::write(dir.join("params.bin"), committee.public.to_bytes()).unwrap();
        fs::write(dir.join("seat.bin"), committee.seats[i].export_private().as_slice()).unwrap();
        fs::write(dir.join("committee.pin"), committee.public.key_commit()).unwrap();
        let quorum = [0, 1, 2];
        fs::write(
            dir.join("rate.json"),
            json!({"issuer":mint.issuer_pin(),"quorum":quorum}).to_string(),
        )
        .unwrap();
        if i == 0 {
            assert!(rt
                .block_on(spawn_daemon_with_local_names(cfg.clone(), n.m().clone(), None))
                .is_err());
        }
        fs::write(dir.join("spent.bin"), []).unwrap();
        let seat = SilentPreOnboardSeat::provision(
            i as u32,
            Master::from_secret([23 + i as u8; 32].into()),
            &[tag],
            [64 + i as u8; 32],
            dir.join("release"),
            [128 + i as u8; 32],
            signing_key(85).verifying_key().encode().to_vec(),
        )
        .unwrap();
        let slot = seat.publish_slot_key(tag).unwrap();
        published.push(hex::encode(slot.encode().unwrap()));
        members.push((seat.commitment(), slot));
        verifier_keys.push((seat.commitment(), seat.auth_pk_bytes().to_vec()));
        schedules.push(Schedule {
            commitment: hex::encode(seat.commitment_bytes_56()),
            auth_pk: hex::encode(seat.auth_pk_bytes()),
        });
        let daemon = rt
            .block_on(spawn_daemon_with_local_names(cfg, n.m().clone(), Some(seat)))
            .unwrap();
        servers.push(daemon);
    }
    let params = committee.public;
    // This fixture puts the gateway in front of an independent set of three
    // leaf services. The operator-supplied URLs never come from the browser.
    let setup = Setup {
        authority: pk(&auth),
        lease: None,
        web: Some(directory::WebPolicy {
            threshold: 2, relay_hashes: profile_pins().iter().map(hex::encode).collect(),
            public_profile_roots: None, earliest: 1_765_151_700, latest: 1_765_152_300,
        }),
        threshold: 2,
        schedules,
        toprf_key_commit: hex::encode(params.key_commit()),
        params: hex::encode(params.to_bytes()),
    };
    let s = Seats {
        n: &n,
        servers,
        routes: Default::default(),
        params,
    };
    s.submit(Op::Configure {
        signature: sig(&auth, &setup.message(&scope)),
        setup,
    });
    let global = NameLocator::GlobalHandle { handle: "alice".into() };
    let owner = principal(7);
    // This directory has no V3 fee inbox. Check that distinct
    // HTTP quorums agree on the global capability. The paid registration
    // itself runs against the Lean vault in the node's shared_vault test.
    let first = s.keys(&s.pins(), &global, 1);
    let second = s.keys(&s.pins(), &global, 2);
    let params: Value = serde_json::from_slice(&s.call(0,"/params",None,200)).unwrap();
    assert_eq!(unhex(&params["ok"]["params"]),s.params.to_bytes());
    assert_eq!(params["ok"]["seats"].as_array().unwrap().len(),3);
    let proof = first.global.unwrap().authorize(&[3; 50]).unwrap();
    assert!(GlobalToken::verify(&s.params, &second.name_key, &[3; 50], &proof));
    assert!(!GlobalToken::verify(&s.params, &second.name_key, &[4; 50], &proof));
    let profile = NameLocator::WebAttested { origin: "api.oracle.example".into(), handle: "alice".into() };
    let keys = s.keys(&s.pins(), &profile, 5);
    let record = LivingPrincipalRecord {
        record_seq: 1,
        principal_pin: owner_pin(&owner),
        edge_label: Some("alice".into()),
        slots: vec![oblivious_naming::living::RoutedCapSlot::ShieldedPay {
            mlkem1024_ek_digest: [12; 32], fmd_detect_tag: [13; 32], pool_home: [14; 32],
        }],
    };
    let raw = seal_living_record(&keys.k_enc, &scope, &keys.name_key, 3, 0, 0, &record, [8; 24]).unwrap();
    let challenge = directory::web_challenge(&directory::locator_message(&scope, s.params.key_commit(), &raw).unwrap());
    let evidence = directory::WebProof {
        origin: "api.oracle.example".into(), handle: "alice".into(), tag: hex::encode(keys.web_tag.unwrap()),
        transcript: B64.encode(profile_get("/.well-known/dregg/alice.json", &challenge).to_wire_bytes()),
    };
    let op = Op::Register {
        record: hex::encode(&raw),
        signature: owner_sig(
            &owner,
            &registration_message(&scope, &raw, None),
            directory::OWNER_CONTEXT,
        ),
        attestation: Some(serde_json::to_string(&evidence).unwrap()),
        lease_payment: None,
    };
    // The seats can issue a token without the batch having room for a
    // web transcript. Check the first submission against an idle ledger.
    let seq = n.still().0;
    let state = n.see().state;
    if let Err(why) = s.try_submit(op) {
        assert_eq!(why, "the batch has no room left for it in its proof: send it for the next");
        let markets = n.get("/markets");
        let row = markets["venueProofs"].as_array().unwrap().iter().find(|r| r["venue"] == "directoryV2").unwrap();
        assert_eq!(row["proofMode"], "unproved");
        assert_eq!(n.still().0, seq);
        assert_eq!(n.see().state, state);
        return;
    }
    assert_eq!(s.read(&profile, 6), record);
    let policy =
        SilentPreOnboardPolicy::new(WebOrigin::Domain("api.oracle.example".into()), "bob-aurora", [85; 32]).unwrap();
    let web = NameLocator::WebAttested {
        origin: "api.oracle.example".into(),
        handle: "bob-aurora".into(),
    };
    let escrow = SilentPreOnboardEscrow::new(tag, 2, policy.claim_policy_commit(), members).unwrap();
    let seed = [27; 32];
    let (anchor, ciphertext) = escrow.seal_note_seed(&seed, SOL).unwrap();
    let gift = Gift::derive(&scope, &seed, SOL).unwrap();
    let gate = gift.gate;
    let note = gift.note.note().unwrap();
    let lock = Lock {
        gate: pk(&gate),
        incarnation: 0,
        tag: hex::encode(tag.encode()),
        policy: hex::encode(policy.claim_policy_commit()),
        ciphertext: hex::encode(&ciphertext),
        seed_commit: anchor.drgpool5_note_cm,
        published,
        note: gift.note,
        memo: gift.memo,
        expires_at: None,
    };
    assert_eq!(lock.anchor().unwrap().ct_da_digest, anchor.ct_da_digest);
    let invoice = lock
        .invoice(&scope, PoolEnv::of(n.m()).unwrap().unwrap().notes)
        .unwrap();
    n.deposit(&address_of(&invoice.address()), SOL);
    s.submit(Op::Lock {
        signature: sig(&gate, &lock.message(&scope)),
        lock: lock.clone(),
    });
    let web_keys = s.keys(&s.pins(), &web, 3);
    let key = web_keys.name_key;
    let claimant = principal(25);
    let dk = MlKem1024DecapsKey::keygen_from_seed(&[18; 32], &[39; 32]);
    let req = ModeEClaimRequest::build(
        lock.gate,
        0,
        &anchor,
        &policy,
        *dk.encapsulation_key(),
        owner_pin(&claimant),
    )
    .unwrap();
    let nf = req.claim_nullifier;
    let mut claim = Approval {
        gate: lock.gate,
        incarnation: 0,
        tag: lock.tag.clone(),
        policy: lock.policy.clone(),
        ek_r: hex::encode(req.ek_r),
        principal: owner_pin(&claimant),
        nf,
        ct_da_digest: anchor.ct_da_digest,
        note_cm: anchor.drgpool5_note_cm,
        policy_salt: policy.sender_salt,
        fact: req.zk_witness.notary_fact_digest,
        proof: B64.encode(&req.zk_witness.proof_bytes),
        name_key: hex::encode(key),
        web: directory::WebProof {
            origin: "api.oracle.example".into(), handle: "bob-aurora".into(),
            tag: hex::encode(web_keys.web_tag.unwrap()), transcript: String::new(),
        },
    };
    let msg = claim.message(&scope).unwrap();
    let transcript = profile_get("/.well-known/dregg/bob-aurora.json", &directory::web_challenge(&msg));
    claim.web.transcript = B64.encode(transcript.to_wire_bytes());
    let path = format!("/release/{}", hex::encode(nf));
    let missing = s.call(1, &path, Some(&[0; 3309]), 400);
    assert!(String::from_utf8_lossy(&missing).contains("no such outstanding certified approval"));
    s.submit(Op::Approve { claim });
    let digest = s.call(0, &format!("/approval/{}", hex::encode(nf)), None, 200);
    let signed = attest(85, APPROVAL_CTX, &digest);
    s.call(1, &path, Some(&attest(84, APPROVAL_CTX, &digest)), 400);
    let shares: Vec<_> = [1, 2]
        .map(|i| {
            let raw = s.call(i, &path, Some(&signed), 200);
            assert_eq!(s.call(i, &path, Some(&signed), 200), raw);
            let share = serde_json::from_slice::<Share>(&raw).unwrap();
            assert_eq!(share.seat, i as u32);
            share.open(&req).unwrap()
        })
        .into_iter()
        .collect();
    let keys: Vec<_> = verifier_keys.iter().map(|(c, k)| (*c, k.as_slice())).collect();
    let graduate = |v: &[ModeESealedShare]| {
        GraduatedClaimOutput::claim_and_graduate(&escrow, &anchor, &ciphertext, &req, &dk, &policy, &keys, v)
    };
    assert!(graduate(&shares[..1]).is_err());
    let output = graduate(&shares).unwrap();
    let recovered = Gift::derive(&scope, &output.drgpool5_note_seed, output.value).unwrap();
    let owner = claimant;
    let inst = n.inst;
    use custody::{Action, Devices, Opening, Request, Spec};
    use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};
    use panzk_zkvm::solana_squared::pq_wallet::{DeviceKeys, WALLET_CTX};
    use wallet_authority::{
        anonymous_recovery::{Enrollment, GuardianBook, Pqtr16Proof},
        recovery::clock_event,
        Gate,
    };
    let signers = [30u8, 31, 32, 33].map(|i| ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([i; 32])));
    let public = signers
        .each_ref()
        .map(|sk| sk.verifying_key().encode().as_slice().to_vec());
    let ids = public
        .each_ref()
        .map(|k| hex::encode(DeviceKeys::default().add(k).unwrap()));
    let devices = |i: usize| Devices {
        keys: vec![ids[i].clone()],
        need: [1; 3],
    };
    let blank = |member| Commitment {
        member,
        chain_id: 7,
        epoch: 12,
        count: 0,
        root: [0; 32],
    };
    let clock = Master::from_secret([101; 32].into());
    let tags: Vec<_> = (0..4).map(|lane| clock_event(&blank(101), lane)).collect();
    let epoch = clock.commit(101, &tags).unwrap();
    let shop = [71; 32];
    let mut spec = Spec {
        name_key: hex::encode(key),
        principal: owner_pin(&owner),
        number: 1,
        devices: devices(0),
        poster: ids[2].clone(),
        witnesses: vec![ids[3].clone()],
        need_witnesses: 1,
        guardian_root: String::new(),
        clocks: vec![hex::encode(encode_schedule_commitment_56(&epoch.commitment()))],
        need_clocks: 1,
        tick: 1,
        delay: 2,
        window: 3,
        freeze_for: 2,
        vetoes: 1,
        pinned: vec![shop],
        haven: [72; 32],
        caps: [100_000, 200_000, 800_000_000],
        drawdown_bps: 1000,
    };
    let mut draft = spec.enrollment_charter(&inst).unwrap();
    let enrollment = Enrollment::new(&draft, &Gate::threshold(2, 8).unwrap()).unwrap();
    // Each guardian is sent the wallet's home and commits under it. It releases by that home.
    let invitation = enrollment.invitation();
    let guardians: [_; 8] = std::array::from_fn(|i| {
        let member = i as u32 + 10;
        let mut book = GuardianBook::new(Master::from_secret([member as u8; 32].into()), member);
        (book.enroll(&invitation).unwrap(), book.release(&invitation.home, 0).unwrap())
    });
    let tree = enrollment
        .finish(&mut draft, guardians.each_ref().map(|g| g.0))
        .unwrap();
    spec.guardian_root = hex::encode(draft.anonymous_guardians.unwrap().guardian_policy_root);
    let (charter, initial) = spec.wallet(&inst).unwrap();
    let home = charter.solana.unwrap();
    let record = LivingPrincipalRecord {
        principal_pin: output.principal.principal_pin,
        record_seq: 1,
        edge_label: Some("bob-aurora".into()),
        slots: vec![spec.route(&inst).unwrap()],
    };
    let raw = seal_living_record(&web_keys.k_enc, &scope, &key, 3, 1, 0, &record, [55; 24]).unwrap();
    let msg = registration_message(&scope, &raw, Some(&nf));
    let graduation = |discovery| Op::Graduate {
        nf,
        record: hex::encode(&raw),
        signature: owner_sig(&owner, &msg, directory::OWNER_CONTEXT),
        discovery,
        gate_sig: sig(
            &recovered.gate,
            &digest50_framed(b"solana-squared.graduate/v2", &[&msg, &lock.message(&scope)]),
        ),
    };
    let mut damaged = recovered.discovery.clone();
    damaged.ciphertext_hex = "00".repeat(damaged.ciphertext_hex.len() / 2);
    let before = s.pins();
    let bad = n.refused("malformed gift discovery", |_| MempoolAction::NameV2 {
        tx_hex: hex::encode(graduation(damaged.clone()).encode()),
    });
    assert!(bad.contains("missing or incorrect invoice memo"), "{bad}");
    assert_eq!(before, s.pins());
    s.submit(graduation(recovered.discovery.clone()));
    assert_eq!(s.read(&web, 4), record);
    s.call(1, &path, Some(&signed), 400);
    let recipient = Notes {
        sk: recovered.spend,
        wallet: recovered.wallet,
    };
    let (notes, _) = recipient.find(&ask("GET", &format!("{}/state", n.gateway), None).unwrap());
    assert_eq!(notes.len(), 1);
    assert_eq!(notes[0].1.note, note);
    let duplicate = n.refused("duplicate graduation", |_| MempoolAction::NameV2 {
        tx_hex: hex::encode(graduation(recovered.discovery.clone()).encode()),
    });

    assert!(duplicate.contains("not approved or already swept"), "{duplicate}");
    let request = |action, before| Request {
        spec: spec.clone(),
        before,
        action,
        public_keys: vec![],
        approvals: vec![],
        witnesses: vec![],
    };
    let post = |r: Request| {
        let v = n.post("/custody", &serde_json::to_value(r).unwrap())?;
        n.still();
        let opening: Opening = serde_json::from_value(v["state"].clone()).unwrap();
        let mut state = initial.clone();
        opening.apply(&mut state).unwrap();
        let expected = wide(&step::short(&state.commitment()));
        assert_eq!(n.shown(&key_of(&home)).account.as_vk().unwrap().commitment, expected);
        Ok::<Opening, String>(opening)
    };
    let create = Action::Create {
        signature: owner_sig(&owner, &spec.creation_message(&inst), directory::OWNER_CONTEXT),
    };
    let mut view = post(request(create, None)).unwrap();
    n.deposit(&home, SOL);
    let mut take = |action: Action, ok: bool| {
        let mut r = request(action, Some(view.clone()));
        let mut before = initial.clone();
        view.apply(&mut before).unwrap();
        let msg = before.signing_digest(&charter, &r.turn().unwrap()).unwrap();
        let mut sign = |i: usize| {
            r.public_keys.push(hex::encode(&public[i]));
            (
                0u8,
                hex::encode(
                    signers[i]
                        .sign_deterministic(&msg, WALLET_CTX)
                        .unwrap()
                        .encode()
                        .as_slice(),
                ),
            )
        };
        match &r.action {
            Action::OpenAnonymous { .. } => r.approvals.push(sign(2)),
            Action::Finish => r.witnesses.push(sign(3)),
            Action::Hot { .. } => r.approvals.push(sign(if ok { 1 } else { 0 })),
            _ => {}
        }
        if ok {
            view = post(r).unwrap();
        } else {
            let expected = match r.action {
                Action::OpenAnonymous { .. } => Some("invalid PQTR16 guardian proof"),
                Action::Finish => Some("its time has not come"),
                _ => None,
            };
            let old = n.see().state;
            let Err(e) = post(r) else { panic!("accepted refused custody turn") };
            if let Some(reason) = expected { assert!(e.contains(reason), "{e}"); }
            assert_eq!(n.see().state, old);
        }
    };
    let pay = |amount: u64| {
        let mut m = vec![1, 0, 0, 3];
        m.extend(home);
        m.extend(shop);
        m.extend([0; 32]);
        m.extend([0x5a; 32]);
        m.extend([1, 2, 2, 0, 1, 12]);
        m.extend(2u32.to_le_bytes());
        m.extend(amount.to_le_bytes());
        hex::encode(m)
    };
    // The request and its opening are one turn of the poster. The proof is for the keys it brings.
    let releases = [0u8, 3].map(|i| (i, guardians[i as usize].1.clone()));
    let open = |from: usize, to: usize| {
        let wallet_authority::Turn::OpenAnonymous { keys, .. } = request(
            Action::OpenAnonymous {
                devices: devices(from),
                proof: String::new(),
            },
            None,
        )
        .turn()
        .unwrap() else {
            unreachable!()
        };
        let p = Pqtr16Proof::prove(&charter, 0, 0, &keys, &tree, &releases).unwrap();
        Action::OpenAnonymous {
            devices: devices(to),
            proof: hex::encode(&p.proof),
        }
    };
    let descriptor = dsig_slab::slab_circuit::LoadedSlabCircuit::from_slbc_bytes(include_bytes!(
        "../../../../../dreggference/crates/oblivious-naming/artifacts/pqtr16_guardian_recovery_v1.slbc"
    )).unwrap();
    assert!(descriptor.pub_io_words().iter().copied().eq(0..15));
    let mut exposed = serde_json::to_value(open(1, 1)).unwrap();
    assert!(exposed.get("nullifier").is_none() && exposed.get("nullifiers").is_none());
    exposed["active_mask"] = serde_json::json!(9);
    assert!(serde_json::from_value::<Action>(exposed).is_err());
    // A proof made for other keys opens nothing. The accepted one takes lane zero,
    // after which the same proof is for a lane the seat has left.
    take(open(0, 1), false);
    take(open(1, 1), true);
    take(open(1, 1), false);
    let tick = |time: u64| Action::Tick {
        time,
        releases: vec![(
            0,
            hex::encode(clock.release(&epoch, tags[time as usize]).unwrap().encode().unwrap()),
        )],
    };
    take(tick(1), true);
    take(Action::Finish, false);
    take(tick(2), true);
    take(Action::Finish, true);
    n.l1.airdrop_rpc(&shop, RENT).unwrap();
    let was = n.balances(&[shop]);
    take(Action::Hot { message: pay(15_000) }, false);
    assert_eq!(n.shown(&key_of(&home)).lamports, SOL);
    assert_eq!(n.balances(&[shop]), was);
    take(Action::Hot { message: pay(15_000) }, true);
    n.paid_out(n.still().0 - 1, &[(shop, 15_000)], &was);
    assert_eq!(n.balances(&[shop]), [was[0] + 15_000]);
    assert_eq!(view.key_epoch, 1);
    assert_eq!(view.devices.keys, devices(1).keys);
    assert!(view.claim.is_none());
    // Of the three openings sent, the accepted one alone took a lane.
    assert_eq!(view.requests, 1);
    assert_eq!(n.shown(&key_of(&home)).lamports, SOL - 15_000 - 5_000);
    for daemon in s.servers {
        rt.block_on(daemon.shutdown());
    }
}

/// Force a v2 record through the seven-opcode L1 program. Read each part
/// back from its actual inbox account and restart the reader at the gap.
#[test]
fn vault_node_multipart_registration_and_duplicate_receipt() {
    use oblivious_naming::forced::upload;
    use solana_squared_node::book::names_of;
    use solana_squared_node::cli::bootstrap_l1_with_verifier;
    use solana_squared_node::l1::clean::Kind as InboxKind;
    use solana_squared_node::names::{Names, Outcome};
    use solana_squared_node::vault_program;

    let dir = tempfile::tempdir().unwrap();
    let mut cluster = generate_cluster_configs(&KeygenOptions {
        pool: false, custody: true, execution: L1ExecutionKind::in_room("open"),
        max_seqs: 4, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let m = &mut cluster.manifest;
    // Only the input prefix is submitted on L1. There is no proof of
    // settlement in this test, so give the two verifier slots distinct pins.
    let p = m.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit, p.epoch_key_hash) = ([0x77; 32], [0xe3; 32], [0x5e; 32]);
    let program = vault_program::of(m, None).unwrap();
    assert_eq!(&program[..], fs::read(custody_program()).unwrap());
    let checker = fs::read(Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../dsig-v2/crates/dsig-lastproof/artifacts/wired-9.so")).unwrap();
    let l1 = bootstrap_l1_with_verifier(m, &program, &cluster.keys_dir, Some(&checker)).unwrap();
    let mut pair = Pair::new(m, dir.path());
    let scope = Names::scope(&pair.member.inst);
    let auth = load_ed25519_signing_key(cluster.keys_dir.join("authority.key")).unwrap();
    let setup = Setup {
        authority: pk(&auth), lease: None, web: None,
        toprf_key_commit: hex::encode([0; 50]), params: String::new(), threshold: 0, schedules: vec![],
    };
    let configure = Op::Configure { signature: sig(&auth, &setup.message(&scope)), setup };
    let init = MempoolAction::Name { tx_hex: hex::encode(configure.encode()) };
    let owner = principal(7);
    let record = LivingPrincipalRecord { record_seq: 1, principal_pin: owner_pin(&owner), edge_label: None, slots: vec![] };
    let scope_proof = NameLocator::ScopedPublic { owner_root: owner_pin(&owner), path: "pay".into() }
        .scope_opening().unwrap();
    let raw = seal_living_record(&[6; 32], &scope, &scope_proof.key(), 1, 0, 0, &record, [8; 24]).unwrap();
    let message = registration_message(&scope, &raw, None);
    let register = Op::Register {
        record: hex::encode(&raw),
        signature: owner_sig(&owner, &message, directory::OWNER_CONTEXT) + &hex::encode(scope_proof.prove(&message)),
        attestation: None,
        lease_payment: None,
    };
    let (id, mut parts) = upload(&register.encode()).unwrap();
    assert!(parts.len() > 2);
    parts[1..].reverse();
    let initial = l1.head().unwrap().total;
    assert_eq!(initial, 0);
    let mut next = initial;
    let mut append = || parts.iter().map(|part| {
        l1.enqueue(InboxKind::EpochEnvelope, [8; 32], 0, None, part, None).unwrap();
        let posted = l1.inbox_record(next).unwrap();
        assert_eq!((posted.seq, posted.amount, &posted.payload), (next, 0, part));
        next += 1;
        posted.wire().to_entry().unwrap()
    }).collect::<Vec<_>>();
    let entries = append();
    let (last, prefix) = entries.split_last().unwrap();
    let first = pair.batch(prefix, vec![init]);
    first.results[0].as_ref().unwrap();
    assert!(names_of(&first.data).unwrap().ordered.is_empty());
    let frame = first.root_public_frame(&l1, None).unwrap();
    assert_eq!(frame.statement.consumed_to, prefix.len() as u64);
    assert_eq!(frame.statement.consumed_inbox_chain, l1.inbox_record(prefix.len() as u64 - 1).unwrap().chain);
    let pins = |p: &Pair| {
        let names = &p.state.names;
        Pins::read(&names.v2_metadata(true).unwrap(), &scope, &names.mail().0).unwrap()
    };
    let empty = pins(&pair);
    let complete = pair.batch(std::slice::from_ref(last), vec![]);
    let published = names_of(&complete.data).unwrap();
    assert_eq!(published.ordered, [(id, Outcome::Done)]);
    assert_eq!(published.v2_ops, [register.encode()]);
    let sealed = pins(&pair);
    assert_ne!(empty.descriptor, sealed.descriptor);
    let duplicate = pair.batch(&append(), vec![]);
    assert_eq!(names_of(&duplicate.data).unwrap().ordered, [(id, Outcome::Refused)]);
    assert_eq!(pair.state.ledger.inbox, 2 * parts.len() as u64);
    assert_eq!(pair.state.ledger.inbox, l1.head().unwrap().total);
    assert_ne!(complete.header.post_state, duplicate.header.post_state);
}

/// Exercises `localnet up --directory` end-to-end on a live proof-settled (`L1ZkProof`) localnet:
/// 1. Verifies `Op::Configure` settled on Solana L1 (`l1_seq > 0`), `GET /node/names` serves a
///    priced `v2` directory (`1,000,000` lamports to dedicated `keys/directory-treasury.key`),
///    `GET /node/state` exposes `directoryV2` (`unproved` before the edit book), and `front`
///    serves `GET /node/names/v2/params`, `POST /node/names/v2/ticket`, and `POST /node/names/v2/blind-eval`
///    across 3 live committee seats producing an authenticated `directoryQuote`, blind shares, and
///    2,420-byte ML-DSA-44 receipts.
/// 2. Verifies the resulting multi-part `leaseUpload` from those live seats enqueues via `OP_ENQUEUE`
///    on a separate Lean V3 custody vault (`vault_node.so` + `Pair`, batches applied directly without
///    a settlement proof), registering mode-2 `@alice` and crediting `1,000,000` lamports to `treasury`.
#[test]
fn localnet_directory_flag_serves_priced_quote_evaluates_toprf_and_registers_paid_handle() {
    use panzk_zkvm::solana_squared::{NATIVE, net as ledger_net};
    use solana_squared_node::book::names_of;
    use solana_squared_node::cli::{
        DIRECTORY_EPOCH, DIRECTORY_LEASE_LAMPORTS, DIRECTORY_LEASE_SLOTS, bootstrap_l1_with_verifier,
    };
    use solana_squared_node::config::load_secret_32;
    use solana_squared_node::l1::clean::Kind as InboxKind;
    use solana_squared_node::names::{Names, Outcome};
    use solana_squared_node::vault_program;
    use std::process::{Child, Command, Stdio};

    struct FrontProc {
        child: Child,
        node_url: String,
    }
    impl Drop for FrontProc {
        fn drop(&mut self) {
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }

    let dir = tempfile::tempdir().unwrap();
    let net_dir = dir.path().join("net");
    let net = Net::of(
        std::thread::scope(|s| {
            s.spawn(|| {
                localnet_up(&LocalnetOptions {
                    directory: true,
                    provers: 1,
                    pool: false,
                    relays: Some(0),
                    base_port: free_ports(),
                    max_seqs: 16,
                    program: Some(vault_program()),
                    binary: Some(env!("CARGO_BIN_EXE_solana-squared").into()),
                    ..LocalnetOptions::new(&net_dir)
                })
            })
            .join()
            .unwrap()
        })
        .unwrap(),
        dir,
    );

    // Put a real `front` proxy in front of light-client (same topology as `scripts/browser-network.mjs`).
    let front_dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(front_dir.path().join("web")).unwrap();
    fs::write(front_dir.path().join("web/index.html"), "<!doctype html>").unwrap();
    let front_bind = format!("127.0.0.1:{}", free_ports());
    let front_toml = front_dir.path().join("front.toml");
    fs::write(
        &front_toml,
        format!(
            "bind_addr = {front_bind:?}\nweb_root = {:?}\nnode = {:?}\nothers = [{:?}]\nsequencer = {:?}\n\
             [limits]\nlooks = 100000\nactions = 100000\nall_actions = 100000\nqueries = 100000\nall_queries = 100000\n",
            front_dir.path().join("web"),
            net.gateway,
            net.sequencer,
            net.sequencer,
        ),
    )
    .unwrap();
    let front_proc = FrontProc {
        child: Command::new(env!("CARGO_BIN_EXE_solana-squared"))
            .args(["front", "--config"])
            .arg(&front_toml)
            .stdout(Stdio::null())
            .spawn()
            .unwrap(),
        node_url: format!("http://{front_bind}/node"),
    };
    until("front proxy health", || {
        ureq::get(&format!("{}/health", front_proc.node_url)).call().ok().map(drop)
    });
    let front = &front_proc.node_url;

    // 1. Verify Op::Configure settled on Solana L1, dedicated treasury key, GET /names, GET /state (venueProofs), and GET /names/v2/params through front.
    let status_view = ask("GET", &format!("{front}/status"), None).unwrap();
    assert!(num(&status_view["l1_seq"]) > 0, "Op::Configure must settle on Solana L1 before localnet_up returns: {status_view}");
    let treasury = SigningKey::from_bytes(&load_secret_32(net.of.dir.join("keys/directory-treasury.key")).unwrap())
        .verifying_key()
        .to_bytes();
    let authority = net.m().authority_pubkey().unwrap();
    let payer = SigningKey::from_bytes(&load_secret_32(net.of.dir.join("keys/payer.key")).unwrap())
        .verifying_key()
        .to_bytes();
    assert_ne!(treasury, authority);
    assert_ne!(treasury, payer);

    let names_view = ask("GET", &format!("{front}/names"), None).unwrap();
    assert!(!names_view["v2"].is_null(), "GET /names must expose non-null v2");
    assert_eq!(names_view["v2"]["lease"]["lamports"], json!(DIRECTORY_LEASE_LAMPORTS.to_string()));
    assert_eq!(names_view["v2"]["lease"]["slots"], json!(DIRECTORY_LEASE_SLOTS.to_string()));
    assert!(names_view["v2"]["lease"]["graceSlots"].is_string(), "lease must expose graceSlots: {names_view}");
    assert_eq!(names_view["v2"]["lease"]["treasury"], json!(treasury.to_vec()));
    assert_eq!(names_view["v2"]["epoch"], json!(DIRECTORY_EPOCH));
    assert!(
        names_view["boundFrame"]["dirAuthority"].is_string()
            && names_view["boundFrame"]["directory"].is_string()
            && names_view["boundFrame"]["meta"].is_string(),
        "GET /names on bound L1ZkProof directory must expose boundFrame: {names_view}"
    );

    let state_view = ask("GET", &format!("{front}/state"), None).unwrap();
    let dir_addr = hex::encode(address_of(&solana_squared_node::names::account()));
    let dir_row = state_view["venueProofs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["venue"] == "directoryV2")
        .expect("venueProofs must include directoryV2");
    assert_eq!(dir_row["address"], json!(dir_addr));
    assert_eq!(dir_row["l1Proved"], json!(true));
    assert_eq!(
        dir_row["proofMode"],
        json!("l1_proof"),
        "bound L1ZkProof directory must report directoryV2 proofMode=l1_proof: {dir_row}"
    );

    let params_view = ask("GET", &format!("{front}/names/v2/params"), None).unwrap();
    assert!(
        params_view["boundFrame"]["dirAuthority"].is_string(),
        "GET /names/v2/params on bound L1ZkProof directory must expose boundFrame: {params_view}"
    );
    let params_bytes = unhex(&params_view["params"]);
    let pin_hex = params_view["v2"]["toprfKeyCommit"].as_str().unwrap().to_string();
    let pin = unhex(&params_view["v2"]["toprfKeyCommit"]);
    assert_eq!(pin.len(), 50);
    let seats_json = params_view["seats"].as_array().unwrap();
    assert_eq!(seats_json.len(), 4);
    for (i, seat) in seats_json.iter().enumerate() {
        assert_eq!(seat["id"], json!(i));
        assert_eq!(seat["path"], json!("/names/v2/blind-eval"));
    }

    // Verify authenticated `directoryQuote` via the browser WASM desk engine (`solana2_names::Desk`).
    let mut quote_desk = solana2_names::Desk::default();
    let net_inst_hex = hex::encode(&wide(&net.inst)[..32]);
    let (quote, _) = quote_desk
        .call(
            &serde_json::to_vec(&json!({
                "v2": {
                    "terms": {
                        "instance": net_inst_hex,
                        "lettersChain": params_view["letters_chain_hex"],
                        "v2": params_view["v2"],
                    }
                }
            }))
            .unwrap(),
            &params_bytes,
        )
        .unwrap();
    assert_eq!(quote["committee"], json!(pin_hex));
    assert_eq!(quote["lamports"], json!(DIRECTORY_LEASE_LAMPORTS.to_string()));
    assert_eq!(quote["slots"], json!(DIRECTORY_LEASE_SLOTS.to_string()));
    assert_eq!(quote["treasury"], json!(hex::encode(treasury)));
    assert_eq!(quote["threshold"], json!(3));
    assert_eq!(quote["total"], json!(4));

    // 2. Stand up the Lean V3 custody vault (`vault_node.so`) with the EXACT TOPRF setup & priced lease
    //    dealt by `localnet_up --directory`, then run blind TOPRF + certification LIVE through `front`
    //    across the 3 started committee seats and register a paid mode-2 `@alice` handle.
    let v3_dir = tempfile::tempdir().unwrap();
    let mut v3_cluster = generate_cluster_configs(&KeygenOptions {
        pool: false,
        custody: true,
        execution: L1ExecutionKind::in_room("open"),
        max_seqs: 32,
        max_rounds: 1,
        ticket_bits: 0,
        ..KeygenOptions::new(v3_dir.path().join("net"))
    })
    .unwrap();
    let vm = &mut v3_cluster.manifest;
    let vp = vm.custody.as_mut().unwrap();
    (vp.batch_circuit, vp.escape_circuit, vp.epoch_key_hash) = ([0x77; 32], [0xe3; 32], [0x5e; 32]);
    let v3_program = vault_program::of(vm, None).unwrap();
    let checker = fs::read(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../dsig-v2/crates/dsig-lastproof/artifacts/wired-9.so"),
    )
    .unwrap();
    let l1 = bootstrap_l1_with_verifier(vm, &v3_program, &v3_cluster.keys_dir, Some(&checker)).unwrap();
    let mut pair = Pair::new(vm, v3_dir.path());
    let v3_inst_hex = hex::encode(&wide(&pair.member.inst)[..32]);
    let v3_scope = Names::scope(&pair.member.inst);
    let v3_auth = load_ed25519_signing_key(v3_cluster.keys_dir.join("authority.key")).unwrap();
    let mut setup: Setup = serde_json::from_slice(&fs::read(net.of.dir.join("keys/directory/setup.json")).unwrap()).unwrap();
    setup.authority = pk(&v3_auth);
    let configure = Op::Configure { signature: sig(&v3_auth, &setup.message(&v3_scope)), setup };
    pair.batch(&[], vec![MempoolAction::Name { tx_hex: hex::encode(configure.encode()) }]).results[0]
        .as_ref()
        .unwrap();

    // Live browser blind-TOPRF + ML-DSA-44 receipt certification through `<front>/node` -> light-client -> committee-0..2.
    let post_octets = |path: &str, body: &[u8]| -> Vec<u8> {
        let (code, res) = http("POST", &format!("{front}{path}"), &[], Some(body));
        let mut out = Vec::new();
        res.into_reader().read_to_end(&mut out).unwrap();
        assert_eq!(code, 200, "POST {path} failed ({code}): {}", String::from_utf8_lossy(&out));
        out
    };
    let mut desk = solana2_names::Desk::default();
    let mut desk_call = |op: Value, data: &[u8]| -> (Value, Vec<u8>) {
        desk.call(&serde_json::to_vec(&json!({ "v2": op })).unwrap(), data).unwrap()
    };
    let chosen: [u8; 3] = [0, 1, 2];
    let mask: u16 = chosen.iter().fold(0u16, |m, &i| m | (1u16 << i));
    let (_, owner_pk) = desk_call(json!({ "ticket": { "random": hex::encode([0x11; 32]), "seats": [0, 1, 2] } }), &[]);
    let mut ticket_body = pin.clone();
    ticket_body.extend_from_slice(&mask.to_le_bytes());
    ticket_body.extend_from_slice(&owner_pk);
    let grant = post_octets("/names/v2/ticket", &ticket_body);

    let (_, blind_req) = desk_call(
        json!({
            "begin": {
                "instance": v3_inst_hex,
                "locator": { "kind": "GlobalHandle", "handle": "alice" },
                "random": hex::encode([0x22; 32]),
                "committee": pin_hex,
                "grant": hex::encode(&grant),
            }
        }),
        &params_bytes,
    );
    let mut shares = Vec::new();
    for id in chosen {
        let mut body = pin.clone();
        body.push(id);
        body.push(0); // hop 0 -> gateway forwards hop 1 to committee-{id}
        body.extend_from_slice(&blind_req);
        let reply = post_octets("/names/v2/blind-eval", &body);
        assert_eq!((reply[8], reply[9]), (id, 0));
        shares.extend_from_slice(&reply);
    }
    let (issue_step, issue_bytes) = desk_call(json!({ "issue": { "random": hex::encode([0x33; 32]) } }), &shares);
    assert_eq!(issue_step["step"], json!("certify"), "{issue_step}");
    let mut receipts = Vec::new();
    for id in chosen {
        let mut body = pin.clone();
        body.push(id);
        body.push(0);
        body.extend_from_slice(&issue_bytes);
        let receipt = post_octets("/names/v2/blind-eval", &body);
        assert_eq!(receipt.len(), 2420);
        receipts.extend_from_slice(&receipt);
    }
    let (cert_step, _) = desk_call(json!("certified"), &receipts);
    assert_eq!(cert_step["step"], json!("ready"), "{cert_step}");

    let job = oblivious_naming::job::Job {
        secret: [0x44; 32],
        random: [0x55; 32],
        scope: v3_scope,
        guardians: [0; 32],
        replaces: None,
        account: [0x66; 32],
        solana: [0x77; 32],
        payment: [0x88; 1584],
        name: "alice".into(),
    };
    let meta = serde_json::to_vec(&json!({
        "slot": "0",
        "expiry": "500",
        "mode": "global_handle",
        "toprfKeyCommit": pin_hex,
    }))
    .unwrap();
    let mut reg_body = b"DRGNV2J1".to_vec();
    reg_body.extend_from_slice(&(meta.len() as u32).to_le_bytes());
    reg_body.extend_from_slice(&meta);
    reg_body.extend_from_slice(&job.to_bytes());
    let (_, signed_bytes) = desk_call(json!("register"), &reg_body);
    let signed: Value = serde_json::from_slice(&signed_bytes).unwrap();
    let name_key: [u8; 50] = unhex(&signed["nameKey"]).try_into().unwrap();
    let upload_id: Hash = unhex(&signed["leaseUpload"]["id"]).try_into().unwrap();
    let parts = signed["leaseUpload"]["parts"].as_array().unwrap();
    assert!(parts.len() > 1);

    for (i, part) in parts.iter().enumerate() {
        let payload = unhex(part);
        let fee = if i == 0 { DIRECTORY_LEASE_LAMPORTS } else { 0 };
        l1.enqueue(InboxKind::EpochEnvelope, treasury, fee, None, &payload, None).unwrap();
        let posted = l1.inbox_record(i as u64).unwrap();
        let entry = posted.wire().to_entry().unwrap();
        let settled = pair.batch(std::slice::from_ref(&entry), vec![]);
        let done = i + 1 == parts.len();
        let ordered = names_of(&settled.data).unwrap().ordered;
        if done {
            assert_eq!(ordered, [(upload_id, Outcome::Done)]);
        } else {
            assert!(ordered.is_empty(), "part {i} should not complete before final part");
        }
    }
    assert_eq!(
        ledger_net(&pair.state.ledger.get(&key_of(&treasury)).unwrap().holds(), NATIVE),
        i128::from(DIRECTORY_LEASE_LAMPORTS),
    );
    let settled_meta = pair.state.names.v2_metadata(true).unwrap();
    assert_eq!(settled_meta["count"], json!(1));
    let raw_rec = unhex(&settled_meta["records"][0]);
    let hdr = CompactRecordHeaderRow::from_bytes(&raw_rec[..COMPACT_RECORD_ROW_BYTES]).unwrap();
    assert_eq!((hdr.mode_tag, hdr.name_key, hdr.record_seq, hdr.lease_expiry), (2, name_key, 1, 500));
    Pins::read(&settled_meta, &v3_scope, &pair.state.names.mail().0).unwrap();
}
