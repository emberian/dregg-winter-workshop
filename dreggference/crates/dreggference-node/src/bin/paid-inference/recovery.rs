//! Claim preparation is independent of the buyer and GGUF. Offline reconciliation
//! authenticates the buyer's already issued decision from both private journals.
use super::*;
use base64::{engine::general_purpose::STANDARD, Engine};
use dreggference_node::{
    bonsai_engine::meter::{InferenceMeter, WorkerMeter},
    chain::payword::{sbf_key_digest, Route},
    paid_service::SettlementPackage,
};
use dreggference_sdk::dreggfi_router::WalletPublicDescriptor;
use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms as Terms;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use panzk_passkey::prf_custody::FaceIdPrfCustody;
use panzk_passkey_wasm::pool5::{Pool5WalletDescriptor, POOL5_DESCRIPTOR_LEN};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    version: u8,
    scope: Word,
    asset: Word,
    program: Word,
    pool_id: Word,
    verifier: Word,
    payword_vk: Word,
    pay_root: Word,
    payee_owner_root: Word,
    payer_refund_owner_root: Word,
    channel_secret: Word,
    channel_salt: Hex<24>,
    commitment: Word,
    note_preimage: Hex<135>,
    amount: String,
    max_ticks: String,
    unit_price: String,
    expiry_slot: String,
}
impl Drop for Request {
    fn drop(&mut self) {
        self.channel_secret.0.zeroize();
        self.channel_salt.0.zeroize();
        self.note_preimage.0.zeroize();
    }
}
impl Request {
    fn recover_worker(&self, terms: Terms, path: &Path) -> Result<WorkerMeter> {
        WorkerMeter::open(
            self.scope.0,
            self.commitment.0,
            self.asset.0,
            terms.payee_owner_root,
            terms.unit_price,
            terms,
            &self.channel_secret.0,
            self.channel_salt.0,
            WorkerJournal::Resume(path),
        )
        .map_err(|_| "worker journal unavailable, damaged or already open".into())
    }

    fn terms(&self, expected: Word) -> Result<Terms> {
        let number = |s: &str| s.parse::<u64>().map_err(|_| "bad wallet amount");
        let t = Terms {
            pay_root: self.pay_root.0,
            max_ticks: number(&self.max_ticks)?,
            unit_price: number(&self.unit_price)?,
            expiry_slot: number(&self.expiry_slot)?,
            payee_owner_root: self.payee_owner_root.0,
            payer_refund_owner_root: self.payer_refund_owner_root.0,
        };
        let amount = number(&self.amount)?;
        if self.version != 1
            || t.max_ticks > POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64
            || amount == 0
            || t.max_ticks.checked_mul(t.unit_price) != Some(amount)
            || self.payword_vk.0 != sbf_key_digest()
        {
            return Err("wrong channel parameters or deployment key".into());
        }
        let note = t.channel_note(
            self.asset.0,
            amount,
            &self.channel_secret.0,
            self.channel_salt.0,
        );
        if note.preimage() != self.note_preimage.0
            || note.commitment() != expected.0
            || self.commitment.0 != expected.0
        {
            return Err("request differs from wallet reservation".into());
        }
        Ok(t)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Recipient {
    pk_prf: Word,
    guardian_policy_root: Word,
    dir_id: Word,
    ek_1024: Hex<1568>,
}
/// Public contact exported with approval by Cipherclerk. Treat the transfer
/// channel as private. Only the lease determines which owner may be paid.
#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct SelectedContact {
    format: String,
    raw_base64: String,
    owner_root5: Word,
    pool_scope: Word,
}
impl SelectedContact {
    fn recipient(&self, scope: [u8; 32], owner: [u8; 32]) -> Result<WalletPublicDescriptor> {
        if self.format != "drg-pool5-descriptor-v1"
            || self.pool_scope.0 != scope
            || self.owner_root5.0 != owner
            || self.raw_base64.len() != POOL5_DESCRIPTOR_LEN.div_ceil(3) * 4
        {
            return Err("contact does not match the funded refund owner and pool".into());
        }
        let bytes = STANDARD
            .decode(&self.raw_base64)
            .map_err(|_| "invalid contact encoding")?;
        let d =
            Pool5WalletDescriptor::decode(&bytes).map_err(|_| "invalid receiving descriptor")?;
        if d.owner_root != owner || d.receive_precommit != owner {
            return Err("contact has a different refund destination".into());
        }
        Ok(WalletPublicDescriptor {
            pk_prf: d.pk_prf,
            guardian_policy_root: d.guardian_policy_root,
            owner_root: owner,
            dir_id: d.dir_id,
            ek_1024: d.ek_1024,
        })
    }
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Wallet {
    version: u8,
    request: PathBuf,
    opening: PathBuf,
    output: PathBuf,
    rpc_url: String,
    min_slot: u64,
    first_index: u64,
    index: u64,
    scope: Word,
    expected_tick: Option<u64>,
    commitment: Word,
    prf: Word,
    guardian_policy_root: Word,
    vk: Word,
    recipient: Word,
    recipient_token: Option<Word>,
    collector_file: Option<PathBuf>,
    worker_journal: Option<PathBuf>,
    buyer: Option<Recipient>,
    buyer_contact: Option<SelectedContact>,
    tier: Option<String>,
}
impl Drop for Wallet {
    fn drop(&mut self) {
        self.prf.0.zeroize();
    }
}

pub(super) fn prepare(path: &Path, collect: bool) -> Result<()> {
    let w: Wallet = private_json(path)?;
    check_rpc(&w.rpc_url)?;
    if w.version != 1
        || w.prf.0 == [0; 32]
        || !w.request.is_absolute()
        || !w.opening.is_absolute()
        || !w.output.is_absolute()
        || w.output.try_exists().map_err(|_| "cannot check output")?
        || w.first_index >= 1 << 24
        || w.expected_tick.is_some() != collect
        || usize::from(w.collector_file.is_some()) + usize::from(w.worker_journal.is_some())
            != usize::from(collect)
        || w.worker_journal.as_ref().is_some_and(|p| !p.is_absolute())
        || w.collector_file.as_ref().is_some_and(|p| !p.is_absolute())
        || (!collect && (w.buyer.is_some() || w.buyer_contact.is_some()))
        || (w.buyer.is_some() && w.buyer_contact.is_some())
    {
        return Err(
            "expected private wallet, matching recovery mode and new absolute output".into(),
        );
    }
    let tier = match w.tier.as_deref() {
        Some("Everyday80") | None => SolanaSecurityTier::Everyday80,
        Some("Standard128") => SolanaSecurityTier::Standard128,
        _ => return Err("unknown proof tier".into()),
    };
    let r: Request = private_json(&w.request)?;
    let terms = r.terms(w.commitment)?;
    let o: Opening = private_json(&w.opening)?;
    if o.index != w.index
        || r.scope.0 != w.scope.0
        || o.version != 1
        || o.index >= 1 << 24
        || o.commitment.0 != w.commitment.0
    {
        return Err("wrong wallet opening".into());
    }
    let path: [QuadStep; POOL5_QUAD_DEPTH] = std::array::from_fn(|i| QuadStep {
        position: ((o.index >> (2 * i)) & 3) as u8,
        siblings: o.siblings[i].map(|x| x.0),
    });
    let custody = FaceIdPrfCustody::from_prf_secret(w.prf.0).map_err(|_| "invalid wallet")?;
    let guardian = w.guardian_policy_root.0;
    let owner = custody.owner_root(&guardian);
    if owner
        != if collect {
            terms.payee_owner_root
        } else {
            terms.payer_refund_owner_root
        }
    {
        return Err("wrong wallet for requested output".into());
    }
    let me = WalletPublicDescriptor {
        pk_prf: custody.pk_prf(),
        guardian_policy_root: guardian,
        owner_root: owner,
        dir_id: custody.dir_id(),
        ek_1024: *custody.mlkem1024_encapsulation_key(),
    };
    let pool = FundingPool {
        program: Address::new_from_array(r.program.0),
        pool_id: r.pool_id.0,
        scope: r.scope.0,
        asset: r.asset.0,
        verifier: Address::new_from_array(r.verifier.0),
        payword_vk: sbf_key_digest(),
    };
    let route = Route {
        program: r.program.0,
        pool_id: r.pool_id.0,
        verifier: r.verifier.0,
        vk: w.vk.0,
        recipient: w.recipient.0,
        recipient_token: w.recipient_token.map(|x| x.0),
        memo_hash: [0; 32],
    };
    let buyer = if let Some(contact) = &w.buyer_contact {
        Some(contact.recipient(w.scope.0, terms.payer_refund_owner_root)?)
    } else {
        w.buyer.as_ref().map(|b| WalletPublicDescriptor {
            pk_prf: b.pk_prf.0,
            guardian_policy_root: b.guardian_policy_root.0,
            owner_root: terms.payer_refund_owner_root,
            dir_id: b.dir_id.0,
            ek_1024: b.ek_1024.0,
        })
    };
    if let Some(recipient) = &buyer {
        recipient
            .verify()
            .map_err(|_| "invalid buyer delivery key")?;
    }
    let mut rpc = RpcChainClient::new(&w.rpc_url).map_err(|_| "invalid RPC")?;
    // Hold the worker lock through durable publication so service cannot
    // advance its local claim while we are preparing the terminal proof.
    let worker = w
        .worker_journal
        .as_ref()
        .map(|p| r.recover_worker(terms, p))
        .transpose()?;
    let package = if collect {
        let frame = if let Some(worker) = &worker {
            let frame = worker
                .paid_frame()
                .ok_or("no acknowledged worker payment")?;
            Zeroizing::new(frame.to_wire_bytes().to_vec())
        } else {
            private_bytes(w.collector_file.as_ref().ok_or("missing payment source")?)?
        };
        let lease = pool
            .for_collection(
                &mut rpc,
                w.min_slot,
                o.index,
                terms,
                r.channel_secret.0,
                r.channel_salt.0,
                &path,
            )
            .map_err(|_| "cannot confirm unspent channel")?;
        lease.prepare(
            &frame,
            w.expected_tick.ok_or("missing worker frontier")?,
            &custody,
            guardian,
            draw_os_bytes::<24>().map_err(|_| "payout entropy unavailable")?,
            route,
            [Some(&me), buyer.as_ref()],
            w.first_index,
            tier,
        )?
    } else {
        let (timeout, _) = pool
            .timeout_witness(
                &mut rpc,
                w.min_slot,
                o.index,
                terms,
                r.channel_secret.0,
                r.channel_salt.0,
                &path,
                &custody,
                guardian,
                [0; 32],
            )
            .map_err(|_| "cannot confirm unspent expired channel")?;
        SettlementPackage::timeout(route, &timeout, &me, w.first_index, tier)?
    };
    package
        .job
        .verify()
        .map_err(|_| "settlement proof failed verification")?;
    package
        .save_new(&w.output)
        .map_err(|_| "cannot persist new package")?;
    eprintln!("Saved verified package. No transaction submitted.");
    Ok(())
}

/// Inspection never authorizes a payment. A single skipped delivery can
/// be repaired from the latest frame. Larger gaps require the operator's
/// independent frontier because extending credit again would risk replay.
fn delivery_phase(issued: u32, acknowledged: u32, pending: bool) -> &'static str {
    match (issued.checked_sub(acknowledged), pending) {
        (Some(0), true) => "proving",
        (Some(0), false) if issued == 0 => "unissued",
        (Some(0), false) => "acknowledged",
        (Some(1), false) => "awaiting_ack",
        _ => "inconsistent",
    }
}

#[test]
fn delivery_phase_distinguishes_lost_ack_from_unverified_work() {
    assert_eq!(delivery_phase(0, 0, false), "unissued");
    assert_eq!(delivery_phase(3, 3, true), "proving");
    assert_eq!(delivery_phase(4, 3, false), "awaiting_ack");
    assert_eq!(delivery_phase(4, 4, false), "acknowledged");
    assert_eq!(delivery_phase(4, 3, true), "inconsistent");
    assert_eq!(delivery_phase(4, 2, false), "inconsistent");
    assert_eq!(delivery_phase(2, 4, false), "inconsistent");
}

fn checked_request(p: &Purchase, path: &Path) -> Result<(Request, Terms)> {
    let r: Request = private_json(path)?;
    let terms = r.terms(r.commitment)?;
    if r.scope.0 != p.scope.0
        || r.asset.0 != p.asset.0
        || r.program.0 != p.program.0
        || r.pool_id.0 != p.pool_id.0
        || r.verifier.0 != p.verifier.0
        || terms.max_ticks != u64::from(p.max_ticks)
        || terms.unit_price != p.unit_price
        || terms.expiry_slot != p.expiry_slot
        || terms.payee_owner_root != p.worker_owner.0
        || terms.payer_refund_owner_root != p.refund_owner.0
    {
        return Err("configuration differs from purchase".into());
    }
    Ok((r, terms))
}

pub(super) fn reservation(
    p: &Purchase,
) -> Result<(Terms, Zeroizing<[u8; 32]>, Zeroizing<[u8; 24]>, [u8; 32])> {
    let (r, terms) = checked_request(p, &cold::request_path(p)?)?;
    Ok((
        terms,
        Zeroizing::new(r.channel_secret.0),
        Zeroizing::new(r.channel_salt.0),
        r.commitment.0,
    ))
}

/// Local reconciliation is deliberately separate from service resumption.
/// It never issues a new tick and cannot create a missing worker journal.
pub(super) fn reconcile(p: &Purchase, tick: Option<u32>) -> Result<()> {
    let dir = &p.session_dir;
    let (r, terms) = checked_request(p, &dir.join("request.json"))?;
    if tick.is_some_and(|n| n == 0 || n > p.steps) {
        return Err("invalid paid tick".into());
    }
    let plan = private_bytes(&dir.join("model.plan"))?;
    let plan = plan
        .as_slice()
        .try_into()
        .map_err(|_| "invalid retained execution plan")?;
    let mut worker = r.recover_worker(terms, &dir.join("worker.journal"))?;
    let history = InferenceMeter::issued_history(
        &dir.join("client.journal"),
        p.scope.0,
        terms,
        plan,
        &p.prompt,
        p.temperature_q16,
        &p.custody.0,
    )
    .map_err(|_| "buyer history could not be authenticated")?;
    let Some(tick) = tick else {
        let phase = if history.delivery_matches(&worker) {
            delivery_phase(
                history.authorized(),
                worker.voucher().tick,
                history.pending(),
            )
        } else {
            "inconsistent"
        };
        println!(
            "{}",
            json!({
                "authorized_ticks":history.authorized(),
                "acknowledged_ticks":worker.voucher().tick,
                "pending_request":history.pending(),
                "delivery_phase":phase,
                "offline_generation_resume":false,
                "host_checked":false
            })
        );
        return Ok(());
    };
    let tokens = history
        .reconcile(tick, &mut worker)
        .map_err(|_| "journals do not confirm the requested payment")?;
    if !history.delivery_matches(&worker) || worker.voucher().tick != tick {
        return Err("worker did not confirm the authenticated decision".into());
    }
    let frame = worker.paid_frame().ok_or("missing durable payment")?;
    save(&p.collector_file, &*Zeroizing::new(frame.to_wire_bytes()))?;
    save(
        &dir.join("tokens.json"),
        &serde_json::to_vec(&tokens).map_err(|_| "cannot encode tokens")?,
    )?;
    eprintln!("Reconciled {tick} acknowledged token(s). No new work or transaction.");
    Ok(())
}

#[cfg(test)]
#[path = "../../inference_funding/bank.rs"]
#[allow(
    dead_code,
    reason = "The observer tests also inspect raw reserve accounts in this shared fixture."
)]
pub(super) mod bank;

#[cfg(test)]
pub(super) fn test_purchase(d: &Path) -> Purchase {
    let base = bank::fixture(sbf_key_digest());
    fixture_purchase(d, &base)
}

#[cfg(test)]
fn fixture_purchase(d: &Path, base: &bank::Fixture) -> Purchase {
    Purchase {
        version: 1,
        model_path: d.join("unavailable.gguf"),
        session_dir: d.to_owned(),
        collector_file: d.join("tick.dtik"),
        rpc_url: "http://127.0.0.1:1".into(),
        program: Hex(base.pool.program.to_bytes()),
        pool_id: Hex(base.pool.pool_id),
        verifier: Hex(base.pool.verifier.to_bytes()),
        scope: Hex(base.pool.scope),
        asset: Hex(base.pool.asset),
        worker_owner: Hex(base.worker.owner_root(&[0; 32])),
        refund_owner: Hex(base.payer.owner_root(&[0; 32])),
        custody: Hex([51; 32]),
        prompt: vec![3, 4],
        temperature_q16: 65536,
        max_ticks: 5,
        steps: 5,
        unit_price: 2,
        min_slot: 18,
        expiry_slot: 25,
        wait_seconds: 60,
        lair_id: 42,
        principal: 1,
        membrane: 1,
        vat_public_key: Hex([4; MLDSA44_PK_LEN]),
        kernel: Hex([5; 32]),
        constraint_book: Hex([6; 50]),
    }
}

#[test]
#[ignore = "verified pass, interrupted payment and three depth-12 proofs against a loopback bank"]
fn cold_wallet_files_prepare_both_packages() {
    use dreggference_node::bonsai_engine::{synth_bonsai_model, StapledReplayModel};
    let base = bank::fixture(sbf_key_digest());
    let scope = base.pool.scope;
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let mut p = fixture_purchase(d, &base);
    validate(&p).unwrap();
    let model = synth_bonsai_model(false, &mut 0x57A9_1ED1);
    let registered = StapledReplayModel::commit(&model).unwrap();
    let cfg = dreggference_node::paid_service::config();
    let mut client = InferenceMeter::new(
        &registered,
        &cfg,
        &p.prompt,
        p.temperature_q16,
        scope,
        5,
        2,
        25,
        p.worker_owner.0,
        p.refund_owner.0,
        &d.join("client.journal"),
        &p.custody.0,
    )
    .unwrap();
    save(&d.join("model.plan"), &client.plan_digest()).unwrap();
    let terms = *client.terms();
    let bank::Fixture {
        pool,
        path,
        keys,
        good,
        payer,
        ..
    } = bank::with_terms(sbf_key_digest(), Some(terms));
    let cm = save_request(d, &pool, &terms, 10, &[7; 32], &[8; 24]).unwrap();
    let siblings: Vec<_> = path.iter().map(|q| q.siblings.map(|x| hex(&x))).collect();
    let write =
        |name: &str, v: serde_json::Value| save(&d.join(name), v.to_string().as_bytes()).unwrap();
    write(
        "opening.json",
        json!({"version":1,"index":1,"commitment":hex(&cm),"siblings":siblings}),
    );
    let worker_path = d.join("worker.journal");
    let mut worker = WorkerMeter::open(
        scope,
        cm,
        pool.asset,
        p.worker_owner.0,
        2,
        terms,
        &[7; 32],
        [8; 24],
        WorkerJournal::Create(&worker_path),
    )
    .unwrap();
    let mut generation = worker
        .generation(&model, &cfg, &p.prompt, p.temperature_q16)
        .unwrap();
    let mut controller = lair(&p, 20);
    let mut registry = MembraneRegistry::new();
    registry
        .create_membrane(p.membrane, p.lair_id, p.constraint_book.0)
        .unwrap();
    let mut portal = AnchorPortalHost::new(p.kernel.0, 20, POOL5_QUAD_DEPTH, false).unwrap();
    let mut policy = InferencePolicy {
        portal: &mut portal,
        lair: &mut controller,
        registry: &registry,
        membrane: p.membrane,
        constraint_book: p.constraint_book.0,
        publication: None,
    };
    let call = policy
        .request(&mut client, worker.offer(20).unwrap())
        .unwrap();
    let (_, bytes) = generation.respond(&mut worker, call.nonce(), 20).unwrap();
    let (token, frame) = policy.fulfill(&mut client, &call, bytes).unwrap();
    // Lose the packet after durable authorization, before the worker sees it.
    drop((worker, client, generation));
    drop(registered);
    drop(model);
    reconcile(&p, None).unwrap();
    assert!(reconcile(&p, Some(2)).is_err());
    p.custody.0[0] ^= 1;
    assert!(reconcile(&p, Some(1)).is_err());
    p.custody.0[0] ^= 1;
    assert!(!p.collector_file.exists());
    // Fail the export after durable worker acceptance. No client export
    // exists for the first claim and the model has been dropped.
    fs::create_dir(&p.collector_file).unwrap();
    assert!(reconcile(&p, Some(1)).is_err());
    fs::remove_dir(&p.collector_file).unwrap();
    reconcile(&p, None).unwrap();
    for (name, seed, frontier) in [
        ("journal", 10, 1),
        ("stale", 10, 2),
        ("collect", 10, 1),
        ("refund", 11, 0),
    ] {
        if name == "journal" {
            assert!(!p.collector_file.exists());
        }
        if name == "collect" {
            reconcile(&p, Some(1)).unwrap();
            reconcile(&p, Some(1)).unwrap();
            assert_eq!(fs::read(&p.collector_file).unwrap(), frame.to_wire_bytes());
            assert_eq!(
                private_json::<Vec<u32>>(&d.join("tokens.json")).unwrap(),
                vec![token]
            );
        }
        let mut response = good.clone();
        response["context"]["slot"] = json!(25);
        let output = d.join(name);
        let result = bank::at_url(&keys, response, |url| {
            let mut wallet = json!({"version":1,"request":d.join("request.json"),"opening":d.join("opening.json"),"output":output,"rpc_url":url,"min_slot":18,"index":1,"first_index":3,"commitment":hex(&cm),"scope":hex(&scope),"prf":hex(&[seed;32]),"guardian_policy_root":hex(&[0;32]),"vk":hex(&[6;32]),"recipient":hex(&[7;32])});
            if frontier > 0 {
                wallet["expected_tick"] = json!(frontier);
                if name == "collect" {
                    wallet["collector_file"] = json!(d.join("tick.dtik"));
                } else {
                    wallet["worker_journal"] = json!(worker_path);
                }
                if name == "journal" {
                    wallet["buyer_contact"] = browser_contact(scope);
                } else {
                    wallet["buyer"] = json!({"pk_prf":hex(&payer.pk_prf()),"guardian_policy_root":hex(&[0;32]),"dir_id":hex(&payer.dir_id()),"ek_1024":hex(payer.mlkem1024_encapsulation_key())});
                }
            }
            write("wallet.json", wallet);
            prepare(&d.join("wallet.json"), frontier > 0)
        });
        if name == "stale" {
            assert!(result.unwrap_err().contains("frontier"));
            assert!(!output.exists());
        } else {
            result.unwrap();
            let saved = SettlementPackage::load(&output).unwrap();
            assert_eq!(saved.envelopes.len(), if frontier > 0 { 2 } else { 1 });
            saved.job.verify().unwrap();
        }
    }
}

#[cfg(test)]
fn browser_contact(scope: [u8; 32]) -> serde_json::Value {
    let descriptor =
        panzk_passkey_wasm::pool5::WasmPool5Vault::open_with_policy_root([11; 32], [0; 32])
            .unwrap()
            .descriptor();
    json!({"format":"drg-pool5-descriptor-v1","rawBase64":STANDARD.encode(descriptor.encode()),"ownerRoot5":hex(&descriptor.owner_root),"poolScope":hex(&scope)})
}

#[test]
fn selected_contact_binds_destination_before_rpc() {
    let scope = [3; 32];
    let value = browser_contact(scope);
    let read = |v: &serde_json::Value| {
        serde_json::from_slice::<SelectedContact>(&serde_json::to_vec(v).unwrap()).unwrap()
    };
    let c = read(&value);
    let owner = c.owner_root5.0;
    assert_eq!(c.recipient(scope, owner).unwrap().owner_root, owner);
    assert!(c.recipient([4; 32], owner).is_err());
    assert!(c.recipient(scope, [4; 32]).is_err());
    for index in [0, 32, 64, 96, 128, 160] {
        let mut bad = value.clone();
        let mut bytes = STANDARD.decode(&c.raw_base64).unwrap();
        bytes[index] ^= 1;
        bad["rawBase64"] = json!(STANDARD.encode(bytes));
        assert!(read(&bad).recipient(scope, owner).is_err());
    }
}

/// The funded controller was saved before the worker had a journal. Reopen
/// through the CLI with a later confirmed bank and STOP already present.
/// Run in a private terminal. The bank and approval are local test fixtures.
#[test]
#[ignore = "requires DREGG_BONSAI_2B_GGUF, a terminal and a loopback bank"]
fn cold_cli_initial_resume_at_new_bank() {
    let session = tempfile::tempdir().unwrap();
    let trusted = tempfile::tempdir().unwrap();
    let pin = trusted.path().join("latest");
    let dir = session.path();
    let mut p = test_purchase(dir);
    p.model_path = PathBuf::from(env::var_os("DREGG_BONSAI_2B_GGUF").unwrap());
    p.min_slot = 15;
    let bank = {
        let model = PaidModel::load(&p.model_path).unwrap();
        let verifier = model.verifier().unwrap();
        let mut buyer = PaidClient::new(
            &verifier,
            &p.prompt,
            p.temperature_q16,
            p.scope.0,
            p.max_ticks,
            p.unit_price,
            p.expiry_slot,
            p.worker_owner.0,
            p.refund_owner.0,
            &dir.join("client.journal"),
            &p.custody.0,
        )
        .unwrap();
        let grant = buyer.approval_summary(p.asset.0).unwrap();
        buyer.approve(&grant).unwrap();
        let terms = grant.terms;
        let bank = bank::with_terms(sbf_key_digest(), Some(terms));
        let mut initial = bank.good.clone();
        initial["context"]["slot"] = json!(18);
        let (lease, slot) = bank::at_url(&bank.keys, initial, |url| {
            let mut rpc = RpcChainClient::new(&url).map_err(|e| format!("{e:?}"))?;
            bank.pool
                .admit(&mut rpc, 18, 1, terms, [7; 32], [8; 24], &bank.path)
        })
        .unwrap();
        assert_eq!(slot, 18);
        buyer.bind(&lease).unwrap();
        let cm = save_request(dir, &bank.pool, &terms, 10, &[7; 32], &[8; 24]).unwrap();
        let siblings: Vec<_> = bank
            .path
            .iter()
            .map(|q| q.siblings.map(|x| hex(&x)))
            .collect();
        save(
            &dir.join("opening.json"),
            json!({
                "version":1,"index":1,"commitment":hex(&cm),"siblings":siblings
            })
            .to_string()
            .as_bytes(),
        )
        .unwrap();
        save(&dir.join("model.plan"), &buyer.plan_digest()).unwrap();
        let mut controller = lair(&p, slot);
        let mut registry = MembraneRegistry::new();
        registry
            .create_membrane(p.membrane, p.lair_id, p.constraint_book.0)
            .unwrap();
        let mut portal = AnchorPortalHost::new(p.kernel.0, slot, POOL5_QUAD_DEPTH, false).unwrap();
        let policy = InferencePolicy {
            portal: &mut portal,
            lair: &mut controller,
            registry: &registry,
            membrane: p.membrane,
            constraint_book: p.constraint_book.0,
            publication: None,
        };
        let mut history = ControllerHistory::new(&policy, p.scope.0, terms).unwrap();
        let mut store = cold::Store::create(&p, &pin, cm, slot, 1).unwrap();
        store
            .publish(
                slot,
                buyer
                    .checkpoint(&policy, &mut history, &p.custody.0)
                    .unwrap(),
            )
            .unwrap();
        bank
    };
    assert!(!dir.join("worker.journal").exists());
    save(&dir.join("STOP"), b"").unwrap();
    bank::at_url_with_preflight(&bank.keys, bank.good, true, |url| {
        p.rpc_url = url;
        validate(&p)?;
        cold::validate_path(&p, &pin, true)?;
        run(&p, Some(&pin), true)
    })
    .unwrap();
    let (store, _, _) = cold::Store::resume(&p, &pin, bank.leaf, 1).unwrap();
    assert_eq!((store.initial_slot(), store.floor()), (18, 20));
    assert!(dir.join("worker.journal").is_file());
    assert!(!p.collector_file.exists());
}
