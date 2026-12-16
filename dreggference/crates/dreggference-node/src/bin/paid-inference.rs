//! One native, explicitly approved purchase. No signer or transaction
//! submission path. The external wallet must supply a confirmed opening.
#[path = "paid-inference/cold.rs"]
mod cold;
#[path = "paid-inference/recovery.rs"]
mod recovery;
#[cfg(test)]
#[path = "paid-inference/reservation_tests.rs"]
mod reservation_tests;
use dreggference_node::{
    bonsai_engine::meter::{ControllerHistory, InferencePolicy, WorkerJournal},
    chain::{ChainClient, RpcChainClient},
    inference_funding::{FundingObserver, FundingPool},
    paid_service::{ClientFrontier, LiveLease, PaidClient, PaidModel, PaidWorker},
};
use dreggference_sdk::dreggfi_router::draw_os_bytes;
use dreggference_wire::{
    mldsa44::MLDSA44_PK_LEN, pool5::POOL5_QUAD_DEPTH,
    pool5_payword::POOL5_PAYWORD_DEFAULT_MAX_STEPS, pool_spend::QuadStep,
};
use panzk_zkvm::{
    anchor_powercall::AnchorPortalHost,
    bushel_host::{
        table_digest, AnchorView, BushelHost, CertGrade, Digest50, FloorChecker, MacKeyring,
        MetaState, OrderingDomain,
    },
    captp_vat::MembraneRegistry,
    clock_wheel::CLOCK_WHEEL_SPAN,
    lair::Lair,
};
use serde::{de::DeserializeOwned, Deserialize, Deserializer};
use serde_json::json;
use solana_address::Address;
use std::{
    env,
    fs::{self, File, OpenOptions},
    io::{self, IsTerminal, Read, Write},
    path::{Path, PathBuf},
    time::{Duration, Instant},
};
use tempfile::NamedTempFile;
use zeroize::{Zeroize, Zeroizing};

const HELP: &str = "paid-inference check CONFIG.json   Validate a private purchase offline
paid-inference run CONFIG.json     Approve at the terminal, wait for wallet funding, buy tokens
paid-inference start CONFIG.json PINFILE  Approve once and retain an independent controller pin
paid-inference resume CONFIG.json PINFILE  Restore that service after a fresh bank check
paid-inference inspect CONFIG.json     Inspect authorized and acknowledged ticks offline
paid-inference reconcile CONFIG.json TICK   Repair already paid outputs offline
paid-inference prepare-collection WALLET.json   Prove a worker claim after disconnect
paid-inference prepare-refund WALLET.json       Prove a buyer timeout at expiry
Use - instead of CONFIG.json only for offline validation from a pipe.
Use a new absolute PINFILE outside the session on trusted rollback-protected storage.
Ordinary run permits offline payment reconciliation only after exit.
This program reads a trusted non-mainnet RPC. It never submits a transaction.
See docs/notes/paid-inference-cli.md for the private wallet protocol.";

type Result<T> = std::result::Result<T, String>;
type Word = Hex<32>;

#[derive(Clone, Copy)]
struct Hex<const N: usize>([u8; N]);

impl<'de, const N: usize> Deserialize<'de> for Hex<N> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        let raw = <&str>::deserialize(d)?;
        if raw.len() != 2 * N || !raw.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(serde::de::Error::custom("invalid fixed-width hex"));
        }
        let mut out = [0; N];
        for (i, byte) in out.iter_mut().enumerate() {
            *byte =
                u8::from_str_radix(&raw[2 * i..2 * i + 2], 16).map_err(serde::de::Error::custom)?;
        }
        Ok(Self(out))
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Purchase {
    version: u8,
    model_path: PathBuf,
    session_dir: PathBuf,
    collector_file: PathBuf,
    rpc_url: String,
    program: Word,
    pool_id: Word,
    verifier: Word,
    scope: Word,
    asset: Word,
    worker_owner: Word,
    refund_owner: Word,
    custody: Word,
    prompt: Vec<u32>,
    temperature_q16: u32,
    max_ticks: u32,
    steps: u32,
    unit_price: u64,
    min_slot: u64,
    expiry_slot: u64,
    wait_seconds: u64,
    lair_id: u64,
    principal: u64,
    membrane: u64,
    vat_public_key: Hex<MLDSA44_PK_LEN>,
    kernel: Word,
    constraint_book: Hex<50>,
}

impl Drop for Purchase {
    fn drop(&mut self) {
        self.custody.0.zeroize();
        self.prompt.zeroize();
        self.rpc_url.zeroize();
    }
}

fn check_rpc(url: &str) -> Result<()> {
    let loopback = url
        .strip_prefix("http://")
        .and_then(|s| s.split('/').next())
        .is_some_and(|h| matches!(h.split(':').next(), Some("localhost" | "127.0.0.1")));
    if !(loopback
        || url
            .strip_prefix("https://")
            .is_some_and(|s| !s.is_empty() && !s.starts_with('/')))
        || url.contains('@')
        || url.contains(char::is_whitespace)
        || url.to_ascii_lowercase().contains("mainnet")
    {
        return Err("expected trusted HTTPS or loopback non-mainnet RPC".into());
    }
    Ok(())
}

fn validate(p: &Purchase) -> Result<()> {
    if p.version != 1
        || p.max_ticks == 0
        || p.max_ticks as usize > POOL5_PAYWORD_DEFAULT_MAX_STEPS
        || !(1..=p.max_ticks).contains(&p.steps)
        || p.unit_price == 0
        || p.unit_price.checked_mul(p.max_ticks.into()).is_none()
        || p.expiry_slot <= p.min_slot
        || !(1..=86400).contains(&p.wait_seconds)
    {
        return Err("invalid version, price, budget or time window".into());
    }
    if p.prompt.is_empty() || p.prompt.iter().any(|&t| t >= 248_320) {
        return Err("expected nonempty Bonsai token IDs".into());
    }
    if [
        p.program,
        p.verifier,
        p.scope,
        p.worker_owner,
        p.refund_owner,
        p.custody,
        p.kernel,
    ]
    .iter()
    .any(|w| w.0 == [0; 32])
        || p.vat_public_key.0 == [0; MLDSA44_PK_LEN]
        || p.constraint_book.0 == [0; 50]
        || p.worker_owner.0 == p.refund_owner.0
    {
        return Err("missing or invalid authority or deployment".into());
    }
    check_rpc(&p.rpc_url)?;
    if !p.model_path.is_absolute()
        || !p.session_dir.is_absolute()
        || p.collector_file.parent() != Some(p.session_dir.as_path())
        || p.collector_file.extension().and_then(|e| e.to_str()) != Some("dtik")
    {
        return Err("use absolute paths and a .dtik collector file directly in session_dir".into());
    }
    Ok(())
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Opening {
    version: u8,
    commitment: Word,
    index: u64,
    siblings: [[Word; 3]; POOL5_QUAD_DEPTH],
}

fn private_bytes(path: &Path) -> Result<Zeroizing<Vec<u8>>> {
    let input: Box<dyn Read> = if path == Path::new("-") {
        if io::stdin().is_terminal() {
            return Err("pipe private JSON or use a file".into());
        }
        Box::new(io::stdin())
    } else {
        let mut options = OpenOptions::new();
        options.read(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
        }
        let file = options.open(path).map_err(|_| "cannot open private JSON")?;
        let meta = file.metadata().map_err(|_| "cannot inspect private JSON")?;
        if !meta.is_file() {
            return Err("expected regular file".into());
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            if meta.permissions().mode() & 0o077 != 0 {
                return Err("private JSON must be owner-only".into());
            }
        }
        Box::new(file)
    };
    let mut data = Zeroizing::new(Vec::new());
    const MAX: u64 = 1 << 20;
    input
        .take(MAX + 1)
        .read_to_end(&mut data)
        .map_err(|_| "cannot read private JSON")?;
    if data.len() as u64 > MAX {
        return Err("private JSON exceeds 1 MiB".into());
    }
    Ok(data)
}

fn private_json<T: DeserializeOwned>(path: &Path) -> Result<T> {
    let data = private_bytes(path)?;
    serde_json::from_slice(&data).map_err(|e| {
        format!(
            "invalid private JSON at line {} column {}",
            e.line(),
            e.column()
        )
    })
}

fn save(path: &Path, data: &[u8]) -> Result<()> {
    let dir = path.parent().ok_or("missing private destination")?;
    let mut file = NamedTempFile::new_in(dir).map_err(|_| "cannot create private output")?;
    file.write_all(data)
        .and_then(|_| file.as_file().sync_all())
        .map_err(|_| "cannot sync private output")?;
    file.persist(path)
        .map_err(|_| "cannot publish private output")?;
    File::open(dir)
        .and_then(|d| d.sync_all())
        .map_err(|_| "cannot sync private directory".into())
}

struct FixedPolicy;
impl FloorChecker for FixedPolicy {
    fn check(&self, _: &Digest50, _: &Digest50, _: &[u8]) -> bool {
        false
    }
}

fn lair(p: &Purchase, slot: u64) -> Lair<MacKeyring, FixedPolicy> {
    // Local observer only. An empty keyring admits no external Bushel calls.
    let meta = MetaState {
        vk: table_digest(&[]),
        floor_spec: p.constraint_book.0,
        controller: p.principal,
        default_domain: Some(OrderingDomain::LocalPeer),
        min_conservation_grade: CertGrade::ImmediateZk,
        transfer_hook: None,
        method_table: vec![],
        layout: p.constraint_book.0,
        layout_epoch: 0,
        ratchet_min_drop: None,
        current_measure: 0,
    };
    let host = BushelHost::new(
        MacKeyring::new(),
        FixedPolicy,
        meta,
        AnchorView {
            root_era: slot,
            now_era: slot,
        },
    );
    Lair::new(p.lair_id, p.principal, p.vat_public_key.0, host)
}

fn wait_for_wallet(p: &Purchase) -> Result<()> {
    let started = Instant::now();
    let opening = p.session_dir.join("opening.json");
    while !opening.try_exists().map_err(|_| "cannot inspect opening")? {
        if p.session_dir.join("STOP").exists()
            || started.elapsed() >= Duration::from_secs(p.wait_seconds)
        {
            return Err("wallet wait stopped without funding evidence".into());
        }
        std::thread::sleep(Duration::from_millis(500));
    }
    Ok(())
}

#[cfg(test)]
fn save_request(
    dir: &Path,
    pool: &FundingPool,
    terms: &dreggference_wire::pool5_payword::Pool5PayWordChannelTerms,
    amount: u64,
    secret: &[u8; 32],
    salt: &[u8; 24],
) -> Result<[u8; 32]> {
    save_request_at(&dir.join("request.json"), pool, terms, amount, secret, salt)
}

fn save_request_at(
    target: &Path,
    pool: &FundingPool,
    terms: &dreggference_wire::pool5_payword::Pool5PayWordChannelTerms,
    amount: u64,
    secret: &[u8; 32],
    salt: &[u8; 24],
) -> Result<[u8; 32]> {
    let note = terms.channel_note(pool.asset, amount, secret, *salt);
    let cm = note.commitment();
    let request = Zeroizing::new(
        json!({
            "version":1, "scope":hex(&pool.scope), "asset":hex(&pool.asset),
            "program":hex(pool.program.as_array()), "pool_id":hex(&pool.pool_id),
            "verifier":hex(pool.verifier.as_array()),"payword_vk":hex(&pool.payword_vk),
            "pay_root":hex(&terms.pay_root),"payee_owner_root":hex(&terms.payee_owner_root),
            "payer_refund_owner_root":hex(&terms.payer_refund_owner_root),
            "channel_secret":hex(secret),"channel_salt":hex(salt),
            "commitment":hex(&cm),"note_preimage":hex(&note.preimage()),
            "amount":amount.to_string(),"max_ticks":terms.max_ticks.to_string(),
            "unit_price":terms.unit_price.to_string(),"expiry_slot":terms.expiry_slot.to_string()
        })
        .to_string(),
    );
    save(target, request.as_bytes())?;
    Ok(cm)
}

fn run(p: &Purchase, pin_path: Option<&Path>, resume: bool) -> Result<()> {
    if !io::stdin().is_terminal() || !io::stderr().is_terminal() {
        return Err("run needs a private interactive terminal".into());
    }
    let pool = FundingPool {
        program: Address::new_from_array(p.program.0),
        pool_id: p.pool_id.0,
        scope: p.scope.0,
        asset: p.asset.0,
        verifier: Address::new_from_array(p.verifier.0),
        payword_vk: dreggference_node::chain::payword::sbf_key_digest(),
    };
    let mut rpc = RpcChainClient::new(&p.rpc_url).map_err(|_| "invalid non-mainnet RPC")?;
    let genesis: Address = rpc
        .verify_not_mainnet()
        .map_err(|_| "RPC genesis unavailable or forbidden")?
        .parse()
        .map_err(|_| "malformed RPC genesis")?;
    pool.check_genesis(genesis.as_array())?;
    let slot = rpc.get_slot().map_err(|_| "cannot read confirmed slot")?;
    if slot < p.min_slot || p.expiry_slot <= slot || p.expiry_slot - slot >= CLOCK_WHEEL_SPAN {
        return Err("RPC is behind or lease outside the policy window".into());
    }

    let model = PaidModel::load(&p.model_path).map_err(|_| "cannot load pinned Bonsai 2B model")?;
    let verifier = model
        .verifier()
        .map_err(|_| "cannot initialize registered verifier")?;
    let mut fresh_client = None;
    let mut store = None;
    let mut saved = None;
    let (terms, secret, salt, cm) = if resume {
        let (terms, secret, salt, cm) = recovery::reservation(p)?;
        let (durable, bytes, pin) =
            cold::Store::restore(p, pin_path.ok_or("missing independent pin")?, cm)?;
        if durable.index().is_none() {
            let grant = cold::restore_approval(p, &bytes, pin, terms)?;
            let client = PaidClient::resume_approved(
                &verifier,
                &p.prompt,
                p.temperature_q16,
                &p.session_dir.join("client.journal"),
                &p.custody.0,
                &grant,
            )?;
            if client.plan_digest().as_slice()
                != private_bytes(&p.session_dir.join("model.plan"))?.as_slice()
            {
                return Err("approved execution plan changed".into());
            }
            fresh_client = Some(client);
        } else {
            saved = Some((bytes, pin));
        }
        store = Some(durable);
        (terms, secret, salt, cm)
    } else {
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder
            .create(&p.session_dir)
            .map_err(|_| "session_dir must be new in an existing private directory")?;
        let mut client = PaidClient::new(
            &verifier,
            &p.prompt,
            p.temperature_q16,
            p.scope.0,
            p.max_ticks,
            p.unit_price,
            p.expiry_slot,
            p.worker_owner.0,
            p.refund_owner.0,
            &p.session_dir.join("client.journal"),
            &p.custody.0,
        )
        .map_err(|_| "cannot prepare inference wallet")?;
        let approved = client.approve_terminal(p.asset.0)?;
        let terms = approved.terms;
        let secret =
            Zeroizing::new(draw_os_bytes::<32>().map_err(|_| "channel entropy unavailable")?);
        let salt =
            Zeroizing::new(draw_os_bytes::<24>().map_err(|_| "channel entropy unavailable")?);
        save(&p.session_dir.join("model.plan"), &client.plan_digest())?;
        let name = if pin_path.is_some() {
            "wallet.intent"
        } else {
            "request.json"
        };
        let cm = save_request_at(
            &p.session_dir.join(name),
            &pool,
            &terms,
            approved.amount,
            &secret,
            &salt,
        )?;
        if let Some(path) = pin_path {
            store = Some(cold::Store::approve(p, path, cm, slot, approved.nonce)?);
        }
        fresh_client = Some(client);
        (terms, secret, salt, cm)
    };
    if saved.is_none() {
        if store.is_some() {
            cold::expose(p)?;
        }
        eprintln!("Private reservation request ready. Waiting for wallet opening.");
        wait_for_wallet(p)?;
    }
    let initial: Opening = private_json(&p.session_dir.join("opening.json"))?;
    let index = initial.index;
    if store
        .as_ref()
        .and_then(cold::Store::index)
        .is_some_and(|prior| prior != index)
    {
        return Err("funded leaf index changed".into());
    }
    // Refreshable path, fixed index and leaf. Each read checks backing and
    // non-consumption at a single confirmed bank, with a monotone slot floor.

    let mut observe = |floor: u64| -> Result<(LiveLease, u64)> {
        let opening: Opening = private_json(&p.session_dir.join("opening.json"))?;
        if opening.version != 1
            || opening.commitment.0 != cm
            || opening.index >= 1 << 24
            || opening.index != index
        {
            return Err("opening changed or belongs to another reservation".into());
        }
        let path: [QuadStep; POOL5_QUAD_DEPTH] = std::array::from_fn(|level| QuadStep {
            position: ((opening.index >> (level * 2)) & 3) as u8,
            siblings: opening.siblings[level].map(|w| w.0),
        });
        let confirmed = pool
            .admit(&mut rpc, floor, opening.index, terms, *secret, *salt, &path)
            .map_err(|_| "RPC could not confirm a live, backed lease")?;

        Ok(confirmed)
    };
    let floor = store.as_ref().map_or(slot, |s| slot.max(s.floor()));
    let (lease, bank) = observe(floor)?;
    if let Some(active) = store.as_mut() {
        if active.index().is_none() {
            active.bind(bank, index)?;
        }
    }
    let start = store.as_ref().map_or(bank, cold::Store::initial_slot);
    let mut controller = lair(p, start);
    let mut registry = MembraneRegistry::new();
    registry
        .create_membrane(p.membrane, p.lair_id, p.constraint_book.0)
        .map_err(|_| "cannot create local policy membrane")?;
    let mut portal = AnchorPortalHost::new(p.kernel.0, start, POOL5_QUAD_DEPTH, false)
        .map_err(|_| "cannot initialize local portal")?;
    let mut policy = InferencePolicy {
        portal: &mut portal,
        lair: &mut controller,
        registry: &registry,
        membrane: p.membrane,
        constraint_book: p.constraint_book.0,
        publication: None,
    };
    let outbox = p.session_dir.join("client.journal");
    let worker_path = p.session_dir.join("worker.journal");
    let mut history = None;
    let mut client = if let Some((bytes, pin)) = saved {
        let (mut restored, journal) = PaidClient::resume_recorded(
            &verifier,
            &p.prompt,
            p.temperature_q16,
            &lease,
            &outbox,
            &p.custody.0,
            &mut policy,
            &bytes,
            pin,
        )?;
        if restored.tokens().len() > p.steps as usize
            || (restored.tokens().len() == p.steps as usize && restored.pending_offer().is_some())
        {
            return Err("controller exceeds approved work limit".into());
        }
        if !restored.tokens().is_empty() {
            // The worker may already have persisted this exact payment.
            // Reconcile only a confirmed receipt before allowing new work.
            let mut collector =
                PaidWorker::recover(&lease, p.worker_owner.0, p.unit_price, &worker_path)?;
            restored.reconcile_worker(&mut collector)?;
            publish_outputs(p, &collector, &restored)?;
        }
        history = Some(journal);
        restored
    } else {
        let mut client = fresh_client.ok_or("missing approved session")?;
        client.bind(&lease)?;
        if store.is_some() {
            history = Some(
                ControllerHistory::new(&policy, p.scope.0, terms)
                    .map_err(|_| "cannot record controller")?,
            );
        }
        client
    };
    // A funded purchase has a durable, independently pinned empty history
    // before the first attempt to create the worker or load its row cache.
    if let (Some(store), Some(history)) = (&mut store, &mut history) {
        store.publish(bank, client.checkpoint(&policy, history, &p.custody.0)?)?;
    }
    let journal = if resume {
        cold::worker_journal(
            &worker_path,
            history.as_ref().is_some_and(ControllerHistory::is_empty),
            client.tokens().len(),
            client.acknowledged_ticks(),
            client.pending_offer().is_some(),
        )?
    } else {
        WorkerJournal::Create(&worker_path)
    };
    let mut worker = PaidWorker::open(
        &model,
        &lease,
        p.worker_owner.0,
        p.unit_price,
        &p.prompt,
        p.temperature_q16,
        journal,
        &p.session_dir.join("worker.cache"),
    )?;

    let mut refresh = |portal: &mut AnchorPortalHost| -> Result<(LiveLease, u64)> {
        let (lease, slot) = observe(portal.current_era())?;
        portal
            .advance_era(slot)
            .map_err(|_| "cannot advance local slot")?;
        Ok((lease, slot))
    };
    let frontier_path = p.session_dir.join("client.frontier");
    while client.tokens().len() < p.steps as usize {
        if p.session_dir
            .join("STOP")
            .try_exists()
            .map_err(|_| "cannot check STOP")?
        {
            break;
        }
        let offer = match client.pending_offer() {
            Some(saved) => saved,
            None => worker.offer(refresh(policy.portal)?.1)?,
        };
        // Cold preprocessing and proving may each take many slots.
        let before = refresh(policy.portal)?.1;
        if let (Some(store), Some(history)) = (&mut store, &mut history) {
            let nonce = client.request_recorded(
                &mut policy,
                offer,
                history,
                &p.custody.0,
                |bytes, pin| store.publish(before, (bytes, pin)),
            )?;
            let response = worker.respond(nonce, before)?;
            let (_, observed) = refresh(policy.portal)?;
            client.fulfill_recorded(
                &mut policy,
                response,
                history,
                &p.custody.0,
                |bytes, pin| store.publish(observed, (bytes, pin)),
            )?;
        } else {
            let nonce = client
                .request(&mut policy, offer)
                .map_err(|_| "request refused by local policy")?;
            // Keep the independent pin in the running controller. Bytes on disk
            // can only point to its records, never recreate a missing receipt.
            let (snapshot, pin) = client.frontier()?.seal(&p.custody.0)?;
            save(&frontier_path, &snapshot)?;
            let response = worker.respond(nonce, before)?;
            let (current, _) = refresh(policy.portal)?;
            match client.fulfill(&mut policy, response) {
                Ok(answer) => answer,
                Err(_) => {
                    // Only retry an interrupted payment write after the original
                    // callback is confirmed. Never re-run a refused generation.
                    drop(client);
                    let frontier = ClientFrontier::restore(
                        &private_bytes(&frontier_path)?,
                        pin,
                        &p.custody.0,
                        &current,
                        &policy,
                    )?;
                    frontier.confirmed_pending(&policy)?;
                    client = PaidClient::resume(
                        &verifier,
                        &p.prompt,
                        p.temperature_q16,
                        &current,
                        &p.session_dir.join("client.journal"),
                        &p.custody.0,
                        &policy,
                        frontier,
                    )?;
                    let saved = worker.pending_response()?;
                    if client.awaiting_ack() {
                        client.recover_payment(&saved)?
                    } else {
                        client.fulfill(&mut policy, saved)?
                    }
                }
            };
        }
        client.reconcile_worker(&mut worker)?;
        if let (Some(store), Some(history)) = (&mut store, &mut history) {
            store.publish(
                policy.portal.current_era(),
                client.checkpoint(&policy, history, &p.custody.0)?,
            )?;
        } else {
            save(&frontier_path, &client.frontier()?.seal(&p.custody.0)?.0)?;
        }
        publish_outputs(p, &worker, &client)?;
        eprintln!(
            "Verified and acknowledged {} token(s).",
            client.acknowledged_ticks()
        );
    }
    eprintln!("Session closed. No transaction was submitted.");
    Ok(())
}

fn publish_outputs(p: &Purchase, worker: &PaidWorker<'_>, client: &PaidClient<'_>) -> Result<()> {
    let frame = worker.paid_frame().ok_or("missing acknowledged payment")?;
    save(&p.collector_file, &*Zeroizing::new(frame.to_wire_bytes()))?;
    save(
        &p.session_dir.join("tokens.json"),
        &serde_json::to_vec(client.tokens()).map_err(|_| "output encoding failed")?,
    )
}

fn command() -> Result<()> {
    let mut args = env::args_os().skip(1);
    let action = args.next();
    let run_service = match action.as_deref().and_then(|s| s.to_str()) {
        None if action.is_none() => {
            println!("{HELP}");
            return Ok(());
        }
        Some("--help" | "-h" | "help") => {
            println!("{HELP}");
            return Ok(());
        }
        Some(mode @ ("reconcile" | "inspect")) => {
            let path = PathBuf::from(args.next().ok_or(HELP)?);
            let tick = if mode == "inspect" {
                None
            } else {
                Some(
                    args.next()
                        .and_then(|s| s.to_str()?.parse::<u32>().ok())
                        .ok_or(HELP)?,
                )
            };
            if args.next().is_some() || path == Path::new("-") {
                return Err(HELP.into());
            }
            let p: Purchase = private_json(&path)?;
            validate(&p)?;
            return recovery::reconcile(&p, tick);
        }
        Some(op @ ("prepare-collection" | "prepare-refund")) => {
            let path = PathBuf::from(args.next().ok_or(HELP)?);
            if args.next().is_some() || path == Path::new("-") {
                return Err(HELP.into());
            }
            return recovery::prepare(&path, op == "prepare-collection");
        }
        Some("check") => false,
        Some("run" | "start" | "resume") => true,
        _ => return Err(HELP.into()),
    };
    let path = PathBuf::from(args.next().ok_or(HELP)?);
    let resume = action.as_deref() == Some(std::ffi::OsStr::new("resume"));
    let pin = if resume || action.as_deref() == Some(std::ffi::OsStr::new("start")) {
        Some(PathBuf::from(args.next().ok_or(HELP)?))
    } else {
        None
    };
    if args.next().is_some() || run_service && path == Path::new("-") {
        return Err(HELP.into());
    }
    let p: Purchase = private_json(&path)?;
    validate(&p)?;
    if let Some(status) = env::var_os("DREGG_INFERENCE_STATUS").map(PathBuf::from) {
        // Status writes replace their destination. Resolve the parent before
        // creating the private lease directory, including through aliases.
        if run_service {
            let parent = status
                .parent()
                .and_then(|p| p.canonicalize().ok())
                .ok_or("status needs an existing directory")?;
            let destination = parent.join(status.file_name().ok_or("invalid status path")?);
            for input in [&path, &p.model_path] {
                if input.canonicalize().ok().as_ref() == Some(&destination) {
                    return Err("status would replace a private input".into());
                }
            }
        }
        if !status.is_absolute()
            || status.starts_with(&p.session_dir)
            || status == p.model_path
            || status == path
        {
            return Err("use an independent absolute status path outside the session".into());
        }
    }
    if run_service {
        if let Some(pin) = pin.as_deref() {
            cold::validate_path(&p, pin, resume)?;
        }
        run(&p, pin.as_deref(), resume)
    } else {
        println!("Valid configuration. Model, wallet and RPC unchecked.");
        Ok(())
    }
}

fn main() {
    if let Err(err) = command() {
        eprintln!("{err}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wallet_paths_are_exact_and_unknown_fields_are_refused() {
        let word = "12".repeat(32);
        let siblings = vec![vec![&word; 3]; POOL5_QUAD_DEPTH];
        let mut opening = json!({"version":1,"commitment":word,"index":0,"siblings":siblings});
        let accepted = |data: &serde_json::Value| {
            serde_json::from_slice::<Opening>(&serde_json::to_vec(data).unwrap()).is_ok()
        };
        assert!(accepted(&opening));
        opening["rpc_url"] = json!("https://example.invalid");
        assert!(!accepted(&opening));
        opening.as_object_mut().unwrap().remove("rpc_url");
        opening["siblings"][7][1] = json!("0123");
        assert!(!accepted(&opening));
        opening["siblings"].as_array_mut().unwrap().clear();
        assert!(!accepted(&opening));
    }

    #[test]
    fn private_parse_errors_do_not_echo_inputs() {
        let mut file = NamedTempFile::new().unwrap();
        writeln!(file, "{{\"never-echo-this\":123}}").unwrap();
        let error = private_json::<Purchase>(file.path()).err().unwrap();
        assert!(!error.contains("never-echo-this"));
    }
}
