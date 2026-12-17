//! Private loopback buyer and provider mailbox, funded by the local D12 auction.
//! For full/cut with DREGG_MARKET_ROOT, retain a fresh DREGG_EXIT_PIN.
//! Run earned_exit --withdraw on the same private directory and market.
//! Keep the caller-supplied head directory protected across participants.
#[path = "private_purchase/cold.rs"]
mod cold;
#[path = "funded_inference/escrow.rs"]
mod escrow;
#[path = "private_purchase/finalize.rs"]
mod finalize;
#[path = "private_purchase/handoff.rs"]
mod handoff;
#[path = "private_purchase/peer_exit.rs"]
mod peer_exit;
#[path = "private_purchase/remote.rs"]
mod remote;
#[path = "private_purchase/renew.rs"]
mod renew;
#[path = "private_purchase/tender.rs"]
mod tender;
use dreggference_sdk::dreggfi_router::{
    draw_os_bytes, local_market::LocalMarket, DreggFiClientWallet,
};
use dreggference_wire::pool5_payword::{
    Pool5PayWordChannelTerms as Terms, ShieldedPayWordVerifier,
};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use std::os::unix::fs::OpenOptionsExt;
use std::{
    env, fs,
    io::{Read, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::Instant,
};

const QUOTE: [u8; 32] = [9; 32];
fn tier() -> SolanaSecurityTier {
    SolanaSecurityTier::Everyday80
}
fn root(n: u8) -> [u8; 32] {
    if let Some(d) = escrow::operator_wallet::payee(n) {
        return d.owner_root;
    }
    DreggFiClientWallet::from_webauthn_prf([n; 32], None)
        .unwrap()
        .descriptor()
        .owner_root
}
fn verify(terms: Terms, scope: [u8; 32], wire: &[u8]) -> Result<u32, String> {
    let mut v = ShieldedPayWordVerifier::new(terms, scope, 5).map_err(|e| format!("{e:?}"))?;
    v.verify_wire_tick(wire).map_err(|e| format!("{e:?}"))?;
    Ok(v.current_voucher().tick)
}

// Every invocation reopens the last durable worker frame. A duplicate may
// obtain another acknowledgement but cannot replace a newer frame.
fn receive(dir: &Path, terms: Terms, scope: [u8; 32], wire: &[u8]) -> Result<u32, String> {
    let tick = verify(terms, scope, wire)?;
    let lock = fs::File::options()
        .create(true)
        .write(true)
        .truncate(false)
        .open(dir.join("lock"))
        .map_err(|e| e.to_string())?;
    lock.lock().map_err(|e| e.to_string())?;
    let old = fs::read(dir.join("earned"));
    let prior = match old {
        Ok(b) if b == wire => {
            // The first attempt may have renamed the synced file but died
            // before syncing its directory. Finish that publication before ACK.
            fs::File::open(dir)
                .and_then(|d| d.sync_all())
                .map_err(|e| e.to_string())?;
            return Ok(tick);
        }
        Ok(b) => verify(terms, scope, &b)?,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => 0,
        Err(e) => return Err(e.to_string()),
    };
    if tick != prior + 1 || tick > 4 {
        return Err("out of order".into());
    }
    let publish = || -> std::io::Result<()> {
        let mut f = fs::OpenOptions::new()
            .create(true)
            .truncate(true)
            .write(true)
            .mode(0o600)
            .open(dir.join("pending"))?;
        f.write_all(wire)?;
        f.sync_all()?;
        fs::rename(dir.join("pending"), dir.join("earned"))?;
        fs::File::open(dir)?.sync_all()
    };
    publish().map_err(|e| e.to_string())?;
    Ok(tick)
}

// A fresh mailbox process gets only public terms and the signed-channel
// payment frame. It never sees a payer seed or the inference prompt.
fn mailbox(
    dir: &Path,
    terms: Terms,
    scope: [u8; 32],
    wire: &[u8; 108],
    lose: bool,
) -> std::io::Result<()> {
    let mut r = Command::new(env::current_exe()?)
        .env_remove("DREGG_BUYER_REQUEST")
        .env_remove("DREGG_BUYER_TAG")
        .arg(if lose { "deliver-drop" } else { "deliver" })
        .arg(dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let mut pipe = r.stdin.take().unwrap();
    for b in [
        &terms.pay_root,
        &terms.payee_owner_root,
        &terms.payer_refund_owner_root,
        &scope,
    ] {
        pipe.write_all(b)?;
    }
    pipe.write_all(&terms.max_ticks.to_le_bytes())?;
    pipe.write_all(wire)?;
    drop(pipe);
    let response = r.wait_with_output()?;
    if lose {
        assert_eq!(response.status.code(), Some(75));
        assert!(response.stdout.is_empty());
    } else {
        assert!(response.status.success());
        assert_eq!(response.stdout, [verify(terms, scope, wire).unwrap() as u8]);
    }
    Ok(())
}
struct Worker(std::process::Child);
impl Drop for Worker {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}
fn publish(dir: &Path, leaf: [u8; 32], tick: u8) -> std::io::Result<()> {
    let mut f = fs::OpenOptions::new()
        .create(true)
        .truncate(true)
        .write(true)
        .mode(0o600)
        .open(dir.join("next"))?;
    f.write_all(&leaf)?;
    f.write_all(&[tick])?;
    f.sync_all()?;
    fs::rename(dir.join("next"), dir.join("credit"))?;
    fs::File::open(dir)?.sync_all()
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    if matches!(
        env::args().nth(1).as_deref(),
        Some("r1-identity" | "r1-provider" | "r1-collect")
    ) {
        return remote::dispatch(&env::args().skip(1).collect::<Vec<_>>());
    }
    let arg = env::args()
        .nth(1)
        .ok_or("expected renew DIR, resident, full, cut, kill, suffix, audit DIR, balance, fault, lost, predelivery, stranded, withhold, endwithhold, resume or timeout")?;
    if matches!(arg.as_str(), "wallet-init" | "wallet-public") {
        let args: Vec<_> = env::args_os().skip(2).collect();
        let [id, dir] = args.as_slice() else {
            return Err("expected wallet-init or wallet-public ID PRIVATE_DIR".into());
        };
        let id = id.to_str().ok_or("invalid id")?.parse()?;
        return if arg == "wallet-init" {
            escrow::operator_wallet::init(id, Path::new(dir))
        } else {
            escrow::operator_wallet::export(id, Path::new(dir))
        };
    }
    escrow::operator_wallet::configure()?;
    if arg == "restore-summary" {
        return handoff::restore_summary();
    }
    if arg == "confirm" {
        return handoff::confirm(Path::new(
            &env::args_os().nth(2).ok_or("missing buyer job")?,
        ));
    }
    if arg == "signer" {
        return tender::signer();
    }
    if arg == "reconcile-final" {
        return finalize::recover();
    }
    if arg == "audit" {
        return handoff::audit(Path::new(
            &env::args_os().nth(2).ok_or("expected audit DIR")?,
        ));
    }
    if arg == "balance" {
        return handoff::balance();
    }
    if arg == "renew" {
        let dir = env::args_os().nth(2).ok_or("expected renew DIR")?;
        if env::args_os().nth(3).is_some() {
            return Err("expected renew DIR".into());
        }
        return renew::run(Path::new(&dir));
    }
    if arg == "prove" {
        return cold::prove(Path::new(&env::args().nth(2).ok_or("missing directory")?));
    }
    if matches!(arg.as_str(), "deliver-drop" | "deliver") {
        let mut public = [[0; 32]; 4];
        for b in &mut public {
            std::io::stdin().read_exact(b)?;
        }
        let [pay_root, payee_owner_root, payer_refund_owner_root, scope] = public;
        let mut capacity = [0; 8];
        std::io::stdin().read_exact(&mut capacity)?;
        let terms = Terms {
            pay_root,
            payee_owner_root,
            payer_refund_owner_root,
            max_ticks: u64::from_le_bytes(capacity),
            unit_price: 2,
            expiry_slot: 500,
        };
        let mut frame = [0; 108];
        std::io::stdin().read_exact(&mut frame)?;
        let tick = receive(
            Path::new(&env::args().nth(2).ok_or("missing mailbox")?),
            terms,
            scope,
            &frame,
        )?;
        if arg == "deliver-drop" {
            std::process::exit(75);
        }
        std::io::stdout().write_all(&[tick as u8])?;
        return Ok(());
    }
    // A bad benchmark option must fail before committing an auction spend.
    if let Some(raw) = env::var_os("DPW_REGISTRATION_WINDOW") {
        if !matches!(
            raw.to_str().and_then(|x| x.parse::<usize>().ok()),
            Some(1..=16)
        ) {
            return Err("expected registration window 1..=16".into());
        }
    }
    if matches!(arg.as_str(), "managed" | "suffix") && env::var_os("DREGG_MARKET_ROOT").is_none() {
        return Err("managed service requires an ordered market".into());
    }
    if env::var_os("DREGG_MARKET_ROOT").is_some() {
        if !matches!(arg.as_str(), "full" | "managed" | "cut" | "kill" | "suffix")
            || env::var_os("DREGG_EXIT_PIN").is_none()
        {
            return Err(
                "shared encrypted purchase requires full, managed, cut, kill or suffix and a fresh DREGG_EXIT_PIN".into(),
            );
        }
        escrow::configure_buyer_from_env()?;
        if escrow::buyer_prf()? != [42; 32]
            || (arg != "suffix" && escrow::worker_prf()? != [43; 32])
            || !matches!(
                env::var("DREGG_AUCTION_TIER").as_deref(),
                Err(env::VarError::NotPresent) | Ok("Everyday80")
            )
        {
            return Err(
                "shared encrypted purchase requires buyer 42, worker 43 (auctioned for suffix) and Everyday80".into(),
            );
        }
        for name in [
            "PRIVATE_BUYER",
            "DPW_LIVE_WORKER_BIN",
            "DREGG_BONSAI_2B_GGUF",
        ] {
            if name == "DPW_LIVE_WORKER_BIN" && env::var_os("DREGG_R1_PROVIDER").is_some() {
                continue;
            }
            if !env::var_os(name).is_some_and(|p| Path::new(&p).is_file()) {
                return Err(format!("missing encrypted purchase input {name}").into());
            }
        }
    }
    if arg == "resident" {
        if env::var_os("DREGG_EXIT_PIN").is_some() || env::var_os("BUYER_RESULT_PIN").is_some() {
            return Err("resident runs require distinct pins per lease; unset DREGG_EXIT_PIN and BUYER_RESULT_PIN".into());
        }
        use std::os::unix::fs::DirBuilderExt;
        let dir = env::current_dir()?.join(format!("operator-{}", std::process::id()));
        fs::DirBuilder::new().mode(0o700).create(&dir)?;
        fs::write(dir.join("key"), [46u8; 57])?;
        let (_worker, port) = spawn_worker("resident", &dir, 0, None)?;
        for i in 1..=3 {
            let start = Instant::now();
            purchase("full", Some((&dir, port)), i)?;
            eprintln!("resident lease {i} {:?}", start.elapsed());
        }
        return Ok(());
    }
    purchase(&arg, None, 0)
}

use handoff::replacement;

fn purchase(
    arg: &str,
    resident: Option<(&Path, u16)>,
    run: usize,
) -> Result<(), Box<dyn std::error::Error>> {
    assert!(matches!(
        arg,
        "full"
            | "managed"
            | "cut"
            | "kill"
            | "suffix"
            | "fault"
            | "timeout"
            | "lost"
            | "withhold"
            | "predelivery"
            | "stranded"
            | "resume"
            | "endwithhold"
    ));
    if matches!(arg, "timeout" | "withhold") && env::var_os("DREGG_EXIT_PIN").is_some() {
        return Err(
            "no earned exit for a zero-voucher trial; unset DREGG_EXIT_PIN to test the refund"
                .into(),
        );
    }
    // Refuse stale or aliased output pins before any debit. Retrying an
    // existing publication belongs to its original lease, not a new auction.
    if let Some(path) = env::var_os("BUYER_RESULT_PIN") {
        fn fresh(path: &Path) -> std::io::Result<PathBuf> {
            let parent = path
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or(Path::new("."))
                .canonicalize()?;
            let name = path
                .file_name()
                .ok_or_else(|| std::io::Error::other("invalid pin path"))?;
            let target = parent.join(name);
            match fs::symlink_metadata(&target) {
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(target),
                Err(e) => Err(e),
                Ok(_) => Err(std::io::Error::other(
                    "refusing an existing pin for a new purchase",
                )),
            }
        }
        let result = fresh(Path::new(&path))?;
        if let Some(exit) = env::var_os("DREGG_EXIT_PIN") {
            if fresh(Path::new(&exit))? == result {
                return Err("buyer and exit pins require separate files".into());
            }
        }
    }
    let managed =
        arg == "managed" || (arg == "suffix" && env::var_os("DREGG_MANAGED_ORDER").is_some());
    // Authenticate the provider before creating either the channel or the auction.
    let peer = remote::connect(arg)?;
    let compact = match env::var("DREGG_COMPACT_ORDER").as_deref() {
        Ok("1") => true,
        Ok("0") | Err(std::env::VarError::NotPresent) => false,
        _ => return Err("invalid compact order mode".into()),
    };
    if compact
        && (!managed
            || env::var("DREGG_COMPACT_ORDER").as_deref() != Ok("1")
            || ["DREGG_TENDER_DIR", "DREGG_MARKET_ROOT", "DREGG_EXIT_PIN"]
                .iter()
                .any(|k| env::var_os(k).is_none()))
    {
        return Err("compact payouts require managed operation, operator roster, exit authority and ordered host".into());
    }
    let dir = if managed {
        env::current_dir()?.join("worker")
    } else {
        env::current_dir()?.join(format!("private-{arg}-{}-{run}", std::process::id()))
    };
    use std::os::unix::fs::DirBuilderExt;
    fs::DirBuilder::new().mode(0o700).create(&dir)?;
    let start = Instant::now();
    let _guard = if managed {
        let lock = fs::File::open(".")?;
        lock.try_lock()?;
        Some(lock)
    } else {
        None
    };
    let mut market = env::var_os("DREGG_MARKET_ROOT")
        .map(|root| LocalMarket::open(Path::new(&root)))
        .transpose()?;
    let mut seed =
        zeroize::Zeroizing::new(draw_os_bytes::<32>().map_err(|_| "missing payer entropy")?);
    let t;
    let (mut bank, terms, award) = if arg == "suffix" {
        t = Instant::now();
        let (bank, terms, award) = replacement(market.as_ref().ok_or("missing market")?, &seed)?;
        (bank, terms, Some(award))
    } else {
        let (host, delivery) =
            escrow::auction_on(market.as_ref().and_then(LocalMarket::pool).cloned())?;
        eprintln!("auction {:?}", start.elapsed());
        t = Instant::now();
        let terms = Terms::open_registered(&seed, 5, 2, 500, root(43), root(42)).unwrap();
        (escrow::fund(host, delivery, terms)?, terms, None)
    };
    let winner = award.as_ref().map_or(43, tender::Tender::worker);
    let leaf = bank.live_leaf(terms)?;
    let operator = tender::pin(winner)?;
    if let Some(pin) = operator {
        let mut f = fs::File::create_new(dir.join("operator.pin"))?;
        f.write_all(&pin)?;
        f.sync_all()?;
    }
    if let Some(a) = &award {
        a.reserve(&dir, terms, leaf)?;
    }
    // Optional cold exit. Publish the funding snapshot before work starts,
    // and hand the expected digest and lease identity to a separate holder.
    let exit = if let Some(path) = env::var_os("DREGG_EXIT_PIN") {
        let mut receiver = fs::File::create_new(path)?;
        let (bytes, pin) = bank.funded_pool().export_ledger()?;
        let opening = bank.opening()?;
        let nf = dreggference_wire::pool5::pool5_nullifier(
            &terms.channel_key(&opening.secret),
            &leaf,
            opening.index.into(),
            &opening.scope,
        );
        if !compact {
            let mut ledger = fs::File::create_new(dir.join("ledger.bin"))?;
            ledger.write_all(&bytes)?;
            ledger.sync_all()?;
        }
        receiver.write_all(&pin)?;
        receiver.write_all(&nf)?;
        receiver.sync_all()?;
        if let Some(shared) = market.as_mut() {
            // Give the worker its opening and pin before publishing the debit.
            // The exit reader must refuse a standalone replay of this package.
            if compact {
                let public = operator.ok_or("missing external operator")?;
                let (reservation, acceptance) = tender::provision(
                    &dir,
                    terms,
                    leaf,
                    pin,
                    opening.index,
                    opening.secret,
                    opening.salt,
                )?;
                let ledger = env::var_os("DREGG_MARKET_ROOT").ok_or("missing market")?;
                dreggference_node::paid_service::r1::register(
                    Path::new(&ledger),
                    pin,
                    opening.index,
                    nf,
                    &reservation,
                    &public,
                    &acceptance,
                    &opening.buyer,
                )?;
            }
            cold::provision(&dir, opening, terms)?;
            let mut shared_pin = fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .mode(0o600)
                .open(dir.join("claim.pin"))?;
            shared_pin.write_all(&pin)?;
            shared_pin.sync_all()?;
            fs::File::open(&dir)?.sync_all()?;
            fs::File::open(env::current_dir()?)?.sync_all()?;
            if shared.commit(bank.funded_pool().clone())? != pin {
                return Err("shared funding head differs from issued channel".into());
            }
            eprintln!("ordered encrypted funding: {}", dir.display());
        }
        Some(receiver)
    } else {
        None
    };
    let shared = market.is_some();
    drop(market);
    eprintln!(
        "fund D12 Everyday80 {:?} reserve={}",
        t.elapsed(),
        terms.registered_amount().unwrap()
    );
    if arg == "timeout" {
        let refund = bank.opening()?.prove(terms, 0, terms.pay_root)?;
        // Exercise the actual ledger boundary on a non-mutating fork.
        for slot in [499, 500] {
            let mut fork = bank.funded_pool().clone();
            let result = fork.settle_payword(
                &refund.stmt,
                &refund.proof,
                tier(),
                slot,
                [79; 32],
                [80; 32],
                refund.envelopes.clone(),
            );
            assert_eq!(result.is_ok(), slot == 500);
            if slot == 499 {
                assert_eq!(fork.current_root(), bank.funded_pool().current_root());
            }
        }
        eprintln!("refund rejected at 499, accepted at 500");
        assert_eq!(bank.refund(terms)?, 140);
        assert!(bank.refund(terms).is_err());
        eprintln!("expiry refund=140 replay rejected");
        return Ok(());
    }
    let t = Instant::now();
    if !shared {
        cold::provision(&dir, bank.opening()?, terms)?;
    }
    if let Some(a) = &award {
        a.check(&dir, terms, leaf)?;
    }
    if let Some((operator, _)) = resident {
        publish(operator, leaf, 0)?;
    } else {
        publish(&dir, leaf, 0)?;
        if operator.is_none() && peer.is_none() {
            fs::write(dir.join("key"), [if winner == 45 { 47u8 } else { 46 }; 57])?;
        }
    }
    let outbox = if managed {
        dir.with_file_name("buyer")
    } else {
        dir.with_file_name(format!("buyer-{}-{run}", std::process::id()))
    };
    fs::DirBuilder::new().mode(0o700).create(&outbox)?;
    if shared && (managed || arg == "kill") {
        // Retain the buyer's own opening before service. The successor
        // needs no access to the failed worker's directory.
        cold::provision(&outbox, bank.opening()?, terms)?;
        if managed {
            let mut f = fs::File::create_new(outbox.join("claim.pin"))?;
            f.write_all(&fs::read(dir.join("claim.pin"))?)?;
            f.sync_all()?;
            if award.is_some() {
                let mut saved = fs::File::create_new(outbox.join("award"))?;
                saved.write_all(&fs::read(dir.join("award"))?)?;
                saved.sync_all()?;
            }
            if let Some(tag) = handoff::request_tag()? {
                let mut f = fs::File::create_new(outbox.join("request.tag"))?;
                f.write_all(tag.as_bytes())?;
                f.sync_all()?;
            }
            fs::File::open(&outbox)?.sync_all()?;
        }
        fs::File::open(env::current_dir()?)?.sync_all()?;
    }
    let expected = if arg == "resume" {
        // Kill the connection at tick two before ACK. The controller retains
        // the seed, while the new operator checks only its stored voucher.
        assert_eq!(
            serve("lost", &dir, &outbox, &bank, terms, &seed, 0, None, None)?,
            2
        );
        let earned = fs::read(dir.join("earned"))?;
        assert!(earned == fs::read(outbox.join("authorized"))?);
        let prior = verify(terms, bank.scope, &earned)?;
        assert_eq!(prior, 2);
        publish(&dir, bank.live_leaf(terms)?, prior as u8)?;
        eprintln!(
            "both sessions closed, replaying paid prefix of {} projections",
            prior * 24
        );
        serve(
            "resume", &dir, &outbox, &bank, terms, &seed, prior, None, None,
        )?
    } else {
        serve(arg, &dir, &outbox, &bank, terms, &seed, 0, resident, peer)?
    };
    zeroize::Zeroize::zeroize(&mut *seed);
    if expected == 0 {
        assert_eq!(bank.refund(terms)?, 140);
        eprintln!("no voucher, expiry restored 140");
        return Ok(());
    }
    let last = fs::read(dir.join("earned"))?;
    let tick = verify(terms, bank.scope, &last)?;
    assert_eq!(tick, expected);
    if !managed {
        let mut forged = last.clone();
        forged[107] ^= 1;
        assert!(bank.collect(terms, &forged).is_err());
    }
    assert_eq!(bank.live_leaf(terms)?, leaf);
    eprintln!(
        "buyer gone elapsed={:?} worker voucher={} bytes tick={tick}",
        t.elapsed(),
        last.len()
    );
    let t = Instant::now();
    let paid = u64::from(tick) * terms.unit_price;
    // Commit the agreed progress before starting an expensive randomized
    // proof. A restarted node can prove from this point without inference.
    if managed {
        let mut receiver = exit.ok_or("missing order authority")?;
        receiver.write_all(&paid.to_le_bytes())?;
        receiver.sync_all()?;
        if fs::read(outbox.join("authorized"))? != last {
            return Err("ambiguous buyer and worker checkpoints".into());
        }
        finalize::publish_state(winner, tick, leaf)?;
        return Ok(());
    }
    let result = Command::new(env::current_exe()?)
        .arg("prove")
        .arg(&dir)
        .env_clear()
        .env("DREGG_LOCAL_WORKER", winner.to_string())
        .env("RAYON_NUM_THREADS", "2")
        .stdin(Stdio::null())
        .stderr(Stdio::inherit())
        .output()?;
    if !result.status.success() {
        return Err("cold proof failed".into());
    }
    let bytes = &result.stdout;
    let claim = cold::parse(bytes)?;
    let mut package = fs::File::create_new(dir.join("claim.bin"))?;
    package.write_all(bytes)?;
    package.sync_all()?;
    if let Some(mut receiver) = exit {
        // The amount comes from the independently verified delivered frame.
        // This process must leave the funded ledger untouched for the receiver.
        receiver.write_all(&paid.to_le_bytes())?;
        receiver.sync_all()?;
        fs::File::open(&dir)?.sync_all()?;
        eprintln!(
            "Cold exit ready after parent departure: {} earned, claim {} B",
            paid,
            bytes.len()
        );
        return Ok(());
    }
    fs::File::open(&dir)?.sync_all()?;
    eprintln!("provider package {}", dir.display());
    eprintln!(
        "cold prove {:?} proof={} B delivery={} B",
        t.elapsed(),
        claim.proof.proof_bytes.len(),
        bytes.len()
    );
    assert!(cold::parse(&bytes[..bytes.len() - 1]).is_err());
    // Run each change through the same consumer; none may consume the leaf.
    let mutations: &[fn(&mut escrow::Claim)] = &[
        |c| c.stmt.pool_root[0] ^= 1,
        |c| c.stmt.pool_scope[0] ^= 1,
        |c| c.stmt.nf[0] ^= 1,
        |c| c.stmt.payee_proceeds_cm[0] ^= 1,
        |c| c.stmt.payer_refund_cm[0] ^= 1,
        |c| c.stmt.expiry_slot += 1,
        |c| c.stmt.settle_mode ^= 1,
        |c| c.stmt.binding[0] ^= 1,
        |c| c.proof.vk_digest[0] ^= 1,
        |c| c.proof.statements_root[0] ^= 1,
        |c| c.proof.proof_bytes[0] ^= 1,
        |c| c.proof.batch_count += 1,
        |c| c.proof.security_tier = 255,
        |c| c.envelopes[0][32] ^= 1,
        |c| c.envelopes[1][32] ^= 1,
        |c| c.envelopes.swap(0, 1),
    ];
    let saved = fs::read(dir.join("claim.bin"))?;
    for mutate in mutations {
        let mut bad = cold::parse(&saved)?;
        mutate(&mut bad);
        assert!(bank.apply_claim(terms, tick.into(), bad).is_err());
        assert_eq!(bank.live_leaf(terms)?, leaf);
    }
    eprintln!("rejected {} claim mutations", mutations.len());
    let t = Instant::now();
    assert_eq!(
        bank.apply_claim(terms, tick.into(), cold::parse(&saved)?)?,
        (paid, 140 - paid)
    );
    assert!(bank
        .apply_claim(terms, tick.into(), cold::parse(bytes)?)
        .is_err());
    assert!(bank.live_leaf(terms).is_err());
    assert!(bank.collect(terms, &last).is_err());
    assert!(bank.refund(terms).is_err());
    eprintln!(
        "collection {:?} worker={paid} buyer={} duplicate and timeout refused",
        t.elapsed(),
        140 - paid
    );
    Ok(())
}

fn spawn_worker(
    arg: &str,
    dir: &Path,
    prior: u32,
    lease: Option<Terms>,
) -> Result<(Worker, u16), Box<dyn std::error::Error>> {
    let t = Instant::now();
    let mut cmd = Command::new(env::var_os("DPW_LIVE_WORKER_BIN").ok_or("missing C++ worker")?);
    if arg == "resident" {
        cmd.arg("--pool5-resident");
    }
    if arg == "fault" {
        cmd.args(["--inject-fault-call", "54"]);
    }
    if arg == "suffix" {
        let ticks = lease.ok_or("missing suffix terms")?.max_ticks;
        cmd.arg("--pool5-base")
            .arg(((4 - ticks) * 24).to_string())
            .arg("--pool5-ticks")
            .arg(ticks.to_string());
    }
    if dir.join("operator.pin").try_exists()? {
        let id = if lease.ok_or("missing worker terms")?.payee_owner_root == root(45) {
            45
        } else {
            43
        };
        cmd.env("DREGG_OPERATOR_ID", id.to_string());
    } else {
        cmd.arg("--key-file").arg(dir.join("key"));
    }
    let mut worker = Worker(
        cmd.arg("--model")
            .arg(env::var_os("DREGG_BONSAI_2B_GGUF").ok_or("no model")?)
            .args(["--host", "127.0.0.1", "--port", "0", "--port-file"])
            .arg(dir.join(format!("port-{prior}")))
            .env_remove("DREGG_TENDER_DIR")
            .env_remove("DREGG_WALLET_ROSTER")
            .env_remove("DPW_ORDER_PIN")
            .arg("--pool5-window")
            .arg(dir.join("credit"))
            .args([
                "--mode",
                "stream",
                "--model-id",
                "1",
                "--threads",
                "2",
                "--verbose",
            ])
            .env_remove("DREGG_BUYER_REQUEST")
            .env_remove("DREGG_BUYER_TAG")
            .env_remove("PRIVATE_SKETCH_DIR")
            .env_remove("DREGG_PREFIX_JOB")
            .env_remove("DREGG_EXIT_PIN")
            .env_remove("DREGG_MARKET_ROOT")
            .env_remove("BUYER_RESULT_PIN")
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .spawn()?,
    );
    let port = loop {
        if let Ok(s) = fs::read_to_string(dir.join(format!("port-{prior}"))) {
            if let Ok(n) = s.trim().parse::<u16>() {
                break n;
            }
        }
        if worker.0.try_wait()?.is_some() || t.elapsed().as_secs() > 30 {
            return Err("worker failed".into());
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    };
    eprintln!("worker ready {:?}", t.elapsed());

    Ok((worker, port))
}

// Recheck the ordered head without holding the market lock while waiting
// for the GPU, the buyer, or the mailbox. Each permit belongs to one leaf.
fn check_live(
    dir: &Path,
    bank: &escrow::Escrow,
    terms: Terms,
) -> Result<(), Box<dyn std::error::Error>> {
    let Some(root) = env::var_os("DREGG_MARKET_ROOT") else {
        return Ok(());
    };
    let market = LocalMarket::open(Path::new(&root))?;
    let pin = fs::read(dir.join("claim.pin"))?
        .try_into()
        .map_err(|_| "invalid encrypted funding pin")?;
    let opening = bank.opening()?;
    let channel = terms.channel_note(
        QUOTE,
        terms.registered_amount().map_err(|_| "invalid terms")?,
        &opening.secret,
        opening.salt,
    );
    let pool = market.pool().ok_or("missing ordered ledger")?;
    if !market.contains(pin)?
        || pool.pool_scope() != opening.scope
        || pool.live_payword_leaf(&terms, &channel, opening.index.into(), &opening.secret)
            != Some(bank.leaf)
    {
        return Err("encrypted purchase channel unavailable at current ledger".into());
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn serve(
    arg: &str,
    dir: &Path,
    outbox: &Path,
    bank: &escrow::Escrow,
    terms: Terms,
    seed: &[u8; 32],
    prior: u32,
    resident: Option<(&Path, u16)>,
    mut peer: Option<remote::Link>,
) -> Result<u32, Box<dyn std::error::Error>> {
    let leaf = bank.live_leaf(terms)?;
    check_live(dir, bank, terms)?;
    let t = Instant::now();
    let (mut worker, port) = if let Some(link) = &mut peer {
        (None, remote::start(link, dir, leaf)?)
    } else if let Some((_, port)) = resident {
        (None, port)
    } else {
        let (worker, port) = spawn_worker(arg, dir, prior, Some(terms))?;
        (Some(worker), port)
    };
    let mut buyer = Command::new(env::var_os("PRIVATE_BUYER").ok_or("missing PRIVATE_BUYER")?);
    // A normal local market-node order always uses the native gate.
    // Compact external signers have a distinct admission and payout path.
    let native = env::var("DREGG_NATIVE_R1").as_deref() == Ok("1")
        || (env::var("DREGG_MANAGED_ORDER").as_deref() == Ok("1")
            && matches!(arg, "managed" | "suffix")
            && env::var("DREGG_COMPACT_ORDER").as_deref() != Ok("1"));
    // A full-capacity suffix discloses the last PayWord preimage. Never
    // derive the buyer's Bushel signing or checkpoint key from that word.
    // Keep this independent key for exactly the life of this controller.
    let approval = if native {
        buyer.env("DREGG_NATIVE_R1", "2");
        Some(zeroize::Zeroizing::new(
            draw_os_bytes::<32>().map_err(|_| "missing R1 approval entropy")?,
        ))
    } else {
        None
    };
    buyer
        .env_remove("DPW_ORDER_PIN")
        .env_remove("DREGG_R1_PROVIDER")
        .env_remove("DREGG_R1_IDENTITY")
        .env_remove("DREGG_TENDER_DIR");
    if dir.join("operator.pin").try_exists()? {
        buyer.env("DPW_ORDER_PIN", dir.join("operator.pin"));
    }
    buyer
        .arg("decode")
        .env("BUYER_OUTBOX", &outbox)
        .env("POOL5_PORT", port.to_string())
        .env(
            "POOL5_PURCHASE",
            if arg == "stranded" {
                "predelivery"
            } else {
                arg
            },
        )
        .env_remove("DREGG_R1_RECOVER")
        .env_remove("DREGG_PREFIX_JOB")
        .env_remove("PREPARE_ONLY")
        .env_remove("SPLIT_SETUP")
        .env_remove("FAULT_FIRST")
        .env_remove("REPEAT")
        .env("PACKED_ROWS", "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped());
    // A replacement buyer gets the original funded terms and payer secret
    // over a fresh pipe. The funding controller survives both processes.
    let launch = |cmd: &mut Command| -> std::io::Result<_> {
        let mut child = cmd.spawn()?;
        let mut input = child.stdin.take().unwrap();
        let output = child.stdout.take().unwrap();
        for b in [
            seed,
            &bank.scope,
            &leaf,
            &terms.payee_owner_root,
            &terms.payer_refund_owner_root,
            &terms.pay_root,
        ] {
            input.write_all(b)?;
        }
        if let Some(key) = &approval {
            input.write_all(key.as_ref())?;
        }
        if arg == "suffix" {
            input.write_all(&[
                if terms.payee_owner_root == root(45) {
                    47
                } else {
                    46
                },
                terms.max_ticks as u8,
            ])?;
        }
        Ok((child, input, output))
    };
    let (mut child, mut input, mut output) = launch(&mut buyer)?;
    let managed =
        arg == "managed" || (arg == "suffix" && env::var_os("DREGG_MANAGED_ORDER").is_some());
    let expected = match arg {
        "full" | "managed" | "resume" => 4,
        "suffix" => terms.max_ticks as u32,
        "endwithhold" => 3,
        "withhold" => 0,
        _ => 2,
    };
    let mut first = None;
    for i in prior + 1..=expected {
        assert_eq!(bank.live_leaf(terms)?, leaf);
        let mut wire = [0u8; 108];
        if matches!(arg, "predelivery" | "stranded") && i == 2 {
            assert_eq!(output.read(&mut wire)?, 0);
            assert_eq!(child.wait()?.code(), Some(77));
            assert_eq!(
                verify(terms, bank.scope, &fs::read(dir.join("earned"))?)?,
                1
            );
            if arg == "stranded" {
                // The buyer has exited and its outbox cannot be consulted.
                eprintln!("buyer absent before delivery, worker holds tick 1");
                break;
            }
            wire = fs::read(outbox.join("authorized"))?
                .try_into()
                .map_err(|_| "bad buyer checkpoint")?;
            assert_eq!(verify(terms, bank.scope, &wire)?, 2);
            mailbox(dir, terms, bank.scope, &wire, false)?;
            eprintln!("recovered undelivered buyer tick 2, worker held tick 1");
            break;
        }
        if managed {
            // EOF between complete frames only. A torn frame, bad proof,
            // payment error or ambiguous checkpoint cannot fund a successor.
            let recovered = if output.read(&mut wire[..1])? == 0 {
                let status = child.wait()?;
                if !status.success() && status.code() != Some(74) && arg == "managed" && native {
                    // A dead buyer's status never authorizes a voucher. A fresh
                    // buyer must find the exact paid prefix and a committed
                    // decision for this tick before touching the payer.
                    drop(worker.take());
                    check_live(dir, bank, terms)?;
                    if i == 1 {
                        // Never send a replacement the payer seed if there
                        // is no first decision to recover. The order owner
                        // alone can close an idle lease after expiry.
                        dreggference_node::paid_service::r1_group::require_publication(
                            outbox, leaf, i,
                        )?;
                    }
                    let earned = dir.join("earned");
                    let authorized = outbox.join("authorized");
                    let prior = if i == 1 {
                        if earned.try_exists()? {
                            return Err("unexpected initial R1 credit".into());
                        }
                        None
                    } else {
                        let frame = fs::read(&earned)?;
                        if verify(terms, bank.scope, &frame)? != i - 1 {
                            return Err("wrong R1 prior credit".into());
                        }
                        Some(frame)
                    };
                    let staged = if authorized.try_exists()? {
                        Some(fs::read(&authorized)?)
                    } else {
                        None
                    };
                    let unsent = if staged == prior {
                        None
                    } else {
                        let saved = staged.ok_or("missing prior authorization")?;
                        if verify(terms, bank.scope, &saved)? != i {
                            return Err("ambiguous R1 outbox".into());
                        }
                        Some(saved)
                    };
                    if i != expected && outbox.join("result.bin").try_exists()? {
                        return Err("premature R1 delivery".into());
                    }
                    eprintln!("native R1 buyer stopped before tick {i}: {status}");
                    (child, input, output) = launch(buyer.env("DREGG_R1_RECOVER", i.to_string()))?;
                    if output.read(&mut wire[..1])? == 0 {
                        let stop = child.wait()?;
                        if stop.code() == Some(79)
                            && i > 1
                            && unsent.is_none()
                            && !outbox.join("result.bin").try_exists()?
                        {
                            check_live(dir, bank, terms)?;
                            eprintln!(
                                "native R1 retained {} earned ticks, incomplete group unpaid",
                                i - 1
                            );
                            return Ok(i - 1);
                        }
                        return Err(format!("no recoverable R1 voucher at tick {i}: {stop}").into());
                    }
                    output.read_exact(&mut wire[1..])?;
                    if let Some(saved) = unsent {
                        if saved != wire {
                            return Err("R1 recovery changed the synchronized voucher".into());
                        }
                        eprintln!("R1 recovered byte-identical synchronized tick {i}");
                    }
                    if fs::read(outbox.join("authorized"))? != wire {
                        return Err("recovered authorization differs from delivery".into());
                    }
                    true
                } else {
                    if status.code() != Some(74) || i == 1 {
                        return Err(format!("service stopped before tick {i}: {status}").into());
                    }
                    let prior = fs::read(dir.join("earned"))?;
                    if prior != fs::read(outbox.join("authorized"))?
                        || verify(terms, bank.scope, &prior)? != i - 1
                        || outbox.join("result.bin").try_exists()?
                    {
                        return Err("ambiguous disconnect".into());
                    }
                    check_live(dir, bank, terms)?;
                    return Ok(i - 1);
                }
            } else {
                output.read_exact(&mut wire[1..])?;
                false
            };
            if verify(terms, bank.scope, &wire)? != i {
                return Err("unexpected voucher sequence".into());
            }
            if native {
                dreggference_node::paid_service::r1_group::require_publication(outbox, leaf, i)?;
            }
            check_live(dir, bank, terms)?;
            if let Some(link) = &mut peer {
                remote::credit(link, dir, &wire, i)?;
            }
            tender::credit(dir, terms, leaf, &wire, i)?;
            if env::var("DREGG_COMPACT_ORDER").as_deref() == Ok("1") {
                // Once the external signer has acknowledged the exact frame,
                // the controller needs only a durable local replay copy.
                receive(dir, terms, bank.scope, &wire)?;
            } else {
                mailbox(dir, terms, bank.scope, &wire, false)?;
            }
            publish(dir, leaf, i as u8)?;
            let stress = recovered
                && (env::var_os("DREGG_R1_CUT_BEFORE_ISSUE").is_some()
                    || env::var_os("DREGG_R1_CUT_AFTER_SYNC").is_some());
            if stress {
                // Exercise retransmission against the durable mailbox. The
                // same tick cannot issue another credit or advance the permit.
                for _ in 0..2 {
                    input.write_all(&[0])?;
                    let mut retry = [0; 108];
                    output.read_exact(&mut retry)?;
                    if retry != wire || fs::read(dir.join("earned"))? != wire {
                        return Err("changed recovered R1 voucher on retry".into());
                    }
                    receive(dir, terms, bank.scope, &retry)?;
                }
            }
            input.write_all(&[i as u8])?;
            if recovered {
                drop(input);
                if output.read(&mut [0])? != 0
                    || child.wait()?.code() != Some(74)
                    || outbox.join("result.bin").try_exists()? != (i == expected)
                {
                    return Err("expected one recovered tick and paid-prefix stop".into());
                }
                check_live(dir, bank, terms)?;
                eprintln!(
                    "native R1 recovered tick {i}, lost ACKs={}",
                    if stress { 2 } else { 0 }
                );
                return Ok(i);
            }
            continue;
        }
        output.read_exact(&mut wire)?;
        let mut bad = wire;
        bad[107] ^= 1;
        assert!(receive(dir, terms, bank.scope, &bad).is_err());
        assert!(verify(terms, [0; 32], &wire).is_err());
        let mut foreign = terms;
        foreign.pay_root[0] ^= 1;
        assert!(verify(foreign, bank.scope, &wire).is_err());
        assert_eq!(verify(terms, bank.scope, &wire)?, i);
        check_live(dir, bank, terms)?;
        mailbox(dir, terms, bank.scope, &wire, true)?;
        let recorded = fs::read(dir.join("earned"))?;
        assert_eq!(verify(terms, bank.scope, &recorded)?, i);
        publish(
            resident.map_or(dir, |(operator, _)| operator),
            leaf,
            i as u8,
        )?;
        if i == prior + 1 {
            first = Some(wire);
        }
        if arg == "lost" && i == 2 {
            // Simulate transport loss after the worker durably accepted the
            // voucher but before any acknowledgement reached the buyer.
            break;
        }
        // Discard the acknowledgement twice. Demand the exact same delivery.
        for loss in 0..2 {
            input.write_all(&[0])?;
            let mut retry = [0u8; 108];
            output.read_exact(&mut retry)?;
            assert!(retry == wire);
            mailbox(dir, terms, bank.scope, &retry, loss == 0)?;
        }
        input.write_all(&[i as u8])?;
        // The buyer and worker also write to this pipe. Format the complete
        // acknowledgement before writing so the summary parser sees one event.
        std::io::stderr()
            .lock()
            .write_all(format!("ack tick={i} after two losses {:?}\n", t.elapsed()).as_bytes())?;
    }
    if arg == "kill" {
        let mut marker = [0];
        output.read_exact(&mut marker)?;
        assert_eq!(marker, [53]);
        let op = &mut worker.as_mut().ok_or("missing worker")?.0;
        op.kill()?;
        use std::os::unix::process::ExitStatusExt;
        assert_eq!(op.wait()?.signal(), Some(9));
        input.write_all(&marker)?;
    }
    drop(input);
    let status = child.wait()?;
    if arg == "lost" {
        assert_eq!(status.code(), Some(76));
    } else if matches!(arg, "predelivery" | "stranded") {
        assert_eq!(status.code(), Some(77));
    } else if !status.success() {
        return Err(format!("buyer stopped: {status}").into());
    }
    drop(worker);
    if expected == 0 {
        assert!(!dir.join("earned").exists());
        return Ok(0);
    }
    let expected = if arg == "stranded" { 1 } else { expected };
    if !managed && expected > prior + 1 {
        assert!(receive(dir, terms, bank.scope, &first.unwrap()).is_err());
    }
    drop(output);
    Ok(expected)
}
