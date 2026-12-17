//! Registered-model purchase funded by a local D12 auction.
//! No live transactions. Independent replay, signatures and meter are real.
//!
//! The network this process runs on (Pool5 scope, quote asset, clock, schedule
//! and operator roster) is one `dreggference_node::market_network::Deployment`,
//! selected once in `main`. Every slot a record carries is read from its clock
//! and derived by its schedule. A tender's deadline is chosen once, when the
//! buyer writes the tender, and every later check reads it from the signed
//! tender or channel terms.
mod access;
mod audit;
mod audit_rpc;
mod funding;
mod mandate;
mod circulate;
pub(crate) mod r1_report;
mod rpc;
mod rpc_bids;
mod rpc_client;
mod rpc_start;
mod notice;
mod open_run;
mod pool5;

use dreggference_node::paid_service::compact::tree as compact_tree;
mod operator_claim;
mod payout;
mod payout_apply;
mod payout_rpc;
use dreggference_node::paid_service::unix::funding_peer;
mod archive;
mod capacity;
mod close;
pub(crate) use close::refund_idle_r1;
use dreggference_sdk::dreggfi_router::local_market::LocalMarket;
/// The network selected at startup. `main` reports an invalid description
/// before any command runs, so the selection cannot fail here.
fn net() -> &'static Deployment {
    market_network::current().expect("market-node selects its network before dispatch")
}
/// The quote asset of every channel on this network.
/// The host clock in UNIX seconds: the era of Authmesh grants and the window of signed offers.
fn unix_now() -> std::result::Result<u64, String> {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .map_err(|_| "host clock before 1970".into())
}

fn quote() -> [u8; 32] {
    net().asset
}
/// Advance the buyer's order authority to the network slot before it issues
/// or checks a statement dated at that slot. No request of a live lease may
/// lapse on the way: its only expiry is the channel's own.
fn advance(portal: &mut AnchorPortalHost, now: u64) -> Result<()> {
    if now > portal.current_era()
        && !portal
            .advance_era(now)
            .map_err(|e| format!("advance buyer authority: {e:?}"))?
            .is_empty()
    {
        return Err("a buyer request expired before the network slot".into());
    }
    Ok(())
}
/// The roles below need the network's ledger: a Pool5 pool on chain, or the
/// ordered local ledger directory.
fn require_market() -> Result<()> {
    if pool5::deployment().is_none() && std::env::var_os("DREGG_MARKET_ROOT").is_none() {
        return Err("set DREGG_MARKET_ROOT to the shared private ledger directory".into());
    }
    Ok(())
}
fn shared_market() -> Result<Option<LocalMarket>> {
    std::env::var_os("DREGG_MARKET_ROOT")
        .map(|root| LocalMarket::open(std::path::Path::new(&root)).map_err(Into::into))
        .transpose()
}
fn check_head(
    pin: [u8; 32],
    original: &dreggference_sdk::dreggfi_router::ChainShieldedPool,
    index: u64,
    terms: dreggference_wire::pool5_payword::Pool5PayWordChannelTerms,
    secret: [u8; 32],
    salt: [u8; 24],
) -> Result<()> {
    if let Some(market) = shared_market()? {
        if !market.contains(pin)? {
            return Err("funding checkpoint was never ordered".into());
        }
        let pool = market.pool().ok_or("missing common ledger")?;
        LiveLease::admit_local(
            pool,
            original.pool_scope(),
            quote(),
            index,
            terms,
            secret,
            salt,
            net().fresh()?,
        )?;
    }
    Ok(())
}

mod directory;
mod quotes;
use dreggference_sdk::provider_market::workshop;

#[cfg(test)]
mod prompt_tests;
#[cfg(test)]
mod renewal_test;

mod resident;
use dreggference_node::paid_service::unix::{self as remote, frontier, transport};
mod recovery;
use dreggference_node::bonsai_engine::meter::ControllerHistory;

#[path = "../../../dreggference-sdk/examples/funded_inference/claim.rs"]
mod codec;
#[allow(dead_code)]
#[path = "../../../dreggference-sdk/examples/funded_inference/escrow.rs"]
pub(crate) mod escrow;
use dreggference_sdk::dreggfi_router::draw_os_bytes;
use dsig_solana_wire::pcs::SolanaSecurityTier;
/// The quote asset of the workshop auction fixture. The included `escrow` and
/// `codec` files read it by this name: they mint the buyer's units in the
/// ordered local ledger and open its notes. The market reads the asset of its
/// network through [`quote`], so a network with another asset cannot be funded
/// by the fixture and fails at the first leaf comparison.
const QUOTE: [u8; 32] = [9; 32];
fn tier() -> SolanaSecurityTier {
    if std::env::var("DREGG_AUCTION_TIER").as_deref() == Ok("Standard128") {
        SolanaSecurityTier::Standard128
    } else {
        SolanaSecurityTier::Everyday80
    }
}
#[allow(dead_code)]
mod observer {
    include!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../dreggference-sdk/tests/support/observer.rs"
    ));
}
use dreggference_node::{
    bonsai_engine::meter::{InferencePolicy, WorkerJournal},
    market_network::{self, Deployment},
    paid_service::{
        purchase::{Purchase, PurchaseRequest, ServingWorker},
        session::SessionChallenge,
        LiveLease, PaidModel, PaidWorker,
    },
    receipt_pq::ReceiptPqKey,
};
use dreggference_sdk::{
    provider_market::{
        BuyerPolicy, Market, Offer, Request, Reservation, ReservationRequest, WorkerPin,
        RESERVATION_DOMAIN,
    },
    service_bill::{Bill, LeaseUsage},
};
use dreggference_wire::receipt::sha256;
use panzk_zkvm::{anchor_powercall::AnchorPortalHost, captp_vat::MembraneRegistry};
#[cfg(unix)]
use std::os::unix::fs::DirBuilderExt;
use std::{error::Error, path::PathBuf};
type Result<T> = std::result::Result<T, Box<dyn Error>>;
static REGISTRATION: std::sync::OnceLock<dreggference_node::paid_service::Registration> =
    std::sync::OnceLock::new();
/// The model this process serves or replays: `market.model` of the network
/// description named by DREGG_NETWORK, or the registered 2B without one.
/// MODEL is the pinned file for a registered model and `-` for the
/// synthetic model of a local stack.
fn open_model(path: &str) -> Result<PaidModel> {
    let choice = dreggference_node::network::Model::from_env()?;
    let model = PaidModel::open(&choice, std::path::Path::new(path))?;
    let _ = REGISTRATION.set(model.registration());
    Ok(model)
}
/// The same selection for commands that check records without the weights.
fn registration() -> Result<dreggference_node::paid_service::Registration> {
    if let Some(known) = REGISTRATION.get() {
        return Ok(*known);
    }
    let choice = dreggference_node::network::Model::from_env()?;
    let known = dreggference_node::paid_service::Registration::of(&choice)?;
    Ok(*REGISTRATION.get_or_init(|| known))
}
fn signed_replay() -> bool {
    std::env::var("DREGG_INFERENCE_PROFILE").as_deref() == Ok("signed-replay")
}
fn serving_profile(worker: PaidWorker<'_>) -> PaidWorker<'_> {
    if signed_replay() {
        worker.with_signed_replay()
    } else {
        worker
    }
}
fn policy_digest() -> [u8; 32] {
    if signed_replay() {
        return workshop::signed_replay_policy(tier().tag());
    }
    workshop::policy_digest(tier().tag())
}
/// The buyer reads its clock once here. The resulting expiry is the tender
/// deadline and the channel expiry of every record this order signs.
fn parse_order(args: &[String], network: bool) -> Result<PurchaseRequest> {
    let scope = net().scope();
    let mut request = PurchaseRequest {
        prompt: args[3]
            .split(",")
            .map(str::parse)
            .collect::<std::result::Result<_, _>>()?,
        temperature_q16: 65536,
        steps: args[4].parse()?,
        max_ticks: args[5].parse()?,
        unit_price: args[6].parse()?,
        budget: args[7].parse()?,
        expiry_slot: net().schedule.deadline(net().now()?)?,
        scope,
        asset: quote(),
        worker: escrow::worker_root()?,
        buyer: escrow::buyer_root()?,
    };
    if request.prompt.len() > 4096 {
        return Err("prompt exceeds 4096 tokens".into());
    }
    if network {
        request.unit_price =
            quotes::policy(request.max_ticks, request.unit_price, request.budget)?.max_price;
    }
    request.reservation()?;
    if request.budget > dreggference_sdk::service_bill::JSON_INTEGER_MAX {
        return Err("budget cannot be represented exactly in the JSON result".into());
    }
    Ok(request)
}

const HELP: &str = r#"Local D12 registered purchases. No live transactions.
  --operator MODEL STATE LEDGER_ROOT PRICE CAPACITY JOBS
  --resume-operator MODEL STATE LEDGER_ROOT PRICE CAPACITY JOBS
  --buy MODEL ORDER PROMPT_CSV STEPS CAPACITY MAX_PRICE BUDGET DIRECTORY
  --prepare-buy MODEL ORDER PROMPT_CSV STEPS CAPACITY MAX_PRICE BUDGET DIRECTORY
  --resume-buy MODEL ORDER
  --recover-result MODEL ORDER
  --archive-result MODEL ORDER NEW_RESCUE_KEY SHARD_A SHARD_B SHARD_C
  --recover-archive MODEL RESCUE_KEY SHARD_A SHARD_B
  --local-fixture MODEL ORDER PROMPT_CSV STEPS CAPACITY PRICE BUDGET [ROW_CACHE]
  --reserve-only MODEL ORDER PROMPT_CSV STEPS CAPACITY PRICE BUDGET [ROW_CACHE]
  --collect ORDER CAPACITY PRICE TICK FUNDED_PIN
  --timeout ORDER CAPACITY PRICE SLOT FUNDED_PIN
  --balance ORDER CAPACITY PRICE TICK FUNDED_PIN
  --encrypted-balance DIR EXIT_AUTHORITY

Set DREGG_MARKET_ROOT to the common private ledger for all network roles.
For remote orders use a new direct child of LEDGER_ROOT. Directory lines
pair a trusted socket path with the operator key hash and payout root (base58).
Use DREGG_OPERATOR_DIR for cold worker collection and DREGG_LOCAL_BUYER=44
for the second buyer. Default buyer 42. Collection and timeout emit binary
authority or pin bytes. Feed the terminal pin to --balance on stdin.
See docs/notes/market-resident.md for restart and settlement commands."#;

pub(crate) fn run_args(mut args: Vec<String>) -> Result<()> {
    match std::env::var("DREGG_INFERENCE_PROFILE").as_deref() {
        Ok("signed-replay" | "stapled") | Err(std::env::VarError::NotPresent) => (),
        _ => return Err("expected DREGG_INFERENCE_PROFILE=signed-replay or stapled".into()),
    }
    match args.first().map(String::as_str) {
        Some("--audit-prove" | "--audit-verify" | "--audit-verify-many") => {
            return audit::run(&args)
        }
        Some("--audit-identity" | "--audit-serve" | "--audit-fetch") => {
            return audit_rpc::run(&args)
        }
        _ => (),
    }
    match std::env::var("DREGG_AUCTION_TIER").as_deref() {
        Ok("Everyday80" | "Standard128") | Err(std::env::VarError::NotPresent) => (),
        _ => return Err("unknown settlement tier".into()),
    }

    if args.as_slice() == ["--note-agent"] {
        return mandate::circulation::serve();
    }
    if matches!(
        args.first().map(String::as_str),
        Some("--note-wallet" | "--note-open" | "--note-pay" | "--r1-pay")
    ) {
        return circulate::run(&args);
    }
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help") {
        println!("{HELP}");
        return Ok(());
    }
    if matches!(
        args.first().map(String::as_str),
        Some("--operator" | "--resume-operator")
    ) {
        let peer = std::env::var_os("DREGG_FUNDING_PEER").is_some();
        let listen = std::env::var_os("DREGG_LISTEN").is_some();
        if pool5::deployment().is_some() {
            // The operator reads the pool itself; it has no funding peer.
            if peer || !listen {
                return Err("an operator on a Pool5 network listens on iroh (DREGG_LISTEN) and reads the pool, with no DREGG_FUNDING_PEER".into());
            }
        } else if peer != listen {
            return Err("iroh operators require both DREGG_LISTEN and DREGG_FUNDING_PEER".into());
        } else if !peer {
            require_market()?;
        }
        return resident::run(&args);
    }
    if args[0] == "--funding-peer" {
        if pool5::deployment().is_some() {
            return Err("a Pool5 network has no funding peer: operators read the pool".into());
        }
        require_market()?;
        return Ok(funding_peer::run(&args)?);
    }
    if args[0] == "--retain" {
        return pool5::retain(&args);
    }
    if args[0] == "--release" {
        return pool5::release(&args);
    }
    if args[0] == "--refund" {
        return pool5::refund(&args);
    }
    if args[0] == "--deposit" {
        return pool5::deposit_note(&args);
    }
    if args[0] == "--pay" {
        return pool5::pay(&args);
    }
    if args[0] == "--owner" {
        return pool5::owner(&args);
    }
    if args[0] == "--timeout" && pool5::deployment().is_some() {
        return Err("on a Pool5 network an expired order is refunded with: refund ORDER".into());
    }
    if matches!(
        args[0].as_str(),
        "--payout-host"
            | "--payout"
            | "--compact-payout-host"
            | "--compact-payout"
            | "--encrypted-payout"
            | "--retain-host"
            | "--compact-retain"
            | "--encrypted-retain"
            | "--compact-redeem"
            | "--encrypted-redeem"
    ) {
        return payout::run(&args);
    }
    if args[0] == "--export-payment" {
        return operator_claim::export(&args);
    }
    escrow::configure_buyer_from_env()?;
    if args[0] == "--recover-reserve" {
        let [_, dir] = args.as_slice() else {
            return Err("expected recover-reserve ORDER".into());
        };
        require_market()?;
        return recovery::recover_reserve(std::path::Path::new(dir));
    }
    if args[0] == "--check-reserve" {
        let [_, dir] = args.as_slice() else {
            return Err("expected check-reserve ORDER".into());
        };
        require_market()?;
        return recovery::check_reserve(std::path::Path::new(dir));
    }
    if args[0] == "--quotes" {
        return quotes::run(&args);
    }
    let export = args[0] == "--archive-result";
    if export && args.len() != 7 {
        return Err(
            "usage: --archive-result MODEL ORDER NEW_RESCUE_KEY SHARD_A SHARD_B SHARD_C".into(),
        );
    }
    let archive_context = if export {
        Some(archive::context()?)
    } else {
        None
    };
    let _restored = if args[0] == "--recover-archive" {
        require_market()?;
        let restored = archive::restore(&args)?;
        args = vec![
            "--recover-result".into(),
            args[1].clone(),
            restored
                .path()
                .to_str()
                .ok_or("invalid private directory")?
                .into(),
        ];
        Some(restored)
    } else {
        None
    };
    let network = matches!(
        args.first().map(String::as_str),
        Some("--buy" | "--prepare-buy")
    );
    if network && args.len() != 9 {
        return Err(
            "usage: --buy MODEL OUTDIR PROMPT_CSV STEPS CAPACITY MAX_PRICE BUDGET DIRECTORY".into(),
        );
    }
    if matches!(
        args.first().map(String::as_str),
        Some(
            "--collect"
                | "--balance"
                | "--recover-balance"
                | "--export-notice"
                | "--retained-balance"
                | "--recover-retained-balance"
                | "--timeout"
        )
    ) {
        return close::run(&args);
    }
    if matches!(
        args[0].as_str(),
        "--encrypted-balance" | "--encrypted-retained-balance"
    ) {
        let [_, dir, authority] = args.as_slice() else {
            return Err("expected --encrypted-balance DIR EXIT_AUTHORITY".into());
        };
        return close::encrypted_balance(
            std::path::Path::new(dir),
            std::path::Path::new(authority),
            args[0] == "--encrypted-retained-balance",
        );
    }
    let read_only = export || args[0] == "--recover-result";
    let restart = read_only || args[0] == "--resume-buy";
    if restart && !export && args.len() != 3 {
        return Err("usage: --resume-buy MODEL OUTDIR".into());
    }
    if !restart
        && (!(8..=9).contains(&args.len())
            || !matches!(
                args[0].as_str(),
                "--local-fixture" | "--reserve-only" | "--buy" | "--prepare-buy"
            ))
    {
        return Err("usage: verified_purchase (--local-fixture | --reserve-only) MODEL OUTDIR PROMPT_CSV STEPS CAPACITY PRICE BUDGET [ROW_CACHE]".into());
    }
    let proposed = if restart {
        None
    } else {
        Some(parse_order(&args, network)?)
    };
    let model = open_model(&args[1])?;
    let verifier = model.verifier()?;
    let dir = PathBuf::from(&args[2]);
    if network || restart {
        require_market()?;
    }
    // Discovery failure must not consume a private head, a key or an order name.
    let discovery = if network {
        if recovery::head(&dir).try_exists()? {
            return Err("independent buyer head already exists".into());
        }
        resident::validate_dir(&dir)?;
        let request = proposed.as_ref().ok_or("missing order")?;
        let key = access::PendingKey::new()?;
        let mandate = mandate::Pending::issue(&key, request, Some(std::path::Path::new(&args[8])))?;
        let plan = verifier.plan_digest();
        if plan != model.registration().plan {
            return Err("buyer model differs from registered quote plan".into());
        }
        let tender = quotes::request(key.id(), plan, request.buyer, request.expiry_slot);
        let policy = quotes::policy(request.max_ticks, request.unit_price, request.budget)?;
        let bids = quotes::discover(std::path::Path::new(&args[8]), tender, policy)?;
        Some((key, mandate, bids))
    } else {
        None
    };
    if !restart {
        let mut directory = std::fs::DirBuilder::new();
        #[cfg(unix)]
        directory.mode(0o700);
        directory.create(&dir)?;
    }
    let _service_lock = close::lock(&dir)?;
    let outbox;
    let admission;
    let (
        request,
        reservation,
        acceptance,
        lease,
        socket,
        mut local_key,
        draft,
        recovered_quote,
        mut records,
        saved,
    ) = if restart {
        let cold = recovery::reopen(&dir, read_only)?;
        admission = cold.admission;
        outbox = dir.join(format!(
            "buyer-{}",
            bs58::encode(cold.reservation.operator).into_string()
        ));
        let (draft, recorded) = match cold.progress {
            recovery::Progress::Approved(approval) => (
                Some(Purchase::resume_approved(
                    &verifier,
                    &cold.request,
                    &outbox,
                    &[51; 32],
                    &approval,
                )?),
                None,
            ),
            recovery::Progress::Active(bytes, inner) => (None, Some((bytes, inner))),
        };
        (
            cold.request,
            cold.reservation,
            cold.acceptance,
            cold.lease,
            Some(cold.socket),
            None,
            draft,
            cold.recovered,
            Some(cold.records),
            recorded,
        )
    } else {
        let mut request = proposed.ok_or("missing new order")?;
        let scope = request.scope;
        let mut local_key = None;
        let mandate;
        let bids = if let Some((key, issued, bids)) = discovery {
            key.persist(&dir)?;
            mandate = issued;
            bids.into_iter()
                .map(|(path, plan, bid)| (Some(path), plan, bid))
                .collect::<Vec<_>>()
        } else {
            if std::env::var_os("DREGG_MARKET_ROOT").is_some() {
                return Err("isolated fixtures cannot fund a shared market".into());
            }
            let key = access::PendingKey::new()?;
            mandate = mandate::Pending::issue(&key, &request, None)?;
            let id = key.id();
            drop(key);
            let tender =
                quotes::request(id, verifier.plan_digest(), request.buyer, request.expiry_slot);
            let policy = BuyerPolicy {
                ticks: request.max_ticks,
                cap: request.budget,
                max_price: request.unit_price,
                incumbent: None,
                switch_cost: 0,
            };
            let mut endpoints = Vec::new();
            dreggference_wire::operator_endpoint::push_entry(
                &mut endpoints,
                dreggference_wire::operator_endpoint::kind::LOCAL,
                dir.to_str().ok_or("invalid order directory")?.as_bytes(),
            )
            .ok_or("order directory path too long for an endpoint entry")?;
            let now_unix_s = unix_now()?;
            let seller = dreggference_node::market_authority::Seller::workshop([61; 57], endpoints, now_unix_s + 3600)?;
            let operator = seller.receipt_key();
            let ready_at = net().now()?;
            let lot = Offer {
                request: tender,
                payee: request.worker,
                unit_price: request.unit_price,
                capacity: request.max_ticks,
                ready_at,
                slots_per_tick: net().schedule.slots_per_tick,
            };
            let bid = seller.bid(lot, now_unix_s)?.bid;
            let plan = Market::default().award(
                &tender,
                &policy,
                &[WorkerPin {
                    key_hash: operator.pk_hash(),
                    payee: request.worker,
                }],
                std::slice::from_ref(&bid),
                net().schedule.service_start(ready_at)?,
            )?;
            local_key = Some(operator);
            vec![(None, plan, bid)]
        };
        let mut selected = None;
        for (socket, plan, bid) in bids {
            request.unit_price = bid.offer.unit_price;
            request.worker = bid.offer.payee;
            let candidate = if network {
                dir.join(format!(
                    "buyer-{}",
                    bs58::encode(plan.leases[0].key_hash).into_string()
                ))
            } else {
                dir.join("buyer")
            };
            let reserved = request.reservation()?;

            let mut purchase = Purchase::new(&verifier, &request, &candidate, &[51; 32])?;
            let approval = purchase.approval()?;

            let terms = *purchase.terms();
            let secret = draw_os_bytes().map_err(|e| format!("{e:?}"))?;
            let salt = draw_os_bytes().map_err(|e| format!("{e:?}"))?;
            let leaf = terms
                .channel_note(quote(), reserved, &secret, salt)
                .commitment();
            let reservation = ReservationRequest::new(
                &plan,
                0,
                Reservation {
                    operator: plan.leases[0].key_hash,
                    offer: &bid,
                    terms,
                    leaf,
                    activate_before: net().schedule.activate_before(bid.offer.ready_at)?,
                },
            )?;
            mandate.check(&request, &reservation, socket.as_deref())?;
            let funding_guard = if network {
                capacity::funding_guard(leaf)?
            } else {
                None
            };
            let acceptance = if let Some(path) = &socket {
                match directory::reserve(net(), path, &reservation) {
                    Ok(sig) => sig,
                    Err(e) => {
                        eprintln!(
                            "Reservation unavailable at {} ({e}), trying next eligible bid",
                            path.display()
                        );
                        continue;
                    }
                }
            } else {
                let digest =
                    plan.reservation_digest(0, &reservation.reservation(), net().now()?)?;
                local_key
                    .as_ref()
                    .unwrap()
                    .sign_message(&digest, RESERVATION_DOMAIN)
                    .ok_or("reservation signature failed")?
            };
            plan.verify_reservations(&[reservation.reservation()], &[acceptance], net().now()?)?;
            selected = Some((
                candidate,
                socket,
                reservation,
                acceptance,
                purchase,
                approval,
                leaf,
                secret,
                salt,
                funding_guard,
            ));
            break;
        }
        let (
            path,
            socket,
            reservation,
            acceptance,
            mut purchase,
            approval,
            leaf,
            secret,
            salt,
            funding_guard,
        ) = selected.ok_or("no provider accepted the reservation")?;
        outbox = path;
        let terms = reservation.terms;
        if let Some(path) = &socket {
            eprintln!(
                "Selected {} at {} quote per step",
                path.display(),
                request.unit_price
            );
            close::retain(&dir, "operator.pin", &reservation.operator)?;
            close::retain(
                &dir,
                "reservation.pin",
                &sha256(&[&reservation.to_bytes()?]),
            )?;
            eprintln!(
                "Channel leaf {}",
                bs58::encode(reservation.leaf).into_string()
            );
        }
        let (lease, records, recovered_quote) = if pool5::deployment().is_some() {
            // A Pool5 network: the buyer funds the channel from its own account
            // and the chain orders the deposit. The operator admits it from the
            // buyer's grant by reading the pool; no shared directory is written.
            let socket = socket.as_ref().ok_or("a Pool5 network buys from an operator")?;
            let balance = pool5::balance()?;
            let (decision, _) = mandate.admit_balance(
                &dir,
                &request,
                &reservation,
                Some(socket.as_path()),
                &acceptance,
                &approval,
                balance,
            )?;
            purchase.approve(&approval)?;
            admission = decision;
            let funded = pool5::fund(&dir, terms, request.reservation()?, &secret, &salt)?;
            if funded.grant.opening.commitment.0 != leaf {
                return Err("funding changed accepted leaf".into());
            }
            close::retain(&dir, close::EXPIRY, &terms.expiry_slot.to_le_bytes())?;
            let records = recovery::Records::new(
                &dir,
                recovery::Order {
                    mandate_pin: admission.pin,
                    prompt: request.prompt.clone(),
                    temperature: request.temperature_q16,
                    steps: request.steps,
                    budget: request.budget,
                    recovered: balance,
                    socket: socket.clone(),
                    reservation: reservation.to_bytes()?,
                    acceptance: acceptance.to_vec(),
                    funded_pin: leaf,
                },
                request.scope,
                leaf,
                approval.nonce,
            )?;
            drop(funding_guard);
            (funded.lease, Some(records), balance)
        } else {
            let mut shared = shared_market()?;
            let (pool, delivery) = escrow::auction_on(shared.as_ref().and_then(|m| m.pool()).cloned())?;
            if pool.pool_scope() != scope {
                return Err("unexpected auction deployment".into());
            }

            let (bank, authorized) =
                escrow::fund_authorized(pool, delivery, terms, secret, salt, |recovered| {
                    let decision = mandate
                        .admit(
                            &dir,
                            &request,
                            &reservation,
                            socket.as_deref(),
                            &acceptance,
                            &approval,
                            recovered,
                        )
                        .map_err(|e| e.to_string())?;
                    purchase.approve(&approval)?;
                    Ok(decision)
                })?;
            admission = authorized;
            let opening = bank.opening()?;
            let index = u64::from(opening.index);
            let lease = LiveLease::admit_local(
                bank.funded_pool(),
                request.scope,
                quote(),
                opening.index.into(),
                terms,
                secret,
                salt,
                // Funding proves for a while. Observe the lease at a fresh slot.
                net().fresh()?,
            )?;
            if bank.live_leaf(terms)? != leaf {
                return Err("funding changed accepted leaf".into());
            }
            let refund_descriptor = opening.buyer.clone();
            codec::provision(&dir, opening, terms)?;
            close::retain(&dir, close::EXPIRY, &terms.expiry_slot.to_le_bytes())?;
            let (ledger, pin) = bank.funded_pool().export_ledger()?;
            close::retain(&dir, "funded.bin", &ledger)?;
            let records = if let Some(path) = &socket {
                Some(recovery::Records::new(
                    &dir,
                    recovery::Order {
                        mandate_pin: admission.pin,
                        prompt: request.prompt.clone(),
                        temperature: request.temperature_q16,
                        steps: request.steps,
                        budget: request.budget,
                        recovered: bank.recovered_quote,
                        socket: path.clone(),
                        reservation: reservation.to_bytes()?,
                        acceptance: acceptance.to_vec(),
                        funded_pin: pin,
                    },
                    request.scope,
                    leaf,
                    approval.nonce,
                )?)
            } else {
                None
            };
            // The local host exposes the new funding head only after its buyer
            // can recover the approved order without a second funding action.
            if let Some(host) = &mut shared {
                close::retain(&dir, "market.pin", &pin)?;
                if network {
                    capacity::index_order(&dir, &reservation)?;
                    let market_dir = PathBuf::from(
                        std::env::var_os("DREGG_MARKET_ROOT").ok_or("missing market directory")?,
                    );
                    let observation = funding::inspect(&reservation, pin, index, secret, salt)?;
                    payout::register(&market_dir, &observation, &reservation, &refund_descriptor)?;
                    close::retain(
                        &market_dir,
                        &format!("observed-{}", bs58::encode(leaf).into_string()),
                        &bincode::serialize(&observation)?,
                    )?;
                }
                // Preparation is complete. No winning portal entry can precede
                // the buyer checkpoint, the operator grant or the exact ledger.
                host.commit_funding(bank.funded_pool().clone(), admission.funding, pin)?;
            }
            close::retain(&dir, "funded.pin", &pin)?;
            drop(shared);
            drop(funding_guard);
            eprintln!(
                "Funded local auction lease. Retain ledger pin {}",
                bs58::encode(pin).into_string()
            );
            (lease, records, bank.recovered_quote)
        };
        if matches!(args[0].as_str(), "--reserve-only" | "--prepare-buy") {
            return Ok(());
        }
        (
            request,
            reservation,
            acceptance,
            lease,
            socket,
            local_key,
            Some(purchase),
            recovered_quote,
            records,
            None,
        )
    };
    let terms = reservation.terms;
    let session_nonce = draw_os_bytes::<32>().map_err(|e| format!("{e:?}"))?;
    // Every challenge is dated at the buyer's network slot as it reads then.
    let fresh_challenge = |counter: u64, now: u64| {
        SessionChallenge::issue(
            &reservation,
            &acceptance,
            &lease,
            &net().schedule,
            now,
            sha256(&[b"local session", &session_nonce, &counter.to_le_bytes()]),
        )
    };
    let mandate::Admission {
        home: mut lair,
        mut portal,
        constraint,
        ..
    } = admission;
    let mut registry = MembraneRegistry::new();
    registry
        .create_membrane(1, lair.lair_id, constraint)
        .map_err(|e| format!("{e:?}"))?;
    let mut policy = InferencePolicy {
        portal: &mut portal,
        lair: &mut lair,
        registry: &registry,
        membrane: 1,
        constraint_book: constraint,
        publication: None,
    };
    if read_only {
        // Use only the originally admitted checkpoint for historical replay.
        // Never return a service handle or reissue a frame from a closed lease.
        let (bytes, inner) = saved.ok_or("no recorded service")?;
        let tokens = dreggference_node::paid_service::PaidClient::recover_recorded_tokens(
            &verifier,
            &request.prompt,
            request.temperature_q16,
            &lease,
            &outbox,
            &[51; 32],
            &mut policy,
            &bytes,
            inner,
            request.steps,
        )?;
        if let Some(scope) = archive_context {
            return archive::backup(&args, scope, reservation.operator);
        }
        println!(
            "{}",
            serde_json::json!({"tokens":tokens,"verified_steps":request.steps,"source":"retained_controller"})
        );
        return Ok(());
    }
    let mut local = None;
    let mut remote: Option<Box<dyn rpc::MarketPeer>> = None;
    // A buyer agent's open run (`open_run`): its prompt carries the run and the agent's tag on
    // its spending grant for this order.
    let open_spec = open_run::OpenRunSpec::from_env()?;
    let open_message = open_spec
        .as_ref()
        .map(|spec| spec.message(&reservation, &acceptance))
        .transpose()?;
    let open_remote = |path: &std::path::Path, counter| -> Result<_> {
        // An exiting listener can accept connect() and then close before
        // replying. Keep authentication failures terminal. Every new socket
        // must prove possession under a fresh buyer challenge.
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(60);
        let mut delay = std::time::Duration::from_millis(200);
        loop {
            let challenge = SessionChallenge::issue(
                &reservation,
                &acceptance,
                &lease,
                &net().schedule,
                net().now()?,
                sha256(&[
                    &session_nonce,
                    &u64::to_le_bytes(counter),
                    &draw_os_bytes::<32>().map_err(|e| format!("{e:?}"))?,
                ]),
            )?;
            let result: Result<(Box<dyn rpc::MarketPeer>, _)> =
                if path.to_str().is_some_and(|p| p.starts_with("iroh://")) {
                    rpc_start::start(
                        path,
                        &dir,
                        &reservation,
                        challenge,
                        &lease,
                        &request.prompt,
                        request.temperature_q16,
                        open_message.clone(),
                    )
                    .map(|(peer, session)| (Box::new(peer) as Box<dyn rpc::MarketPeer>, session))
                } else if open_message.is_some() {
                    Err("an open run is bought from an iroh operator".into())
                } else {
                    resident::start(
                        path,
                        &dir,
                        &reservation,
                        challenge,
                        &lease,
                        &request.prompt,
                        request.temperature_q16,
                    )
                    .map(|(peer, session)| (Box::new(peer) as Box<dyn rpc::MarketPeer>, session))
                };
            match result {
                Err(e)
                    if (transport::is_disconnect(&e.to_string())
                        || rpc_start::is_disconnect(&e.to_string()))
                        && std::time::Instant::now() < deadline =>
                {
                    eprintln!("Interrupted operator handshake, retrying");
                    std::thread::sleep(delay);
                    delay = (delay * 2).min(std::time::Duration::from_secs(2));
                }
                result => return result,
            }
        }
    };
    let mut history = None;
    let mut purchase;
    if let Some(path) = &socket {
        let (peer, session) = open_remote(path, 1)?;
        if let Some((bytes, inner)) = saved {
            let (restored, tracked) = Purchase::resume_recorded(
                &verifier,
                &request,
                &lease,
                &outbox,
                &[51; 32],
                &mut policy,
                &bytes,
                inner,
                &session,
            )?;
            purchase = restored;
            history = Some(tracked);
            eprintln!(
                "Restored buyer at {} acknowledged ticks",
                purchase.acknowledged_ticks()
            );
        } else {
            purchase = draft.ok_or("missing purchase")?;
            purchase.bind(&lease, &session, net().now()?)?;
            let mut tracked =
                ControllerHistory::new(&policy, request.scope, terms).map_err(|e| e.to_string())?;
            let (record, inner) = purchase.checkpoint(&policy, &mut tracked, &[51; 32])?;
            records.as_mut().unwrap().save(record, inner)?;
            history = Some(tracked);
        }
        remote = Some(peer);
    } else if open_spec.is_some() {
        return Err("an open run is bought from an iroh operator".into());
    } else {
        purchase = draft.ok_or("missing local purchase")?;
        let operator = local_key.take().unwrap();
        let wrong_operator = ReceiptPqKey::from_xi(&[62; 32]);
        let now = net().now()?;
        let challenge = fresh_challenge(1, now)?;
        let response = challenge.answer(&operator)?;
        let session = challenge.verify(&response, now)?;
        purchase.bind(&lease, &session, now)?;
        let journal = dir.join("worker");
        let cache = args
            .get(8)
            .map(PathBuf::from)
            .unwrap_or_else(|| dir.join("rows"));
        let mut worker = PaidWorker::open(
            &model,
            &lease,
            request.worker,
            request.unit_price,
            &request.prompt,
            request.temperature_q16,
            WorkerJournal::Create(&journal),
            &cache,
        )?
        .with_session_key(wrong_operator);
        advance(policy.portal, now)?;
        if purchase
            .execute_next(&mut policy, &mut worker, fresh_challenge(2, now)?)
            .is_ok()
            || !purchase.tokens().is_empty()
        {
            return Err("wrong worker passed authentication".into());
        }
        local = Some(serving_profile(worker.with_session_key(operator)));
    }
    if let Some(spec) = &open_spec {
        purchase.set_open_run(spec.lease, spec.draws.clone())?;
    }
    let mut reconnects = 0u32;
    let mut counter = 3;
    let mut resumed = restart;
    let paid = loop {
        if purchase.acknowledged_ticks() == request.steps {
            break u64::from(request.steps)
                .checked_mul(request.unit_price)
                .ok_or("payment overflow")?;
        }
        let worker: &mut dyn ServingWorker = match &mut remote {
            Some(peer) => peer.as_mut(),
            None => local.as_mut().unwrap(),
        };
        // The purchase checks this step at the buyer's authority era, so
        // bring it to the network slot the challenge is dated at.
        let now = net().now()?;
        advance(policy.portal, now)?;
        let reply = if let (Some(history), Some(records)) = (&mut history, &mut records) {
            purchase.execute_next_recorded(
                &mut policy,
                worker,
                fresh_challenge(counter, now)?,
                history,
                &[51; 32],
                |body, inner| {
                    records.save(body, inner)?;
                    if std::env::var_os("DREGG_CUT_BUYER_ADMISSION").is_some() {
                        std::process::exit(76);
                    }
                    Ok(())
                },
            )
        } else {
            purchase.execute_next(&mut policy, worker, fresh_challenge(counter, now)?)
        };
        counter += 1;
        let step = match reply {
            Ok(step) => step,
            Err(e)
                if remote.as_ref().is_some_and(|peer| peer.is_disconnected()) && reconnects < 3 =>
            {
                eprintln!("Reconnecting after interrupted step ({e})");
                drop(remote.take());
                let path = socket.as_ref().unwrap();
                // open_remote authenticates the prompt exchange. Purchase
                // challenges the peer again for each step, including retries.
                let (peer, _) = open_remote(path, counter)?;
                counter += 1;
                remote = Some(peer);
                reconnects += 1;
                continue;
            }
            Err(e) => return Err(e.into()),
        };
        eprintln!(
            "Verified step {} of {}; earned {} quote units",
            step.tick, request.steps, step.paid_total
        );
        if step.done {
            break step.paid_total;
        }
        if !resumed && socket.is_none() {
            let prefix = purchase.tokens().to_vec();
            let now = net().now()?;
            advance(policy.portal, now)?;
            let challenge = fresh_challenge(counter, now)?;
            counter += 1;
            let response = worker.authenticate_session(&challenge)?;
            let session = challenge.verify(&response, policy.portal.current_era())?;
            let frontier = purchase.into_frontier()?;
            purchase = Purchase::resume(
                &verifier, &request, &lease, &outbox, &[51; 32], &policy, &frontier, &session,
            )?;
            if purchase.tokens() != prefix {
                return Err("buyer restart changed verified prefix".into());
            }
            resumed = true;
            eprintln!("Buyer reopened with the same funded lease and verified prefix");
        }
    };

    // Projection, not a claim that settlement or refund already occurred.
    let remaining = recovered_quote
        .checked_sub(paid)
        .ok_or("balance underflow")?;
    let bill = Bill::reconcile(
        recovered_quote,
        0,
        remaining,
        purchase.tokens().len() as u64,
        &[LeaseUsage { terms, paid }],
    )?;
    let accounting: serde_json::Value = serde_json::from_str(&bill.json_accounting()?)?;
    let funding = if pool5::deployment().is_some() { "pool5_deposit" } else { "local_auction" };
    let result = serde_json::json!({"funding":funding, "settlement":"awaiting_collection", "budget":request.budget,
        "profile": if signed_replay() {"signed-replay"} else {"stapled"}, "buyer_resumed":resumed, "reconnects":reconnects, "prompt":request.prompt, "tokens":purchase.tokens(), "projected_accounting":accounting});
    let result_path = dir.join("result.json");
    let result = if restart && result_path.try_exists()? {
        let meta = result_path.symlink_metadata()?;
        use std::os::unix::fs::MetadataExt;
        if !meta.is_file()
            || meta.mode() & 0o077 != 0
            || meta.nlink() != 1
            || meta.len() > 256 * 1024
        {
            return Err("invalid retained result file".into());
        }
        let prior: serde_json::Value = serde_json::from_slice(&std::fs::read(result_path)?)?;
        let mut expected = result;
        for field in ["buyer_resumed", "reconnects"] {
            expected[field] = prior[field].clone();
        }
        if prior != expected
            || !prior["buyer_resumed"].is_boolean()
            || !prior["reconnects"].is_u64()
        {
            return Err("retained result differs from controller".into());
        }
        prior
    } else {
        close::retain(&dir, "result.json", &serde_json::to_vec_pretty(&result)?)?;
        result
    };
    if let Some(peer) = &mut remote {
        if let Err(e) = peer.finish() {
            eprintln!("Verified result retained, operator shutdown unconfirmed ({e})");
        }
    }
    println!("{}", serde_json::to_string_pretty(&result)?);
    Ok(())
}
