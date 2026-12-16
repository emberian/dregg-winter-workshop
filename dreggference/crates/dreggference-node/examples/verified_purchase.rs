//! Registered-model purchase funded by a local D12 auction.
//! No live transactions. Independent replay, signatures and meter are real.
#[path = "verified_purchase/close.rs"]
mod close;
#[path = "../../dreggference-sdk/examples/funded_inference/claim.rs"]
mod codec;
#[allow(dead_code)]
#[path = "../../dreggference-sdk/examples/funded_inference/escrow.rs"]
mod escrow;
use dreggference_sdk::dreggfi_router::draw_os_bytes;
use dsig_solana_wire::pcs::SolanaSecurityTier;
const QUOTE: [u8; 32] = [9; 32];
fn tier() -> SolanaSecurityTier {
    if std::env::var("DREGG_AUCTION_TIER").as_deref() == Ok("Standard128") {
        SolanaSecurityTier::Standard128
    } else {
        SolanaSecurityTier::Everyday80
    }
}
mod observer {
    include!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../dreggference-sdk/tests/support/observer.rs"
    ));
}
use dreggference_node::{
    bonsai_engine::meter::{InferencePolicy, WorkerJournal},
    paid_service::{
        purchase::{Purchase, PurchaseRequest},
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
fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1);
    }
}
fn run() -> Result<()> {
    match std::env::var("DREGG_AUCTION_TIER").as_deref() {
        Ok("Everyday80" | "Standard128") | Err(std::env::VarError::NotPresent) => (),
        _ => return Err("unknown settlement tier".into()),
    }
    let args: Vec<_> = std::env::args().skip(1).collect();
    if matches!(
        args.first().map(String::as_str),
        Some("--collect" | "--balance" | "--timeout")
    ) {
        return close::run(&args);
    }
    if !(8..=9).contains(&args.len())
        || !matches!(args[0].as_str(), "--local-fixture" | "--reserve-only")
    {
        return Err("usage: verified_purchase (--local-fixture | --reserve-only) MODEL OUTDIR PROMPT_CSV STEPS CAPACITY PRICE BUDGET [ROW_CACHE]".into());
    }
    let dir = PathBuf::from(&args[2]);
    let scope = dreggference_wire::pool5::pool5_scope(&[1; 32], &[2; 32], &[3; 32]);
    let request = PurchaseRequest {
        prompt: args[3]
            .split(",")
            .map(str::parse)
            .collect::<std::result::Result<_, _>>()?,
        temperature_q16: 65536,
        steps: args[4].parse()?,
        max_ticks: args[5].parse()?,
        unit_price: args[6].parse()?,
        budget: args[7].parse()?,
        expiry_slot: 500,
        scope,
        asset: QUOTE,
        worker: escrow::worker_root()?,
        buyer: escrow::buyer_root()?,
    };
    let reserved = request.reservation()?;
    if request.budget > dreggference_sdk::service_bill::JSON_INTEGER_MAX {
        return Err("budget cannot be represented exactly in the JSON result".into());
    }
    let (pool, delivery) = escrow::auction()?;
    if pool.pool_scope() != scope {
        return Err("unexpected auction deployment".into());
    }
    let mut directory = std::fs::DirBuilder::new();
    #[cfg(unix)]
    directory.mode(0o700);
    directory.create(&dir)?;
    let _service_lock = close::lock(&dir)?;
    let model = PaidModel::load(std::path::Path::new(&args[1]))?;
    let verifier = model.verifier()?;
    let outbox = dir.join("buyer");
    let mut purchase = Purchase::new(&verifier, &request, &outbox, &[51; 32])?;
    let approval = purchase.approval()?;
    eprintln!("LOCAL FIXTURE ONLY: {approval}");
    let terms = *purchase.terms();
    let secret = draw_os_bytes().map_err(|e| format!("{e:?}"))?;
    let salt = draw_os_bytes().map_err(|e| format!("{e:?}"))?;
    let leaf = terms
        .channel_note(QUOTE, reserved, &secret, salt)
        .commitment();
    let operator = ReceiptPqKey::from_xi(&[61; 32]);
    let wrong_operator = ReceiptPqKey::from_xi(&[62; 32]);
    let tender = Request {
        id: sha256(&[outbox.to_string_lossy().as_bytes(), &approval.nonce]),
        model_plan: purchase.plan_digest(),
        policy: sha256(&[b"registered-sampled-local-auction/v1", &[tier().tag()]]),
        scope: request.scope,
        asset: request.asset,
        buyer: request.buyer,
        deadline: request.expiry_slot,
    };
    let bid = Offer {
        request: tender,
        payee: request.worker,
        unit_price: request.unit_price,
        capacity: request.max_ticks,
        ready_at: 20,
        slots_per_tick: 1,
    }
    .sign(*operator.pk(), |m, c| operator.sign_message(m, c))?;
    let plan = Market::default().award(
        &tender,
        &BuyerPolicy {
            ticks: request.max_ticks,
            cap: request.budget,
            max_price: request.unit_price,
            incumbent: None,
            switch_cost: 0,
        },
        &[WorkerPin {
            key_hash: operator.pk_hash(),
            payee: request.worker,
        }],
        &[bid.clone()],
        20,
    )?;
    let reservation = ReservationRequest::new(
        &plan,
        0,
        Reservation {
            operator: operator.pk_hash(),
            offer: &bid,
            terms,
            leaf,
            activate_before: 21,
        },
    )?;
    let digest = plan.reservation_digest(0, &reservation.reservation(), 20)?;
    let acceptance = operator
        .sign_message(&digest, RESERVATION_DOMAIN)
        .ok_or("reservation signature failed")?;
    plan.verify_reservations(&[reservation.reservation()], &[acceptance], 20)?;
    purchase.approve(&approval)?;
    let bank = escrow::fund_with_opening(pool, delivery, terms, secret, salt)?;
    let opening = bank.opening()?;
    let lease = LiveLease::admit_local(
        bank.funded_pool(),
        request.scope,
        QUOTE,
        opening.index.into(),
        terms,
        secret,
        salt,
        20,
    )?;
    if bank.live_leaf(terms)? != leaf {
        return Err("funding changed accepted leaf".into());
    }
    codec::provision(&dir, opening, terms)?;
    let (ledger, pin) = bank.funded_pool().export_ledger()?;
    close::retain(&dir, "funded.bin", &ledger)?;
    eprintln!(
        "Funded local auction lease. Retain ledger pin {}",
        bs58::encode(pin).into_string()
    );
    if args[0] == "--reserve-only" {
        return Ok(());
    }
    let fresh_challenge = |counter: u64| {
        SessionChallenge::for_lease(
            &reservation,
            &acceptance,
            &lease,
            20,
            20,
            sha256(&[b"local session", &approval.nonce, &counter.to_le_bytes()]),
        )
    };
    let challenge = fresh_challenge(0)?;
    if let Ok(response) = challenge.answer(&wrong_operator) {
        if challenge.verify(&response, 20).is_ok() {
            return Err("wrong operator authenticated".into());
        }
    }
    let challenge = fresh_challenge(1)?;
    let response = challenge.answer(&operator)?;
    let session = challenge.verify(&response, 20)?;
    purchase.bind(&lease, &session, 20)?;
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
    let mut lair = observer::observer(20);
    let mut registry = MembraneRegistry::new();
    registry
        .create_membrane(1, lair.lair_id, [4; 50])
        .map_err(|e| format!("{e:?}"))?;
    let mut portal = AnchorPortalHost::new([5; 32], 20, 6, false).map_err(|e| format!("{e:?}"))?;
    let mut policy = InferencePolicy {
        portal: &mut portal,
        lair: &mut lair,
        registry: &registry,
        membrane: 1,
        constraint_book: [4; 50],
        publication: None,
    };
    if purchase
        .execute_next(&mut policy, &mut worker, fresh_challenge(2)?)
        .is_ok()
    {
        return Err("wrong serving worker earned payment".into());
    }
    if !purchase.tokens().is_empty() {
        return Err("wrong serving worker changed buyer state".into());
    }
    let mut worker = worker.with_session_key(operator);
    let mut counter = 3;
    let mut resumed = false;
    let paid = loop {
        let step = purchase.execute_next(&mut policy, &mut worker, fresh_challenge(counter)?)?;
        counter += 1;
        eprintln!(
            "Verified step {} of {}; earned {} quote units",
            step.tick, request.steps, step.paid_total
        );
        if step.done {
            break step.paid_total;
        }
        if !resumed {
            let prefix = purchase.tokens().to_vec();
            let challenge = fresh_challenge(counter)?;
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
    let remaining = bank
        .recovered_quote
        .checked_sub(paid)
        .ok_or("balance underflow")?;
    let bill = Bill::reconcile(
        bank.recovered_quote,
        0,
        remaining,
        purchase.tokens().len() as u64,
        &[LeaseUsage { terms, paid }],
    )?;
    let accounting: serde_json::Value = serde_json::from_str(&bill.json_accounting()?)?;
    let result = serde_json::json!({"funding":"local_auction", "settlement":"awaiting_collection", "budget":request.budget,
        "buyer_resumed":resumed, "prompt":request.prompt, "tokens":purchase.tokens(), "projected_accounting":accounting});
    close::retain(&dir, "result.json", &serde_json::to_vec_pretty(&result)?)?;
    println!("{}", serde_json::to_string_pretty(&result)?);
    Ok(())
}
