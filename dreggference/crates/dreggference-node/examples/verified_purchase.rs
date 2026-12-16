//! Registered-model purchase with explicitly isolated fixture funding.
//! No live transactions. Independent replay, signatures and meter are real.
#[path = "verified_purchase/funding.rs"]
mod funding;
mod observer {
    include!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../dreggference-sdk/tests/support/observer.rs"
    ));
}
use dreggference_node::{
    bonsai_engine::meter::{InferencePolicy, WorkerJournal},
    chain::{payword::sbf_key_digest, RpcChainClient},
    inference_funding::FundingObserver,
    paid_service::{
        purchase::{Purchase, PurchaseRequest},
        session::SessionChallenge,
        PaidModel, PaidWorker,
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
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
use std::{error::Error, io::Write, path::PathBuf};
type Result<T> = std::result::Result<T, Box<dyn Error>>;
fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1);
    }
}
fn run() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if !(8..=9).contains(&args.len()) || args[0] != "--local-fixture" {
        return Err("usage: verified_purchase --local-fixture MODEL OUTDIR PROMPT_CSV STEPS CAPACITY PRICE BUDGET [ROW_CACHE]".into());
    }
    let dir = PathBuf::from(&args[2]);
    let fixture = funding::fixture(sbf_key_digest());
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
        expiry_slot: 10000,
        scope: fixture.pool.scope,
        asset: fixture.pool.asset,
        worker: fixture.worker.owner_root(&[0; 32]),
        buyer: fixture.payer.owner_root(&[0; 32]),
    };
    request
        .reservation()?
        .checked_add(100)
        .ok_or("fixture rent balance overflow")?;
    if request.budget > dreggference_sdk::service_bill::JSON_INTEGER_MAX {
        return Err("budget cannot be represented exactly in the JSON result".into());
    }
    let mut directory = std::fs::DirBuilder::new();
    #[cfg(unix)]
    directory.mode(0o700);
    directory.create(&dir)?;
    let model = PaidModel::load(std::path::Path::new(&args[1]))?;
    let verifier = model.verifier()?;
    let outbox = dir.join("buyer");
    let mut purchase = Purchase::new(&verifier, &request, &outbox, &[51; 32])?;
    let approval = purchase.approval()?;
    eprintln!("LOCAL FIXTURE ONLY: {approval}");
    purchase.approve(&approval)?;
    let bank = funding::with_terms(sbf_key_digest(), Some(*purchase.terms()));
    let terms = *purchase.terms();
    let (lease, _) = funding::at_url(&bank.keys, bank.good.clone(), |url| {
        bank.pool.admit(
            &mut RpcChainClient::new(url).map_err(|e| format!("{e:?}"))?,
            18,
            1,
            terms,
            [7; 32],
            [8; 24],
            &bank.path,
        )
    })?;
    let operator = ReceiptPqKey::from_xi(&[61; 32]);
    let wrong_operator = ReceiptPqKey::from_xi(&[62; 32]);
    let tender = Request {
        id: sha256(&[outbox.to_string_lossy().as_bytes(), &approval.nonce]),
        model_plan: purchase.plan_digest(),
        policy: [71; 32],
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
            leaf: bank.leaf,
            activate_before: 21,
        },
    )?;
    let digest = plan.reservation_digest(0, &reservation.reservation(), 20)?;
    let acceptance = operator
        .sign_message(&digest, RESERVATION_DOMAIN)
        .ok_or("reservation signature failed")?;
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
    let remaining = request.budget.checked_sub(paid).ok_or("budget exceeded")?;
    let bill = Bill::reconcile(
        request.budget,
        0,
        remaining,
        purchase.tokens().len() as u64,
        &[LeaseUsage { terms, paid }],
    )?;
    let accounting: serde_json::Value = serde_json::from_str(&bill.json_accounting()?)?;
    let result = serde_json::json!({"funding":"local_fixture", "settlement":"not_submitted",
        "buyer_resumed":resumed, "prompt":request.prompt, "tokens":purchase.tokens(), "projected_accounting":accounting});
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    options.mode(0o600);
    let mut output = options.open(dir.join("result.json"))?;
    output.write_all(&serde_json::to_vec_pretty(&result)?)?;
    output.sync_all()?;
    println!("{}", serde_json::to_string_pretty(&result)?);
    Ok(())
}
