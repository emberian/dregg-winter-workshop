//! Local multi-provider market. All funding and settlement are test fixtures.
//! Workers run in separate processes. A fresh auditor receives only authorized
//! proof records and independently supplied callback and payout expectations.
#[path = "service_network/escrow.rs"]
mod escrow;
#[path = "funded_inference/model.rs"]
mod model;
#[path = "../tests/support/observer.rs"]
mod observer;
#[path = "funded_inference/worker.rs"]
mod worker;

// The headless network has no browser cancellation or progress sink.
mod http {
    pub fn preparing() {}
    pub fn proving() {}
    pub fn stopping() -> bool {
        false
    }
}
use dark_pouw::xof::SeedSource;
use dreggference_node::{
    bonsai_engine::{
        meter::{
            audit::{Archive, ExpectedCall},
            model_plan, GenerationHandoff, InferenceCall, InferenceMeter, InferencePolicy,
        },
        stapled_prompt_digest_for_tokens, StapledReplayModel,
    },
    paid_service::config,
    receipt_pq::ReceiptPqKey,
};
use dreggference_sdk::provider_market::{
    BuyerPolicy, Market, Offer, Plan, Request, SignedOffer, WorkerPin,
};
use dreggference_wire::receipt::sha256;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use escrow::QUOTE;
use panzk_zkvm::{anchor_powercall::AnchorPortalHost, captp_vat::MembraneRegistry};
use std::{
    collections::BTreeMap,
    env,
    fs::{self, File},
    io::{Read, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};
use worker::Worker;

const TEMP: u32 = 65536;
const BOOK: [u8; 50] = [0x47; 50];
const CAP: u64 = 20;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Result<Self> {
        let nonce = SeedSource::OsEntropy.draw(b"network/directory");
        let path = env::temp_dir().join(format!(
            "service-network-{:x}",
            u128::from_le_bytes(nonce[..16].try_into()?)
        ));
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder.create(&path)?;
        Ok(Self(path))
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn award(model: &StapledReplayModel, scope: [u8; 32]) -> Result<Plan> {
    let prompt = stapled_prompt_digest_for_tokens(model::prompt());
    let nonce = SeedSource::OsEntropy.draw(b"network/tender");
    let request = Request {
        id: sha256(&[b"job/v1", &prompt, &nonce]),
        model_plan: model_plan(model, &config()),
        policy: sha256(&[b"allow-one-prefix-transfer/v1", &BOOK, &TEMP.to_le_bytes()]),
        scope,
        asset: QUOTE,
        buyer: escrow::buyer()?,
        deadline: 500,
    };
    let mut pins = vec![];
    let mut offers = vec![];
    // Independent fixture identities, including an expensive third offer.
    for i in 0..3 {
        let payee = if i < 2 { escrow::worker(i)? } else { [77; 32] };
        let key = ReceiptPqKey::from_xi(&[80 + i as u8; 32]);
        pins.push(WorkerPin {
            key_hash: key.pk_hash(),
            payee,
        });
        let ask = Offer {
            request,
            payee,
            unit_price: if i == 2 { 3 } else { 2 },
            capacity: 5,
            ready_at: 400 + 5 * i as u64,
            slots_per_tick: 1,
        };
        let offer = ask.sign(*key.pk(), |m, c| key.sign_message(m, c))?;
        offers.push(SignedOffer::from_bytes(&offer.to_bytes())?);
    }
    offers.reverse();
    let policy = BuyerPolicy {
        ticks: 10,
        cap: CAP,
        max_price: 2,
        incumbent: None,
        switch_cost: 0,
    };
    let mut market = Market::default();
    let plan = market.award(&request, &policy, &pins, &offers, 400)?;
    assert!(market
        .award(&request, &policy, &pins, &offers, 400)
        .is_err());
    assert_eq!(plan.leases.len(), 2);
    assert_eq!(plan.reserved, CAP);
    for i in [0, 1] {
        assert_eq!(plan.leases[i].payee, escrow::worker(i)?);
    }
    println!(
        "{} signed offers ({} B) → two funded leases, cap {}",
        offers.len(),
        offers.len() * SignedOffer::LEN,
        plan.reserved
    );
    Ok(plan)
}

fn open(dir: &Path, market: &escrow::Escrow, i: usize, tip: Option<u32>) -> Result<Worker> {
    let o = market.opening(i)?;
    Ok(Worker::start(
        &dir.join(format!("operator-{i}")),
        o.scope,
        o.leaf,
        o.terms,
        &o.secret,
        o.salt,
        43 + i as u8,
        tip,
    )?)
}

struct Evidence {
    archive: Archive,
    pins: Vec<ExpectedCall>,
}

fn buy(
    worker: &mut Worker,
    client: &mut InferenceMeter,
    policy: &mut InferencePolicy<'_, panzk_zkvm::bushel_host::MacKeyring, observer::Fixed>,
    evidence: &mut Evidence,
    scope: [u8; 32],
) -> Result<InferenceCall> {
    let offer = worker.offer()?;
    let call = policy.request(client, offer)?;
    let response = worker.respond(call.nonce())?;
    // Lose the successor's first reply before the buyer sees it. Only the
    // pending journal entry may answer the original challenge on retry.
    let response = if client.released() == 0 && client.chain().steps_taken() > 0 {
        let digest = sha256(&[&response]);
        drop(response);
        let retry = worker.pending_response()?;
        if sha256(&[&retry]) != digest {
            return Err("replacement worker changed its pending response".into());
        }
        println!("recovered first successor reply before payment");
        retry
    } else {
        response
    };
    let (token, frame) = policy.fulfill(client, &call, response.clone())?;
    let pin = ExpectedCall::confirmed(policy, &call, *client.terms(), scope)?;
    evidence.archive.push(call.nonce(), offer, response)?;
    evidence.pins.push(pin);
    worker.ack(&frame.to_wire_bytes())?;
    println!(
        "worker {} generation step {} → token {}, lease tick {}",
        worker.pid(),
        client.chain().steps_taken(),
        token,
        frame.tick
    );
    Ok(call)
}

fn audit() -> Result<()> {
    let mut input = std::io::stdin().lock();
    let mut payouts = BTreeMap::new();
    for _ in 0..2 {
        let mut tag = [0; 32];
        let mut fee = [0; 8];
        input.read_exact(&mut tag)?;
        input.read_exact(&mut fee)?;
        if payouts.insert(tag, u64::from_le_bytes(fee)).is_some() {
            return Err("duplicate paid lease".into());
        }
    }
    let mut chain = [0; 32];
    input.read_exact(&mut chain)?;
    let mut pins = vec![];
    input.take(64 * 1024).read_to_end(&mut pins)?;
    let expected = ExpectedCall::decode_all(&pins)?;
    let weights = model::load()?;
    let verifier = StapledReplayModel::commit(&weights)?;
    let file = File::open(env::args_os().nth(2).ok_or("missing archive")?)?;
    let report = Archive::verify_reader(
        file,
        64 << 20,
        &verifier,
        &config(),
        model::prompt(),
        TEMP,
        &expected,
    )?;
    report.check_effects(&payouts, CAP)?;
    if report.final_chain != chain || report.tokens.len() != 4 {
        return Err("generation mismatch".into());
    }
    // The correct total paid to the wrong leases is still wrong.
    let mut shifted = payouts;
    *shifted.first_entry().unwrap().get_mut() += 1;
    *shifted.last_entry().unwrap().get_mut() -= 1;
    assert!(report.check_effects(&shifted, CAP).is_err());
    println!(
        "fresh audit: {} response bytes, {} pins bytes, {} tokens, {} paid",
        report.response_bytes,
        pins.len(),
        report.tokens.len(),
        report.paid
    );
    Ok(())
}

// Exercise three recovery positions without asking either provider to
// regenerate anything. The controller and its confirmed receipt survive.
#[allow(clippy::too_many_arguments)]
fn resume_transfer<'a>(
    source: InferenceMeter<'a>,
    mut target: InferenceMeter<'a>,
    last: &InferenceCall,
    policy: &InferencePolicy<'_, panzk_zkvm::bushel_host::MacKeyring, observer::Fixed>,
    model: &'a StapledReplayModel<'a>,
    dir: &Path,
    scope: [u8; 32],
    custody: &[u8; 32],
) -> Result<(InferenceMeter<'a>, GenerationHandoff, [u8; 32])> {
    let funded = [*source.terms(), *target.terms()];
    let plan = source.plan_digest();
    let chain = source.chain().digest();
    let paid = policy.checkpoint(last)?;
    let donor = dir.join("buyer-0");
    let recipient = dir.join("buyer-1");
    let record = dir.join("transfer");
    let pin = policy.prepare_handoff(&source, last, &target, &record)?;
    let record_len = fs::metadata(&record)?.len();

    // Isolated copies model a crash immediately after preparation. Keep
    // the live files for the actual failure between the two journal writes.
    let initial = [dir.join("prepared-0"), dir.join("prepared-1")];
    fs::copy(&donor, &initial[0])?;
    fs::copy(&recipient, &initial[1])?;

    // A directory cannot be replaced by the target's atomic file rename.
    // Both meters hold their normal file locks when handoff begins.
    let blocked = dir.join("recipient-backup");
    fs::rename(&recipient, &blocked)?;
    fs::create_dir(&recipient)?;
    let interrupted = policy.handoff(source, last, &mut target, &record);
    drop(target);
    fs::remove_dir(&recipient)?;
    fs::rename(blocked, &recipient)?;
    assert!(interrupted.is_err());
    let retired = fs::read(&donor)?;
    assert!(retired != fs::read(&initial[0])?, "donor was never retired");
    assert!(
        fs::read(&recipient)? == fs::read(&initial[1])?,
        "unexpected successor update"
    );
    // Retirement blocks new work on A. Its existing voucher is still valid.
    assert!(InferenceMeter::resume(
        model,
        &config(),
        model::prompt(),
        TEMP,
        scope,
        funded[0],
        &donor,
        custody,
        paid.0,
        paid.1,
        None,
    )
    .is_err());
    let original =
        InferenceMeter::recover_confirmed_frame(&donor, scope, funded[0], paid.0, paid.1)?;

    let recover = |a: &Path, b: &Path| {
        policy.recover_handoff(
            last,
            scope,
            funded,
            [a, b],
            [custody, custody],
            plan,
            model::prompt(),
            TEMP,
            &record,
        )
    };
    let packet = recover(&donor, &recipient)?;
    assert_eq!(packet.digest(), pin);
    assert_eq!(packet.chain_digest(), chain);
    let linked = fs::read(&recipient)?;
    assert!(linked != fs::read(&initial[1])?, "successor link missing");
    // Recovering a prepared pair and replaying a completed transfer must
    // converge to exactly the same linked snapshots and payment frontier.
    for (a, b) in [(&initial[0], &initial[1]), (&donor, &recipient)] {
        assert_eq!(recover(a, b)?.digest(), pin);
        assert!(fs::read(a)? == retired, "donor history changed on retry");
        assert!(fs::read(b)? == linked, "successor history changed on retry");
        let retained =
            InferenceMeter::recover_confirmed_frame(a, scope, funded[0], paid.0, paid.1)?;
        assert!(retained == original, "retired voucher changed");
    }
    let target = InferenceMeter::resume_handoff(
        model,
        &config(),
        model::prompt(),
        TEMP,
        scope,
        funded[1],
        &recipient,
        custody,
        0,
        [0; 32],
        None,
        &packet,
    )?;
    assert!(target.tokens().is_empty());
    assert_eq!(target.inherited_tokens(), packet.tokens());
    assert_eq!(target.chain().digest(), chain);
    println!(
        "Recovered after preparation, donor retirement and successor link. Private record {record_len} B, donor tick {}, successor tick {}",
        paid.0, target.released()
    );
    Ok((target, packet, pin))
}

fn market() -> Result<()> {
    let dir = Scratch::new()?;
    let tier = match env::var("DREGG_AUCTION_TIER").as_deref() {
        Ok("Standard128") => SolanaSecurityTier::Standard128,
        Ok("Everyday80") | Err(env::VarError::NotPresent) => SolanaSecurityTier::Everyday80,
        _ => return Err("unknown tier".into()),
    };
    let (host, [_seller, delivery]) = escrow::auction()?;
    let scope = host.pool_scope();
    let mut evidence = Evidence {
        archive: Archive::default(),
        pins: vec![],
    };
    let (mut pool, terms, chain) = {
        let weights = model::load()?;
        let model = StapledReplayModel::commit(&weights)?;
        let plan = award(&model, scope)?;
        let custody = SeedSource::OsEntropy.draw(b"network/payer");
        let client = |i: usize| {
            let l = &plan.leases[i];
            InferenceMeter::new(
                &model,
                &config(),
                model::prompt(),
                TEMP,
                scope,
                l.ticks,
                l.unit_price,
                plan.request.deadline,
                l.payee,
                plan.request.buyer,
                &dir.0.join(format!("buyer-{i}")),
                &custody,
            )
        };
        let mut a = client(0)?;
        let b = client(1)?;
        assert_eq!(a.plan_digest(), plan.request.model_plan);
        let terms = [*a.terms(), *b.terms()];
        plan.check_terms(&terms)?;
        let pool = escrow::fund(host, delivery, terms, tier)?;
        assert_eq!(pool.pool().pool_scope(), scope);
        let mut lair = observer::observer(400);
        let mut registry = MembraneRegistry::new();
        registry
            .create_membrane(1, lair.lair_id, BOOK)
            .map_err(|e| format!("{e:?}"))?;
        let mut portal =
            AnchorPortalHost::new([0x61; 32], 400, 6, false).map_err(|e| format!("{e:?}"))?;
        let mut policy = InferencePolicy {
            portal: &mut portal,
            lair: &mut lair,
            registry: &registry,
            membrane: 1,
            constraint_book: BOOK,
        };
        let mut first = open(&dir.0, &pool, 0, None)?;
        buy(&mut first, &mut a, &mut policy, &mut evidence, scope)?;
        let last = buy(&mut first, &mut a, &mut policy, &mut evidence, scope)?;
        let earned_a = sha256(&[&first.voucher()?]);
        drop(first);
        // The old worker cannot assist the handoff. Only the client
        // authorizes disclosure of its already verified two-token prefix.
        policy
            .portal
            .advance_era(405)
            .map_err(|e| format!("{e:?}"))?;
        let (mut b, packet, pin) =
            resume_transfer(a, b, &last, &policy, &model, &dir.0, scope, &custody)?;
        let recovered_a = InferenceMeter::recover_confirmed_frame(
            &dir.0.join("buyer-0"),
            scope,
            terms[0],
            2,
            policy.checkpoint(&last)?.1,
        )?;
        assert_eq!(sha256(&[&recovered_a.to_wire_bytes()]), earned_a);
        let bytes = packet.to_bytes();
        assert!(GenerationHandoff::from_bytes(&bytes, [0; 32]).is_err());
        let mut changed = bytes.clone();
        *changed.last_mut().unwrap() ^= 1;
        assert!(GenerationHandoff::from_bytes(&changed, pin).is_err());
        assert_eq!(b.released(), 0);
        assert_eq!(b.chain().steps_taken(), 2);
        println!(
            "source offline, {} B continuation, successor bill zero",
            bytes.len()
        );
        let mut second = open(&dir.0, &pool, 1, None)?;
        second.handoff(&bytes, pin)?;
        let first_b = buy(&mut second, &mut b, &mut policy, &mut evidence, scope)?;
        let boundary = policy.checkpoint(&first_b)?;
        drop(second);
        drop(b);
        // A delayed recovery request can arrive after B has earned a tick.
        // Re-open the grant from the durable record, without the old packet.
        drop(packet);
        drop(bytes);
        let successor = dir.0.join("buyer-1");
        let after_payment = fs::read(&successor)?;
        let packet = policy.recover_handoff(
            &last,
            scope,
            terms,
            [&dir.0.join("buyer-0"), &successor],
            [&custody, &custody],
            plan.request.model_plan,
            model::prompt(),
            TEMP,
            &dir.0.join("transfer"),
        )?;
        assert_eq!(packet.digest(), pin);
        assert!(
            fs::read(&successor)? == after_payment,
            "successor payment was reset"
        );
        let mut b = InferenceMeter::resume_handoff(
            &model,
            &config(),
            model::prompt(),
            TEMP,
            scope,
            terms[1],
            &successor,
            &custody,
            boundary.0,
            boundary.1,
            None,
            &packet,
        )?;
        assert_eq!((b.released(), b.chain().steps_taken()), (1, 3));
        let mut second = open(&dir.0, &pool, 1, Some(1))?;
        second.handoff(&packet.to_bytes(), pin)?;
        buy(&mut second, &mut b, &mut policy, &mut evidence, scope)?;
        assert_eq!(b.chain().steps_taken(), 4);
        (pool, terms, b.chain().digest())
    };
    // Fresh worker processes need no model for collection. The client and
    // both workers' forward states have left the system.
    let frames = [
        open(&dir.0, &pool, 0, Some(2))?.voucher()?,
        open(&dir.0, &pool, 1, Some(2))?.voucher()?,
    ];
    let balances = pool.settle([&frames[0], &frames[1]])?;
    assert_eq!(balances.paid, [4, 4]);
    assert_eq!(
        (
            balances.buyer,
            balances.seller,
            balances.mixed_buyer,
            balances.idle_buyer
        ),
        (132, 110, 136, 140)
    );
    let archive = dir.0.join("responses");
    evidence.archive.write_to(File::create(&archive)?)?;
    drop(evidence.archive);
    let mut child = Command::new(env::current_exe()?)
        .arg("--audit")
        .arg(&archive)
        .stdin(Stdio::piped())
        .spawn()?;
    let mut tx = child.stdin.take().ok_or("missing auditor input")?;
    for (terms, paid) in terms.into_iter().zip(balances.paid) {
        tx.write_all(&terms.app_tag())?;
        tx.write_all(&paid.to_le_bytes())?;
    }
    tx.write_all(&chain)?;
    tx.write_all(&ExpectedCall::encode_all(&evidence.pins))?;
    drop(tx);
    if !child.wait()?.success() {
        return Err("independent audit failed".into());
    }
    Ok(())
}

fn main() -> Result<()> {
    match env::args().nth(1).as_deref() {
        Some("--worker") => Ok(worker::serve()?),
        Some("--audit") => audit(),
        Some("--synthetic") if !model::real() => market(),
        _ => Err("Local fixture only. Unset DREGG_BONSAI_2B_GGUF and pass --synthetic.".into()),
    }
}
