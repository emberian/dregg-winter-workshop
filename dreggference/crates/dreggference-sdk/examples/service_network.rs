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
            handoff_predecessor, model_plan, GenerationHandoff, HandoffWinner, InferenceCall,
            InferenceMeter, InferencePolicy, PortalHandoff,
        },
        stapled_prompt_digest_for_tokens, StapledReplayModel,
    },
    paid_service::config,
    receipt_pq::ReceiptPqKey,
};
use dreggference_sdk::provider_market::{
    BuyerPolicy, Market, Offer, Plan, Request, SignedOffer, WorkerPin,
};
use dreggference_wire::{pool5_payword::Pool5PayWordChannelTerms as Terms, receipt::sha256};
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

#[path = "service_network/admission.rs"]
mod admission;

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

// One private directory per purchase, retained separately from the response archive.
// Its single-assignment records must be served by the same trusted filesystem.
const KERNEL: [u8; 32] = [0x61; 32];
fn funding_key() -> [u8; 32] {
    sha256(&[b"DRGHNDO1/fixture/award"])
}
fn funding_digest(scope: &[u8; 32], leases: &[Terms; 2]) -> [u8; 32] {
    sha256(&[
        b"DRGHNDO1/funding",
        scope,
        &ExpectedCall::encode_terms(leases),
    ])
}

// Restore another buyer controller against the live paid and pending frontiers.
struct Donor<'a> {
    dir: &'a Path,
    custody: &'a [u8; 32],
    model: &'a StapledReplayModel<'a>,
    scope: [u8; 32],
    terms: Terms,
}

impl<'a> Donor<'a> {
    fn replica(
        &self,
        name: &str,
        paid: (u32, [u8; 32]),
        pending: Option<[u8; 32]>,
    ) -> Result<InferenceMeter<'a>> {
        let snapshot = self.dir.join(name);
        fs::copy(self.dir.join("buyer-0"), &snapshot)?;
        Ok(InferenceMeter::resume(
            self.model,
            &config(),
            model::prompt(),
            TEMP,
            self.scope,
            self.terms,
            &snapshot,
            self.custody,
            paid.0,
            paid.1,
            pending,
        )?)
    }
}

struct Evidence {
    scope: [u8; 32],
    archive: Archive,
    pins: Vec<ExpectedCall>,
    publication: PathBuf,
    leases: [Terms; 2],
}

impl Evidence {
    // A restored controller can hold an old, locally valid donor snapshot.
    // Consult the retained decision before requesting work and again before
    // paying. This is advisory. Publication inside fulfill
    // orders even a response already in flight against a transfer.
    fn check_active(
        &self,
        portal: &AnchorPortalHost,
        terms: &Terms,
        paid: u32,
        inherited: Option<[u8; 32]>,
    ) -> Result<()> {
        let scope = self.scope;
        let authority = PortalHandoff::new(portal, &self.publication);
        // Check the next slot as well as the lease index. A crash can
        // leave a transfer selected before its index is published.
        authority.confirm_tip(handoff_predecessor(scope, terms), paid)?;
        if terms == &self.leases[0] && inherited.is_none() {
            return Ok(());
        }
        if terms == &self.leases[1]
            && inherited.is_some()
            && inherited == authority.lookup(handoff_predecessor(scope, &self.leases[0]))?
        {
            return Ok(());
        }
        Err("lease is not the current published generation".into())
    }
}

fn buy(
    worker: &mut Worker,
    client: &mut InferenceMeter,
    policy: &mut InferencePolicy<'_, panzk_zkvm::bushel_host::MacKeyring, observer::Fixed>,
    evidence: &mut Evidence,
    retry: Option<&Donor>,
) -> Result<InferenceCall> {
    let scope = evidence.scope;
    evidence.check_active(
        policy.portal,
        client.terms(),
        client.released(),
        client.handoff_digest(),
    )?;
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
    evidence.check_active(
        policy.portal,
        client.terms(),
        client.released(),
        client.handoff_digest(),
    )?;
    let mut pending = retry
        .map(|donor| donor.replica("retry", (0, [0; 32]), Some(call.nonce())))
        .transpose()?;
    let (token, frame) = policy.fulfill(client, &call, response.clone())?;
    // Replay the saved challenge after the first callback has committed.
    if let Some(replica) = pending.as_mut() {
        let (again, duplicate) = policy.fulfill(replica, &call, response.clone())?;
        assert!(again == token && duplicate == frame);
        assert_eq!(replica.chain().digest(), client.chain().digest());
        assert_eq!(replica.released(), 1);
        println!("identical published callback recovered the same first payment");
    }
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

impl Evidence {
    // Keep controller pins and observed Pool5 outcomes off the archive channel.
    fn check(&self, chain: [u8; 32], paid: [u64; 2], idle: bool) -> Result<()> {
        // Separate transport paths do not isolate same-user processes.
        let audit_dir = Scratch::new()?;
        let archive = audit_dir.0.join("responses");
        self.archive.write_to(File::create(&archive)?)?;
        let mut child = Command::new(env::current_exe()?)
            .arg(if idle { "--audit-idle" } else { "--audit" })
            .arg(&archive)
            .arg(&self.publication)
            .env_clear()
            .envs(env::var_os(model::PATH).map(|path| (model::PATH, path)))
            .env("DSIG_THREADS", "2")
            .stdin(Stdio::piped())
            .spawn()?;
        let mut tx = child.stdin.take().ok_or("missing auditor input")?;
        tx.write_all(&self.scope)?;
        tx.write_all(&ExpectedCall::encode_terms(&self.leases))?;
        for fee in paid {
            tx.write_all(&fee.to_le_bytes())?;
        }
        tx.write_all(&chain)?;
        tx.write_all(&ExpectedCall::encode_all(&self.pins))?;
        drop(tx);
        if !child.wait()?.success() {
            return Err("independent audit failed".into());
        }
        Ok(())
    }
}

fn audit(idle: bool) -> Result<()> {
    let mut input = std::io::stdin().lock();
    let mut scope = [0; 32];
    input.read_exact(&mut scope)?;
    let mut funded = [0; 240];
    input.read_exact(&mut funded)?;
    let terms = ExpectedCall::decode_terms(&funded)?;
    let mut payouts = BTreeMap::new();
    for lease in terms {
        let mut fee = [0; 8];
        input.read_exact(&mut fee)?;
        if payouts
            .insert(lease.app_tag(), u64::from_le_bytes(fee))
            .is_some()
        {
            return Err("duplicate funded lease".into());
        }
    }
    let mut chain = [0; 32];
    input.read_exact(&mut chain)?;
    let dir = PathBuf::from(
        env::args_os()
            .nth(3)
            .ok_or("missing trusted publication directory")?,
    );
    let portal = AnchorPortalHost::new(KERNEL, 400, 6, false).map_err(|e| format!("{e:?}"))?;
    let committed = portal
        .published_successor(&dir, funding_key())?
        .ok_or("missing funded award")?;
    if committed != funding_digest(&scope, &terms) {
        return Err("audit terms differ from the retained award".into());
    }
    let mut replaced = terms;
    replaced[1].payee_owner_root[0] ^= 1;
    assert_ne!(funding_digest(&scope, &replaced), committed);
    let expected = ExpectedCall::read_all(&mut input)?;
    // Verify every paid boundary and recover each grant against the final
    // donor tick independently of the archive and the controller's copy.
    let grants = ExpectedCall::check_publications(&expected, &portal, &dir, &terms)?;
    let weights = model::load()?;
    let verifier = StapledReplayModel::commit(&weights)?;
    let file = File::open(env::args_os().nth(2).ok_or("missing archive")?)?;
    let report = Archive::verify_funded(
        file,
        64 << 20,
        &verifier,
        &config(),
        model::prompt(),
        TEMP,
        &expected,
        scope,
        &terms,
        &grants,
        &payouts,
        CAP,
        chain,
    )?;
    let ticks = if idle { [2u32, 0] } else { [2, 2] };
    if report.final_chain != chain
        || report.reserved != CAP
        || report.tokens.len() != ticks.iter().sum::<u32>() as usize
        || terms
            .iter()
            .zip(ticks)
            .any(|(lease, n)| report.channel_ticks.get(&lease.app_tag()) != Some(&n))
    {
        return Err("generation or funding mismatch".into());
    }
    // Absent evidence differs from an explicit zero. Even a one-unit
    // shift between known payees must fail reconciliation.
    if idle {
        let mut missing = payouts.clone();
        missing.remove(&terms[1].app_tag());
        assert!(report.check_effects(&missing, CAP).is_err());
    }
    let mut shifted = payouts;
    *shifted.get_mut(&terms[0].app_tag()).unwrap() -= 1;
    *shifted.get_mut(&terms[1].app_tag()).unwrap() += 1;
    assert!(report.check_effects(&shifted, CAP).is_err());
    println!(
        "fresh audit: {} response bytes, {} pins bytes, {} tokens, {} paid, ticks {ticks:?}, {} refunded",
        report.response_bytes,
        ExpectedCall::encode_all(&expected).len(),
        report.tokens.len(),
        report.paid,
        report.reserved - report.paid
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
    let publication_dir = policy
        .publication
        .ok_or("handoff requires a shared publication directory")?;
    let authority = || {
        PortalHandoff::at_boundary(
            &*policy.portal,
            publication_dir,
            scope,
            &funded[0],
            paid.0,
            paid.1,
        )
    };
    let mut winner = authority()?;
    let candidate = policy.prepare_handoff(&source, last, &target, &record)?;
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
    let interrupted = policy.handoff(source, last, &mut target, &record, &mut winner);
    drop(target);
    fs::remove_dir(&recipient)?;
    fs::rename(blocked, &recipient)?;
    assert!(interrupted.is_err());
    let pin = winner
        .lookup(handoff_predecessor(scope, &funded[0]))?
        .ok_or("missing published grant")?;
    assert_eq!(pin, candidate);
    // A fresh observer after expiry can inspect without resurrecting a grant.
    let closed = AnchorPortalHost::new(KERNEL, funded[1].expiry_slot + 1, 6, false)
        .map_err(|e| format!("{e:?}"))?;
    let inspect = |expected| {
        InferenceMeter::inspect_published_handoff(
            &closed,
            publication_dir,
            scope,
            funded,
            [&donor, &recipient],
            [custody, custody],
            plan,
            model::prompt(),
            TEMP,
            &record,
            expected,
        )
    };
    assert_eq!(inspect(pin)?, None);
    let mut wrong = pin;
    wrong[0] ^= 1;
    assert!(inspect(wrong).is_err());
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
        let mut reopened = authority()?;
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
            &mut reopened,
        )
    };
    let packet = recover(&donor, &recipient)?;
    assert_eq!(packet.digest(), pin);
    assert_eq!(packet.chain_digest(), chain);
    let linked = fs::read(&recipient)?;
    assert_eq!(inspect(pin)?, Some(0));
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
    let operators = [Scratch::new()?, Scratch::new()?];
    let retained = Scratch::new()?;
    let tier = match env::var("DREGG_AUCTION_TIER").as_deref() {
        Ok("Standard128") => SolanaSecurityTier::Standard128,
        Ok("Everyday80") | Err(env::VarError::NotPresent) => SolanaSecurityTier::Everyday80,
        _ => return Err("unknown tier".into()),
    };
    let (host, deliveries) = escrow::auction()?;
    let scope = host.pool_scope();
    let mut evidence;
    let (mut pool, chain, idle) = {
        let weights = model::load()?;
        let model = StapledReplayModel::commit(&weights)?;
        let award = admission::award(&model, scope)?;
        let plan = &award.plan;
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
        evidence = Evidence {
            scope,
            archive: Archive::default(),
            pins: vec![],
            publication: retained.0.clone(),
            leases: terms,
        };
        let pool = escrow::fund(host, deliveries, terms, tier, &award)?;
        assert_eq!(pool.pool().pool_scope(), scope);
        let mut lair = observer::observer(400);
        let mut registry = MembraneRegistry::new();
        registry
            .create_membrane(1, lair.lair_id, BOOK)
            .map_err(|e| format!("{e:?}"))?;
        let mut portal =
            AnchorPortalHost::new(KERNEL, 400, 6, false).map_err(|e| format!("{e:?}"))?;
        portal.publish_successor(
            &evidence.publication,
            funding_key(),
            funding_digest(&scope, &terms),
        )?;
        let mut policy = InferencePolicy {
            publication: Some(&retained.0),
            portal: &mut portal,
            lair: &mut lair,
            registry: &registry,
            membrane: 1,
            constraint_book: BOOK,
        };
        let mut first = open(&operators[0].0, &pool, 0, None)?;
        let donor = Donor {
            dir: &dir.0,
            custody: &custody,
            model: &model,
            scope,
            terms: terms[0],
        };
        buy(&mut first, &mut a, &mut policy, &mut evidence, Some(&donor))?;
        let last = buy(&mut first, &mut a, &mut policy, &mut evidence, None)?;
        let earned_a = sha256(&[&first.voucher()?]);
        // A second buyer replica requests a genuine third result while A
        // is still active. Delay delivery until the transfer has committed.
        let paid = policy.checkpoint(&last)?;
        // Tick one is already stale, even before the donor retires.
        assert!(evidence
            .check_active(policy.portal, &terms[0], 1, None)
            .is_err());
        let mut rival = donor.replica("competing", paid, None)?;
        evidence.check_active(
            policy.portal,
            rival.terms(),
            rival.released(),
            rival.handoff_digest(),
        )?;
        let late = policy.request(&mut rival, first.offer()?)?;
        let response = first.respond(late.nonce())?;
        let pending = fs::read(dir.0.join("competing"))?;
        drop(first);
        // The old worker cannot assist the handoff. Only the client
        // authorizes disclosure of its already verified two-token prefix.
        policy
            .portal
            .advance_era(405)
            .map_err(|e| format!("{e:?}"))?;
        let (mut b, packet, pin) =
            resume_transfer(a, b, &last, &policy, &model, &dir.0, scope, &custody)?;
        // Bypass the advisory check deliberately. The ordinary callback
        // must still reject this delayed response under the policy itself.
        let refusal = policy
            .fulfill(&mut rival, &late, response)
            .err()
            .ok_or("late donor continuation released payment")?;
        assert!(
            refusal
                .to_string()
                .contains("paid boundary already consumed"),
            "unexpected donor refusal {refusal}"
        );
        assert!(
            policy.checkpoint(&late).is_err(),
            "losing callback was resolved"
        );
        assert_eq!(policy.checkpoint(&last)?, paid);
        assert_eq!(rival.released(), paid.0);
        assert!(fs::read(dir.0.join("competing"))? == pending);
        drop(rival);
        println!(
            "ordinary fulfill refused competing donor result after transfer, payment stayed at tick {}",
            paid.0
        );
        assert!(evidence
            .check_active(policy.portal, &terms[0], paid.0, None)
            .is_err());
        assert!(evidence
            .check_active(policy.portal, &terms[1], 0, None)
            .is_err());
        let mut other = pin;
        other[0] ^= 1;
        assert!(evidence
            .check_active(policy.portal, &terms[1], 0, Some(other))
            .is_err());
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
        // Fork the funded pool before B has authorized work. A's claim
        // is shared by both histories. Only this branch expires B.
        let idle = pool.idle_successor(&recovered_a.to_wire_bytes())?;
        assert_eq!(idle.paid, [4, 0]);
        assert_eq!((idle.buyer, idle.seller), (136, 110));
        evidence.check(b.chain().digest(), idle.paid, true)?;
        let idle_len = evidence.pins.len();
        let mut second = open(&operators[1].0, &pool, 1, None)?;
        second.handoff(&bytes, pin)?;
        let first_b = buy(&mut second, &mut b, &mut policy, &mut evidence, None)?;
        // The idle snapshot passed before this callback. Once B has a
        // published payment, the same snapshot cannot attest the live tip.
        assert!(
            ExpectedCall::check_publications(
                &evidence.pins[..idle_len],
                policy.portal,
                &evidence.publication,
                &terms
            )
            .is_err(),
            "obsolete idle evidence passed after the successor was paid"
        );
        ExpectedCall::check_publications(
            &evidence.pins,
            policy.portal,
            &evidence.publication,
            &terms,
        )?;
        println!("superseded idle evidence rejected after first successor payment");
        let boundary = policy.checkpoint(&first_b)?;
        drop(second);
        drop(b);
        // A delayed recovery request can arrive after B has earned a tick.
        // Re-open the grant from the durable record, without the old packet.
        drop(packet);
        drop(bytes);
        let successor = dir.0.join("buyer-1");
        let after_payment = fs::read(&successor)?;
        let observer = AnchorPortalHost::new(KERNEL, terms[1].expiry_slot + 1, 6, false)
            .map_err(|e| format!("{e:?}"))?;
        assert_eq!(
            InferenceMeter::inspect_published_handoff(
                &observer,
                &retained.0,
                scope,
                terms,
                [&dir.0.join("buyer-0"), &successor],
                [&custody, &custody],
                plan.request.model_plan,
                model::prompt(),
                TEMP,
                &dir.0.join("transfer"),
                pin,
            )?,
            Some(1)
        );
        assert!(fs::read(&successor)? == after_payment);
        println!("Fresh portal after expiry confirmed the linked successor at tick 1 without resuming service");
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
            &mut PortalHandoff::at_boundary(
                &*policy.portal,
                policy
                    .publication
                    .ok_or("missing shared publication directory")?,
                scope,
                &terms[0],
                paid.0,
                paid.1,
            )?,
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
        let mut second = open(&operators[1].0, &pool, 1, Some(1))?;
        second.handoff(&packet.to_bytes(), pin)?;
        buy(&mut second, &mut b, &mut policy, &mut evidence, None)?;
        assert_eq!(b.chain().steps_taken(), 4);
        (pool, b.chain().digest(), idle)
    };
    // Fresh worker processes need no model for collection. The client and
    // both workers' forward states have left the system.
    let frames = [
        open(&operators[0].0, &pool, 0, Some(2))?.voucher()?,
        open(&operators[1].0, &pool, 1, Some(2))?.voucher()?,
    ];
    let balances = pool.settle([&frames[0], &frames[1]], idle)?;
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
    evidence.check(chain, balances.paid, false)
}

fn main() -> Result<()> {
    match env::args().nth(1).as_deref() {
        Some("--worker") => Ok(worker::serve()?),
        Some("--audit") => audit(false),
        Some("--audit-idle") => audit(true),
        Some("--synthetic") if !model::real() => market(),
        _ => Err("Local fixture only. Unset DREGG_BONSAI_2B_GGUF and pass --synthetic.".into()),
    }
}
