//! Local multi-provider market. All funding and settlement are test fixtures.
//! Workers run in separate processes. A fresh auditor receives only authorized
//! proof records and independently supplied callback and payout expectations.
#[path = "service_network/bill.rs"]
mod bill;
#[path = "service_network/escrow.rs"]
mod escrow;
#[path = "service_network/grant.rs"]
mod grant;
#[path = "funded_inference/model.rs"]
mod model;
#[path = "../tests/support/observer.rs"]
mod observer;
#[path = "service_network/operator.rs"]
mod operator;
#[path = "service_network/result.rs"]
mod result;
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
            audit::{Archive, ExpectedCall, ProofFile},
            handoff_predecessor, model_plan, ControllerHistory, GenerationHandoff, HandoffWinner,
            InferenceCall, InferenceMeter, InferencePolicy, PortalHandoff,
        },
        stapled_prompt_digest_for_tokens, BonsaiGgufModel, StapledReplayModel,
    },
    paid_service::config,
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
    time::Instant,
};
use worker::Worker;

const TEMP: u32 = 65536;
const BOOK: [u8; 50] = [0x47; 50];
const CAP: u64 = 20;
// Per pass. The auditor streams the archive. Four registered responses
// together can exceed this limit without any one of them doing so.
const MAX_RESPONSE: usize = 64 << 20;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

// All controllers and fresh auditors rebuild scale tables from their
// own hash-checked weights. No worker supplies the registered commitment.
fn replay_model(weights: &BonsaiGgufModel) -> Result<StapledReplayModel<'_>> {
    if !model::real() {
        return Ok(StapledReplayModel::commit(weights)?);
    }
    let verifier = StapledReplayModel::from_registered_commitment(weights, model::REGISTERED, 97)?;
    if verifier.model_commitment() != model::REGISTERED || verifier.projection_count() != 97 {
        return Err("unexpected Bonsai model registration".into());
    }
    Ok(verifier)
}

fn buyer_budget(raw: Option<&str>) -> Result<u64> {
    let Some(raw) = raw else { return Ok(CAP) };
    if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
        return Err("expected an unsigned decimal quote budget".into());
    }
    let budget = raw.parse::<u64>()?;
    // The partial-fill buyer has 140 quote. More headroom never enlarges
    // the two five-token leases or permits spending the rest of the note.
    if !(CAP..=140).contains(&budget) {
        return Err(
            "budget must cover the 20 quote reservation and fit the 140 quote recovery".into(),
        );
    }
    Ok(budget)
}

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

// The controller pins the actual authorization and accepted reservation set.
// The auditor checks their identity against a separate trusted publication.
// This is a local receipt commitment, not a portable signature certificate.
#[derive(Clone, Copy)]
struct PurchasePin {
    order: [u8; 32],
    reservations: [u8; 32],
    tier: u8,
}

fn purchase_key() -> [u8; 32] {
    sha256(&[b"DRGNET/fixture/purchase/v1"])
}

impl PurchasePin {
    fn binding(self, funding: [u8; 32]) -> [u8; 32] {
        sha256(&[
            b"DRGNET/authorized-award/v1",
            &self.order,
            &self.reservations,
            &funding,
        ])
    }

    fn id(self, funding: [u8; 32]) -> [u8; 32] {
        bill::purchase_id(self.binding(funding), self.tier)
    }

    fn check(self, portal: &AnchorPortalHost, dir: &Path, funding: [u8; 32]) -> Result<()> {
        if ![
            SolanaSecurityTier::Everyday80.tag(),
            SolanaSecurityTier::Standard128.tag(),
        ]
        .contains(&self.tier)
            || portal.published_successor(dir, purchase_key())? != Some(self.id(funding))
        {
            return Err("purchase differs from buyer authorization or operator acceptance".into());
        }
        Ok(())
    }

    fn send(self, output: &mut impl Write) -> Result<()> {
        output.write_all(&self.order)?;
        output.write_all(&self.reservations)?;
        output.write_all(&[self.tier])?;
        Ok(())
    }

    fn receive(input: &mut impl Read) -> Result<Self> {
        Ok(Self {
            order: read(input)?,
            reservations: read(input)?,
            tier: read::<1>(input)?[0],
        })
    }
}

#[cfg(test)]
#[test]
fn buyer_purchase_pin_refuses_cross_order_replay() -> Result<()> {
    let dir = Scratch::new()?;
    let portal = Controller::new()?.portal;
    let funding = [3; 32];
    let purchase = PurchasePin {
        order: [1; 32],
        reservations: [2; 32],
        tier: SolanaSecurityTier::Everyday80.tag(),
    };
    // A funding pin alone says nothing about authorization or activation.
    portal.publish_successor(&dir.0, funding_key(), funding)?;
    assert!(purchase.check(&portal, &dir.0, funding).is_err());
    portal.publish_successor(&dir.0, purchase_key(), purchase.id(funding))?;
    let mut pipe = vec![];
    purchase.send(&mut pipe)?;
    assert_eq!(pipe.len(), 65);
    assert!(PurchasePin::receive(&mut &pipe[..64]).is_err());
    let restored = PurchasePin::receive(&mut &pipe[..])?;
    restored.check(&portal, &dir.0, funding)?;
    assert!(restored.check(&portal, &dir.0, [4; 32]).is_err());
    for wrong in [
        PurchasePin {
            order: [5; 32],
            ..restored
        },
        PurchasePin {
            reservations: [6; 32],
            ..restored
        },
        PurchasePin {
            tier: SolanaSecurityTier::Standard128.tag(),
            ..restored
        },
    ] {
        assert!(wrong.check(&portal, &dir.0, funding).is_err());
    }
    Ok(())
}

struct Evidence {
    purchase: PurchasePin,
    scope: [u8; 32],
    archive: ProofFile,
    history: ControllerHistory,
    key: [u8; 32],
    pins: Vec<ExpectedCall>,
    publication: PathBuf,
    leases: [Terms; 2],
}

// Exact retries may reuse evidence, but may never replace an earlier record.
fn save_exact(path: &Path, bytes: &[u8]) -> Result<()> {
    if path.exists() {
        if fs::read(path)? != bytes {
            return Err("retry differs from retained payment evidence".into());
        }
        File::open(path)?.sync_all()?;
        File::open(path.parent().ok_or("missing evidence directory")?)?.sync_all()?;
        return Ok(());
    }
    bill::save_new(path, bytes)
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

// DRGRPLY2 bodies crossing the worker pipe. Only a newly confirmed
// callback increments accepted bytes; a local callback replay sends nothing.
#[derive(Clone, Copy)]
struct Traffic {
    accepted: u64,
    sent: u64,
}

impl Traffic {
    fn pair(first: Self, second: Self, unpaid: u64) -> Self {
        // Each input is bounded by MAX_RESPONSE, at most two sends per pass.
        Self {
            accepted: first.accepted + second.accepted,
            sent: first.sent + second.sent + unpaid,
        }
    }

    fn illustrative_rate(self) -> Result<u64> {
        use dreggference_sdk::provider_market::pricing::break_even;
        Ok(break_even(2, 1, 0, self.sent, 1)?)
    }
}

fn buy(
    worker: &mut Worker,
    client: &mut InferenceMeter,
    policy: &mut InferencePolicy<'_, panzk_zkvm::bushel_host::MacKeyring, observer::Fixed>,
    evidence: &mut Evidence,
    retry: Option<&Donor>,
) -> Result<(InferenceCall, Traffic)> {
    let scope = evidence.scope;
    evidence.check_active(
        policy.portal,
        client.terms(),
        client.released(),
        client.handoff_digest(),
    )?;
    let offer = worker.offer()?;
    let call = policy.request(client, offer)?;
    evidence.history.observe(policy, &call)?;
    let start = Instant::now();
    let response = worker.respond(call.nonce())?;
    let mut sent = response.len() as u64;
    let proof = start.elapsed();
    // Lose the successor's first reply before the buyer sees it. Only the
    // pending journal entry may answer the original challenge on retry.
    let response = if client.released() == 0 && client.chain().steps_taken() > 0 {
        let digest = sha256(&[&response]);
        drop(response);
        let retry = worker.pending_response()?;
        sent += retry.len() as u64;
        if sha256(&[&retry]) != digest {
            return Err("replacement worker changed its pending response".into());
        }
        eprintln!("recovered first successor reply before payment");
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
    let verify = Instant::now();
    let terms = *client.terms();
    let index = evidence.pins.len();
    let (token, frame) =
        policy.fulfill_recorded(client, &call, response.clone(), |policy, call| {
            (|| -> Result<()> {
                let pin = ExpectedCall::confirmed(policy, call, terms, scope)?;
                evidence
                    .archive
                    .append(index, call.nonce(), offer, &response)?;
                evidence.history.observe(policy, call)?;
                let sealed = evidence.history.seal(&evidence.key)?;
                save_exact(
                    &evidence
                        .publication
                        .join(format!("audit-controller-{index}")),
                    &sealed,
                )?;
                save_exact(
                    &evidence.publication.join(format!("audit-pin-{index}")),
                    &ExpectedCall::encode_all(&[pin]),
                )?;
                Ok(())
            })()
            .map_err(|e| e.to_string())
        })?;
    eprintln!(
        "proof response {} B in {:?}, verified and paid in {:?}",
        response.len(),
        proof,
        verify.elapsed()
    );
    // Replay the saved challenge after the first callback has committed.
    if let Some(replica) = pending.as_mut() {
        let (again, duplicate) = policy.fulfill(replica, &call, response.clone())?;
        assert!(again == token && duplicate == frame);
        assert_eq!(replica.chain().digest(), client.chain().digest());
        assert_eq!(replica.released(), 1);
        eprintln!("identical published callback recovered the same first payment");
    }
    let pin = ExpectedCall::confirmed(policy, &call, *client.terms(), scope)?;
    evidence.pins.push(pin);
    worker.ack(&frame.to_wire_bytes())?;
    eprintln!(
        "worker {} generation step {} → token {}, lease tick {}",
        worker.pid(),
        client.chain().steps_taken(),
        token,
        frame.tick
    );
    Ok((
        call,
        Traffic {
            accepted: response.len() as u64,
            sent,
        },
    ))
}

impl Evidence {
    // Keep controller pins and observed Pool5 outcomes off the archive channel.
    fn check(&self, chain: [u8; 32], paid: [u64; 2], idle: bool) -> Result<Vec<u32>> {
        // Separate transport paths do not isolate same-user processes.
        let archive = self.archive.path();
        let mut child = Command::new(env::current_exe()?)
            .arg(if idle { "--audit-idle" } else { "--audit" })
            .arg(archive)
            .arg(&self.publication)
            .env_clear()
            .envs(env::var_os(model::PATH).map(|path| (model::PATH, path)))
            .env("DSIG_THREADS", "2")
            .env("RAYON_NUM_THREADS", "2")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let sent = (|| -> Result<()> {
            let mut tx = child.stdin.take().ok_or("missing private child input")?;
            self.purchase.send(&mut tx)?;
            tx.write_all(&self.scope)?;
            tx.write_all(&ExpectedCall::encode_terms(&self.leases))?;
            for fee in paid {
                tx.write_all(&fee.to_le_bytes())?;
            }
            tx.write_all(&chain)?;
            tx.write_all(&ExpectedCall::encode_all(&self.pins))?;
            Ok(())
        })();
        // Reap even when an early exit broke the input pipe. Prefer the
        // child's failure over an incidental transport error.
        let result = child.wait_with_output()?;
        if !result.status.success() {
            return Err(format!("independent audit failed ({})", result.status).into());
        }
        sent?;
        let count = if idle { 2 } else { 4 };
        if result.stdout.len() != count * 4 {
            return Err("invalid audited token delivery".into());
        }
        Ok(result
            .stdout
            .chunks_exact(4)
            .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
            .collect())
    }
}

fn audit(idle: bool) -> Result<()> {
    let mut input = std::io::stdin().lock();
    let purchase = PurchasePin::receive(&mut input)?;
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
    purchase.check(&portal, &dir, committed)?;
    let mut replaced = terms;
    replaced[1].payee_owner_root[0] ^= 1;
    assert_ne!(funding_digest(&scope, &replaced), committed);
    let expected = ExpectedCall::read_all(&mut input)?;
    // Verify every paid boundary and recover each grant against the final
    // donor tick independently of the archive and the controller's copy.
    let grants = ExpectedCall::check_publications(&expected, &portal, &dir, &terms)?;
    let weights = model::load()?;
    let verifier = replay_model(&weights)?;
    let file = File::open(env::args_os().nth(2).ok_or("missing archive")?)?;
    let report = Archive::verify_funded(
        file,
        MAX_RESPONSE,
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
    eprintln!(
        "fresh audit: {} response bytes, {} pins bytes, {} tokens, {} paid, ticks {ticks:?}, {} refunded",
        report.response_bytes,
        ExpectedCall::encode_all(&expected).len(),
        report.tokens.len(),
        report.paid,
        report.reserved - report.paid
    );
    let mut output = std::io::stdout().lock();
    for token in &report.tokens {
        output.write_all(&token.to_le_bytes())?;
    }
    output.flush()?;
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

type Policy<'a> = InferencePolicy<'a, panzk_zkvm::bushel_host::MacKeyring, observer::Fixed>;

struct Controller {
    portal: AnchorPortalHost,
    registry: MembraneRegistry,
    lair: panzk_zkvm::lair::Lair<panzk_zkvm::bushel_host::MacKeyring, observer::Fixed>,
}
impl Controller {
    fn new() -> Result<Self> {
        let lair = observer::observer(400);
        let mut registry = MembraneRegistry::new();
        registry
            .create_membrane(1, lair.lair_id, BOOK)
            .map_err(|e| format!("{e:?}"))?;
        let portal = AnchorPortalHost::new(KERNEL, 400, 6, false).map_err(|e| format!("{e:?}"))?;
        Ok(Self {
            portal,
            registry,
            lair,
        })
    }
    fn policy<'a>(&'a mut self, publication: &'a Path) -> Policy<'a> {
        InferencePolicy {
            portal: &mut self.portal,
            lair: &mut self.lair,
            registry: &self.registry,
            publication: Some(publication),
            membrane: 1,
            constraint_book: BOOK,
        }
    }
}

// Only a private pipe carries these keys and externally retained pins.
struct Restart {
    purchase: PurchasePin,
    scope: [u8; 32],
    terms: [Terms; 2],
    custody: [u8; 32],
    key: [u8; 32],
    grant: [u8; 32],
    frontier: [u8; 32],
}

fn read<const N: usize>(input: &mut impl Read) -> Result<[u8; N]> {
    let mut bytes = [0; N];
    input.read_exact(&mut bytes)?;
    Ok(bytes)
}

impl Restart {
    fn load(
        &self,
        policy: &mut Policy,
        dir: &Path,
        archive: &Path,
        paid: bool,
    ) -> Result<(Evidence, GenerationHandoff)> {
        let start = Instant::now();
        let publication = policy.publication.ok_or("missing publication")?;
        let scope = self.scope;
        let terms = self.terms;
        if policy
            .portal
            .published_successor(publication, funding_key())?
            != Some(funding_digest(&scope, &terms))
        {
            return Err("reopened funding differs from the retained award".into());
        }
        self.purchase
            .check(policy.portal, publication, funding_digest(&scope, &terms))?;
        let packet = GenerationHandoff::from_bytes(&fs::read(dir.join("grant"))?, self.grant)?;
        let bytes = fs::read(dir.join(if paid {
            "controller-paid"
        } else {
            "controller-idle"
        }))?;
        let history = ControllerHistory::restore_network(
            policy,
            scope,
            terms,
            &packet,
            &bytes,
            &self.key,
            self.frontier,
        )?;
        assert!(history.seal(&self.key)? == bytes);
        // Call three is a competing donor proposal, never a payment.
        let mut pins = vec![];
        for id in [1, 2, 4].into_iter().take(if paid { 3 } else { 2 }) {
            let call = history.call(policy, id)?;
            pins.push(ExpectedCall::confirmed(
                policy,
                &call,
                terms[usize::from(id == 4)],
                scope,
            )?);
        }
        let grants = ExpectedCall::check_publications(&pins, policy.portal, publication, &terms)?;
        assert_eq!(grants, [self.grant]);
        let replay = start.elapsed();
        let archive = ProofFile::resume(archive, MAX_RESPONSE, &pins)?;
        eprintln!(
            "controller {} restored {} receipts from {} B in {:?}, proof file checked in {:?}",
            std::process::id(),
            pins.len(),
            bytes.len(),
            replay,
            start.elapsed().saturating_sub(replay)
        );
        Ok((
            Evidence {
                purchase: self.purchase,
                scope,
                archive,
                pins,
                publication: publication.to_owned(),
                leases: terms,
                history,
                key: self.key,
            },
            packet,
        ))
    }

    fn continue_elsewhere(
        &mut self,
        dir: &Path,
        publication: &Path,
        archive: &Path,
        operator: &Path,
        opening: escrow::Opening,
    ) -> Result<Traffic> {
        let mut child = Command::new(env::current_exe()?)
            .arg("--continue")
            .args([dir, publication, archive, operator])
            .env_clear()
            .envs(env::var_os(model::PATH).map(|path| (model::PATH, path)))
            .env("DSIG_THREADS", "2")
            .env("RAYON_NUM_THREADS", "2")
            .envs(env::var_os("DREGG_INFERENCE_CENSUS").map(|v| ("DREGG_INFERENCE_CENSUS", v)))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let sent = (|| -> Result<()> {
            let mut tx = child.stdin.take().ok_or("missing private child input")?;
            self.purchase.send(&mut tx)?;
            for field in [
                self.scope,
                self.custody,
                self.key,
                self.grant,
                self.frontier,
                opening.leaf,
                opening.secret,
            ] {
                tx.write_all(&field)?;
            }
            tx.write_all(&opening.salt)?;
            tx.write_all(&ExpectedCall::encode_terms(&self.terms))?;
            Ok(())
        })();
        // Reap even when an early exit broke the input pipe. Prefer the
        // child's failure over an incidental transport error.
        let result = child.wait_with_output()?;
        if !result.status.success() {
            return Err(format!("successor process failed ({})", result.status).into());
        }
        sent?;
        let reply: [u8; 48] = result
            .stdout
            .try_into()
            .map_err(|_| "bad returned controller pin or byte count")?;
        self.frontier.copy_from_slice(&reply[..32]);
        let accepted = u64::from_le_bytes(reply[32..40].try_into()?);
        let sent = u64::from_le_bytes(reply[40..].try_into()?);
        if !(8..=MAX_RESPONSE as u64).contains(&accepted) || sent != accepted * 2 {
            return Err("invalid successor first response or retry size".into());
        }
        Ok(Traffic { accepted, sent })
    }
}

// No inherited controller or execution state. Restore the idle transfer,
// settle the pending race and purchase B's first token in this process.
fn continue_purchase() -> Result<()> {
    let mut args = env::args_os().skip(2).map(PathBuf::from);
    let mut path = || args.next().ok_or("missing restart path");
    let dir = path()?;
    let publication = path()?;
    let archive = path()?;
    let operator = path()?;
    let mut input = std::io::stdin().lock();
    let purchase = PurchasePin::receive(&mut input)?;
    let scope = read(&mut input)?;
    let custody = read(&mut input)?;
    let key = read(&mut input)?;
    let grant = read(&mut input)?;
    let frontier = read(&mut input)?;
    let leaf = read(&mut input)?;
    let secret = read(&mut input)?;
    let salt = read(&mut input)?;
    let terms = ExpectedCall::decode_terms(&read::<240>(&mut input)?)?;
    let restart = Restart {
        purchase,
        scope,
        terms,
        custody,
        key,
        grant,
        frontier,
    };
    let mut controller = Controller::new()?;
    let mut policy = controller.policy(&publication);
    let (mut evidence, packet) = restart.load(&mut policy, &dir, &archive, false)?;
    let last = evidence.history.call(&policy, 2)?;
    let late = evidence.history.call(&policy, 3)?;
    let paid = policy.checkpoint(&last)?;
    let weights = model::load()?;
    let model = replay_model(&weights)?;
    let pending = fs::read(dir.join("competing"))?;
    let mut rival = InferenceMeter::resume(
        &model,
        &config(),
        model::prompt(),
        TEMP,
        scope,
        terms[0],
        &dir.join("competing"),
        &custody,
        paid.0,
        paid.1,
        Some(late.nonce()),
    )?;
    let response = fs::read(dir.join("late"))?;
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
    assert!(fs::read(dir.join("competing"))? == pending);
    drop(rival);
    eprintln!(
        "ordinary fulfill refused competing donor result after transfer, payment stayed at tick {}",
        paid.0
    );

    let mut b = InferenceMeter::resume_handoff(
        &model,
        &config(),
        model::prompt(),
        TEMP,
        scope,
        terms[1],
        &dir.join("buyer-1"),
        &custody,
        0,
        [0; 32],
        None,
        &packet,
    )?;
    assert_eq!((b.released(), b.chain().steps_taken()), (0, 2));
    let mut second = Worker::start(
        &operator.join("operator-1"),
        scope,
        leaf,
        terms[1],
        &secret,
        salt,
        44,
        None,
    )?;
    second.handoff(&packet.to_bytes(), grant)?;
    let (first_b, b1) = buy(&mut second, &mut b, &mut policy, &mut evidence, None)?;
    assert_eq!(first_b.id(), 4);
    assert_eq!(policy.checkpoint(&first_b)?.0, 1);
    evidence.history.check_job(
        b.plan_digest(),
        model::prompt(),
        TEMP,
        &[packet.tokens(), b.tokens()].concat(),
        None,
    )?;
    let sealed = evidence.history.seal(&key)?;
    fs::write(dir.join("controller-paid"), &sealed)?;
    let mut tx = std::io::stdout().lock();
    tx.write_all(&sha256(&[&sealed]))?;
    tx.write_all(&b1.accepted.to_le_bytes())?;
    tx.write_all(&b1.sent.to_le_bytes())?;
    Ok(())
}

fn market() -> Result<()> {
    let budget = match env::var("DREGG_SERVICE_BUDGET") {
        Ok(raw) => buyer_budget(Some(&raw))?,
        Err(env::VarError::NotPresent) => buyer_budget(None)?,
        Err(_) => return Err("invalid service budget encoding".into()),
    };
    let tier = match env::var("DREGG_AUCTION_TIER").as_deref() {
        Ok("Standard128") => SolanaSecurityTier::Standard128,
        Ok("Everyday80") | Err(env::VarError::NotPresent) => SolanaSecurityTier::Everyday80,
        _ => return Err("unknown tier".into()),
    };
    let outputs = bill::Outputs::preflight()?;
    let result_output = result::Output::preflight()?;
    if outputs.archive.is_some() && model::real() {
        return Err("synthetic export requires synthetic weights".into());
    }
    let dir = Scratch::new()?;
    let operators = [Scratch::new()?, Scratch::new()?];
    let retained = Scratch::new()?;
    let proofs = Scratch::new()?;
    let archive = proofs.0.join("responses");
    let started = Instant::now();
    let (host, deliveries) = escrow::auction()?;
    let auction_time = started.elapsed();
    let scope = host.pool_scope();
    let mut evidence;
    let (mut pool, chain, idle, traffic, result_digest) = {
        let weights = model::load()?;
        let model = replay_model(&weights)?;
        let started = Instant::now();
        let award = admission::award(&model, scope)?;
        let bidding_time = started.elapsed();
        let plan = &award.plan;
        if plan.reserved > budget || plan.reserved != CAP || plan.leases.len() != 2 {
            return Err("selected leases exceed the approved split".into());
        }
        // Keep the local runner's receipt lines stable for existing users.
        println!(
            "3 signed offers ({} B) → two proposed leases, cap {}",
            3 * dreggference_sdk::provider_market::SignedOffer::LEN,
            plan.reserved
        );
        let pinned_plan = plan.request.model_plan;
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
        let mut controller = Controller::new()?;
        let started = Instant::now();
        println!("DREGG_PHASE_V1 funding");
        let (pool, order) = grant::purchase(
            &mut controller.lair.bushel,
            plan,
            &terms,
            scope,
            CAP,
            400,
            tier.tag(),
            |_| escrow::fund(host, deliveries, terms, tier, &award),
        )?;
        let funding_time = started.elapsed();
        // Funding has consumed the signed capacity holds. Neither the
        // bidding keys nor the operator processes take part in replay.
        let purchase = PurchasePin {
            order,
            reservations: award.reservation_pin()?,
            tier: tier.tag(),
        };
        drop(award);
        println!(
            "Both fixture operators accepted the channel commitments and confirmed activation"
        );
        assert_eq!(pool.pool().pool_scope(), scope);
        eprintln!("Local auction {auction_time:?}, solicitation and selection {bidding_time:?}, acceptance and funding {funding_time:?}. Reserved {CAP} quote within buyer budget {budget}.");
        let mut policy = controller.policy(&retained.0);
        policy.portal.publish_successor(
            &retained.0,
            funding_key(),
            funding_digest(&scope, &terms),
        )?;
        policy.portal.publish_successor(
            &retained.0,
            purchase_key(),
            purchase.id(funding_digest(&scope, &terms)),
        )?;
        outputs.activate(purchase.id(funding_digest(&scope, &terms)))?;
        evidence = Evidence {
            purchase,
            scope,
            archive: ProofFile::create(&archive, MAX_RESPONSE)?,
            history: ControllerHistory::new_network(&policy, scope, terms)?,
            key: SeedSource::OsEntropy.draw(b"network/controller"),
            pins: vec![],
            publication: retained.0.clone(),
            leases: terms,
        };
        println!("DREGG_PHASE_V1 service");
        let mut first = open(&operators[0].0, &pool, 0, None)?;
        let donor = Donor {
            dir: &dir.0,
            custody: &custody,
            model: &model,
            scope,
            terms: terms[0],
        };
        let (_, a1) = buy(&mut first, &mut a, &mut policy, &mut evidence, Some(&donor))?;
        let (last, a2) = buy(&mut first, &mut a, &mut policy, &mut evidence, None)?;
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
        evidence.history.observe(&policy, &late)?;
        let key = evidence.key;
        let prior = evidence.history.seal(&key)?;
        let prior_pin = sha256(&[&prior]);
        fs::write(dir.0.join("controller-prior"), prior)?;
        let late_bytes = {
            let body = first.respond(late.nonce())?;
            fs::write(dir.0.join("late"), &body)?;
            body.len() as u64
        };
        drop(rival);
        drop(first);
        // The old worker cannot assist the handoff. Only the client
        // authorizes disclosure of its already verified two-token prefix.
        policy
            .portal
            .advance_era(405)
            .map_err(|e| format!("{e:?}"))?;
        println!("DREGG_PHASE_V1 handoff");
        let (b, packet, pin) =
            resume_transfer(a, b, &last, &policy, &model, &dir.0, scope, &custody)?;
        evidence.history.transfer(&policy, &packet)?;
        evidence
            .history
            .check_job(pinned_plan, model::prompt(), TEMP, packet.tokens(), None)?;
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
        let sealed = evidence.history.seal(&key)?;
        let idle_pin = sha256(&[&sealed]);
        // If the host stops after publication but before saving the new
        // decision, only this externally confirmed grant may fill the gap.
        let catch_up = |p: &mut Policy, packet: &GenerationHandoff| -> Result<ControllerHistory> {
            let prior = fs::read(dir.0.join("controller-prior"))?;
            Ok(ControllerHistory::recover_published(
                p, scope, terms, packet, &prior, &key, prior_pin, 405,
            )?)
        };
        {
            let mut isolated = Controller::new()?;
            let recovered = catch_up(&mut isolated.policy(&retained.0), &packet)?;
            assert!(recovered.seal(&key)? == sealed);
            println!("pre-transfer controller recovered the identical published grant");
        }
        let mut restart = Restart {
            purchase: evidence.purchase,
            scope,
            terms,
            custody,
            key,
            grant: pin,
            frontier: idle_pin,
        };
        fs::write(dir.0.join("controller-idle"), sealed)?;
        fs::write(dir.0.join("grant"), bytes)?;
        drop((policy, late, last, packet, b, evidence));
        drop(controller);

        // A different process reopens the buyer and signs off on B1.
        // It returns the new controller pin and both byte counts privately.
        let b1 = restart.continue_elsewhere(
            &dir.0,
            &retained.0,
            &archive,
            &operators[1].0,
            pool.opening(1)?,
        )?;
        let mut controller = Controller::new()?;
        let mut policy = controller.policy(&retained.0);
        // Both authenticated records were usable before B earned a tick.
        // Neither may rewind B, even if its original pin is supplied.
        let stale = GenerationHandoff::from_bytes(&fs::read(dir.0.join("grant"))?, pin)?;
        let idle_bytes = fs::read(dir.0.join("controller-idle"))?;
        assert!(catch_up(&mut policy, &stale).is_err());
        assert!(ControllerHistory::restore_network(
            &mut policy,
            scope,
            terms,
            &stale,
            &idle_bytes,
            &key,
            idle_pin
        )
        .is_err());
        assert_eq!(policy.portal.current_era(), 400);
        assert!(policy.portal.async_powercall(1).is_none() && policy.lair.soons.get(1).is_none());
        let (restored, packet) = restart.load(&mut policy, &dir.0, &archive, true)?;
        evidence = restored;
        let last = evidence.history.call(&policy, 2)?;
        let first_b = evidence.history.call(&policy, 4)?;
        assert_eq!(policy.checkpoint(&last)?, paid);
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
        // A delayed recovery request can arrive after B has earned a tick.
        // Re-open the grant from the durable record, without the old packet.
        drop(packet);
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
                pinned_plan,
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
            pinned_plan,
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
        evidence.history.check_job(
            pinned_plan,
            model::prompt(),
            TEMP,
            &[packet.tokens(), b.tokens()].concat(),
            None,
        )?;
        let mut second = open(&operators[1].0, &pool, 1, Some(1))?;
        second.handoff(&packet.to_bytes(), pin)?;
        let (_, b2) = buy(&mut second, &mut b, &mut policy, &mut evidence, None)?;
        assert_eq!(b.chain().steps_taken(), 4);
        evidence.history.check_job(
            pinned_plan,
            model::prompt(),
            TEMP,
            &[packet.tokens(), b.tokens()].concat(),
            None,
        )?;
        let traffic = [Traffic::pair(a1, a2, late_bytes), Traffic::pair(b1, b2, 0)];
        let result_digest = result::token_digest(&[packet.tokens(), b.tokens()].concat());
        (pool, b.chain().digest(), idle, traffic, result_digest)
    };
    // Fresh worker processes need no model for collection. The client and
    // both workers' forward states have left the system.
    println!("DREGG_PHASE_V1 settlement");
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
    println!("DREGG_PHASE_V1 audit");
    bill::finish(&outputs, &evidence, chain, &balances, tier, |tokens| {
        result_output.finish(
            evidence
                .purchase
                .id(funding_digest(&evidence.scope, &evidence.leases)),
            tokens,
            result_digest,
        )
    })?;
    if let Some(path) = outputs.archive {
        export_synthetic(evidence.archive.path(), &path)?;
    }
    let [a, b] = traffic;
    let pa = a.illustrative_rate()?;
    let pb = b.illustrative_rate()?;
    eprintln!(
        "Unpaid response bytes include {} from A's late proof and {} from B's retry.",
        a.sent - a.accepted,
        b.sent - b.accepted
    );
    eprintln!(
        "Illustrative break-even per paid tick is {pa} and {pb} quote, assuming 1 fixed per lease, 1 per started MiB of all response bodies sent and zero marginal compute."
    );
    println!(
        "DREGG_COST_V2 {} {} {} {} {pa} {pb}",
        a.accepted, b.accepted, a.sent, b.sent
    );
    Ok(())
}

// Deliberate opt-in for offline replication probes. Keep journals, keys,
// payment frames, handoff grants and controller records out of the export.
#[cfg(unix)]
fn export_synthetic(source: &Path, destination: &Path) -> Result<()> {
    const LIMIT: u64 = 17 << 20; // Four synthetic responses at 4 MiB plus framing.
    let mut bytes = Vec::new();
    File::open(source)?
        .take(LIMIT + 1)
        .read_to_end(&mut bytes)?;
    if model::real() || bytes.len() as u64 > LIMIT || !bytes.starts_with(b"DRGAUD01") {
        return Err("invalid synthetic archive".into());
    }
    bill::save_new(destination, &bytes)?;
    let digest = sha256(&[&bytes])
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>();
    println!("DREGG_SYNTHETIC_SHA256 {digest}");
    Ok(())
}
#[cfg(not(unix))]
fn export_synthetic(_source: &Path, _destination: &Path) -> Result<()> {
    Err("private synthetic export needs Unix file permissions".into())
}

fn main() -> Result<()> {
    match env::args().nth(1).as_deref() {
        Some("--describe") => {
            let tier = match env::var("DREGG_AUCTION_TIER").as_deref() {
                Ok("Standard128") => "Standard128",
                Ok("Everyday80") | Err(env::VarError::NotPresent) => "Everyday80",
                _ => return Err("unknown tier".into()),
            };
            let model = if model::real() { "registered" } else { "synthetic" };
            println!(r#"{{"schema":"dregg.service.order.v1","mode":"local_fixture","unit":"quote","tier":"{tier}","model":"{model}","fees":0,"recovered":140,"seller":110,"workers":[{{"lease":1,"unit_price":2,"reserved":10,"max_ticks":5}},{{"lease":2,"unit_price":2,"reserved":10,"max_ticks":5}}],"requested_steps":4}}"#);
            Ok(())
        }
        Some("--operator") => operator::serve(),
        Some("--continue") => continue_purchase(),
        Some("--worker") => Ok(worker::serve()?),
        Some("--audit") => audit(false),
        Some("--audit-idle") => audit(true),
        Some("--synthetic") if !model::real() && env::args_os().len() == 2 => market(),
        Some("--registered-local") if model::real() && env::args_os().len() == 2 => {
            eprintln!("Registered Bonsai 2B, local test balances and provider identities. No live transactions.");
            market()
        }
        Some("--help" | "-h") => {
            println!("service_network --synthetic           Unset DREGG_BONSAI_2B_GGUF
service_network --registered-local    Set DREGG_BONSAI_2B_GGUF to the pinned model
Local auction and ledger in both modes. DREGG_SERVICE_BUDGET accepts 20 through 140 quote.
DREGG_AUCTION_TIER selects Everyday80 (default) or Standard128.
DREGG_ORDER_PIN saves the activated purchase ID before service to a new absolute path.
DREGG_RESULT saves the audited token IDs to a new private file.
DREGG_BILL saves a private JSON bill to a new absolute path after the final audit.
DREGG_SYNTHETIC_ARCHIVE saves only synthetic proof records to a new absolute file.
Use paid-inference --help for the native funded wallet workflow.");
            Ok(())
        }
        _ => Err("Choose --synthetic without DREGG_BONSAI_2B_GGUF or --registered-local with the pinned file.".into()),
    }
}

#[test]
fn budget_covers_only_the_fixed_auction_reservation() {
    assert_eq!(buyer_budget(None).unwrap(), 20);
    for n in [20u64, 21, 140] {
        assert_eq!(buyer_budget(Some(&n.to_string())).unwrap(), n);
    }
    for bad in [
        "",
        "0",
        "19",
        "141",
        "+20",
        "20.0",
        "20 ",
        "18446744073709551616",
    ] {
        assert!(buyer_budget(Some(bad)).is_err(), "{bad:?}");
    }
}

#[cfg(unix)]
#[test]
fn synthetic_archive_export_is_private_and_exclusive() {
    use std::os::unix::{fs::symlink, fs::PermissionsExt};
    let dir = Scratch::new().unwrap();
    let source = dir.0.join("src");
    let target = dir.0.join("out");
    fs::write(&source, b"DRGAUD01").unwrap();
    if model::real() {
        assert!(export_synthetic(&source, &target).is_err());
        assert!(!target.exists());
        return;
    }
    export_synthetic(&source, &target).unwrap();
    assert_eq!(
        fs::metadata(&target).unwrap().permissions().mode() & 0o077,
        0
    );
    fs::write(&source, b"DRGAUD01changed").unwrap();
    assert!(export_synthetic(&source, &target).is_err());
    let alias = dir.0.join("alias");
    symlink(&target, &alias).unwrap();
    assert!(export_synthetic(&source, &alias).is_err());
    assert_eq!(fs::read(target).unwrap(), b"DRGAUD01");
}

#[test]
fn traffic_counts_unpaid_bytes_without_adding_ticks() {
    let pass = Traffic {
        accepted: 1 << 19,
        sent: 1 << 19,
    };
    let retry = Traffic {
        accepted: pass.accepted,
        sent: pass.sent * 2,
    };
    let a = Traffic::pair(pass, pass, 1);
    let b = Traffic::pair(retry, pass, 0);
    assert_eq!(a.accepted, 1 << 20);
    assert_eq!(a.accepted, b.accepted);
    assert_eq!(a.sent, (1 << 20) + 1);
    assert_eq!(b.sent, 3 << 19);
    assert_eq!(Traffic::pair(pass, pass, 0).illustrative_rate().unwrap(), 1);
    assert_eq!(a.illustrative_rate().unwrap(), 2);
    assert_eq!(b.illustrative_rate().unwrap(), 2);
}
