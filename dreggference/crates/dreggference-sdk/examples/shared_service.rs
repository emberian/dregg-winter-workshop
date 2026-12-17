//! Local pre-funding broker. Run with --synthetic. The directory, identities,
//! clock and prices are fixtures. Signed asks, signed buyer choices, Pool5
//! commitments and persistent queue reservations use the actual libraries.
//! Each selected buyer delegates receipt collection through a parent Lair.
//! No wallet spends, model passes or payment ticks occur in this example.
//! One controller owns a locked award journal. Its independent head must
//! survive restart. Different controllers or a lost journal cannot enforce
//! global exclusivity. Ambiguous writes stop dispatch, never re-open a job.
use dark_pouw::xof::SeedSource;
use dreggference_node::{
    receipt_pq::ReceiptPqKey,
    worker_discovery::full_pass::{
        fixture::{directory, provider},
        queue::{Observation, Queue},
        AdmissionError, Bidder, FullPassTender,
    },
};
use dreggference_sdk::{
    dreggfi_router::DreggFiClientWallet,
    provider_market::{
        pricing::Budget, BuyerPolicy, Market, MarketError, Offer, Request, Reservation,
        ReservationRequest, SignedOffer, WorkerPin,
    },
};
use dreggference_wire::{
    mldsa44::mldsa44_verify,
    operator_endpoint::{kind, push_entry},
    pool5::pool5_scope,
    pool5_payword::ShieldedPayWordPayer,
    pq_receipt::PqAttestation,
    receipt::sha256,
    service_offer::{ServiceOffer, Settlement},
};
use panzk_zkvm::{
    captp_vat::{MlDsa44VatSigner, WormholeSigner},
    lair::obligations::{portal, Authority, Book},
};
use std::{
    cmp::Reverse,
    collections::{BTreeMap, BTreeSet},
    env, fs,
    io::{Read, Write},
    path::{Path, PathBuf},
};

type Digest = [u8; 32];
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const NOW: u64 = 500;
const HOLD: u64 = 10;
const CLAIM: u64 = 8;
const FUND: u64 = 7;
const BYTES: u64 = 1 << 20;
const TARIFF: u64 = 1;
const FIXED: u64 = 1;
const DOMAIN: &[u8] = b"dreggference/example/one-lease/v1";

// Buyer approval covers an exact pinned roster (via tender), operators'
// signed terms, limits and expense assumptions. The broker knows an
// independent mapping from refund roots to local authorization keys.
struct Intent {
    tender: FullPassTender,
    opaque_job: Digest,
    asks: [SignedOffer; 2],
    ticks: u32,
    cap: u64,
    auth: PqAttestation,
}
impl Intent {
    fn message(&self) -> Digest {
        sha256(&[
            DOMAIN,
            &self.tender.request().to_bytes(),
            &self.asks[0].to_bytes(),
            &self.asks[1].to_bytes(),
            &self.ticks.to_le_bytes(),
            &self.cap.to_le_bytes(),
            &NOW.to_le_bytes(),
            &HOLD.to_le_bytes(),
            &CLAIM.to_le_bytes(),
            &FUND.to_le_bytes(),
            &BYTES.to_le_bytes(),
            &TARIFF.to_le_bytes(),
            &FIXED.to_le_bytes(),
        ])
    }
    fn policy(&self) -> BuyerPolicy {
        BuyerPolicy {
            ticks: self.ticks,
            cap: self.cap,
            max_price: self.cap,
            incumbent: None,
            switch_cost: 0,
        }
    }
    fn authenticated(&self, owners: &BTreeMap<Digest, Digest>) -> bool {
        let request = self.tender.request();
        // Each buyer mints its own request IDs, so one authenticated
        // participant cannot copy a rival's ID and win a replay race.
        request.id == scoped_id(request.buyer, self.opaque_job)
            && owners.get(&request.buyer) == Some(&self.auth.pk_hash(sha256))
            && mldsa44_verify(&self.auth.pk, &self.message(), DOMAIN, &self.auth.signature)
    }
}

/// The standing offer bidder `idx` quotes under: this example's deployment (program `[9; 32]`,
/// cluster `[7; 32]`, pool `[8; 32]`), reached through the directory rather than a published
/// endpoint, as the session endpoint under the reserved `.invalid` domain says.
fn standing(idx: usize) -> ServiceOffer {
    let mut endpoints = Vec::new();
    push_entry(&mut endpoints, kind::SESSION, b"wss://bidder.invalid/shared").expect("one short entry");
    ServiceOffer {
        program_id: [9; 32],
        cluster_genesis: [7; 32],
        operator: [90 + idx as u8; 32],
        model_id: 1,
        model_root: [0x5b; 32],
        model_sha256: [0x5c; 32],
        endpoints,
        settlement: Settlement::SolanaPool5 { pool: [8; 32], asset: [0; 32] },
        payee_owner: [1; 32],
        unit_price: 1,
        max_ticks: 1,
        ticks_per_token: 1,
        worker_ed448_pk: [0x5d; 57],
        issued_unix_s: 1_800_000_000,
        expires_unix_s: 1_800_000_060,
        quote: None,
    }
}

fn scoped_id(root: Digest, opaque_job: Digest) -> Digest {
    sha256(&[b"buyer-job/v1", &root, &opaque_job])
}

fn owner(seed: u8) -> Digest {
    DreggFiClientWallet::from_webauthn_prf([seed; 32], None)
        .unwrap()
        .owner_root()
}

fn invite(
    obs: Observation<'_>,
    signers: [&ReceiptPqKey; 2],
    buyer: &ReceiptPqKey,
    seed: u8,
    ticks: u32,
    cap: u64,
    deadline: u64,
) -> Result<Intent> {
    // Keep the job opening (prefix digest, nonce) out of the broker.
    let opaque_job = Request::job_id(
        sha256(&[b"fixture-prefix", &[seed]]),
        SeedSource::OsEntropy.draw(b"shared/nonce"),
    );
    let root = owner(seed);
    let req = Request {
        id: scoped_id(root, opaque_job),
        buyer: root,
        deadline,
        scope: pool5_scope(&[9; 32], &[7; 32], &[8; 32]),
        asset: [0; 32],
        model_plan: sha256(&[b"public-model-plan-fixture"]),
        policy: sha256(&[b"one-complete-lease/either-provider/v1"]),
    };
    let invitation = obs
        .directory
        .discover_full_pass(req, [8; 32], obs.bidders, NOW)?;
    if invitation.bidders.len() != 2 {
        return Err("missing approved provider".into());
    }
    let tender = invitation.tender;
    let quote = |idx: usize, unit_price, ready_at, slots_per_tick| {
        let key = signers[idx];
        Offer {
            request: tender.request(),
            payee: obs.bidders[idx].payee,
            unit_price,
            capacity: 5,
            ready_at,
            slots_per_tick,
        }
        .sign(standing(idx), *key.pk(), |m, c| key.sign_message(m, c))
    };
    let asks = [quote(0, 2, 510, 5)?, quote(1, 3, 516, 7)?];
    let mut intent = Intent {
        tender,
        opaque_job,
        asks,
        ticks,
        cap,
        auth: PqAttestation::UNSIGNED,
    };
    intent.auth = PqAttestation {
        pk: *buyer.pk(),
        signature: buyer
            .sign_message(&intent.message(), DOMAIN)
            .ok_or("intent signing failed")?,
    };
    Ok(intent)
}

// Exactly two one-slot queues. The secondary is a separately priced solo
// route. Rank all feasible assignments by complete buyers served, earliest
// deadlines served, total cost and a stable request tie-break. No partial
// job can displace a complete one, even if the SDK market can fill a prefix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Choice {
    request: Digest,
    deadline: u64,
    finish: u64,
    reserved: u64,
    total: u64,
}
type Assignment = [Option<Choice>; 2];
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
enum Status {
    Unauthenticated,
    Duplicate,
    Busy,
    Contending,
    Selected,
    ClaimMargin,
    ExternalCost,
    Rejected(MarketError),
}

fn schedule(
    jobs: &[Intent],
    owners: &BTreeMap<Digest, Digest>,
    obs: Observation<'_>,
    free: [bool; 2],
) -> Result<(Assignment, Vec<[Status; 2]>)> {
    if jobs.len() > 32 || obs.slot != NOW || obs.bidders.len() != 2 {
        return Err("invalid auction size or slot".into());
    }
    let mut seen = BTreeSet::new();
    let mut report = vec![[Status::Busy; 2]; jobs.len()];
    let mut choices = [vec![None], vec![None]];
    for (job, status) in jobs.iter().zip(&mut report) {
        let req = job.tender.request();
        if !job.authenticated(owners) {
            status.fill(Status::Unauthenticated);
            continue;
        }
        if !seen.insert(req.id) {
            status.fill(Status::Duplicate);
            continue;
        }
        let budget = Budget {
            model_plan: req.model_plan,
            policy: req.policy,
            total_cap: job.cap,
            funding_slots: FUND,
            setup_slots: 0,
            claim_slots: CLAIM,
            fixed_quote_per_lease: FIXED,
            response_bytes_per_tick: BYTES,
            quote_per_mib: TARIFF,
            bytes_per_slot: None,
        };
        for (i, ask) in job.asks.iter().enumerate() {
            if !free[i] {
                continue;
            }
            let pin = WorkerPin {
                key_hash: obs.bidders[i].state.identity.mldsa44_pk_hash,
                payee: obs.bidders[i].payee,
            };
            // estimate_wire verifies each pinned signature and ignores
            // invalid offers. The operator rechecks the winning route.
            let frame = ask.to_bytes();
            let preview =
                |costs: &Budget| costs.estimate_wire(&req, &job.policy(), &[pin], &[&frame], NOW);
            let estimate = match preview(&budget) {
                Ok(e) => e,
                Err(e) => {
                    // Only attribute a denial to a margin or expense if
                    // removing it alone makes the complete lot feasible.
                    status[i] = match e {
                        MarketError::NoCompleteLot { .. }
                            if preview(&Budget {
                                claim_slots: 0,
                                ..budget
                            })
                            .is_ok() =>
                        {
                            Status::ClaimMargin
                        }
                        MarketError::NoCompleteLot { .. }
                            if preview(&Budget {
                                fixed_quote_per_lease: 0,
                                quote_per_mib: 0,
                                ..budget
                            })
                            .is_ok() =>
                        {
                            Status::ExternalCost
                        }
                        _ => Status::Rejected(e),
                    };
                    continue;
                }
            };
            status[i] = Status::Contending;
            choices[i].push(Some(Choice {
                request: req.id,
                deadline: req.deadline,
                finish: estimate.finish_by,
                total: estimate.total_quote,
                reserved: estimate.plan.reserved,
            }));
        }
    }
    let rank = |a: &Assignment| {
        let mut deadlines = a.map(|c| c.map_or(u64::MAX, |v| v.deadline));
        deadlines.sort();
        let total: u128 = a.iter().flatten().map(|c| u128::from(c.total)).sum();
        (
            Reverse(a.iter().flatten().count()),
            deadlines,
            total,
            a.map(|c| c.map_or([255; 32], |v| v.request)),
        )
    };
    let selected = choices[0]
        .iter()
        .flat_map(|&a| choices[1].iter().map(move |&b| [a, b]))
        .filter(|v| !matches!(v,[Some(a),Some(b)] if a.request==b.request))
        .min_by_key(rank)
        .expect("empty schedule always feasible");
    for (job, status) in jobs.iter().zip(&mut report) {
        for (i, outcome) in selected.iter().enumerate() {
            if status[i] == Status::Contending
                && outcome.is_some_and(|c| c.request == job.tender.request().id)
            {
                status[i] = Status::Selected;
            }
        }
    }
    Ok((selected, report))
}

// The controller retains the head independently, like a queue pin.
// A torn append or stale head is a hard stop. Persist before contacting
// any operator; losing a reply only permits retrying the identical hold.
fn restore(path: &Path, head: Digest) -> Result<(fs::File, Market)> {
    let mut log = fs::OpenOptions::new().read(true).append(true).open(path)?;
    log.try_lock()?;
    let mut bytes = Vec::new();
    log.read_to_end(&mut bytes)?;
    let mut actual = [0; 32];
    let mut ids = Vec::new();
    for entry in bytes.chunks(32) {
        let id: Digest = entry.try_into()?;
        actual = sha256(&[b"award-log/v1", &actual, &id]);
        ids.push(id);
    }
    if actual != head {
        return Err("unexpected controller journal".into());
    }
    Ok((log, Market::from_awarded_ids(ids)))
}

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run() -> Result<()> {
    let (ad0, chain0, key0) = provider(41, "http://primary.test:8000", NOW);
    let (ad1, chain1, key1) = provider(42, "http://solo.test:8000", NOW);
    let mut dir = directory();
    dir.ingest_verified(&ad0, &chain0, NOW)
        .map_err(|e| format!("{e:?}"))?;
    dir.ingest_verified(&ad1, &chain1, NOW)
        .map_err(|e| format!("{e:?}"))?;
    let bidders = [
        Bidder {
            operator: [41; 32],
            endpoint: ad0.endpoint_url(),
            payee: owner(71),
            state: &chain0,
        },
        Bidder {
            operator: [42; 32],
            endpoint: ad1.endpoint_url(),
            payee: owner(72),
            state: &chain1,
        },
    ];
    let obs = Observation {
        directory: &dir,
        bidders: &bidders,
        slot: NOW,
    };
    let signers = [&key0, &key1];
    let mut owners = BTreeMap::new();
    let mut authorizers = BTreeMap::new();
    let mut jobs = Vec::new();
    // A is flexible, B needs the faster operator, C can use the solo route.
    // D fits the raw bid but misses collection slack. E cannot afford delivery.
    for (id, ticks, cap, deadline) in [
        (11, 4, 17, 680),
        (12, 3, 10, 535),
        (13, 2, 9, 555),
        (14, 2, 9, 523),
        (15, 2, 6, 580),
    ] {
        let buyer = ReceiptPqKey::from_xi(&[id; 32]);
        owners.insert(owner(id), buyer.pk_hash());
        let signer = MlDsa44VatSigner::from_seed([id; 32]);
        assert_eq!(signer.public_key(), *buyer.pk());
        authorizers.insert(owner(id), signer);
        jobs.push(invite(obs, signers, &buyer, id, ticks, cap, deadline)?);
    }
    let ids: Vec<_> = jobs.iter().map(|j| j.tender.request().id).collect();
    // Even a correctly authenticated bad budget is isolated to its owner.
    let malformed = ReceiptPqKey::from_xi(&[16; 32]);
    owners.insert(owner(16), malformed.pk_hash());
    jobs.push(invite(obs, signers, &malformed, 16, 2, 0, 600)?);
    let (unblocked, report) = schedule(&jobs, &owners, obs, [true, true])?;
    assert_eq!(report[5], [Status::Rejected(MarketError::BadRequest); 2]);
    assert_eq!(unblocked.map(|c| c.unwrap().request), [ids[1], ids[2]]);
    jobs.pop();
    jobs[0].cap += 1;
    assert_eq!(
        schedule(&jobs[..1], &owners, obs, [true, true])?.1,
        vec![[Status::Unauthenticated; 2]]
    );
    jobs[0].cap -= 1;
    let old = jobs[1].auth.signature[0];
    jobs[1].auth.signature[0] ^= 1;
    let (remaining, bad) = schedule(&jobs, &owners, obs, [true, true])?;
    assert_eq!(bad[1], [Status::Unauthenticated; 2]);
    assert_eq!(remaining.map(|x| x.unwrap().request), [ids[0], ids[2]]);
    jobs[1].auth.signature[0] = old;
    let (excluded, why) = schedule(&jobs[3..], &owners, obs, [true, true])?;
    assert_eq!(excluded, [None, None]);
    assert_eq!(why[0][0], Status::ClaimMargin);
    assert_eq!(why[1][0], Status::ExternalCost);
    let path = env::temp_dir().join(format!(
        "shared-{:x}",
        u128::from_le_bytes(SeedSource::OsEntropy.draw(b"shared/queue")[..16].try_into()?)
    ));
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder.create(&path)?;
    let dir = Scratch(path);
    let paths = [dir.0.join("primary"), dir.0.join("solo")];
    let mut queues = [
        Queue::create(&paths[0], &key0, 1, HOLD)?,
        Queue::create(&paths[1], &key1, 1, HOLD)?,
    ];
    let free = [
        queues[0].observe(NOW)?.available > 0,
        queues[1].observe(NOW)?.available > 0,
    ];
    let (selected, _) = schedule(&jobs, &owners, obs, free)?;
    assert_eq!(selected.map(|c| c.unwrap().request), [ids[1], ids[2]]);
    jobs.reverse();
    assert_eq!(schedule(&jobs, &owners, obs, free)?.0, selected);

    println!("Five signed buyer intents, two one-slot providers. Funding 7 slots, collection margin 8 slots, fixed 1 + 1 per MiB at 1 MiB per tick.");
    let journal = dir.0.join("awards");
    fs::File::create_new(&journal)?.sync_all()?;
    #[cfg(unix)]
    fs::File::open(&dir.0)?.sync_all()?;
    let mut head = [0; 32];
    let mut queues = queues.map(Some);
    for i in 0..2 {
        let mut queue = queues[i].take().unwrap();
        let (mut log, mut awarded) = restore(&journal, head)?;
        assert!(restore(&journal, head).is_err());
        let c = if i == 0 {
            selected[0].unwrap()
        } else {
            // Primary is still holding B. Recheck the outstanding buyers
            // against observed capacity before dispatching C to solo.
            let free = [
                queues[0].as_mut().unwrap().observe(NOW)?.available > 0,
                queue.observe(NOW)?.available > 0,
            ];
            assert_eq!(free, [false, true]);
            let consumed: BTreeSet<_> = awarded.awarded_ids().collect();
            assert_eq!(consumed, BTreeSet::from([ids[1]]));
            jobs.retain(|j| !consumed.contains(&j.tender.request().id));
            let (backup_only, _) = schedule(&jobs, &owners, obs, free)?;
            assert_eq!(backup_only, [None, selected[1]]);
            backup_only[1].unwrap()
        };
        let job = jobs
            .iter()
            .find(|j| j.tender.request().id == c.request)
            .unwrap();
        let ask = &job.asks[i];
        let award = job.tender.award_wire(
            obs.directory,
            obs.bidders,
            NOW,
            &mut awarded,
            &job.policy(),
            &[&ask.to_bytes()],
        )?;
        assert_eq!(award.plan.reserved, c.reserved);
        assert_eq!(award.plan.leases[0].ticks, job.ticks);
        assert_eq!(award.plan.leases[0].finish_by, c.finish);
        let r = job.tender.request();
        // The buyer creates the leaf privately. Only this commitment and
        // public terms go to the operator. No tick preimage leaves custody.
        let entropy = || SeedSource::OsEntropy.draw(b"shared/private");
        let payer = ShieldedPayWordPayer::new(
            entropy(),
            r.scope,
            u64::from(job.ticks),
            ask.offer.unit_price,
            r.deadline,
            ask.offer.payee,
            r.buyer,
        )
        .map_err(|e| format!("{e:?}"))?;
        let terms = *payer.terms();
        let leaf = terms
            .channel_note(r.asset, c.reserved, &entropy(), entropy()[..24].try_into()?)
            .commitment();
        let hold = Reservation {
            operator: obs.bidders[i].operator,
            offer: ask,
            terms,
            leaf,
            activate_before: NOW + HOLD,
        };
        let wire = ReservationRequest::new(&award.plan, 0, hold)?.to_bytes()?;
        let req = ReservationRequest::from_bytes(&wire)?;
        assert_eq!(req.plan, award.plan);
        let task =
            job.tender
                .reservation_task(&award, &job.policy(), std::slice::from_ref(&req))?;
        // The award log excludes a second selection for this tender.
        // The buyer's Lair separately tracks the precise holds still owed.
        let owner_key = authorizers.remove(&r.buyer).ok_or("missing buyer")?;
        let delegate = MlDsa44VatSigner::from_seed([81 + i as u8; 32]);
        let executor = MlDsa44VatSigner::from_seed([91 + i as u8; 32]);
        let authority = Authority {
            lair_id: 1 + i as u64,
            owner: owner_key.public_key(),
            executor: executor.public_key(),
        };
        log.write_all(&c.request)?;
        log.sync_all()?;
        let previous = head;
        head = sha256(&[b"award-log/v1", &previous, &c.request]);
        drop((log, awarded));
        let mut parent = Book::new(authority.clone());
        assert!(task.admit(
            obs,
            &mut parent,
            &dir.0,
            &owner_key,
            delegate.public_key(),
            &executor
        )?);
        let checkpoint = (parent.encode(), parent.tip());
        drop((parent, owner_key));
        let proposal = task.proposal(0).ok_or("missing selected hold")?;
        let ack = queue.reserve(&proposal, obs)?;
        // Losing a reply is not permission to switch routes. Reopen and
        // retry the same reservation, keeping the buyer's local pins.
        assert!(restore(&journal, previous).is_err());
        let (_log, mut restored) = restore(&journal, head)?;
        assert!(matches!(
            job.tender.award_wire(
                obs.directory,
                obs.bidders,
                NOW,
                &mut restored,
                &job.policy(),
                &[&job.asks[1 - i].to_bytes()],
            ),
            Err(AdmissionError::Market(MarketError::AlreadyAwarded))
        ));
        let pin = queue.snapshot_pin()?;
        drop(queue);
        let mut queue = Queue::resume_pinned(&paths[i], signers[i], 1, HOLD, pin)?;
        let retry = queue.reserve(&proposal, obs)?;
        award.plan.verify_reservations(&[hold], &[retry], NOW)?;
        assert_eq!(proposal.verify(obs, &retry)?, proposal.verify(obs, &ack)?);
        let mut parent = Book::restore(authority.clone(), &checkpoint.0, checkpoint.1)?;
        assert!(task.finish(obs, &[retry], &mut parent, &dir.0, &delegate, &executor)?);
        drop((parent, delegate));
        let mut cold = Book::restore(authority, &checkpoint.0, checkpoint.1)?;
        assert_eq!(cold.catch_up(&portal()?, &dir.0, &executor)?, 1);
        task.check_current(obs, &[retry], &cold, &dir.0)?;
        assert!(task
            .check_current(
                Observation {
                    slot: NOW + HOLD,
                    ..obs
                },
                &[retry],
                &cold,
                &dir.0
            )
            .is_err());
        assert_eq!(queue.observe(NOW)?.held, 1);
        assert_eq!(queue.observe(NOW)?.available, 0);
        queues[i] = Some(queue);
        assert!(proposal
            .verify(
                Observation {
                    slot: NOW + HOLD,
                    ..obs
                },
                &retry
            )
            .is_err());
        println!(
            "{} buyer {}: {} ticks, hold {}, total {}, finish {} < deadline {}, proposal {} B",
            ["shared", "solo"][i],
            if i == 0 { "B" } else { "C" },
            job.ticks,
            c.reserved,
            c.total,
            c.finish,
            c.deadline,
            wire.len()
        );
    }
    for mut queue in queues.into_iter().flatten() {
        assert_eq!(queue.observe(NOW + HOLD)?.available, 1);
    }
    assert_eq!(restore(&journal, head)?.1.awarded_ids().count(), 2);
    assert_eq!(
        selected.iter().flatten().map(|c| c.reserved).sum::<u64>(),
        12
    );
    assert_eq!(selected.iter().flatten().map(|c| c.total).sum::<u64>(), 19);
    println!("Recovered both Lair decisions after buyer departure. Held 12 quote, forecast 19 including external expenses. D misses collection margin, E exceeds all-in cap, A waits. Both unused holds expired. Paid 0.");
    Ok(())
}

fn main() -> Result<()> {
    if env::args().skip(1).collect::<Vec<_>>() != ["--synthetic"] {
        return Err("use --synthetic for local admission only".into());
    }
    run()
}
