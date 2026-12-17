use super::*;
use crate::worker_discovery::full_pass::{fixture, queue::Queue, Bidder};
use dreggference_sdk::provider_market::{Market, Offer, Request, Reservation, SignedOffer};
use dreggference_wire::{
    mldsa44::MLDSA44_SIG_LEN, pool5::pool5_scope, pool5_payword::Pool5PayWordChannelTerms,
};
use panzk_zkvm::{
    captp_vat::{CapTpError, MlDsa44VatSigner as Signer},
    lair::obligations::Authority,
};

// The delegate has published the signed decision, but the parent has not
// received the executor's signature. Only the original decision may resume.
struct Interrupt<'a>(&'a Signer);
impl WormholeSigner for Interrupt<'_> {
    fn public_key(&self) -> [u8; MLDSA44_PK_LEN] {
        self.0.public_key()
    }
    fn sign(&self, _: &[u8], _: &[u8]) -> Result<[u8; MLDSA44_SIG_LEN], CapTpError> {
        Err(CapTpError::SigningFailed)
    }
}

#[test]
fn two_native_holds_survive_owner_exit_and_interrupted_publication() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let mut directory = fixture::directory();
    let providers = [
        fixture::provider(1, "https://one.test", 500),
        fixture::provider(2, "https://two.test", 500),
        fixture::provider(3, "https://three.test", 500),
    ];
    for (ad, state, _) in &providers {
        directory.ingest_verified(ad, state, 500).unwrap();
    }
    let bidders = [0, 1, 2].map(|i| Bidder {
        operator: providers[i].1.identity.operator,
        endpoint: providers[i].0.endpoint_url(),
        payee: [43 + i as u8; 32],
        state: &providers[i].1,
    });
    let obs = |slot| Observation {
        directory: &directory,
        bidders: &bidders,
        slot,
    };
    let request = Request {
        id: Request::job_id([6; 32], [5; 32]),
        buyer: [88; 32],
        model_plan: [33; 32],
        policy: [44; 32],
        scope: pool5_scope(&[9; 32], &[7; 32], &[8; 32]),
        asset: [9; 32],
        deadline: 570,
    };
    let tender = directory
        .full_pass_tender(request, [8; 32], &bidders, 500)
        .unwrap();
    let bids = [0, 1, 2].map(|i| {
        let key = &providers[i].2;
        Offer {
            request: tender.request(),
            payee: bidders[i].payee,
            unit_price: [2, 1, 3][i],
            capacity: 2,
            ready_at: 510,
            slots_per_tick: 2,
        }
        .sign(crate::service_offer::fixture_standing(), *key.pk(), |msg, ctx| key.sign_message(msg, ctx))
        .unwrap()
        .to_bytes()
    });
    let policy = BuyerPolicy {
        ticks: 4,
        cap: 8,
        max_price: 3,
        incumbent: None,
        switch_cost: 0,
    };
    let mut market = Market::default();
    let frames = [&bids[2][..], &bids[0], &bids[1]];
    let award = tender
        .award_wire(&directory, &bidders, 501, &mut market, &policy, &frames)
        .unwrap();
    assert_eq!(award.plan.reserved, 6);
    assert_eq!(award.routes.len(), 2);
    assert!(!award
        .routes
        .iter()
        .any(|r| r.operator == bidders[2].operator));
    assert!(tender
        .award_wire(&directory, &bidders, 501, &mut market, &policy, &frames)
        .is_err());

    let requests = [0, 1].map(|i| {
        let l = award.plan.leases[i];
        let operator = award.routes[i].operator;
        let offer = SignedOffer::from_bytes(&bids[operator[0] as usize - 1]).unwrap();
        let terms = Pool5PayWordChannelTerms::open_from_seed(
            &[80 + i as u8; 32],
            l.ticks.into(),
            l.unit_price,
            request.deadline,
            l.payee,
            request.buyer,
        )
        .unwrap();
        let leaf = terms
            .channel_note(request.asset, l.reserved, &[i as u8; 32], [1; 24])
            .commitment();
        ReservationRequest::new(
            &award.plan,
            i,
            Reservation {
                operator,
                offer: &offer,
                terms,
                leaf,
                activate_before: 510,
            },
        )
        .unwrap()
    });
    assert!(tender
        .reservation_task(&award, &BuyerPolicy { cap: 5, ..policy }, &requests)
        .is_err());
    assert!(tender
        .reservation_task(&award, &policy, &requests[..1])
        .is_err());
    let task = tender.reservation_task(&award, &policy, &requests).unwrap();
    let [owner, delegate, executor] = [11, 12, 13].map(|i| Signer::from_seed([i; 32]));
    let auth = Authority {
        lair_id: 41,
        owner: owner.public_key(),
        executor: executor.public_key(),
    };
    let mut parent = Book::new(auth.clone());
    assert!(task
        .admit(
            obs(501),
            &mut parent,
            dir,
            &owner,
            delegate.public_key(),
            &executor
        )
        .unwrap());
    let pin = parent.tip();
    let snapshot = parent.encode();
    let wires = requests.each_ref().map(|r| r.to_bytes().unwrap());
    // Independent control: an authorized delegate can sign a metadata
    // assertion without having collected either operator's acceptance.
    let mut unsupported = Book::new(Authority {
        lair_id: 42,
        ..auth.clone()
    });
    task.admit(
        obs(501),
        &mut unsupported,
        dir,
        &owner,
        delegate.public_key(),
        &executor,
    )
    .unwrap();
    unsupported
        .finish(
            &portal().unwrap(),
            dir,
            task.id(),
            [7; 32],
            &delegate,
            &executor,
        )
        .unwrap();
    drop(owner);
    drop(parent);
    drop(market);

    let restored = wires
        .each_ref()
        .map(|wire| ReservationRequest::from_bytes(wire).unwrap());
    let task = tender.reservation_task(&award, &policy, &restored).unwrap();
    let mut book = Book::restore(auth.clone(), &snapshot, pin).unwrap();
    assert_eq!(book.entries()[&task.id()].delegate, delegate.public_key());
    let receipts = [0, 1].map(|index| {
        let key = &providers[award.routes[index].operator[0] as usize - 1].2;
        let path = dir.join(format!("hold-{index}"));
        let proposal = task.proposal(index).unwrap();
        let mut queue = Queue::create(&path, key, 1, 25).unwrap();
        let stale = queue.snapshot_pin().unwrap();
        // The observer keeps the first reply for comparison. The retrier
        // gets only the queue path and independently retained head.
        let first = queue.reserve(&proposal, obs(502)).unwrap();
        let head = queue.snapshot_pin().unwrap();
        drop(queue); // Lose the reply and resume from the authoritative queue.
        assert!(Queue::resume_pinned(&path, key, 1, 25, stale).is_err());
        let mut queue = Queue::resume_pinned(&path, key, 1, 25, head).unwrap();
        let receipt = queue.reserve(&proposal, obs(503)).unwrap();
        assert_eq!(queue.observe(503).unwrap().held, 1);
        assert_eq!(
            proposal.verify(obs(504), &first).unwrap(),
            proposal.verify(obs(504), &receipt).unwrap()
        );
        receipt
    });
    let mut reversed = receipts;
    reversed.reverse();
    assert!(task
        .check_current(obs(504), &receipts, &unsupported, dir)
        .is_err());
    assert!(task.check_current(obs(504), &receipts, &book, dir).is_err());
    let mut changed = bidders;
    changed[0].payee = [99; 32];
    let wrong = Observation {
        bidders: &changed,
        ..obs(504)
    };
    assert!(task
        .finish(wrong, &receipts, &mut book, dir, &delegate, &executor)
        .is_err());
    for invalid in [&receipts[..1], &reversed[..]] {
        assert!(task
            .finish(obs(504), invalid, &mut book, dir, &delegate, &executor)
            .is_err());
    }
    assert!(task
        .finish(obs(510), &receipts, &mut book, dir, &delegate, &executor)
        .is_err());
    let sibling = tender
        .reservation_task(&award, &BuyerPolicy { cap: 9, ..policy }, &restored)
        .unwrap();
    assert_ne!(sibling.id(), task.id());
    assert!(sibling
        .finish(obs(504), &receipts, &mut book, dir, &delegate, &executor)
        .is_err());
    assert_eq!(book.tip(), pin);

    let terminal = task.receipt(obs(504), &receipts).unwrap();
    assert!(task
        .finish(
            obs(504),
            &receipts,
            &mut book,
            dir,
            &delegate,
            &Interrupt(&executor)
        )
        .is_err());
    let p = portal().unwrap();
    assert!(book.check_current(&p, dir).is_err());
    let mut cold = Book::restore(auth.clone(), &snapshot, pin).unwrap();
    assert_eq!(cold.catch_up(&p, dir, &executor).unwrap(), 1);
    assert_eq!(cold.entries()[&task.id()].terminal, Some(terminal));
    assert!(!task
        .finish(obs(505), &receipts, &mut cold, dir, &delegate, &executor)
        .unwrap());
    assert_eq!(cold.tip().0, 2);
    assert!(task.receipt(obs(510), &receipts).is_err());
    let before = cold.encode();
    drop(delegate);
    let mut reader = Book::new(auth);
    assert_eq!(reader.catch_up(&p, dir, &Interrupt(&executor)).unwrap(), 2);
    assert_eq!(reader.encode(), before);
    task.check_current(obs(505), &receipts, &reader, dir)
        .unwrap();
    assert!(task
        .check_current(obs(505), &reversed, &reader, dir)
        .is_err());
    assert!(task
        .check_current(obs(510), &receipts, &reader, dir)
        .is_err());
}
