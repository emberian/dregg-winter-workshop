//! Rolling procurement of the NEXT tokens, in indivisible short leases.
//! rustc --edition=2021 --test docs/notes/token-auction.rs -o /tmp/token-auction
//! /tmp/token-auction --nocapture
//!
//! Economic model only. One sequential buyer tenders q passes, each eligible
//! worker offers the entire lot for its ask per pass. One fill, ties-low
//! clearing and frozen slot priority match dark_fba for this special case.
//! The award binds service terms. It does not issue the seller a payout for
//! unperformed work. A winning worker gets a fresh Pool5 PayWord channel.
//!
//! See funded-inference.md, SDK tests/funded_pool5.rs and
//! dreggference-node/src/bonsai_engine/meter/{policy,journal}.rs.
//! The existing regression runs independent prompts. Moving one generation
//! assumes the client can supply an authorized continuation or replay prefix,
//! and verify the same model, sampling policy and prior head under a NEW
//! channel. A checkpoint digest alone cannot reconstruct a worker's KV state.
//! IDs here stand for authenticated records. No model, proof or hash runs here.

const MAX_TICKS: u64 = 16; // POOL5_PAYWORD_DEFAULT_MAX_STEPS
type Worker = u8;
#[derive(Clone, Copy, Debug)]
enum Pricing {
    Posted,
    Rolling,
    // Private valuation of latency / prefix replay in quote equivalents.
    // It is not a second payment. This is a client selection policy beyond
    // ties-low FBA and requires prior knowledge of comparable offers.
    Sticky(u64),
}

#[derive(Clone, Copy, Debug)]
struct Ask {
    worker: Worker,
    price: u64,
    capacity: u64,
    // Advertised service times in the lease clock. The worker still has
    // to deliver a verified pass before any payment is released.
    ready_at: u64,
    passes_per_slot: u64,
}

#[derive(Clone, Copy, Debug, PartialEq)]
struct Head {
    job: u64, // Includes model and sampling policy, independent of worker.
    step: u64,
    token: u32, // Stand-in for the authenticated prefix at this step.
}

// Only the client verifier may issue this after InferencePolicy::fulfill,
// a successful checkpoint and a durably recorded response. Payment retry
// retransmits the SAME frame without advancing the head again.
#[derive(Clone, Copy)]
struct VerifiedPass {
    channel: usize,
    worker: Worker,
    prior: Head,
    token: u32,
}

#[derive(Debug)]
struct Lease {
    worker: Worker,
    price: u64,
    cap: u64,
    expiry: u64,
    ticks: u64,
    closed: bool,
}

struct Session {
    initial: u64,
    free: u64,
    paid: u64,
    head: Head,
    leases: Vec<Lease>, // append-only so an old receipt never names a new lease
    live: Option<usize>,
    switches: usize,
}

impl Session {
    fn new(quote: u64) -> Self {
        Self {
            initial: quote,
            free: quote,
            paid: 0,
            head: Head {
                job: 1,
                step: 0,
                token: 42,
            },
            leases: Vec::new(),
            live: None,
            switches: 0,
        }
    }

    fn conserved(&self) {
        let locked: u64 = self
            .leases
            .iter()
            .filter(|l| !l.closed)
            .map(|l| l.price * l.cap)
            .sum();
        assert_eq!(self.free + self.paid + locked, self.initial);
    }

    fn tender(
        &mut self,
        pricing: Pricing,
        limit: u64,
        wanted: u64,
        now: u64,
        asks: &[Ask],
    ) -> Option<usize> {
        if self.live.is_some() || limit == 0 {
            return None;
        }
        // Affordability precedes price discovery. The buyer can reserve
        // q*limit without borrowing uncollected change from earlier leases.
        let q = wanted.min(MAX_TICKS).min(self.free / limit);
        if q == 0 {
            return None;
        }
        let expiry = now.checked_add(10)?;
        let eligible = asks
            .iter()
            .filter(|a| a.capacity >= q && a.price > 0 && a.price <= limit)
            .filter(|a| {
                a.passes_per_slot > 0
                    && now
                        .max(a.ready_at)
                        .checked_add(q.div_ceil(a.passes_per_slot))
                        .is_some_and(|end| end < expiry)
            });
        let (winner, price) = match pricing {
            // At the posted price keep the incumbent when available.
            Pricing::Posted => {
                let prev = self.leases.last().map(|l| l.worker);
                (eligible.min_by_key(|a| Some(a.worker) != prev)?, limit)
            }
            Pricing::Rolling => {
                let winner = eligible.min_by_key(|a| a.price)?;
                (winner, winner.price)
            }
            Pricing::Sticky(cost) => {
                let winner = eligible.min_by_key(|a| {
                    let switch = self.leases.last().is_some_and(|l| l.worker != a.worker);
                    let penalty = if switch { u128::from(cost) } else { 0 };
                    (u128::from(q * a.price) + penalty, switch)
                })?;
                (winner, winner.price)
            }
        };
        // Model atomic price-improvement return and funding. In the SDK
        // these require an authenticated award and a confirmed spend.
        let reserve = q * limit;
        self.free -= reserve;
        self.free += reserve - q * price;
        let channel = self.leases.len();
        self.switches += usize::from(
            self.leases
                .last()
                .is_some_and(|l| l.worker != winner.worker),
        );
        self.leases.push(Lease {
            worker: winner.worker,
            price,
            cap: q,
            expiry,
            ticks: 0,
            closed: false,
        });
        self.live = Some(channel);
        self.conserved();
        Some(channel)
    }

    fn accept(&mut self, pass: VerifiedPass, now: u64) -> bool {
        if Some(pass.channel) != self.live || pass.prior != self.head {
            return false;
        }
        let l = &mut self.leases[pass.channel];
        if l.worker != pass.worker || now >= l.expiry || l.ticks == l.cap {
            return false;
        }
        l.ticks += 1;
        self.head.step += 1;
        self.head.token = pass.token;
        if l.ticks == l.cap {
            self.live = None;
        }
        true
    }

    // Stop accepting responses. Only close can release the reservation.
    fn interrupt(&mut self, channel: usize) -> bool {
        if self.live != Some(channel) {
            return false;
        }
        self.live = None;
        self.conserved();
        true
    }

    // A worker can submit its last accepted cumulative voucher after the
    // next tender. Model delivery of that exact voucher before expiry.
    // Pool5 itself permits an earlier voucher, and after expiry the payer
    // can race any uncollected voucher. This is not a fair exchange proof.
    fn close(&mut self, channel: usize, worker: Worker, ticks: u64, now: u64) -> bool {
        let Some(l) = self.leases.get_mut(channel) else {
            return false;
        };
        if l.closed || worker != l.worker || ticks != l.ticks || (ticks == 0 && now < l.expiry) {
            return false;
        }
        l.closed = true;
        self.free += (l.cap - ticks) * l.price;
        self.paid += ticks * l.price;
        if self.live == Some(channel) {
            self.live = None;
        }
        self.conserved();
        true
    }
}

fn ask(worker: Worker, price: u64) -> Ask {
    Ask {
        worker,
        price,
        capacity: 16,
        ready_at: 0,
        passes_per_slot: 1,
    }
}
fn next(s: &Session, channel: usize) -> VerifiedPass {
    VerifiedPass {
        channel,
        worker: s.leases[channel].worker,
        prior: s.head,
        token: 101 + s.head.step as u32,
    }
}

#[test]
fn same_demand_and_budget() {
    let simulate = |pricing, lot| {
        let mut s = Session::new(20); // 20 of the buyer's 140 quote, 120 untouched
        for (epoch, asks) in [
            [ask(1, 1), ask(2, 2)],
            [ask(1, 2), ask(2, 1)],
            [ask(1, 1), ask(2, 2)],
            [ask(1, 2), ask(2, 1)],
        ]
        .into_iter()
        .enumerate()
        {
            let now = epoch as u64 * 10;
            let Some(id) = s.tender(pricing, 2, lot, now, &asks) else {
                continue;
            };
            for _ in 0..s.leases[id].cap {
                assert!(s.accept(next(&s, id), now));
            }
            let l = &s.leases[id];
            assert!(s.close(id, l.worker, l.ticks, now + 1));
        }
        println!(
            "{pricing:?} desired={} accepted={} paid={} free={} switches={} leases={}",
            lot * 4,
            s.head.step,
            s.paid,
            s.free,
            s.switches,
            s.leases.len()
        );
        (s.head.step, s.paid, s.free, s.switches)
    };
    let posted = simulate(Pricing::Posted, 2);
    let rolling = simulate(Pricing::Rolling, 2);
    let sticky = simulate(Pricing::Sticky(3), 2);
    assert_eq!(posted, (8, 16, 4, 0));
    assert_eq!(rolling, (8, 8, 12, 3));
    assert_eq!(sticky, (8, 12, 8, 0));
    // Even the fixed price beats naive rolling at a cost of 3 per handoff.
    assert!(rolling.1 + 3 * rolling.3 as u64 > posted.1);
    // A longer run amortizes the same switch. The decision is local, with
    // no claim of optimality for unknown future asks or interrupted work.
    assert_eq!(simulate(Pricing::Sticky(3), 4), (16, 16, 4, 3));
    assert_eq!(simulate(Pricing::Posted, 4), (10, 20, 0, 0));
    assert_eq!(simulate(Pricing::Rolling, 4), (16, 16, 4, 3));
}

#[test]
fn switching_does_not_duplicate_the_prefix_or_the_budget() {
    let mut s = Session::new(20);
    let a = s.tender(Pricing::Rolling, 2, 6, 0, &[ask(1, 2)]).unwrap();
    let first = next(&s, a);
    assert!(s.accept(first, 1));
    assert!(!s.accept(first, 1)); // duplicate response
    assert!(s.tender(Pricing::Rolling, 2, 5, 2, &[ask(2, 1)]).is_none());
    assert!(s.interrupt(a));
    assert!(!s.interrupt(a));
    let b = s.tender(Pricing::Rolling, 2, 5, 2, &[ask(2, 1)]).unwrap();
    assert!(!s.interrupt(a)); // a late disconnect cannot interrupt B
    assert_eq!(s.leases[b].cap, 4); // 12 still locked, 8 free at bid time
    assert_eq!(s.free, 4);
    assert!(!s.accept(next(&s, a), 2));
    let resumed = next(&s, b);
    assert!(!s.accept(
        VerifiedPass {
            prior: first.prior,
            ..resumed
        },
        2
    ));
    assert!(!s.accept(
        VerifiedPass {
            worker: 1,
            ..resumed
        },
        2
    ));
    assert!(s.accept(resumed, 2));
    assert!(!s.close(a, 2, 1, 3));
    assert!(s.close(b, 2, 1, 3));
    assert!(s.close(a, 1, 1, 4));
    assert!(!s.close(a, 1, 1, 4));
    assert_eq!((s.head.step, s.paid, s.free), (2, 3, 17));
}

#[test]
fn no_work_no_pay_and_no_unfunded_offer() {
    let mut s = Session::new(100);
    assert!(s.tender(Pricing::Rolling, 2, 1, 0, &[ask(1, 3)]).is_none());
    let id = s
        .tender(
            Pricing::Rolling,
            2,
            64,
            0,
            &[
                Ask {
                    passes_per_slot: 2,
                    ..ask(5, 1)
                },
                Ask {
                    passes_per_slot: 2,
                    ..ask(4, 1)
                },
            ],
        )
        .unwrap();
    assert_eq!((s.leases[id].worker, s.leases[id].cap), (5, MAX_TICKS));
    assert!(s.interrupt(id));
    assert!(!s.accept(next(&s, id), 1));
    assert_eq!(s.free, 100 - MAX_TICKS);
    assert!(!s.accept(next(&s, id), 10));
    assert!(!s.close(id, 5, 0, 9));
    assert!(s.close(id, 5, 0, 10));
    assert_eq!(s.free, 100);
    assert!(s
        .tender(Pricing::Rolling, 101, 1, 11, &[ask(1, 1)])
        .is_none());
}

#[test]
fn bid_only_wins_when_the_whole_lot_fits_before_expiry() {
    let mut s = Session::new(20);
    let offers = [
        Ask {
            passes_per_slot: 0,
            ..ask(3, 1)
        },
        Ask {
            ready_at: 8,
            ..ask(1, 1)
        },
        ask(2, 2),
    ];
    // Cold worker predicts a final pass at the exclusive expiry, slot 10.
    let a = s.tender(Pricing::Rolling, 2, 2, 0, &offers).unwrap();
    assert_eq!(s.leases[a].worker, 2);
    assert!(s.accept(next(&s, a), 1));
    assert!(s.accept(next(&s, a), 2));
    assert!(s.close(a, 2, 2, 3));
    // At the next tender the same cold offer now fits. If it never
    // delivers, expiry releases the full reservation without a tick.
    let b = s.tender(Pricing::Rolling, 2, 2, 3, &offers).unwrap();
    assert_eq!(s.leases[b].worker, 1);
    assert!(!s.accept(next(&s, b), 13));
    assert!(s.close(b, 1, 0, 13));
    assert_eq!((s.paid, s.free), (4, 16));
}
