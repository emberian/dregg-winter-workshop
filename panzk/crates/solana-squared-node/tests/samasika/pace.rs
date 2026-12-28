// SPDX-License-Identifier: AGPL-3.0-or-later
//! L1 and provers at the speed of a validator, where three provers serve five producers and L1 settles by proofs.
//! A proof is made once here and given to each that has it made, after its time.

use solana_squared_node::wire::ProverJob;

use super::*;

/// What a proof takes here, by its kind, and a settlement, in milliseconds.
fn proof_ms(job: &ProverJob) -> u64 {
    match job {
        ProverJob::OffchainStepBatch { .. } => 2_500,
        ProverJob::Fold { .. } | ProverJob::Root { .. } => 11_000,
        _ => 4_000,
    }
}
pub(super) const SETTLES_MS: u64 = 8_000;

/// What is left of it when L1 has checked the proof before: one transaction.
const LAST_MS: u64 = 800;

/// The first and the last batch of a settlement, or of its check.
fn of(a: &L1Action) -> Option<(u64, u64)> {
    match a {
        L1Action::SettleTrustlessProof { header, between, .. } => Some((header.seq - between.len() as u64, header.seq)),
        _ => None,
    }
}

/// Whether that is a settlement or its check.
fn settles(a: &L1Action) -> bool {
    matches!(a, L1Action::SettleTrustlessProof { .. } | L1Action::PrepareTrustlessProof { .. })
}

/// What one producer has L1 do, one thing after another (`l1_actions` of the node).
#[derive(Default)]
struct Hands {
    /// What it is at, and until when.
    at: Option<(L1Action, u64)>,
    waiting: std::collections::VecDeque<L1Action>,
    /// The batch whose proof L1 has checked for it, by its header. It is on L1, and outlives the producer's process.
    checked: Option<[u8; 32]>,
}

/// L1 and the provers at their own speed.
#[derive(Default)]
pub(super) struct Pace {
    outputs: BTreeMap<u64, ProverOutput>,
    /// How many proofs provers were at.
    pub proofs: usize,
    hands: BTreeMap<PeerId, Hands>,
    /// Each time that L1 began to check a proof: for whom, of which batches, when, and whether that was before their turn.
    pub begun: Vec<(PeerId, u64, u64, u64, bool)>,
    /// Settlements for which the check was done when their turn came.
    pub found: usize,
    /// Until when L1 takes nothing.
    pub away_until: u64,
    /// Nothing that is to be checked early gets to L1: so it is where nobody asks for it.
    pub never_early: bool,
    /// How much longer than [`SETTLES_MS`] L1 takes for a check.
    pub slower_ms: u64,
    /// Use the one-tick proof room, where an early check cannot cut a direct run short.
    pub one_tick: bool,
    /// Producers that say that they settle, and whose settlements come to nothing.
    pub never: BTreeSet<PeerId>,
    /// Producers that know nothing of the word: none reaches them, and they give none.
    pub old: BTreeSet<PeerId>,
}

impl Pace {
    /// A successful early check still occupying this producer's L1 worker.
    pub(super) fn checking_early(&self, p: PeerId, now: u64) -> bool {
        matches!(self.hands.get(&p).and_then(|h| h.at.as_ref()),
            Some((L1Action::PrepareTrustlessProof { .. }, until)) if now < *until)
    }

    /// Whether `p` looks at L1 now: each does once a second, and not all at once.
    pub fn looks(&self, p: PeerId, now: u64) -> bool {
        now % 1_000 == if let PeerId::Producer(i) = p { 200 * u64::from(i) } else { 0 }
    }

    pub fn proves(&mut self, job: &ProverJob, make: impl FnOnce() -> ProverOutput) -> (u64, ProverOutput) {
        self.proofs += 1;
        (proof_ms(job), self.outputs.entry(job.id()).or_insert_with(make).clone())
    }

    /// `p` is gone, and with it what it was at. What L1 has checked for it stays there.
    fn drops(&mut self, p: PeerId) {
        let h = self.hands.entry(p).or_default();
        (h.at, h.waiting) = (None, Default::default());
    }
}

impl Sim {
    /// `p` has something for L1, which comes after all that it had before. The same settlement is not asked for twice.
    pub(super) fn queues(&mut self, p: PeerId, a: L1Action) {
        let x = self.pace.as_mut().unwrap();
        // What gets to no L1 is lost, and is sent again.
        if self.now < x.away_until && settles(&a) {
            return;
        }
        let h = x.hands.entry(p).or_default();
        if of(&a).is_none() || h.at.iter().map(|x| &x.0).chain(&h.waiting).all(|w| of(w) != of(&a)) {
            h.waiting.push_back(a);
        }
        self.goes_on(p);
    }

    /// `p` begins the next that it has for L1, if it is at nothing. An early check is done there at once, for it says what the vault is then, and `p` is busy for as long as it takes.
    fn goes_on(&mut self, p: PeerId) {
        loop {
            let (now, prove) = (self.now, self.prove);
            let x = self.pace.as_mut().unwrap();
            let h = x.hands.entry(p).or_default();
            if h.at.is_some() {
                return;
            }
            let Some(a) = h.waiting.pop_front() else { return };
            let ms = match &a {
                L1Action::PrepareTrustlessProof { .. } if x.never_early || x.never.contains(&p) => 0,
                L1Action::PrepareTrustlessProof { header, prefix, between, .. } => {
                    assert!(prove);
                    let PeerId::Producer(i) = p else { panic!("{p:?} settles nothing") };
                    let r = self.purses[i as usize].execute_action(&a);
                    if std::env::var_os("CHAOS_LOG").is_some() {
                        println!("{now:>7} {p:?} checks {} early, after {}: {r:?}", header.seq, prefix.len());
                    }
                    if r.is_ok_and(|units| units > 0) {
                        h.checked = Some(header.digest(&dsig_solana_wire::keccak::HostKeccak256));
                        x.begun.push((p, header.seq - between.len() as u64, header.seq, now, true));
                        SETTLES_MS + x.slower_ms - LAST_MS
                    } else {
                        LAST_MS
                    }
                }
                L1Action::SettleTrustlessProof { header, .. } => {
                    if h.checked.take() == Some(header.digest(&dsig_solana_wire::keccak::HostKeccak256)) {
                        x.found += 1;
                        LAST_MS
                    } else {
                        let (first, last) = of(&a).unwrap();
                        x.begun.push((p, first, last, now, false));
                        SETTLES_MS + x.slower_ms
                    }
                }
                L1Action::Tidy => {
                    h.checked = None;
                    0
                }
                _ => 0,
            };
            if ms == 0 {
                if !matches!(a, L1Action::PrepareTrustlessProof { .. }) {
                    self.submits_now(p, &a);
                }
                continue;
            }
            h.at = Some((a.clone(), now + ms));
            return self.at(now + ms, Event::Lands(p, a, true));
        }
    }

    fn submits_now(&mut self, p: PeerId, a: &L1Action) {
        self.lands(p, a, false);
        let l1 = self.seen(p);
        self.at(self.now, Event::Give(p, NodeIn::L1Observed(l1)));
    }

    /// What `p` was at on L1 comes to its end there, unless `p` went down meanwhile.
    pub(super) fn ends(&mut self, p: PeerId, a: &L1Action) {
        let (up, now) = (self.nodes[&p].is_some(), self.now);
        let x = self.pace.as_mut().unwrap();
        if !up {
            return x.drops(p);
        }
        let h = x.hands.entry(p).or_default();
        if h.at.as_ref().is_none_or(|w| w.1 != now || of(&w.0) != of(a)) {
            return;
        }
        h.at = None;
        if of(a).is_some() && !x.never.contains(&p) {
            self.lands(p, a, true);
        }
        self.goes_on(p);
    }

    /// What the producers have, when L1 has given back what it holds for their checks.
    fn purses(&self) -> u64 {
        // A deposit record can repay a different payer. Finish every refund
        // before reading even the first balance.
        for l in &self.purses {
            l.execute_action(&L1Action::Tidy).unwrap();
        }
        self.purses.iter().map(|l| l.payer_lamports().unwrap().unwrap()).sum()
    }
}

pub(super) struct Ran {
    /// From the first deposit until all were settled.
    pub took_ms: u64,
    /// Batches, settlements that L1 needed for them, those that were begun, and the proofs that were made.
    pub batches: u64,
    pub needed: usize,
    pub begun: usize,
    pub proofs: usize,
    pub by: BTreeMap<PeerId, usize>,
    /// Checks that L1 began before their turn, and settlements that found theirs done.
    pub early: usize,
    pub found: usize,
    /// Lamports that all of that took from the producers.
    pub paid: u64,
    /// How long batches waited from when they were locked, in the mean and at the most.
    pub mean_ms: u64,
    pub most_ms: u64,
    /// From the end of each settlement on L1 to the beginning of the next, of those that waited already.
    pub idle_ms: Vec<u64>,
}

/// `batches` one after another, each `every_ms`, with something that happens on the way.
pub(super) fn run(name: &str, batches: u64, every_ms: u64, on_the_way: impl FnMut(&mut Sim)) -> Ran {
    paced(name, batches, every_ms, Pace::default(), on_the_way)
}

pub(super) fn paced(name: &str, batches: u64, every_ms: u64, pace: Pace, mut on_the_way: impl FnMut(&mut Sim)) -> Ran {
    let dir = tempfile::tempdir().unwrap();
    let mut o = KeygenOptions { two_gear: true, lease_slots: 9_000, drawn: Some([57; 32]), provers: 3, ..options(&[30, 25, 20, 15, 10], 256, 16, dir.path()) };
    if pace.one_tick {
        o.execution = solana_squared_node::config::L1ExecutionKind::in_room("small");
    }
    let mut s = Sim::with_prover(dir, o, None, true);
    s.fixed_link_ms = Some(50);
    s.l1_slot_ms = 400;
    // All locked blocks can be settled while some initial deposits are still
    // waiting. Their record rent belongs to setup, as does their proving time.
    let initial = s.l1.observe_vault().unwrap().deposits_total_count;
    s.until("the first deposits are settled", 200_000, |s| {
        let v = s.l1.observe_vault().unwrap();
        v.inbox == initial && !s.blocks().is_empty() && v.seq == s.blocks().len() as u64
    });
    // The bootstrap client shares payer.key with producer zero. Use a
    // separate depositor so the principal, transaction fees and record
    // rent of deposits never enter the producers' settlement costs.
    let depositor = user(30);
    s.l1.airdrop(&address(&depositor), PURSE).unwrap();
    let key = Arc::new(solana_keypair::Keypair::new_from_array(depositor.to_bytes()));
    let deposits = InMemoryLiteSvmL1::new(s.l1.rpc.clone(), &s.manifest, Some(key), None).unwrap();
    let had = s.purses();
    s.pace = Some(pace);
    let first = s.settled();
    let (mut locked, mut settled) = (vec![], vec![]);
    let (mut sent, began) = (0, s.now);
    let blocks = |s: &Sim| s.nodes.values().flatten().filter_map(|n| n.chain()).map(|k| k.locked()).max().unwrap_or(0);
    while (settled.len() as u64) < batches || s.l1.observe_vault().unwrap().inbox < initial + batches {
        if sent < batches && s.now >= began + sent * every_ms && blocks(&s) >= first + sent {
            deposits.deposit(1_000, &solana_key(&address(&user(3))), None).unwrap();
            sent += 1;
        }
        on_the_way(&mut s);
        s.run(TICK);
        locked.resize((blocks(&s) - first).max(locked.len() as u64) as usize, s.now);
        settled.resize((s.settled() - first) as usize, s.now);
        assert!(s.now < began + 1_500_000, "{name}: {} of {batches} batches are settled", settled.len());
    }
    let waits: Vec<u64> = settled.iter().zip(&locked).map(|(a, b)| a - b).collect();
    let pace = s.pace.take().unwrap();
    assert_eq!(sent, batches, "each timed deposit was sent");
    let left = s.purses();
    let paid = had.checked_sub(left).unwrap_or_else(|| panic!("{name}: producers gained {} lamports during a deposit-only run", left - had));
    let mut by = BTreeMap::new();
    pace.begun.iter().for_each(|b| *by.entry(b.0).or_default() += 1);
    let early = pace.begun.iter().filter(|b| b.4).count();
    // What ended on L1 is one settlement for all the batches that came to be settled at the same moment.
    let needed = settled.iter().collect::<BTreeSet<_>>().len();
    let idle_ms = (1..settled.len()).filter(|i| settled[*i] > settled[*i - 1] && locked[*i] + 8_000 < settled[*i - 1])
        .filter_map(|i| Some(pace.begun.iter().find(|b| b.1 == first + i as u64)?.3.saturating_sub(settled[i - 1]))).collect();
    let r = Ran { idle_ms, batches: settled.len() as u64, needed, begun: pace.begun.len(), by, early, found: pace.found, paid, proofs: pace.proofs, mean_ms: waits.iter().sum::<u64>() / waits.len() as u64, most_ms: *waits.iter().max().unwrap(), took_ms: s.now - began };
    println!("{name}: {} batches in {} settlements, {} begun ({:.2} times), {} early and {} of them found, {} lamports a batch, {} proofs; all settled after {} ms; a batch waited {} ms, {} at the most; {:?}", r.batches, r.needed, r.begun, r.begun as f64 / r.needed as f64, r.early, r.found, r.paid / r.batches, r.proofs, r.took_ms, r.mean_ms, r.most_ms,
        pace.begun.iter().map(|b| (match b.0 { PeerId::Producer(i) => i.to_string(), p => format!("{p:?}") }, b.1, b.2, b.3.saturating_sub(began) / 100, b.4)).collect::<Vec<_>>());
    r
}
