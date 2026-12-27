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

/// L1 and the provers at their own speed.
#[derive(Default)]
pub(super) struct Pace {
    outputs: BTreeMap<u64, ProverOutput>,
    /// How many proofs provers were at.
    pub proofs: usize,
    /// What each producer is at on L1, which takes one thing at a time from it.
    at: BTreeMap<PeerId, (u64, u64)>,
    /// Each settlement that was begun: by whom, of which batches, and when.
    pub begun: Vec<(PeerId, u64, u64, u64)>,
    /// Until when L1 takes nothing.
    pub away_until: u64,
    /// Producers that say that they settle, and whose settlements come to nothing.
    pub never: BTreeSet<PeerId>,
    /// Producers that know nothing of the word: none reaches them, and they give none.
    pub old: BTreeSet<PeerId>,
}

impl Pace {
    /// Whether `p` looks at L1 now: each does once a second, and not all at once.
    pub fn looks(&self, p: PeerId, now: u64) -> bool {
        now % 1_000 == if let PeerId::Producer(i) = p { 200 * u64::from(i) } else { 0 }
    }

    pub fn proves(&mut self, job: &ProverJob, make: impl FnOnce() -> ProverOutput) -> (u64, ProverOutput) {
        self.proofs += 1;
        (proof_ms(job), self.outputs.entry(job.id()).or_insert_with(make).clone())
    }

    /// Whether `p` begins that now, and how long it takes.
    pub fn begins(&mut self, p: PeerId, a: &L1Action, now: u64) -> Option<u64> {
        let L1Action::SettleTrustlessProof { header, between, .. } = a else { return Some(0) };
        let of = (header.seq - between.len() as u64, header.seq);
        if self.at.contains_key(&p) || now < self.away_until {
            return None;
        }
        self.at.insert(p, of);
        self.begun.push((p, of.0, of.1, now));
        Some(SETTLES_MS)
    }

    /// Whether what `p` was at comes to an end on L1.
    pub fn ends(&mut self, p: PeerId, a: &L1Action, up: bool) -> bool {
        !matches!(a, L1Action::SettleTrustlessProof { .. }) || self.at.remove(&p).is_some() && up && !self.never.contains(&p)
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
    /// How long batches waited from when they were locked, in the mean and at the most.
    pub mean_ms: u64,
    pub most_ms: u64,
    /// From the end of each settlement on L1 to the beginning of the next, of those that waited already.
    pub idle_ms: Vec<u64>,
}

/// `batches` one after another, each `every_ms`, with something that happens on the way.
pub(super) fn run(name: &str, batches: u64, every_ms: u64, mut on_the_way: impl FnMut(&mut Sim)) -> Ran {
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions { two_gear: true, lease_slots: 9_000, drawn: Some([57; 32]), provers: 3, ..options(&[30, 25, 20, 15, 10], 256, 16, dir.path()) };
    let mut s = Sim::with_prover(dir, o, None, true);
    s.fixed_link_ms = Some(50);
    s.l1_slot_ms = 400;
    s.until("the first deposits are settled", 200_000, |s| !s.blocks().is_empty() && s.settled() == s.blocks().len() as u64);
    s.pace = Some(Pace::default());
    let first = s.settled();
    let (mut locked, mut settled) = (vec![], vec![]);
    let (mut paid, began) = (0, s.now);
    let blocks = |s: &Sim| s.nodes.values().flatten().filter_map(|n| n.chain()).map(|k| k.locked()).max().unwrap_or(0);
    while (settled.len() as u64) < batches {
        if paid < batches && s.now >= began + paid * every_ms && blocks(&s) >= first + paid {
            s.l1.deposit(1_000, &solana_key(&address(&user(3))), None).unwrap();
            paid += 1;
        }
        on_the_way(&mut s);
        s.run(TICK);
        locked.resize((blocks(&s) - first).max(locked.len() as u64) as usize, s.now);
        settled.resize((s.settled() - first) as usize, s.now);
        assert!(s.now < began + 1_500_000, "{name}: {} of {batches} batches are settled", settled.len());
    }
    let waits: Vec<u64> = settled.iter().zip(&locked).map(|(a, b)| a - b).collect();
    let pace = s.pace.take().unwrap();
    // What ended on L1 is one settlement for all the batches that came to be settled at the same moment.
    let needed = settled.iter().collect::<BTreeSet<_>>().len();
    let idle_ms = (1..settled.len()).filter(|i| settled[*i] > settled[*i - 1] && locked[*i] + 8_000 < settled[*i - 1])
        .filter_map(|i| Some(pace.begun.iter().find(|b| b.1 == first + i as u64)?.3.saturating_sub(settled[i - 1]))).collect();
    let r = Ran { idle_ms, batches: settled.len() as u64, needed, begun: pace.begun.len(), proofs: pace.proofs, mean_ms: waits.iter().sum::<u64>() / waits.len() as u64, most_ms: *waits.iter().max().unwrap(), took_ms: s.now - began };
    println!("{name}: {} batches in {} settlements, {} begun ({:.2} times), {} proofs; all settled after {} ms; a batch waited {} ms, {} at the most; {:?}", r.batches, r.needed, r.begun, r.begun as f64 / r.needed as f64, r.proofs, r.took_ms, r.mean_ms, r.most_ms,
        pace.begun.iter().map(|b| (match b.0 { PeerId::Producer(i) => i.to_string(), p => format!("{p:?}") }, b.1, b.2, b.3.saturating_sub(began) / 100)).collect::<Vec<_>>());
    r
}
