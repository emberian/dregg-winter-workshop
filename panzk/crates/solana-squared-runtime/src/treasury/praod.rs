// SPDX-License-Identifier: AGPL-3.0-or-later
//! Autonomous optimization of public exact-payment contracts. No committee
//! ticket: the contract book itself binds the proof to the finder's VkAccount.
use super::*;
use panzk_zkvm::ratchet_floor::Measure;
mod fold;
pub(crate) use fold::PaymentFold;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::Path;
use std::time::{Duration, Instant};

#[derive(Debug, Args)]
pub struct Hunt {
    #[command(flatten)]
    access: Access,
    /// Secret of an existing one-time account. Its address is in the theorem.
    #[arg(long)]
    key: PathBuf,
    /// Restrict the scan to one contract address in hex.
    #[arg(long)]
    contract: Option<String>,
    /// Minimum actual prize after capping by the remaining balance.
    #[arg(long, default_value_t = 1)]
    least: u64,
    #[arg(long, default_value_t = 10)]
    seconds: u64,
    /// Scan once, submitting at most one improvement.
    #[arg(long)]
    once: bool,
}

pub fn hunt(a: Hunt) -> Result<(), String> {
    let (desk, pins) = a.access.desk()?;
    let who = Holder::load(&a.key, &desk.inst)?;
    let only = a.contract.as_deref().map(|v| decode_hex_exact::<32>("contract", v).map(|b| key_of(&b))).transpose()?;
    let (account, _) = desk.account(&who.account)?;
    who.keys(&account)?;
    let mut pending: Option<u64> = None;
    let mut failed = Failed::default();
    loop {
        match scan(&a, &desk, &pins, &who, only, pending, &mut failed) {
            Err(e) if a.once => return Err(e),
            Err(e) => eprintln!("praod-hunt: {e}"),
            Ok(sent) => pending = sent,
        }
        if a.once { return Ok(()) }
        std::thread::sleep(Duration::from_secs(a.seconds.max(1)));
    }
}

/// One look at the ledger, with at most one improvement sent: the batch that it is in.
fn scan(a: &Hunt, desk: &Desk, pins: &ProvenContractEnv, who: &Holder, only: Option<Root>, pending: Option<u64>, failed: &mut Failed) -> Result<Option<u64>, String> {
    let state = desk.ask("/state", None)?;
    // Only one signing turn at a time, even with several contracts.
    // Once this batch is visible, retry any offer it left out.
    if let Some(seq) = pending && num(&state, "batches")? <= seq { return Ok(pending) }
    let rows = state["provenContracts"].as_array().ok_or("no provenContracts in state")?;
    let mut floors = Vec::new();
    for row in rows {
        let key = key_of(&decode_hex_exact("contract", text(row, "address")?)?);
        if only.is_none_or(|target| target == key) { floors.push(((key, num(row, "nonce")?), row)); }
    }
    // One floor that fails must not keep the finder from the others: whoever opened it chose what is in it.
    let mut first = None;
    for (at, row) in failed.turns(floors, Instant::now()) {
        match improve(a, desk, pins, who, at, row) {
            Ok(Some(seq)) => {
                failed.done(&at.0);
                return Ok(Some(seq));
            }
            Ok(None) => {}
            Err(e) => {
                let again = failed.note(at, &e, Instant::now());
                let when = again.map_or("not again until it moves".into(), |t| format!("again in {} s", t.as_secs()));
                let e = format!("{}: {e} ({when})", hex::encode(address_of(&at.0)));
                eprintln!("praod-hunt: {e}");
                first.get_or_insert(e);
            }
        }
    }
    first.map_or(Ok(None), Err)
}

/// Prove the improvement of one floor for this finder and send it, if there is one worth it.
fn improve(a: &Hunt, desk: &Desk, pins: &ProvenContractEnv, who: &Holder, (key, nonce): (Root, u64), row: &Value) -> Result<Option<u64>, String> {
    let finder = who.account;
    let least = a.least.max(1);
    if num(row, "bounty")? < least || row["treasury"].is_null() { return Ok(None) }
    let Some(c) = ProvenContract::from_bytes(&unhex("contract", text(row, "opening")?)?) else { return Ok(None) };
    let Some(fold) = PaymentFold::search(&c.held.circuit, &finder)? else { return Ok(None) };
    let next = fold.next();
    let prize = c.held.prize(&c.terms, &next);
    if prize < least { return Ok(None) }
    // Re-read the opening, verify both pins and check the
    // account's ledger commitment before using a signing turn.
    if (c.clone(), nonce) != current(desk, pins, key)? { return Ok(None) }
    let finding = fold.finding(&a.access.artifacts, &finder)?;
    let [old, new] = [&c.held.circuit, &next].map(|by| Measure::of(by).cost.to_string());
    let ctx = Context { contract: &c, inst: desk.inst, key, nonce, other: finder };
    let receipt = ctx.submit(desk, who, &Move::Improve { next }, Some(&finding), &a.access.artifacts)?;
    println!("{}", json!({"submitted":hex::encode(address_of(&key)),"finder":hex::encode(address_of(&finder)),
        "oldCost":old,"newCost":new,"prize":prize.to_string(),"receipt":receipt}));
    Ok(Some(num(&receipt, "seq")?))
}

/// The floors whose improvement failed: how often, after how many moves of the floor it did last, and when it is tried again.
/// A proof takes minutes of every core, so a floor that fails is tried less and less often. Its owner's moves do not make it new.
#[derive(Default)]
struct Failed(BTreeMap<Root, Failure>);

struct Failure {
    times: u32,
    nonce: u64,
    again: Instant,
    /// The proof is over what a request holds, as another of the same move would be.
    large: bool,
}

impl Failed {
    /// What `ProvenLeg::node_bytes` and a node say of a proof that no request holds.
    const LARGE: [&str; 2] = ["program proof too large", "a body of more than"];

    /// Those of `floors` whose turn it is, the ones that failed least first.
    fn turns<T>(&self, mut floors: Vec<((Root, u64), T)>, now: Instant) -> Vec<((Root, u64), T)> {
        floors.retain(|((key, nonce), _)| self.0.get(key).is_none_or(|f| f.again <= now && !(f.large && f.nonce == *nonce)));
        floors.sort_by_key(|((key, _), _)| self.0.get(key).map_or(0, |f| f.times));
        floors
    }

    /// How long it waits now, or `None` where it waits until the floor moves.
    fn note(&mut self, (key, nonce): (Root, u64), why: &str, now: Instant) -> Option<Duration> {
        let times = self.0.get(&key).map_or(1, |f| f.times.saturating_add(1));
        let wait = Duration::from_secs(30 << times.min(7));
        let large = Self::LARGE.iter().any(|w| why.contains(w));
        self.0.insert(key, Failure { times, nonce, again: now + wait, large });
        (!large).then_some(wait)
    }

    fn done(&mut self, key: &Root) {
        self.0.remove(key);
    }
}

#[test]
fn praod_failed_floors_wait_behind_the_others() {
    let (a, b, c) = (([1; 4], 1), ([2; 4], 1), ([3; 4], 1));
    let (mut failed, now) = (Failed::default(), Instant::now());
    let names = |failed: &Failed, all: &[(Root, u64)], after: u64| -> Vec<_> {
        failed.turns(all.iter().map(|k| (*k, ())).collect(), now + Duration::from_secs(after)).into_iter().map(|f| f.0).collect()
    };
    assert_eq!(names(&failed, &[a, b, c], 0), [a, b, c]);
    assert_eq!(failed.note(a, "the batch has no room left for its bytes: send it for the next", now), Some(Duration::from_secs(60)));
    assert_eq!(failed.note(b, r#"Shape("program proof too large")"#, now), None);
    assert_eq!(names(&failed, &[a, b, c], 59), [c]);
    assert_eq!(names(&failed, &[a, b, c], 60), [c, a]);
    // One that was too large is another floor to prove once it moved, and only then. A move shortens nobody's wait.
    assert_eq!(names(&failed, &[a, b, c], 1 << 20), [c, a]);
    let [a2, b2] = [a, b].map(|(key, nonce)| (key, nonce + 1));
    assert_eq!(names(&failed, &[a2, b2, c], 59), [c]);
    assert_eq!(names(&failed, &[a2, b2, c], 60), [c, a2, b2]);
    assert_eq!(failed.note(a2, "no answer", now), Some(Duration::from_secs(120)));
    assert_eq!(names(&failed, &[a2, b2, c], 120), [c, b2, a2]);
    assert_eq!((0..9).map(|_| failed.note(c, "no answer", now).unwrap().as_secs()).max(), Some(3840));
    failed.done(&c.0);
    assert_eq!(names(&failed, &[a2, c], 0), [c]);
}

pub(crate) struct Context<'a> {
    pub contract: &'a ProvenContract,
    pub inst: Root,
    pub key: Root,
    pub nonce: u64,
    pub other: Root,
}

impl Context<'_> {
    fn place(&self, action: &Move, slot: u64, with: With) -> Result<(Root, panzk_zkvm::solana_squared::step::closing::Place), String> {
        let c = self.contract;
        contract::place(&c.terms, &c.held, action, c.vk(), [self.key, self.inst], [self.nonce, slot], with).map_err(why)
    }

    pub(crate) fn prove(&self, action: &Move, finding: Option<&Finding>, slot: u64, with: With, verifiers: &Path) -> Result<(Root, AcrossLeg), String> {
        let c = self.contract;
        let (salt, place) = self.place(action, slot, with)?;
        let shapes = [descriptor(verifiers, contract::PLAIN)?, descriptor(verifiers, contract::BETTER)?];
        if c.shapes != [shapes[0].digest(), shapes[1].digest()] || self.key != address(c) || self.other != with.other {
            return Err("contract key, participant or verifier mismatch".into());
        }
        let leg = Leg { terms: &c.terms, before: &c.held, action, finding, place: &place, vk: c.vk(), with: Some(with) };
        let (after, gain, proof) = leg.show(&shapes, crate::cli::fresh_secret()?).map_err(why)?;
        let opening = Opening { terms: c.terms.clone(), before: c.held.clone(), action: action.clone() };
        let shown = AcrossProof::Contract { opening_hex: hex::encode(opening.to_bytes()), proof_hex: hex::encode(proof.node_bytes().map_err(why)?) };
        Ok((salt, AcrossLeg { account: self.key, commitment: after.commitment(), lamports: gain, asset: NATIVE, amount: 0, shown }))
    }

    /// Lane 18 checks the program's exact slot. The one-time payment can
    /// separately authorize a window. On a moving network, measure how many
    /// slots the proof took and prove for a future slot before signing.
    pub(super) fn submit(&self, d: &Desk, who: &Holder, action: &Move, finding: Option<&Finding>, dir: &Path) -> Result<Value, String> {
        use panzk_zkvm::solana_squared::step::{Moves, claims::Claim, tx_of, wide};

        let next = || num(&d.ask("/next", None)?, "slot");
        let other = who.account;
        let with = With { other, first: false };
        let mut lead = 0u64;
        for _ in 0..3 {
            let start = next()?;
            let slot = start.checked_add(lead).ok_or("slot overflow")?;
            let (salt, debit) = self.prove(action, finding, slot, with, &ProvenContractEnv::local_verifier_dir(dir))?;
            let (at, held) = d.account(&self.key)?;
            if at.nonce != self.nonce || at.vk != wide(&self.contract.vk()) || held != self.contract.held.commitment() {
                return Err("contract changed while proving; rescan".into());
            }
            let mut now = next()?;
            let mut progress = Instant::now();
            while now < slot {
                std::thread::sleep(Duration::from_millis(350));
                let later = next()?;
                if later > now { progress = Instant::now(); }
                if progress.elapsed() > Duration::from_secs(60) { break; }
                now = later;
            }
            if now != slot {
                lead = retry_lead(start, slot, now);
                eprintln!("proof targeted slot {slot}, next is {now}; adjusting lead to {lead}");
                continue;
            }
            let until = slot.checked_add(64).ok_or("deadline overflow")?;
            let tx = tx_of(&salt, &[], [self.key, other].into_iter());
            return who.send(|choice| {
                let (v, before) = d.account(&other)?;
                let turn = who.turn(&v, choice)?;
                let leg = Claim::Leg { tx, key: other, commitment: PLAIN, moves: Moves::lamports(-debit.lamports), before, vk: turn.vk(), nonce: turn.nonce, slot: until };
                let auth = turn.sign_until(&leg.digest(&d.inst).ok_or("a payment leg")?, until)?;
                let wallet = AcrossLeg { account: other, commitment: PLAIN, lamports: -debit.lamports, asset: NATIVE, amount: 0, shown: AcrossProof::OneTime(auth) };
                let pair = MempoolAction::AcrossInstances { salt, fee: 0, legs: vec![debit.clone(), wallet] };
                let request = serde_json::to_value(turn.then(pair)).map_err(why)?;
                // No blind resubmission after an ambiguous receipt.
                d.ask("/improve", Some(&request))
            });
        }
        Err("batch timing changed while proving; rescan".into())
    }
}

// A stopped network needs the current slot. On a moving one, allow
// another quarter of the observed proving span for timing variation.
fn retry_lead(start: u64, target: u64, observed: u64) -> u64 {
    if observed <= target { return 0 }
    let elapsed = observed.saturating_sub(start);
    elapsed.saturating_add(elapsed.div_ceil(4)).saturating_add(1)
}

#[test]
fn praod_slot_selection() {
    assert_eq!(retry_lead(100, 100, 158), 74);
    assert_eq!(retry_lead(200, 274, 201), 0);
    assert_eq!(retry_lead(100, 100, 101), 3);
}

/// A public, unsigned proof job. The signer supplies a fresh opening and
/// constructs the other leg locally. Proofs are specific to a batch slot.
/// With `next`, the job is an improvement: `owner` is then the account of the
/// finder, whom the derivation names, and who has the prize.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Prepare {
    opening: String,
    address: String,
    owner: String,
    nonce: u64,
    slot: u64,
    principal: u64,
    bounty: u64,
    pay: u64,
    first: bool,
    /// The code of the circuit that the finder brings, in hex.
    #[serde(default)]
    next: Option<String>,
}

impl Prepare {
    pub(crate) fn prove(self, inst: Root) -> Result<Value, String> {
        let artifacts = crate::book::statements_dir();
        let pinned = ProvenContractEnv::load_strict(&artifacts)?;
        let c = ProvenContract::from_bytes(&unhex("contract", &self.opening)?).ok_or("invalid opening")?;
        let policy = Policy::recover(&c.terms)?;
        let expected = policy.open(&pinned)?;
        let key = key_of(&decode_hex_exact("contract", &self.address)?);
        let other = key_of(&decode_hex_exact("owner", &self.owner)?);
        if let Some(next) = &self.next {
            if c.terms != expected.terms || c.shapes != expected.shapes || key != address(&expected) {
                return Err("opening does not match the pinned floor".into());
            }
            return self.improve(inst, &c, key, other, crate::book::circuit("next", next)?, &artifacts);
        }
        if c.terms != expected.terms || c.shapes != expected.shapes || key != address(&expected) || other != c.terms.owner {
            return Err("opening does not match this owner and pinned floor".into());
        }
        if policy.flexible || !matches!(policy.rows, 2 | 4 | 8) || c.held.circuit.rows > 8 || c.held.circuit.gates.len() > 8 {
            return Err("expected a bounded multi-pass payment".into());
        }
        let action = if self.pay == 0 && !self.first {
            let max = u128::from(policy.reward) * u128::from(3 * (policy.rows - 1));
            if self.principal == 0 || self.bounty == 0 || u128::from(self.bounty) > max || c.held != c.terms.fresh() {
                return Err("fund a fresh floor with whole payments and a collectible bounty".into());
            }
            policy.fund(self.principal, self.bounty)?
        } else if self.principal == 0 && self.bounty == 0 {
            Move::Pay { lamports: self.pay, first: self.first }
        } else {
            return Err("choose funding or release".into());
        };
        check_move(&c, other, &action)?;
        // Wallet What::Fund puts its leg first, What::Earn puts it last.
        let with = With { other, first: matches!(action, Move::Fund { .. }) };
        let ctx = Context { contract: &c, inst, key, nonce: self.nonce, other };
        let (salt, debit) = ctx.prove(&action, None, self.slot, with, &ProvenContractEnv::local_verifier_dir(&artifacts))?;
        self.answer(key, other, salt, debit)
    }

    /// The improvement of the treasury to `next` for the finder `other`: the derivation of `Ratchets` that names it, and the proof of the move. A circuit
    /// that is no fold of the payment has no derivation here; one that is a fold of another sum has one that the kernel refuses, and the reason says so.
    fn improve(&self, inst: Root, c: &ProvenContract, key: Root, other: Root, next: CircuitDesc, artifacts: &Path) -> Result<Value, String> {
        if self.principal != 0 || self.bounty != 0 || self.pay != 0 || self.first {
            return Err("an improvement moves no principal".into());
        }
        if c.held.bounty == 0 {
            return Err("this treasury has no bounty left".into());
        }
        let action = Move::Improve { next: next.clone() };
        check_move(c, other, &action)?;
        let fold = PaymentFold::toward(&c.held.circuit, &next).ok_or(
            "not a fold of the payment in force: the same price in fewer rows, 1, 2 or 4 (a proof of any other circuit is the finder's own, `treasury upgrade --next --theorem`)")?;
        let finding = fold.finding(artifacts, &other).map_err(|e| {
            let [now, then] = fold.pays();
            format!("Lean's kernel takes no proof that the two circuits make the same payments: the circuit in force pays {now} lamports a payment, this one {then} ({e})")
        })?;
        let with = With { other, first: false };
        let ctx = Context { contract: c, inst, key, nonce: self.nonce, other };
        let (salt, debit) = ctx.prove(&action, Some(&finding), self.slot, with, &ProvenContractEnv::local_verifier_dir(artifacts))?;
        self.answer(key, other, salt, debit)
    }

    fn answer(&self, key: Root, other: Root, salt: Root, debit: AcrossLeg) -> Result<Value, String> {
        let raw = |r: &Root| hex::encode(address_of(r));
        let AcrossProof::Contract { opening_hex, proof_hex } = debit.shown else { return Err("expected contract proof".into()) };
        Ok(json!({
            "address":raw(&key), "owner":raw(&other), "salt":raw(&salt), "commitment":raw(&debit.commitment),
            "nonce":self.nonce.to_string(), "slot":self.slot.to_string(), "lamports":debit.lamports.to_string(),
            "opening":opening_hex, "proof":proof_hex,
        }))
    }
}
