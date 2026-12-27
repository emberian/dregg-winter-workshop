// SPDX-License-Identifier: AGPL-3.0-or-later
//! Two proof vaults and an independent arbiter. Only the arbiter advances
//! its clock. The accounts read seals through the closed panel program.
use super::*;
use dsig_solana_wire::bridge_vault::{InboxRecordV3, INBOX_KIND_DEPOSIT, inbox_payload_hash_v3};
use dsig_solana_wire::ledger_run::bytes;
use panzk_zkvm::solana_squared::atomic::{
    audit::{Verdict, judge},
    book::Entry,
    panel::{self, Certificate, PanelLeg, PanelMove, PanelTerms},
};
use panzk_zkvm::solana_squared::step::{
    Keys, account,
    closed::{Closed, Shown as Evidence, custody::{Approval, Custody, crossing_of, opening}},
};

const ZERO: Root = [0; 4];
const LOCK: Root = [70, 4, 4, 4];
const AMOUNTS: [u64; 2] = [100, 42];

struct Vault {
    net: Net,
    owners: [Keys; 2],
    collect: [Keys; 2],
    committee: Keys,
}

impl Vault {
    fn new(i: usize, seed: &[u8]) -> Result<Self, String> {
        let vault = addr(&key(seed, b"custody", i as u8));
        let chain = StepChain { id: solana_key(&vault), profile: BinZkProfile::Everyday80, solana: Some(wide(&[i as u64 + 2; 4])), floors: None };
        let trees = |tag: &[u8], n| Keys::new(key(seed, tag, 2 * i as u8 + n).to_bytes());
        let owners = [trees(b"accounts", 0), trees(b"accounts", 1)];
        let ledger = Ledger::genesis((0..2).map(|j| (at(j), account(&owners[j].vk(), &ZERO))).collect(), &[]).map_err(why)?;
        let net = Net {
            chain, vault, ledger, book: Book::default(), genesis: Final::genesis(vault, vault), line: vec![], states: vec![], salt: 0,
            stakers: (0..4).map(|s| key(seed, &[b'v', i as u8], s)).collect(),
        };
        Ok(Self { net, owners, collect: [trees(b"collect", 0), trees(b"collect", 1)], committee: trees(b"committee", 0) })
    }

    /// Run SettleV3 before publishing the signed header used for an opening.
    fn apply(&mut self, b: Batch, shown: &[Evidence], records: Vec<InboxRecordV3>) -> Result<(), String> {
        let n = &mut self.net;
        let names = opening(&n.vault, n.chain.solana.ok_or("no chain")?);
        let deposits: Vec<_> = records.iter().map(crossing_of).collect();
        let data = dsig_solana_wire::keccak::Keccak256Oracle::keccak256(&HostKeccak256, &b.published());
        let closed = Closed::of(b, names, shown)?;
        let nonce = n.line.len() as u64;
        let c = Custody::new(closed, n.vault, records, [0; 32], nonce + 1)?;
        let signature = self.committee.sign(nonce, &c.signs([0; 32], &data, nonce)).ok_or("committee key exhausted")?;
        let approval = Approval { threshold: 1, members: vec![(self.committee.vk(), Some(signature))], nonce };
        let c = c.approved([0; 32], data, approval)?;
        c.run().map_err(why)?;
        n.certify(n.clone(), c.ledger(), &deposits)
    }

    fn deposit(&mut self, i: usize) -> Result<(), String> {
        let mut b = Batch::new(self.net.chain.instance(), &self.net.ledger);
        b.deposit(at(i), AMOUNTS[i]).map_err(why)?;
        let to = bytes(&at(i));
        let r = InboxRecordV3 {
            seq: 0, posted_slot: 1, mint: [0; 32], amount: AMOUNTS[i], refund_to: to, l2_recipient: to,
            decimals: 0, kind: INBOX_KIND_DEPOSIT, payload_hash: inbox_payload_hash_v3(&HostKeccak256, &[]), chain: [0; 32],
        };
        self.apply(b, &[], vec![r])
    }

    /// Only funding and collection change balances. Both require the real
    /// account's signature. Collection also requires the agreement's tree.
    fn transfer(&mut self, i: usize, terms: PanelTerms, cert: Option<&Certificate>) -> Result<(), String> {
        let mut b = Batch::new(self.net.chain.instance(), &self.net.ledger);
        let (who, after, value) = if let Some(c) = cert {
            c.check(&terms.root, &terms.step)?;
            if b.ledger().get(&LOCK).and_then(Account::as_vk).map(|v| v.commitment) != Some(wide(&panel::OPEN)) {
                return Err("already paid or never funded".into());
            }
            (if c.outcome == Outcome::Commit { 1 - i } else { i }, panel::DONE, -(terms.lamports as i64))
        } else {
            (i, panel::OPEN, terms.lamports as i64)
        };
        let salt = [self.net.line.len() as u64, 0, 0, 0];
        let tx = tx_of(&salt, &[], [LOCK, at(who)].into_iter());
        let (mine, other) = (Moves::lamports(value), Moves::lamports(-value));
        let nonce = b.ledger().get(&at(who)).and_then(Account::as_vk).ok_or("no signer")?.nonce;
        let d = b.leg_digest(&tx, &at(who), &ZERO, &other).ok_or("no counterparty")?;
        let sig = self.owners[who].sign(nonce, &d).ok_or("no account key")?;
        let action = if let Some(c) = cert {
            let leg = b.leg_digest(&tx, &LOCK, &after, &mine).ok_or("no lock")?;
            PanelMove::Take { certificate: c.clone(), signature: self.collect[who].sign(0, &leg).ok_or("no collection key")? }
        } else {
            PanelMove::Fund
        };
        let legs = vec![
            StepLeg { key: LOCK, commitment: after, moves: mine, auth: Auth::Claimed },
            StepLeg { key: at(who), commitment: ZERO, moves: other, auth: Auth::Signed(sig) },
        ];
        b.transaction(&Transaction { salt, legs, ..Transaction::default() }).map_err(why)?;
        self.apply(b, &[Evidence::from(&PanelLeg { terms, action })], vec![])
    }

    fn show(&self, from: usize) -> Result<Shown, String> {
        let steps = self.net.line[from..].iter().map(|c| Step { certified: c.clone(), book: None }).collect();
        Ok(Shown { line: Line { steps, turns: vec![] }, sight: self.net.sight(self.net.line.len() - 1, LOCK)? })
    }
}

/// The arbiter can accept a fail in its next view, never on a vault's local clock.
fn expire(arb: &mut Net, agreed: &Agreed) -> Result<(), String> {
    let enter = || Act::Enter { view: 1, words: vec![], behind: false };
    if arb.clone().acts(agreed, enter()).is_ok() { return Err("early timeout".into()); }
    Swap::ticks(arb, DEADLINE)?;
    arb.acts(agreed, enter())?;
    arb.acts(agreed, Act::Prepare { view: 1, outcome: Outcome::Fail, entered: vec![], lock: None, first: None })?;
    arb.acts(agreed, Act::Accept { view: 1, outcome: Outcome::Fail, prepared: vec![] })
}

fn trial(how: How) -> Result<([[i128; 2]; 2], Option<Verdict>), String> {
    let seed = &[how as u8 + 1; 32];
    let people = [0, 1].map(|i| key(seed, b"payer", i));
    let mut arb = Net::new(seed, 0, &people)?;
    let mut vaults = [Vault::new(0, seed)?, Vault::new(1, seed)?];
    let seals = Keys::new(key(seed, b"seal", 0).to_bytes());
    let start = arb.line.len();
    let parties = vaults.iter().enumerate().map(|(i, v)| Party {
        vault: v.net.vault, payer: addr(&people[i]), payee: addr(&people[1 - i]), asset: NATIVE, amount: AMOUNTS[i],
        follows: FOLLOWS, trees: Some([v.collect[1 - i].vk(), v.collect[i].vk()]),
    }).collect();
    let terms = Terms {
        parties, passes_convicted: false,
        panel: Panel { arbiters: vec![Arbiter { vault: arb.vault, deadline: DEADLINE, seals: seals.vk() }], answers: 1, patience: PATIENCE },
        instances: vec![vaults[0].net.instance(), vaults[1].net.instance(), arb.instance()],
    };
    let id = terms.id();
    let signatures = people.iter().map(|p| p.sign(&agreement(&id)).to_bytes()).collect();
    let agreed = Agreed { terms, signatures };
    let t = &agreed.terms;
    let of = t.instance(&arb.vault).ok_or("missing arbiter")?;
    let mut shown = vec![];
    for (i, v) in vaults.iter_mut().enumerate() {
        let terms = t.proven(i).ok_or("bad panel terms")?;
        // At genesis the panel account is empty, so its key can be installed
        // after the parties have named the initial finality checkpoints.
        v.net.ledger = Ledger::genesis(vec![
            (at(0), account(&v.owners[0].vk(), &ZERO)), (at(1), account(&v.owners[1].vk(), &ZERO)),
            (LOCK, account(&terms.vk(), &panel::OPEN)),
        ], &[]).map_err(why)?;
        v.deposit(i)?;
        if i == 1 && how == How::WalksAway { continue; }
        v.transfer(i, terms, None)?;
        shown.push(v.show(0)?);
    }
    let (view, outcome) = if how == How::WalksAway {
        if arb.clone().acts(&agreed, Act::Commit { shown }).is_ok() { return Err("missing lock accepted".into()); }
        expire(&mut arb, &agreed)?;
        (1, Outcome::Fail)
    } else {
        let mut fork = arb.clone();
        arb.acts(&agreed, Act::Commit { shown })?;
        arb.acts(&agreed, Act::Accept { view: 0, outcome: Outcome::Commit, prepared: vec![] })?;
        if how == How::Lies {
            expire(&mut fork, &agreed)?;
            for (branch, view, expected) in [(&arb, 0, Outcome::Commit), (&fork, 1, Outcome::Fail)] {
                let r = branch.said(start, &id, In::Accept(view))?.check(of, &id, In::Accept(view))?;
                if r.entry != Entry::Vote(expected) { return Err("missing conflicting acceptance".into()); }
            }
            let (proof, verdict) = disagreement(of, &arb.follow(start)?, &fork.follow(start)?)?;
            let expected: BTreeSet<_> = arb.stakers.iter().map(addr).collect();
            let signers: BTreeSet<_> = verdict.pairs.iter().map(|p| p.0).collect();
            if judge(of, None, &proof)? != verdict || verdict.culprits != expected || signers != expected
                || verdict.stake != verdict.total || disagreement(of, &arb.follow(start)?, &arb.follow(start)?).is_ok()
            {
                return Err("inconsistent conviction".into());
            }
            return Ok((balances(&vaults), Some(verdict)));
        }
        (0, Outcome::Commit)
    };
    let accepted = arb.said(start, &id, In::Accept(view))?.check(of, &id, In::Accept(view))?;
    if accepted.entry != Entry::Vote(outcome) { return Err("wrong certified decision".into()); }
    let seal = panel::seal(t, &arb.book, &seals, 0, view)?;
    let cert = Certificate::of(t.sealers().ok_or("no panel")?, view, outcome, &[seal]);
    for (i, v) in vaults.iter_mut().enumerate() {
        if i == 1 && how == How::WalksAway { continue; }
        let terms = t.proven(i).ok_or("no terms")?;
        v.transfer(i, terms, Some(&cert))?;
        if v.transfer(i, terms, Some(&cert)).is_ok() { return Err("paid twice".into()); }
    }
    Ok((balances(&vaults), None))
}

fn balances(vaults: &[Vault; 2]) -> [[i128; 2]; 2] {
    [0, 1].map(|i| [0, 1].map(|who| vaults[i].net.holds(who, NATIVE)))
}

pub(crate) fn run() -> Result<Value, String> {
    let (commit, _) = trial(How::Both)?;
    let (refund, _) = trial(How::WalksAway)?;
    let (_, guilty) = trial(How::Lies)?;
    let v = guilty.ok_or("no conviction")?;
    if commit != [[0, 100], [42, 0]] || refund != [[100, 0], [0, 42]] || v.pairs.len() != 4 {
        return Err("unexpected payout or missing signatures".into());
    }
    Ok(json!({"commit":commit, "refund":refund, "convicted":v.pairs.len(), "stake":v.stake, "total":v.total}))
}

#[test]
fn two_proof_vaults_one_arbiter() {
    assert_eq!(run().unwrap(), json!({"commit":[[0,100],[42,0]],"refund":[[100,0],[0,42]],"convicted":4,"stake":100,"total":100}));
}
