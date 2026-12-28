// SPDX-License-Identifier: AGPL-3.0-or-later
//! A completed nonzero sBPF exit on an ordered message. The VM binds
//! the exit code, the step binds the refund, and both bind the same
//! pre-credit state, payer, amount and message through the Stuck claim.

use super::*;
use super::super::{LIMIT, wide, sbpf_closing::mixed::Evidence, settle::Opening as WalletPath, stuck::StuckProof};
use dsig_solana_wire::{
    bridge_vault::{INBOX_KIND_FORCED_PUBLIC_TX, InboxRecordV3},
    ledger_run::{CALL, EMPTY_DATA},
};

#[derive(Clone, Debug)]
pub(super) struct Failure {
    root: Root,
    payer: Root,
    salt: Root,
    amount: u64,
    old: u64,
    pub(super) slot: u64,
    path: WalletPath,
}

impl Failure {
    pub(super) fn claim(&self) -> Claim {
        Claim::Stuck { root: self.root, to: self.payer, what: self.salt, lamports: self.amount, kind: CALL }
    }

    /// Four words in place of the successful transaction digest (Lean stuckClaim).
    pub(super) fn lay(&self, arena: &mut Vec<u64>) -> Root {
        let p = &self.path;
        let opening = p.done.into_iter().chain(p.registry).chain([p.fees, p.inbox, p.vault, p.bond_pool])
            .chain(p.siblings.iter().flat_map(|tree| tree.as_flattened().iter().copied()));
        [put(arena, opening), p.siblings.len() as u64, self.old, self.amount]
    }
}

impl PostedRun {
    /// Replay one instruction with just its paying wallet. Read that wallet
    /// from the ledger immediately before the bounce, then credit the call
    /// in the input image only. The normal walker takes the signature fee.
    /// Errors are propagated. Only execute_sparse_run returning a nonzero
    /// exit on this exact input can produce the witness.
    pub fn failed(chain: &Chain, at: &Ledger, record: &InboxRecordV3, msg: &[u8]) -> Result<Self, String> {
        if record.kind != INBOX_KIND_FORCED_PUBLIC_TX || record.mint != [0; 32] || record.seq != at.inbox {
            return Err("not this posted call".into());
        }
        let to = dg(&record.l2_recipient);
        let Some(Kept::Svm { lamports, token: None, data }) = at.get(&to) else {
            return Err("no paying wallet at the bounce".into());
        };
        if *data != wide(&EMPTY_DATA) {
            return Err("expected a wallet".into());
        }
        let claim = Claim::Stuck { root: at.root(), to, what: dg(&record.payload_hash), lamports: record.amount, kind: CALL };
        Self::failed_at(chain, &claim, msg, *lamports, at.open(&to))
    }

    fn failed_at(chain: &Chain, claim: &Claim, msg: &[u8], old: u64, path: WalletPath) -> Result<Self, String> {
        let &Claim::Stuck { root, to: payer, what: salt, lamports: amount, kind: CALL } = claim else {
            return Err("not a posted call refund".into());
        };
        let m = Message::read(chain, msg)?;
        if dg(&inbox_payload_hash_v3(&HostKeccak256, msg)) != salt || dg(&m.keys[0]) != payer {
            return Err("not this posted call".into());
        }
        if m.keys.len() != 2 || m.read_only != 1 || m.program != 1 || m.accounts != [0]
            || !named(chain).any(|p| p.0 == m.keys[1])
        {
            return Err("expected just the payer and one program of the chain".into());
        }
        let wallet = Kept::Svm { lamports: old, token: None, data: wide(&EMPTY_DATA) };
        if !on_curve(&m.keys[0]) || path.root(&payer, &wallet) != Some(root) {
            return Err("the paying wallet does not open at this crossing".into());
        }
        let credit = |n: u64| n.checked_add(amount).filter(|x| *x < LIMIT).ok_or("call credit overflow");
        credit(path.vault)?;
        let image = Image {
            pubkey: m.keys[0], owner: [0; 32], data: vec![],
            lamports: credit(old)?, executable: false,
        };
        let failure = Failure { root, payer, salt, amount, old, slot: path.slot(), path };
        Self::run(chain, msg, &[image], &Aside::default(), true, Some(Box::new(failure)))
    }

    /// The short versioned header cannot be a legacy CLAIMS_STUCK header.
    /// Carry the pre-credit opening in the existing bounded account field.
    pub fn refund_witness(&self) -> Option<StuckProof> {
        let f = self.failure()?;
        Some(StuckProof {
            data: [*b"SSQBACK1", f.old.to_le_bytes()].concat(),
            message: self.message.clone(), accounts: f.path.to_bytes(), ..Default::default()
        })
    }

    /// Both member and worker replay from the same opening. The claim's root
    /// belongs to the step at BACK, which can follow a tick, draw or deposit.
    pub fn replay_refund(chain: &Chain, claim: &Claim, proof: &StuckProof) -> Result<(u64, Self), String> {
        if !matches!(claim, Claim::Stuck { kind: CALL, lamports: 1.., .. }) || proof.input != 0 || !proof.paths.is_empty() {
            return Err("expected one paid posted call and its wallet opening".into());
        }
        let old = proof.data.strip_prefix(b"SSQBACK1").and_then(|b| b.try_into().ok()).map(u64::from_le_bytes)
            .ok_or("missing posted refund witness")?;
        let path = WalletPath::from_bytes(&proof.accounts).ok_or("invalid refund wallet opening")?;
        Ok((path.inbox, Self::failed_at(chain, claim, &proof.message, old, path)?))
    }

    pub(in super::super) fn instance(&self) -> &Root {
        &self.instance
    }

    pub(super) fn failure(&self) -> Option<&Failure> {
        match &self.act {
            Act::Run(r) => r.failure.as_deref(),
            Act::Assign { .. } => None,
        }
    }

    pub(in super::super) fn failed_call(&self) -> bool {
        self.failure().is_some()
    }
}

impl Evidence<'_> {
    /// Append only after replay and both books accept within their rooms.
    /// Prove the resulting batch in the recursive open room. The returned
    /// pair goes to close_runs.
    pub fn bounce(&self, batch: &mut Batch, record: &InboxRecordV3, msg: &[u8]) -> Result<(usize, PostedRun), StepError> {
        let run = PostedRun::failed(self.chain, batch.ledger(), record, msg)
            .map_err(|_| StepError::Shape("no proved nonzero exit for this posted call"))?;
        if &run.instance != batch.instance() {
            return Err(StepError::Shape("failed call in another instance"));
        }
        self.provable(&run, batch.ledger().slot)?;
        let i = batch.claims().len();
        let mut trial = batch.clone();
        trial.bounce(dg(&record.l2_recipient), record.amount, dg(&record.refund_to), dg(&record.payload_hash))?;
        // The room of the execution proof and that of the step proof are
        // independent. A valid execution cannot enlarge the step proof.
        static OPEN: OnceLock<Result<SemTileCounts, StepError>> = OnceLock::new();
        let open = OPEN.get_or_init(|| super::super::fold::room("open")
            .ok_or(StepError::Shape("missing open step room"))?.counts()).as_ref().map_err(Clone::clone)?;
        if !SemTileCounts::of(&trial.run()?).fits(open) {
            return Err(StepError::Shape("no room for another refund in this step proof"));
        }
        *batch = trial;
        Ok((i, run))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::super::ZERO;
    use crate::solana_squared::solana_key;
    use dsig_solana_wire::{bridge_vault, ledger_run::Crossing};
    use sbpf::insn;

    const VAULT: Address = [0x52; 32];
    const PROGRAM: Address = [0x33; 32];
    const BALANCE: u64 = 1_000_000;

    // Read the payer's lamports from the real invocation buffer. Return
    // zero exactly when credit and fee cancel one another.
    fn code() -> Vec<u64> {
        vec![
            insn::ldxdw(SbpfVersion::V3, 0, 1, 80),
            insn::add64_imm(0, -(BALANCE as i32)),
            insn::exit(),
        ]
    }

    fn case(program: Vec<u64>) -> (Chain, Ledger, InboxRecordV3, Vec<u8>) {
        let payer = ed25519_dalek::SigningKey::from_bytes(&[13; 32]).verifying_key().to_bytes();
        let chain = Chain {
            id: solana_key(&VAULT), assets: Default::default(), bridged: Default::default(),
            profile: BinZkProfile::Common128,
            programs: Programs {
                deployed: vec![(PROGRAM, Program::new(SbpfVersion::V3, program, 0, vec![]))],
                token: TOKEN, rent: RENT, reserved: Reserved::runtime(),
            },
        };
        let ix = evidence::Instruction { program: PROGRAM, accounts: vec![(payer, true, true)], data: vec![7] };
        let msg = evidence::message(&chain, 9, &payer, &[ix]);
        let mut funded = Batch::new(opening(&chain).unwrap().instance(), &Ledger::default());
        funded.deposit(dg(&payer), BALANCE).unwrap();
        let record = InboxRecordV3 {
            seq: funded.ledger().inbox, posted_slot: 3, mint: [0; 32], amount: 5_007, refund_to: [42; 32],
            l2_recipient: payer, decimals: 0, kind: INBOX_KIND_FORCED_PUBLIC_TX,
            payload_hash: inbox_payload_hash_v3(&HostKeccak256, &msg), chain: [0; 32],
        };
        (chain, funded.ledger().clone(), record, msg)
    }

    #[test]
    fn exit_depends_on_the_posted_credit_and_the_wallet_at_the_bounce() {
        let (chain, ledger, record, msg) = case(code());
        let inst = opening(&chain).unwrap().instance();
        let mut batch = Batch::new(inst, &ledger);
        let evidence = Evidence { chain: &chain, first: &ledger, program: sbpf_evidence_book(), room: &room() };

        // A real successful run on the same message goes through the normal
        // evidence book, and cannot be used for a bounce.
        let success = InboxRecordV3 { amount: 5_000, ..record };
        let payer = Image {
            pubkey: record.l2_recipient, owner: [0; 32], data: vec![],
            lamports: BALANCE + success.amount, executable: false,
        };
        let ok = PostedRun::reexecute(&chain, &msg, &[payer], &Aside::default()).unwrap();
        assert_eq!(ok.io().unwrap().exit_code, 0);
        evidence.provable(&ok, ledger.slot).unwrap();
        assert_eq!(PostedRun::failed(&chain, &ledger, &success, &msg).unwrap_err(), "successful exit cannot be refunded");
        assert!(evidence.bounce(&mut batch, &success, &msg).is_err());
        assert!(batch.claims().is_empty());
        let mut tiny = room();
        tiny.activations[25] = 0;
        assert!(matches!(Evidence { room: &tiny, ..evidence }.bounce(&mut batch, &record, &msg),
            Err(StepError::Shape("an execution larger than the room of its proof"))));
        assert!(batch.exits().is_empty());
        assert_eq!(batch.ledger().root(), ledger.root());

        let (i, run) = evidence.bounce(&mut batch, &record, &msg).unwrap();
        assert_eq!(i, 0);
        assert_eq!(run.io().unwrap().exit_code, 7);
        assert!(run.transaction().writes.is_empty());
        assert_eq!(batch.claims(), [Claim::Stuck {
            root: ledger.root(), to: dg(&record.l2_recipient), what: dg(&record.payload_hash),
            lamports: record.amount, kind: CALL,
        }]);
        assert_eq!(batch.exits(), [Crossing::given_back(dg(&record.refund_to), record.amount, record.seq)]);
        let mut expected = ledger.clone();
        expected.inbox += 1;
        assert_eq!(batch.ledger().root(), expected.root());
        // A replay of the same record is stale. It cannot issue a second refund.
        let once = (batch.claims().to_vec(), batch.exits().to_vec(), batch.ledger().root());
        assert!(evidence.bounce(&mut batch, &record, &msg).is_err());
        assert_eq!((batch.claims().to_vec(), batch.exits().to_vec(), batch.ledger().root()), once);
        // Region 17 has four activations in open. The entry after those
        // must be left to the next batch, even when it too would exit 7.
        let mut full = batch.clone();
        let limit = super::super::super::fold::room("open").unwrap().bounces;
        for _ in 1..limit {
            let next = InboxRecordV3 { seq: full.ledger().inbox, ..record };
            evidence.bounce(&mut full, &next, &msg).unwrap();
        }
        let end = full.ledger().root();
        let next = InboxRecordV3 { seq: full.ledger().inbox, ..record };
        assert!(matches!(evidence.bounce(&mut full, &next, &msg),
            Err(StepError::Shape("no room for another refund in this step proof"))));
        assert_eq!((full.ledger().root(), full.claims().len(), full.exits().len()), (end, limit, limit));

        let one = std::slice::from_ref(&run);
        assert!(Stretch::new(&chain, &ledger, ZERO, one, &[ok.claim(ledger.slot)]).is_err());

        // Bypass the typed-claim checks. Alter real advice one field at a
        // time and compare the VM's output with the requested accumulator.
        let make = || Stretch::new(&chain, &ledger, ZERO, one, batch.claims()).unwrap();
        let a = make();
        let at = a.arena[1] as usize * 2;
        let state = a.arena[at + 12] as usize * 2;
        let keys = a.arena[at + 6] as usize * 2;
        let cells = a.arena[keys] as usize * 2;
        let message = a.arena[at + 4] as usize * 2;
        a.execute(evidence.program).unwrap();
        for word in [at + 17, at + 14, at + 15, at + 2, state, state + 9, state + 12, cells + 18, message + 1] {
            let mut altered = make();
            altered.arena[word] ^= 1;
            assert!(altered.execute(evidence.program).is_err(), "accepted mutation at {word}");
        }
        // Keep the successful run's real sparse tape, load, price and
        // message. Supply the matching wallet opening and Stuck digest,
        // but claim that the VM exited with 7. Only its real exit is zero.
        let mut forged = Stretch::new(&chain, &ledger, ZERO, std::slice::from_ref(&ok), &[ok.claim(ledger.slot)]).unwrap();
        let at = forged.arena[1] as usize * 2;
        let mut fake = run.failure().unwrap().clone();
        fake.amount = success.amount;
        let opening = fake.lay(&mut forged.arena);
        forged.arena[at + 12..at + 16].copy_from_slice(&opening);
        forged.arena[at + 17] = 7;
        forged.after = h(ZERO, fake.claim().digest(&inst).unwrap());
        assert!(forged.execute(evidence.program).is_err());

        // The initial program root need not be the root of this bounce.
        let mut second = Batch::new(inst, &ledger);
        second.deposit(dg(&record.l2_recipient), 1).unwrap();
        let at_bounce = second.ledger().root();
        let later = InboxRecordV3 { seq: record.seq + 1, ..record };
        let (_, next) = evidence.bounce(&mut second, &later, &msg).unwrap();
        assert_eq!(next.io().unwrap().exit_code, 8);
        assert!(matches!(second.claims(), [Claim::Stuck { root, .. }] if *root == at_bounce));
        assert!(Stretch::new(&chain, &ledger, ZERO, one, second.claims()).is_err());
    }

    #[test]
    fn fault_and_unsupported_messages_are_not_exits() {
        // A fault while r0 already holds 7 is still not an exit of 7.
        let (chain, ledger, r, msg) = case(vec![
            insn::mov64_imm(0, 7), insn::ldxdw(SbpfVersion::V3, 1, 2, 0), insn::exit(),
        ]);
        let err = PostedRun::failed(&chain, &ledger, &r, &msg).unwrap_err();
        assert!(err.contains("Address") || err.contains("Memory") || err.contains("Fault"), "{err}");
        let mut batch = Batch::new(opening(&chain).unwrap().instance(), &ledger);
        let evidence = Evidence { chain: &chain, first: &ledger, program: sbpf_evidence_book(), room: &room() };
        assert!(evidence.bounce(&mut batch, &r, &msg).is_err());
        assert!(batch.claims().is_empty() && batch.exits().is_empty());
        assert_eq!(batch.ledger().root(), ledger.root());

        // Even a completed 7 cannot stand in for a supported invocation
        // when the program tried to write its own input.
        let (chain, ledger, r, msg) = case(vec![
            insn::mov64_imm(0, 7), insn::stxdw(SbpfVersion::V3, 1, 0, 80), insn::exit(),
        ]);
        let err = PostedRun::failed(&chain, &ledger, &r, &msg).unwrap_err();
        assert_eq!(err, "a failed run that changed its input");
        let (chain, ledger, r, msg) = case(code());
        let absent = InboxRecordV3 { seq: 0, ..r };
        assert_eq!(PostedRun::failed(&chain, &Ledger::default(), &absent, &msg).unwrap_err(),
            "no paying wallet at the bounce");
        assert!(PostedRun::failed(&chain, &ledger, &InboxRecordV3 { amount: u64::MAX, ..r }, &msg).is_err());
        assert!(PostedRun::failed(&chain, &ledger, &InboxRecordV3 { l2_recipient: [2; 32], ..r }, &msg).is_err());
        assert!(PostedRun::failed(&chain, &ledger, &InboxRecordV3 { payload_hash: [0; 32], ..r }, &msg).is_err());
        let ix = evidence::Instruction { program: PROGRAM, accounts: vec![(r.l2_recipient, true, true)], data: vec![] };
        let multi = evidence::message(&chain, 9, &r.l2_recipient, &[ix.clone(), ix]);
        let other = InboxRecordV3 { payload_hash: bridge_vault::inbox_payload_hash_v3(&HostKeccak256, &multi), ..r };
        assert!(PostedRun::failed(&chain, &ledger, &other, &multi).is_err());
    }

    #[test]
    #[ignore = "proves the step, joined execution and closing with the emitted registry"]
    fn closed_nonzero_exit_refunds_the_posted_amount() {
        use super::super::super::{fold::Keys, sbpf_closing::mixed::close_runs};
        let (chain, ledger, record, msg) = case(code());
        let names = opening(&chain).unwrap();
        let inst = names.instance();
        let mut batch = Batch::new(inst, &ledger);
        let evidence = Evidence { chain: &chain, first: &ledger, program: sbpf_evidence_book(), room: &room() };
        let run = evidence.bounce(&mut batch, &record, &msg).unwrap();
        assert_eq!(run.1.io().unwrap().exit_code, 7);
        // The registered open room includes region 17. Small has no bounces.
        let step = batch.proving_tape().prove_child("open", [14; 32]).unwrap();
        let sem = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm");
        let keys = Keys::read(&sem.join("verifier")).unwrap();
        let mut seed = 14;
        let (closed, left) = close_runs(&keys, &evidence, &inst, batch.claims(), step, &[run], || {
            seed += 1;
            [seed; 32]
        }).unwrap();
        assert!(left.is_empty() && closed.claims.is_empty());
        assert_eq!(closed.statement().outs[1..5], ZERO);
        assert_eq!(closed.statement().settled_root, batch.ledger().root());
        assert_eq!(closed.exits, [Crossing::given_back(dg(&record.refund_to), record.amount, record.seq)]);
        use super::super::super::closed::{custody::leaf_of, custody_span::{CustodySpan, CustodySpanBook, custody_span_room}};
        let expected = bridge_vault::exit_v3_root(&HostKeccak256, &VAULT, &[leaf_of(&closed.exits[0])]);
        // The preceding native deposit funded the paying wallet.
        let previous = bridge_vault::inbox_chain_link_v3(
            &HostKeccak256, &[0; 32], 0, 1, &[0; 32], BALANCE,
            &record.l2_recipient, &record.l2_recipient, 0, 0, &[0; 32],
        );
        let span_of = |mut r: InboxRecordV3| {
            r.chain = bridge_vault::inbox_chain_link_v3(
                &HostKeccak256, &previous, r.seq, r.posted_slot, &r.mint, r.amount,
                &r.refund_to, &r.l2_recipient, r.kind, r.decimals, &r.payload_hash,
            );
            CustodySpan::new(closed.clone(), VAULT, names, &ledger, vec![r], previous, r.posted_slot)
        };
        let span = span_of(record).unwrap();
        let book = CustodySpanBook::read(&sem, &keys).unwrap();
        let exec = book.run(&keys, &span).unwrap();
        assert!(SemTileCounts::of(&exec).fits(&custody_span_room()));
        let statement = span.statement();
        assert_eq!(statement.proved_committee_root, [0; 32]);
        assert_eq!(statement.consumed_to, ledger.inbox + 1);
        assert_eq!(statement.exits_count, 1);
        assert_eq!(statement.exits_sol_total, record.amount);
        assert_eq!(statement.exits_merkle_root, expected);
        assert!(span_of(InboxRecordV3 { refund_to: record.l2_recipient, ..record }).is_err());
        assert!(span_of(InboxRecordV3 { amount: record.amount - 1, ..record }).is_err());
    }
}
