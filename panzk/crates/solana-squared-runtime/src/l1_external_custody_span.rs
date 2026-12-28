// SPDX-License-Identifier: AGPL-3.0-or-later
//! Multi-batch (`1..=64`) folded/closed custody span settlement over one `LastProof`
//! (`SolanaLift.Vault.Clean` + `solift/last-proof-custody-span` + `3,600 B` v1 direct staging).
//!
//! A single `LastProof` of `custodySpanBook` (`PanZk.Zkvm.SolanaSquaredBook.SettleV3Span*`)
//! proves `1..=64` consecutive L2 batches (with `ClosingBook` legs already discharged) and
//! settles them through `VaultClient::settle_custody_span` in one `OP_SETTLE`.

use super::*;
use crate::l1::last_proof::{LastProof, LastProver};
use panzk_zkvm::solana_squared::step::closed::custody_span::{CustodySpan, CustodySpanBook, SPAN_OPENING, custody_span_room};
use panzk_zkvm::solana_squared::step::fold::Keys as FoldKeys;

/// What a prover of spans keeps: the span book over the registry of keys, and the circuit of its last proof.
pub struct CustodySpanProver {
    pub book: &'static CustodySpanBook,
    pub keys: FoldKeys,
    pub last: LastProver,
}

impl CustodySpanProver {
    /// Of the emitted files: the book and the registry in `sem_vm`, the circuit's rows and its plan in `last_proof`
    /// (`scripts/emit-all solift/last-proof-custody-span`). `program` is the address of `last_proof_span.so`.
    pub fn read(sem_vm: &std::path::Path, last_proof: &std::path::Path, program: Address) -> Result<Self, String> {
        let file = |name: &str| std::fs::read(last_proof.join(name)).map_err(|e| format!("{}: {e}", last_proof.join(name).display()));
        let plan = String::from_utf8(file("wired-19.plan")?).map_err(|e| format!("wired-19.plan: {e}"))?;
        let keys = FoldKeys::read(&sem_vm.join("verifier"))?;
        let book = CustodySpanBook::read(sem_vm, &keys)?;
        let last = LastProver::new(&plan, &file("last_proof_span.rows")?, program)?;
        let named = String::from_utf8(file("last_proof_span.name")?).map_err(|e| format!("last_proof_span.name: {e}"))?;
        if named.trim() != hex::encode(last.circuit_name()) {
            return Err("last_proof_span.name and last_proof_span.rows are of two circuits: emit them again".into());
        }
        Ok(CustodySpanProver { book, keys, last })
    }
}

impl<R: L1Rpc> VaultClient<R> {
    /// Produce a reusable receipt input for this vault. The plan, circuit and
    /// verifier travel together, including when the span is a secondary tier.
    pub fn prove_custody_span(
        &self,
        frame: &clean::Frame,
        span: &CustodySpan,
        book: &'static CustodySpanBook,
        keys: &FoldKeys,
        prover: &LastProver,
        entropy: [u8; 32],
    ) -> Result<LastProof, String> {
        if frame.statement.instance_id != self.vault_address || span.statement() != frame.statement {
            return Err("custody span statement does not match this settlement frame".into());
        }
        let programs = &self.settings()?.programs;
        programs.validate_batch_keys()?;
        if !programs.batch_keys().any(|pair| pair == prover.settle_key()) {
            return Err("unregistered custody span prover".into());
        }
        let wire = book.prove_last_wire(keys, span, SPAN_OPENING, &custody_span_room(), entropy)
            .map_err(|e| format!("custody span proof: {e:?}"))?;
        let streams = wire.streams().map_err(|e| format!("custody span streams: {e:?}"))?;
        drop(wire);
        let proof = prover.prove(&streams)?;
        if !proof.bytes.starts_with(&frame.bytes()) || proof.bytes.get(256..312) != Some(&[0; 56]) {
            return Err("custody span proof says a different statement".into());
        }
        Ok(proof)
    }

    /// Upload, check and settle the span. A retry uses the same bytes and
    /// the same verifier accounts even after a partial upload or a lost reply.
    pub fn settle_custody_span(&self, frame: &clean::Frame, proof: &LastProof) -> Result<u64, String> {
        self.verify_and_settle_at(frame, &proof.bytes, proof.state, None, Some((proof.program, proof.circuit)))
    }
}

#[cfg(all(test, feature = "litesvm-backend"))]
mod tests {
    use super::*;
    use crate::cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
    use crate::vault_program;
    use clean::{ExitLeaf, Kind};
    use dsig_lastproof::circuit::{Circuit, Gate};
    use dsig_solana_wire::bridge_vault::InboxRecordV3;
    use dsig_solana_wire::claim_run::dg;
    use dsig_solana_wire::ledger_run::Crossing;
    use panzk_zkvm::solana_squared::fission::{Ask, Pool, PoolKey, Rate, Terms};
    use panzk_zkvm::solana_squared::fission_child;
    use panzk_zkvm::solana_squared::step::closed::custody::{Approval, leaf_of, opening};
    use panzk_zkvm::solana_squared::step::closed::custody_span::{CustodySpan, CustodySpanBook, fold_children};
    use panzk_zkvm::solana_squared::step::closing::{ProvenLeg, Shown, closing_book};
    use panzk_zkvm::solana_squared::step::fold::Keys as FoldKeys;
    use panzk_zkvm::solana_squared::step::{Auth, Batch, Keys as Signers, LIMIT, Moves, StepError, StepLeg, Transaction, l1_asset, tx_of};
    use panzk_zkvm::verifier_machine::Descriptor;
    use std::time::Instant;

    const ZERO: [u64; 4] = [0; 4];

    const DATA_ROOT: [u8; 32] = [0x42; 32];
    const CHAIN_DIGEST: [u8; 50] = [0x21; 50];

    struct SpanFixture {
        prover: LastProver,
        verifier: Vec<u8>,
        book: &'static CustodySpanBook,
        keys: FoldKeys,
        cpmm_desc: Descriptor,
    }

    // The eight word checks are precisely the rowCompare operations emitted for
    // the pinned header in CustodySpanRoom. Compare with the loaded state book,
    // independently of the sidecar and of the name/cap checks on the ELF.
    #[test]
    fn custody_span_artifact_pins() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm");
        let keys = FoldKeys::read(&dir.join("verifier")).unwrap();
        let book = CustodySpanBook::read(&dir, &keys).unwrap();
        let c = Circuit::read(&read_lp("last_proof_span.rows")).unwrap();
        assert_eq!(c.k, 19);
        let plan = String::from_utf8(read_lp("wired-19.plan")).unwrap();
        assert_eq!(dsig_lastproof::prover::Plan::read(&plan).unwrap().k, c.k);
        let state = plan.lines().nth(2).unwrap().strip_prefix("calls 3 state ").unwrap();
        assert!(state.parse::<usize>().unwrap() >= S_WORK);
        assert!(read_lp("last_proof_span.so").starts_with(b"\x7fELF"));
        assert_eq!(hex::decode(String::from_utf8(read_lp("last_proof_span.name")).unwrap().trim()).unwrap().len(), 32);
        let program = book.program();
        let registry = std::fs::read_to_string(dir.join("verifier/keys.txt")).unwrap();
        assert_eq!(registry.trim(), keys.digest().map(|w| w.to_string()).join(" "));
        // An actual entry-9 run checks this registry against the constants
        // in the book, in custody_span_checks_force_window_approval_and_refusals.
        let digest = std::fs::read_to_string(dir.join("solana_squared_custody_span.digest")).unwrap();
        assert_eq!(hex::encode(program.book_digest()), digest.trim());
        let header = c.statement[0] - 15;
        let order: Vec<_> = (15..19).chain(4..8).chain(11..15).chain(19..39).map(|i| header + i).collect();
        assert_eq!(c.statement, order);
        let pinned = |i: u32, kappa| {
            let addr = [0, 0, c.streams[0].at[i as usize], 0];
            assert!(c.gates.contains(&Gate { kappa, addr, cm: true, ..Gate::default() }), "unpinned word {i}");
        };
        let kind = program.hash_kind();
        let words = program.book_digest().chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap()))
            .chain([u64::from(kind.domain_byte()), kind.rounds() as u64]);
        for (i, word) in (header - 8..header).zip(words) {
            pinned(i, word);
        }
        for (i, word) in [(0, 9), (1, 0), (2, 0), (3, 1 << 32), (10, 0)] {
            pinned(header + i, word);
        }
        // SemTraceShape::write_statement_words follows the 39 run words:
        // one region count, one lane width per region, five layout words,
        // then the exact tile counts. This includes the refund scan at 18
        // even though the recording batch contains a plain deposit.
        let room = custody_span_room();
        let shape = header + 39;
        let regions = room.activations.len() as u32;
        assert_eq!(regions, 19);
        assert_eq!(program.regions()[18].name, "ssq_span_returned");
        pinned(shape, regions as u64);
        pinned(shape + regions + 5, 1);
        let tiles = shape + regions + 6;
        for (i, count) in room.activations.iter().chain([&room.arena_words, &room.hash_ops]).enumerate() {
            pinned(tiles + i as u32, *count as u64);
        }
    }

    fn read_lp(name: &str) -> Vec<u8> {
        let at = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/dsig-lastproof/artifacts").join(name);
        std::fs::read(&at).unwrap_or_else(|e| panic!("{}: {e} (scripts/emit-all solift/last-proof-custody-span)", at.display()))
    }

    fn load_fixture(program: Address) -> SpanFixture {
        let sem_vm = Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm");
        let rows = read_lp("last_proof_span.rows");
        let plan_text = String::from_utf8(read_lp("wired-19.plan")).unwrap();
        let prover = LastProver::new(&plan_text, &rows, program).unwrap();
        let verifier = read_lp("last_proof_span.so");
        assert_eq!(
            hex::encode(prover.circuit_name()),
            String::from_utf8(read_lp("last_proof_span.name")).unwrap().trim(),
            "last_proof_span.name matches circuit key"
        );
        assert!(
            { let cap = prover.commitment(); verifier.windows(cap.len()).any(|w| w == cap) },
            "last_proof_span.so embeds circuit cap"
        );
        let keys = FoldKeys::read(&sem_vm.join("verifier")).unwrap();
        let book = CustodySpanBook::read(&sem_vm, &keys).unwrap();
        let cpmm_path = sem_vm.join("verifier/cpmm/verifier.desc");
        let cpmm_desc = Descriptor::from_bytes(&std::fs::read(&cpmm_path).unwrap()).unwrap();
        SpanFixture { prover, verifier, book, keys, cpmm_desc }
    }

    fn fetch_records(l: &InMemoryLiteSvmL1, from: u64, to: u64) -> Vec<InboxRecordV3> {
        (from..to)
            .map(|i| l.inbox_record(i).unwrap())
            .map(|r| InboxRecordV3 {
                seq: r.seq,
                posted_slot: r.posted_slot,
                mint: r.mint,
                amount: r.amount,
                refund_to: r.refund,
                l2_recipient: r.recipient,
                kind: r.kind as u32,
                decimals: r.decimals,
                payload_hash: vault::inbox_payload_hash_v3(&HostKeccak256, &r.payload),
                chain: r.chain,
            })
            .collect()
    }

    fn approve(span: CustodySpan, members: &[Signers; 3], nonce: u64) -> CustodySpan {
        let m = span.signs([0; 32], &DATA_ROOT, nonce);
        let approval = Approval {
            threshold: 2,
            members: vec![
                (members[0].vk(), Some(members[0].sign(nonce, &m).unwrap())),
                (members[1].vk(), None),
                (members[2].vk(), Some(members[2].sign(nonce, &m).unwrap())),
            ],
            nonce,
        };
        span.approved([0; 32], DATA_ROOT, approval).unwrap()
    }

    fn committee_root(members: &[Signers; 3]) -> [u8; 32] {
        Approval {
            threshold: 2,
            members: members.iter().map(|k| (k.vk(), None)).collect(),
            nonce: 0,
        }
        .root()
        .unwrap()
    }

    struct Measured {
        total_txs: usize,
        stage_writes: usize,
        total_cu: u64,
        fees_lamports: u64,
    }

    fn settle_and_measure(
        label: &str,
        batches: usize,
        l: &InMemoryLiteSvmL1,
        decider_id: &Address,
        frame: &clean::Frame,
        proof: &LastProof,
    ) -> Measured {
        let start = l.head().unwrap();
        let payer_pk = l.payer().unwrap().pubkey();
        let spent_before = l.rpc.spent(decider_id).len();
        let fees_before = l.rpc.fees_paid(&payer_pk);
        let settle_cu = l.settle_custody_span(frame, proof).unwrap();
        let fees_lamports = l.rpc.fees_paid(&payer_pk) - fees_before;
        let ran_txs: Vec<_> = l.rpc.spent(decider_id).into_iter().skip(spent_before).collect();
        let ran: Vec<_> = ran_txs.iter().flat_map(|tx| tx.ops.iter().copied()).collect();
        let stage_writes = ran.iter().filter(|&&(op, _)| op == OP_STAGE_WRITE).count();
        let stage_cu: u64 = ran.iter().filter(|&&(op, _)| op >= OP_STAGE_OPEN).map(|&(_, cu)| cu).sum();
        let verify_cu: u64 = ran.iter().filter(|&&(op, _)| op < OP_STAGE_OPEN && op != 2).map(|&(_, cu)| cu).sum();
        let verify_ops: Vec<_> = ran.iter().copied().filter(|&(op, _)| op < OP_STAGE_OPEN && op != 2).collect();
        // spent(program) includes every successful transaction. Only ops is
        // filtered. Sum transaction units once, including setup and all closes.
        let total_txs = ran_txs.len();
        let verifier_txs = ran_txs.iter().filter(|tx| !tx.ops.is_empty()).count();
        let total_cu: u64 = ran_txs.iter().map(|tx| tx.units).sum();
        // A 48-close bundle can truncate the 10 kB transaction log. Count
        // settlements by the vault counter and closes by their actual accounts.
        let end = l.head().unwrap();
        assert_eq!(end.batch, start.batch + 1);
        let settled = l.vault_data().unwrap();
        assert!(l.settle_custody_span(frame, proof).unwrap_err().contains("not current"));
        assert_eq!(l.vault_data().unwrap(), settled, "a retry must not settle twice");
        let inbox: Vec<_> = (start.consumed..end.consumed).map(|i| l.record(vault::INBOX_V3_SEED, i)).collect();
        let closes = l.rpc.accounts(&inbox).unwrap().iter().filter(|a| a.is_none()).count();
        assert_eq!(closes, batches);
        assert_eq!(verify_ops.iter().map(|x| x.0).collect::<Vec<_>>(), [0, 1, 3]);
        assert!(verify_ops.iter().all(|&(_, cu)| (1..=1_400_000).contains(&cu)));
        assert_eq!(ran.iter().filter(|x| x.0 == 2).count(), 1, "verifier returned the receipt rent");
        assert_eq!(fees_lamports, ran_txs.iter().map(|tx| tx.fee).sum::<u64>());
        assert_eq!(stage_writes, proof.bytes.len().div_ceil(WRITE_SIZE));
        eprintln!(
            "CustodySpan {label} (LiteSVM, B={batches}, proof={} B, WRITE_SIZE={WRITE_SIZE}): \
             total_txs={total_txs} ({:.2} tx/batch, stage_writes={stage_writes}, verifier_txs={verifier_txs}, settle_txs=1, closes={closes}), \
             stage_cu={stage_cu}, verify_cu={verify_cu} (verify_ops={verify_ops:?}), settle_cu={settle_cu}, \
             total_cu={total_cu} ({} CU/batch), fees_lamports={fees_lamports} ({} lamports/batch)",
            proof.bytes.len(),
            total_txs as f64 / batches as f64,
            total_cu / batches as u64,
            fees_lamports / batches as u64,
        );
        Measured { total_txs, stage_writes, total_cu, fees_lamports }
    }

    fn reject_corruption(l: &InMemoryLiteSvmL1, frame: &clean::Frame, proof: &LastProof, all_words: bool) {
        let bytes = &proof.bytes;
        let before = l.vault_data().unwrap();
        if all_words {
            for word in 0..32 {
                let mut bad = bytes.to_vec();
                bad[8 * word] ^= 1;
                let err = l.verify_external(&bad, proof.state, false).unwrap_err();
                // The driver rejects a different vault before allocating the stage.
                let expected = if word < 4 { "invalid statement" } else { "verifier phase" };
                assert!(err.contains(expected), "word {word}: {err}");
            }
        }
        let reject = |bad: &LastProof, why: &str| {
            let err = l.settle_custody_span(frame, bad).unwrap_err();
            assert!(err.contains(why), "{err}");
        };
        for i in [256, 311] {
            let mut bad = proof.clone();
            bad.bytes[i] ^= 1;
            reject(&bad, "invalid statement");
        }
        let mut wrong_program = proof.clone();
        wrong_program.program[0] ^= 1;
        reject(&wrong_program, "unapproved batch verifier");
        let mut wrong_circuit = proof.clone();
        wrong_circuit.circuit[0] ^= 1;
        reject(&wrong_circuit, "unapproved batch verifier");
        reject(&LastProof { state: 0, ..proof.clone() }, "invalid statement");
        for offset in [312, bytes.len() / 2, bytes.len() - 1] {
            let mut bad = proof.clone();
            bad.bytes[offset] ^= 1;
            let err = l.settle_custody_span(frame, &bad).unwrap_err();
            assert!(err.contains("verifier phase"), "byte {offset}: {err}");
        }
        assert_eq!(l.vault_data().unwrap(), before);
        eprintln!("Rejected {} statement mutations and 3 one-byte proof corruptions, vault unchanged", if all_words { 32 } else { 0 });
    }

    fn boot_vault(committee: [u8; 32]) -> (tempfile::TempDir, NetworkManifest, InMemoryLiteSvmL1, SpanFixture) {
        let dir = tempfile::tempdir().unwrap();
        let mut made = generate_cluster_configs(&KeygenOptions {
            pool: false,
            custody: true,
            execution: L1ExecutionKind::in_room(format!("small:{}", hex::encode([7; 32]))),
            max_rounds: 1,
            max_seqs: 2,
            ticket_bits: 0,
            tickets: 0,
            relays: Some(0),
            ..KeygenOptions::new(dir.path().join("net"))
        })
        .unwrap();
        let m = &mut made.manifest;
        m.qax_roster_root_hex = hex::encode(committee);
        let p = m.custody.as_mut().unwrap();
        let fx = load_fixture(p.decider);
        (p.batch_circuit, p.escape_circuit, p.epoch_key_hash) = (fx.prover.circuit_name(), [0xE3; 32], [0x5E; 32]);
        let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(&fx.verifier)).unwrap();
        (dir, made.manifest, l, fx)
    }

    /// Proves and settles (1) a 1-batch custody span (plus adversarial mutations) and
    /// (2) an 8-batch folded span containing a `ClosingBook`-discharged CPMM `ProvenLeg` swap,
    /// recording exact LiteSVM `(txs, CU, lamports)` for both.
    #[test]
    #[ignore = "proves 2^19 CustodySpan LastProofs for 1-batch and 8-batch ClosingBook spans: 40 GB"]
    fn custody_span_settles_01_and_08_closed_batches() {
        let members = [31, 32, 33].map(|s| Signers::new([s; 32]));
        let (_dir, m, l, fx) = boot_vault(committee_root(&members));
        let decider_id = m.custody.as_ref().unwrap().decider;
        let v = l.vault_address;
        let payer = l.payer().unwrap().pubkey().to_bytes();
        let names = opening(&v, CHAIN_DIGEST);
        let inst = names.instance();
        let mint = m.dregg_mint().unwrap();
        let source = associated_token_address(&payer, &mint);
        l.rpc.give_dregg(&m, &payer, 5_000_000).unwrap();

        // === Part 1: 1-batch CustodySpan (deposit + exit + committee approval + adversarial checks) ===
        let buyer = Signers::new([11; 32]);
        let pre_ledger = m.genesis_ledger().unwrap();
        let buyer_addr = panzk_zkvm::solana_squared::step::home_of(&buyer.vk(), None, &ZERO, 0);
        l.enqueue(Kind::Deposit, ledger_run::bytes(&buyer_addr), 2_000_000, None, &[], None).unwrap();
        let rec0 = fetch_records(&l, 0, 1);
        let prev_chain_1 = rec0[0].chain;

        let mut b0 = Batch::new(inst, &pre_ledger);
        b0.register(buyer.vk()).unwrap();
        let created = b0.create(buyer.vk(), None, ZERO, 0).unwrap();
        assert_eq!(created, buyer_addr);
        b0.deposit_back(buyer_addr, 2_000_000, dg(&rec0[0].refund_to)).unwrap();
        let exit0 = Crossing::value(dg(&payer), 100_000);
        let tx0 = tx_of(&[1, 0, 0, 0], &[exit0], [buyer_addr].into_iter());
        let mv0 = Moves::lamports(-100_005);
        let sig0 = buyer.sign(0, &b0.leg_digest(&tx0, &buyer_addr, &ZERO, &mv0).unwrap()).unwrap();
        b0.transaction(&Transaction {
            salt: [1, 0, 0, 0],
            legs: vec![StepLeg { key: buyer_addr, commitment: ZERO, moves: mv0, auth: Auth::Signed(sig0) }],
            exits: vec![exit0],
            fee: 5,
            ..Transaction::default()
        })
        .unwrap();
        let (child1, ledger_after_1) = b0.prove_child("open", [1; 32]).unwrap();
        let head0 = l.head().unwrap();
        let leaves1: Vec<ExitLeaf> = child1.exits.iter().map(leaf_of).collect();
        let post1 = ledger_run::bytes(&ledger_after_1.root());
        let frame1 = l.frame_to_sign(&head0, post1, &leaves1, 1, None).unwrap();
        let raw_span1 = CustodySpan::new(child1.clone(), v, names, &pre_ledger, rec0, [0; 32], frame1.statement.l1_ref_slot).unwrap();
        // Without committee approval, non-deposit actions must be refused by `custodySpanBook`.
        assert!(matches!(fx.book.run(&fx.keys, &raw_span1), Err(StepError::Refused)), "non-deposit span without committee must be refused");
        let span1 = approve(raw_span1, &members, 0);
        assert_eq!(span1.statement(), frame1.statement);

        let clock = Instant::now();
        let proof1 = l.prove_custody_span(&frame1, &span1, fx.book, &fx.keys, &fx.prover, [5; 32]).unwrap();
        eprintln!("{:.1?}: 1-batch CustodySpan LastProof = {} bytes", clock.elapsed(), proof1.bytes.len());

        reject_corruption(&l, &frame1, &proof1, true);
        let m1 = settle_and_measure("1-batch", 1, &l, &decider_id, &frame1, &proof1);
        let head1 = l.head().unwrap();
        assert_eq!((head1.state, head1.consumed, head1.batch), (post1, 1, 1));
        l.claim_exit(0, &leaves1, 0, None).unwrap();

        // === Part 2: 8-batch folded span WITH a ClosingBook-discharged CPMM ProvenLeg swap ===
        let terms = Terms { fee: Rate { parts: 30, cap: LIMIT }, transfer: Rate { parts: 100, cap: 5_000 } };
        let pool0 = Pool { lamports: 1_000_000, tokens: 3_000_000, fees: 11, withheld: 5 };
        // Peek the mint's decimals from the SPL token account on L1.
        let decimals = l.account(&mint.into()).unwrap().unwrap().data[44];
        let token_asset = l1_asset(&dg(&mint), decimals);
        let pool_key = PoolKey { terms, asset: token_asset };
        let market = fission_child::key_of(&pool_key, fx.cpmm_desc.digest());
        let pool_addr = panzk_zkvm::solana_squared::step::home_of(&market.vk(), None, &pool0.commitment(), 0);

        // Enqueue inbox records 1..9 (8 records: pool SOL, pool SPL, and 6 buyer SOL deposits).
        l.enqueue(Kind::Deposit, ledger_run::bytes(&pool_addr), pool0.holds()[0], None, &[], None).unwrap();
        l.enqueue(Kind::Deposit, ledger_run::bytes(&pool_addr), pool0.holds()[1], None, &[], Some((mint, source))).unwrap();
        for _ in 0..6 {
            l.enqueue(Kind::Deposit, ledger_run::bytes(&buyer_addr), 50_000, None, &[], None).unwrap();
        }
        let recs8 = fetch_records(&l, 1, 9);
        let head1 = l.head().unwrap();

        let mut cur_ledger = ledger_after_1.clone();
        let mut children8 = Vec::with_capacity(8);
        // Track per-batch (prev_root, post_root, inbox_after, exits) for batches 0..=8 so we can
        // also verify C3 `VaultClient::settled_with` multi-batch outbox resolution end-to-end.
        let mut batch_history: Vec<([u8; 32], [u8; 32], u64, Vec<Exit>)> = vec![(
            ledger_run::bytes(&pre_ledger.root()),
            post1,
            1,
            child1.exits.iter().map(Exit::of).collect(),
        )];

        // Batch 0 of 8 (seq 1, `open`): register bridge mint + CPMM market, create pool, fund pool SOL+SPL.
        let mut b = Batch::new(inst, &cur_ledger);
        b.register_bridge(dg(&mint), decimals).unwrap();
        b.register(market.vk()).unwrap();
        let created_pool = b.create(market.vk(), None, pool0.commitment(), 0).unwrap();
        assert_eq!(created_pool, pool_addr);
        b.deposit_back(pool_addr, pool0.holds()[0], dg(&recs8[0].refund_to)).unwrap();
        assert!(b.tokens(pool_addr, pool0.holds()[1], dg(&recs8[1].refund_to), dg(&mint), decimals).unwrap());
        let (c0, next_l) = b.prove_child("open", [20; 32]).unwrap();
        batch_history.push((ledger_run::bytes(&cur_ledger.root()), ledger_run::bytes(&next_l.root()), next_l.inbox, vec![]));
        children8.push(c0);
        cur_ledger = next_l;

        // Batch 1 of 8 (seq 2, `small` + `ClosingBook` discharge): buyer swaps 10,000 lamports on the CPMM!
        let mut b = Batch::new(inst, &cur_ledger);
        b.deposit_back(buyer_addr, 50_000, dg(&recs8[2].refund_to)).unwrap();
        let (swap_out, cpmm_proof) = fission_child::prove(&pool_key, &pool0, &[Ask { sell: false, amount: 10_000, least: 1 }], [21; 32]).unwrap();
        let leg_proof = ProvenLeg { key: market.clone(), shape: fx.cpmm_desc.clone(), proof: cpmm_proof };
        let tx_swap = tx_of(&[2, 0, 0, 0], &[], [buyer_addr, pool_addr].into_iter());
        let buyer_mv = Moves { lamports: -swap_out.gained[0], asset: token_asset, amount: -swap_out.gained[1] };
        let pool_mv = Moves { lamports: swap_out.gained[0], asset: token_asset, amount: swap_out.gained[1] };
        let buyer_sig = buyer.sign(1, &b.leg_digest(&tx_swap, &buyer_addr, &ZERO, &buyer_mv).unwrap()).unwrap();
        b.transaction(&Transaction {
            salt: [2, 0, 0, 0],
            legs: vec![
                StepLeg { key: buyer_addr, commitment: ZERO, moves: buyer_mv, auth: Auth::Signed(buyer_sig) },
                StepLeg { key: pool_addr, commitment: swap_out.after.commitment(), moves: pool_mv, auth: Auth::Claimed },
            ],
            ..Transaction::default()
        })
        .unwrap();
        assert_eq!(b.claims().len(), 1, "CPMM pool leg produces 1 claim");
        let swap_claim = b.claims()[0].clone();
        let (raw_c1, next_l) = b.prove_child("small", [22; 32]).unwrap();
        // Verify CustodySpan refuses an undischarged child with nonzero claims!
        assert!(matches!(
            CustodySpan::new(raw_c1.clone(), v, names, &cur_ledger, vec![recs8[2].clone()], recs8[1].chain, head1.slot + 100),
            Err(e) if e.contains("zero claims")
        ));
        // Discharge the CPMM claim via ClosingBook!
        let closed_c1 = closing_book()
            .prove_child(&inst, &fx.keys, &raw_c1, &[Shown::Proven(&swap_claim, &leg_proof)], [23; 32])
            .unwrap();
        assert!(closed_c1.claims.is_empty(), "ClosingBook discharged the CPMM leg");
        batch_history.push((ledger_run::bytes(&cur_ledger.root()), ledger_run::bytes(&next_l.root()), next_l.inbox, vec![]));
        children8.push(closed_c1);
        cur_ledger = next_l;

        // Batch 2 of 8 (seq 3, `small`): deposit + early SOL exit (10,000 lamports) so exits span
        // multiple batches (batch seq 3 at leaf 0, batch seq 8 at leaves 1..2) inside one joined exit tree.
        let mut b = Batch::new(inst, &cur_ledger);
        b.deposit_back(buyer_addr, 50_000, dg(&recs8[3].refund_to)).unwrap();
        let exit_early = Crossing::value(dg(&payer), 10_000);
        let tx_early = tx_of(&[3, 0, 0, 0], &[exit_early], [buyer_addr].into_iter());
        let mv_early = Moves::lamports(-10_005);
        let sig_early = buyer.sign(2, &b.leg_digest(&tx_early, &buyer_addr, &ZERO, &mv_early).unwrap()).unwrap();
        b.transaction(&Transaction {
            salt: [3, 0, 0, 0],
            legs: vec![StepLeg { key: buyer_addr, commitment: ZERO, moves: mv_early, auth: Auth::Signed(sig_early) }],
            exits: vec![exit_early],
            fee: 5,
            ..Transaction::default()
        })
        .unwrap();
        let (c2, next_l) = b.prove_child("small", [30; 32]).unwrap();
        batch_history.push((
            ledger_run::bytes(&cur_ledger.root()),
            ledger_run::bytes(&next_l.root()),
            next_l.inbox,
            vec![Exit::of(&exit_early)],
        ));
        children8.push(c2);
        cur_ledger = next_l;

        // Batches 3..6 of 8 (seqs 4..=7, `small`): 4 consecutive batches consuming inbox deposits 5..8.
        for i in 1..5usize {
            let mut b = Batch::new(inst, &cur_ledger);
            b.deposit_back(buyer_addr, 50_000, dg(&recs8[3 + i].refund_to)).unwrap();
            b.tick();
            let (ci, next_l) = b.prove_child("small", [30 + i as u8; 32]).unwrap();
            batch_history.push((ledger_run::bytes(&cur_ledger.root()), ledger_run::bytes(&next_l.root()), next_l.inbox, vec![]));
            children8.push(ci);
            cur_ledger = next_l;
        }

        // Batch 7 of 8 (seq 8, `open`): withdraw 25,000 lamports AND 1,000 swapped SPL tokens back to Solana!
        let mut b = Batch::new(inst, &cur_ledger);
        let exit_sol = Crossing::value(dg(&payer), 25_000);
        let exit_tok = Crossing::token_back(dg(&payer), 1_000, decimals, dg(&mint));
        let tx_out = tx_of(&[9, 0, 0, 0], &[exit_sol, exit_tok], [buyer_addr].into_iter());
        let mv_out = Moves { lamports: -25_005, asset: token_asset, amount: -1_000 };
        let sig_out = buyer.sign(3, &b.leg_digest(&tx_out, &buyer_addr, &ZERO, &mv_out).unwrap()).unwrap();
        b.transaction(&Transaction {
            salt: [9, 0, 0, 0],
            legs: vec![StepLeg { key: buyer_addr, commitment: ZERO, moves: mv_out, auth: Auth::Signed(sig_out) }],
            exits: vec![exit_sol, exit_tok],
            fee: 5,
            ..Transaction::default()
        })
        .unwrap();
        let (c7, ledger_after_8) = b.prove_child("open", [37; 32]).unwrap();
        // This last child consumes nothing. Like Head::frame and the book,
        // keep the cursor but zero the chain word, even after nonzero links.
        assert_ne!(recs8[7].chain, [0; 32]);
        let no_deposit = CustodySpan::new(c7.clone(), v, names, &cur_ledger, vec![], recs8[7].chain, head1.slot).unwrap();
        assert_eq!(no_deposit.statement().consumed_inbox_chain, [0; 32]);
        assert_eq!(no_deposit.statement().consumed_to, cur_ledger.inbox);
        batch_history.push((
            ledger_run::bytes(&cur_ledger.root()),
            ledger_run::bytes(&ledger_after_8.root()),
            ledger_after_8.inbox,
            vec![Exit::of(&exit_sol), Exit::of(&exit_tok)],
        ));
        children8.push(c7);

        let clock = Instant::now();
        let root8 = fold_children(&inst, &fx.keys, children8, 50).unwrap();
        assert!(root8.claims.is_empty());
        assert_eq!((root8.deposits.len(), root8.exits.len()), (8, 3));

        let leaves8: Vec<ExitLeaf> = root8.exits.iter().map(leaf_of).collect();
        let post8 = ledger_run::bytes(&ledger_after_8.root());
        let frame8 = l.frame_to_sign(&head1, post8, &leaves8, 9, None).unwrap();
        let span8 = approve(
            CustodySpan::new(root8, v, names, &ledger_after_1, recs8, prev_chain_1, frame8.statement.l1_ref_slot).unwrap(),
            &members,
            1,
        );
        assert_eq!(span8.statement(), frame8.statement);
        let proof8 = l.prove_custody_span(&frame8, &span8, fx.book, &fx.keys, &fx.prover, [6; 32]).unwrap();
        eprintln!("{:.1?}: 8-batch ClosingBook+Fold CustodySpan LastProof = {} bytes", clock.elapsed(), proof8.bytes.len());

        reject_corruption(&l, &frame8, &proof8, false);
        let m8 = settle_and_measure("8-batch+ClosingBook", 8, &l, &decider_id, &frame8, &proof8);
        let head2 = l.head().unwrap();
        assert_eq!((head2.state, head2.consumed, head2.batch), (post8, 9, 2));
        // C3: resolve per-batch exits through `VaultClient::settled_with` when 1 settlement
        // covers 8 batches (seqs 1..=8 -> outbox 1): batch 3 owns leaf 0, batch 8 owns leaves 1..3,
        // and intermediate batch 4 has no exits.
        let read_batch = |n: u64| {
            let (prev, post, inbox, exits) = batch_history
                .get(n as usize)
                .ok_or_else(|| format!("missing batch {n}"))?;
            let mut header = Header::from_bytes(&[0; vault::HEADER_BYTES]);
            header.instance = v;
            header.seq = n;
            header.inbox = *inbox;
            header.prev_state[..32].copy_from_slice(prev);
            header.post_state[..32].copy_from_slice(post);
            Ok((header, exits.clone()))
        };
        let p3 = l.settled_with(3, read_batch).unwrap().unwrap();
        assert_eq!((p3.outbox, p3.first, p3.last, p3.own.clone()), (1, 1, 8, 0..1));
        assert!(l.settled_with(4, read_batch).unwrap().is_none());
        let p8 = l.settled_with(8, read_batch).unwrap().unwrap();
        assert_eq!((p8.outbox, p8.first, p8.last, p8.own.clone()), (1, 1, 8, 1..3));
        assert_eq!(l.unclaimed(p3.outbox, p3.exits.len()).unwrap(), [0, 1, 2]);
        // Claim exits from BOTH batch 3 (leaf 0) and batch 8 (leaves 1 & 2) under settlement 1,
        // and confirm double-claim and wrong-settlement-index claims are rejected.
        l.claim_exit(p3.outbox, &leaves8, p3.own.start, None).unwrap();
        assert_eq!(l.unclaimed(p8.outbox, p8.exits.len()).unwrap(), [1, 2]);
        l.claim_exit(p8.outbox, &leaves8, p8.own.start, None).unwrap();
        l.claim_exit(p8.outbox, &leaves8, p8.own.start + 1, Some(source)).unwrap();
        assert!(l.outbox(p8.outbox).unwrap().is_none(), "all 3 exits claimed closes outbox 1");
        assert!(l.claim_exit(1, &leaves8, 0, None).is_err(), "replayed span exit must fail");
        assert!(l.claim_exit(2, &leaves8, 0, None).is_err(), "unsettled settlement index must fail");
        // One verifier proof and a single settlement for either span.
        // The number of Merkle siblings depends on the opened rows.
        // Only the non-write transactions are constant for these two spans.
        assert_eq!(m1.total_txs - m1.stage_writes, m8.total_txs - m8.stage_writes);
        assert!(m8.total_cu / 8 < m1.total_cu / 4);
        assert!(m8.fees_lamports / 8 < m1.fees_lamports / 4);
    }

    /// Proves and settles a full 64-batch folded custody span (depth-6 `FoldBook` binary tree,
    /// 64 consecutive inbox deposits + SOL exit) through ONE `LastProof` and ONE `OP_SETTLE`.
    #[test]
    #[ignore = "proves 64 consecutive batches + 63 FoldBook merges + 1 CustodySpan LastProof: 40 GB"]
    fn custody_span_settles_64_batches_in_one_last_proof() {
        let members = [41, 42, 43].map(|s| Signers::new([s; 32]));
        let (_dir, m, l, fx) = boot_vault(committee_root(&members));
        let decider_id = m.custody.as_ref().unwrap().decider;
        let v = l.vault_address;
        let payer = l.payer().unwrap().pubkey().to_bytes();
        let names = opening(&v, CHAIN_DIGEST);
        let inst = names.instance();
        let user = Signers::new([19; 32]);
        let pre_ledger = m.genesis_ledger().unwrap();
        let user_addr = panzk_zkvm::solana_squared::step::home_of(&user.vk(), None, &ZERO, 0);

        for _ in 0..64 {
            l.enqueue(Kind::Deposit, ledger_run::bytes(&user_addr), 20_000, None, &[], None).unwrap();
        }
        let recs64 = fetch_records(&l, 0, 64);

        let clock = Instant::now();
        let mut cur_ledger = pre_ledger.clone();
        let mut children = Vec::with_capacity(64);
        for i in 0..64usize {
            if i % 8 == 0 {
                eprintln!("{:.1?}: child {}/64", clock.elapsed(), i + 1);
            }
            let mut b = Batch::new(inst, &cur_ledger);
            if i == 0 {
                b.register(user.vk()).unwrap();
                assert_eq!(b.create(user.vk(), None, ZERO, 0).unwrap(), user_addr);
                b.deposit_back(user_addr, 20_000, dg(&recs64[0].refund_to)).unwrap();
                let (c, next_l) = b.prove_child("open", [1; 32]).unwrap();
                children.push(c);
                cur_ledger = next_l;
            } else if i == 63 {
                b.deposit_back(user_addr, 20_000, dg(&recs64[63].refund_to)).unwrap();
                let exit = Crossing::value(dg(&payer), 500_000);
                let tx = tx_of(&[63, 0, 0, 0], &[exit], [user_addr].into_iter());
                let mv = Moves::lamports(-500_005);
                let sig = user.sign(0, &b.leg_digest(&tx, &user_addr, &ZERO, &mv).unwrap()).unwrap();
                b.transaction(&Transaction {
                    salt: [63, 0, 0, 0],
                    legs: vec![StepLeg { key: user_addr, commitment: ZERO, moves: mv, auth: Auth::Signed(sig) }],
                    exits: vec![exit],
                    fee: 5,
                    ..Transaction::default()
                })
                .unwrap();
                let (c, next_l) = b.prove_child("small", [64; 32]).unwrap();
                children.push(c);
                cur_ledger = next_l;
            } else {
                b.deposit_back(user_addr, 20_000, dg(&recs64[i].refund_to)).unwrap();
                b.tick();
                let (c, next_l) = b.prove_child("small", [1 + i as u8; 32]).unwrap();
                children.push(c);
                cur_ledger = next_l;
            }
        }
        eprintln!("{:.1?}: 64 child proofs done, folding depth-6 binary tree...", clock.elapsed());
        let root64 = fold_children(&inst, &fx.keys, children, 90).unwrap();
        assert!(root64.claims.is_empty());
        assert_eq!((root64.deposits.len(), root64.exits.len()), (64, 1));

        let head0 = l.head().unwrap();
        let leaves64: Vec<ExitLeaf> = root64.exits.iter().map(leaf_of).collect();
        let post64 = ledger_run::bytes(&cur_ledger.root());
        let frame64 = l.frame_to_sign(&head0, post64, &leaves64, 64, None).unwrap();
        let span64 = approve(
            CustodySpan::new(root64, v, names, &pre_ledger, recs64, [0; 32], frame64.statement.l1_ref_slot).unwrap(),
            &members,
            0,
        );
        assert_eq!(span64.statement(), frame64.statement);

        let proof64 = l.prove_custody_span(&frame64, &span64, fx.book, &fx.keys, &fx.prover, [7; 32]).unwrap();
        eprintln!("{:.1?}: 64-batch CustodySpan LastProof = {} bytes", clock.elapsed(), proof64.bytes.len());
        reject_corruption(&l, &frame64, &proof64, false);
        let m64 = settle_and_measure("64-batch", 64, &l, &decider_id, &frame64, &proof64);
        let head1 = l.head().unwrap();
        assert_eq!((head1.state, head1.consumed, head1.batch), (post64, 64, 1));
        l.claim_exit(0, &leaves64, 0, None).unwrap();
        assert!(m64.total_cu / 64 < 60_000, "expected <60k CU/batch at 64 batches, got {}", m64.total_cu / 64);
    }
}
