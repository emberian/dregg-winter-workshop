//! Lose the transport reply *after* the actual CPU court processor has
//! accepted an instruction. A fresh invocation retains no local progress.
use super::*;
use std::cell::Cell;

struct Court {
    processor: Dispute58CourtProcessor,
    lose: Option<u8>,
    reads: Cell<usize>,
    attempts: Vec<u8>,
    rival_timeout: Option<bool>,
}

impl Court {
    fn new(id: Address, lose: Option<u8>) -> Self {
        Self {
            processor: Dispute58CourtProcessor::new(id, 5_010),
            lose,
            reads: Cell::new(0),
            attempts: Vec::new(),
            rival_timeout: None,
        }
    }

    fn landed(&self) -> Vec<u8> {
        self.processor
            .instructions_executed()
            .iter()
            .map(|ix| ix.data[0])
            .collect()
    }
}

impl DisputeTxExecutor for Court {
    fn submit(&mut self, ixs: &[Instruction], payer: &dyn SolSigner) -> Result<(), DisputeTxError> {
        self.processor.advance_slot(1);
        let ix = ixs.last().expect("empty court transaction");
        let op = ix.data[0];
        self.attempts.push(op);
        if op == d58_op::CLAIM_TIMEOUT {
            if let Some(landed) = self.rival_timeout {
                if landed {
                    let other = Keypair::new().pubkey();
                    let other_claim = ix_d58_claim_timeout(
                        &self.processor.court_id,
                        &self.processor.pda.unwrap(),
                        &other,
                    );
                    self.processor.execute(&other_claim, &other).unwrap();
                }
                return Err(DisputeTxError::Rejected("timeout refused".into()));
            }
        }
        if op == d58_op::OPEN_DISPUTE {
            assert_eq!(ixs.len(), 2);
            self.processor
                .execute_standalone_open(&ixs[0], ix, &payer.pubkey())
        } else {
            assert_eq!(ixs.len(), 1);
            self.processor.execute(ix, &payer.pubkey())
        }
        .map_err(|e| DisputeTxError::Rejected(format!("{e:?}")))?;
        if self.lose == Some(op) {
            self.lose = None;
            return Err(DisputeTxError::Transport("lost court reply".into()));
        }
        Ok(())
    }

    fn account_data(&self, address: &Address) -> Result<Option<Vec<u8>>, String> {
        self.reads.set(self.reads.get() + 1);
        let Some(pda) = self.processor.pda else {
            return Ok(None);
        };
        // A bonded restart must not even read the consumed signature job.
        assert_eq!(pda, *address);
        Ok(Some(match self.processor.closed_tombstone() {
            Some(tomb) => tomb.to_vec(),
            None => self.processor.state().to_vec(),
        }))
    }

    fn current_slot(&self) -> Result<u64, String> {
        Ok(self.processor.slot)
    }

    fn wait_until_slot(&mut self, slot: u64) -> Result<(), String> {
        self.processor.slot = slot.max(self.processor.slot);
        Ok(())
    }
}

#[test]
fn standalone_lost_replies_resume_each_actual_round_once() {
    let (sk, model, ev, expected) = signed_case_fixture();
    let worker = Keypair::new_from_array(sk.to_bytes());
    let challenger = Keypair::new();
    let id = Address::new_from_array([0xDD; 32]);
    let drive = |court: &mut Court| {
        ev.challenger(&model)
            .unwrap()
            .drive_dispute58_with_executor(
                &ev,
                &expected,
                court,
                id,
                &Dispute58Opening::Standalone {
                    worker_open_sig: None,
                },
                &challenger,
                Dispute58Counterparty::InProcess {
                    worker: &worker,
                    strategy: WorkerCourtStrategy::BestDefense { lie_step: 13 },
                },
                5_005,
                10,
                Some((1, 139)),
                None,
            )
    };
    let turns = [
        d58_op::OPEN_DISPUTE,
        d58_op::WORKER_OPEN_Y,
        d58_op::SELECT_CASE,
        d58_op::WORKER_POST_COARSE,
        d58_op::CHALLENGER_PICK_CHUNK,
        d58_op::WORKER_POST_FINE,
        d58_op::RESOLVE_CASE_B_STEP,
        d58_op::CLOSE_DISPUTE,
    ];
    for lost in turns {
        let mut court = Court::new(id, Some(lost));
        let result = if lost == d58_op::CLOSE_DISPUTE {
            // Terminal case state is still in memory on this path.
            drive(&mut court).unwrap()
        } else {
            let err = drive(&mut court).unwrap_err();
            assert!(err.contains("lost court reply"), "{err}");
            drive(&mut court).unwrap()
        };
        assert_eq!(court.landed(), turns);
        assert_eq!(result.verdict, Verdict::SlashWorker);
        assert_eq!(result.fault_kind, FaultKind::CaseBStepFault);
        assert_eq!(result.tombstone, court.processor.closed_tombstone());
        // The reduced tombstone cannot stand in for a full case on another
        // startup, and its existence must never trigger another opening.
        assert!(drive(&mut court).unwrap_err().contains("already closed"));
        assert_eq!(court.landed(), turns);
    }
}

#[test]
fn bond_restart_reuses_committed_cpi_and_refuses_another_cell() {
    let (sk, model, ev, expected) = signed_case_fixture();
    let worker = Keypair::new_from_array(sk.to_bytes());
    let challenger = Keypair::new();
    let id = Address::new_from_array([0xDD; 32]);
    let program_id = Address::new_from_array([0xEE; 32]);
    let strategy = WorkerCourtStrategy::BestDefense { lie_step: 13 };
    let reference = ev
        .challenger(&model)
        .unwrap()
        .drive_dispute58_court(
            &ev,
            &expected,
            id,
            program_id,
            challenger.pubkey(),
            5_010,
            5_005,
            10,
            strategy,
            Some((1, 139)),
            None,
        )
        .unwrap();
    // The initial gate and source program are outside this CPU test.
    // Replay the actual CPI open generated by the signed-receipt driver.
    let mut court = Court::new(id, None);
    let open = &reference.instructions[0];
    assert_eq!(open.data[0], d58_op::OPEN_FROM_PROGRAM);
    court
        .processor
        .execute_open_from_program(&program_id, open, &challenger.pubkey())
        .unwrap();
    let drive = |court: &mut Court, cell| {
        ev.challenger(&model)
            .unwrap()
            .drive_dispute58_with_executor(
                &ev,
                &expected,
                court,
                id,
                &Dispute58Opening::Bond {
                    program_id,
                    manifest: None,
                    h_manifest: None,
                    pq_step_rows: 2,
                },
                &challenger,
                Dispute58Counterparty::InProcess {
                    worker: &worker,
                    strategy,
                },
                5_005,
                10,
                Some(cell),
                None,
            )
    };
    assert!(drive(&mut court, (1, 138))
        .unwrap_err()
        .contains("disputed cell mismatch"));
    assert_eq!(court.landed(), [d58_op::OPEN_FROM_PROGRAM]);
    let accepted = drive(&mut court, (1, 139)).unwrap();
    assert_eq!(accepted.verdict, reference.verdict);
    assert_eq!(accepted.fault_kind, reference.fault_kind);
    assert_eq!(accepted.resolved_step_global, Some(13));
    assert!(accepted.tombstone.is_none());
    let before = court.reads.get();
    let repeated = drive(&mut court, (1, 139)).unwrap();
    assert_eq!(court.reads.get(), before + 1);
    assert_eq!(repeated.tx_count, 0);
    assert_eq!(repeated.onchain_state, accepted.onchain_state);
}

#[test]
fn timeout_collision_requires_observed_progress() {
    let (sk, model, ev, expected) = signed_case_fixture();
    let worker = Keypair::new_from_array(sk.to_bytes());
    let challenger = Keypair::new();
    let id = Address::new_from_array([0xDD; 32]);
    let drive = |court: &mut Court, remote: bool| {
        let who = if remote {
            Dispute58Counterparty::Remote
        } else {
            Dispute58Counterparty::InProcess {
                worker: &worker,
                strategy: WorkerCourtStrategy::WithholdY,
            }
        };
        ev.challenger(&model)
            .unwrap()
            .drive_dispute58_with_executor(
                &ev,
                &expected,
                court,
                id,
                &Dispute58Opening::Standalone {
                    worker_open_sig: None,
                },
                &challenger,
                who,
                5_005,
                10,
                Some((1, 139)),
                None,
            )
    };
    let mut court = Court::new(id, Some(d58_op::OPEN_DISPUTE));
    assert!(drive(&mut court, false)
        .unwrap_err()
        .contains("lost court reply"));
    court.processor.advance_slot(WORKER_ROUND_TIMEOUT_SLOTS + 1);
    court.rival_timeout = Some(false);
    assert!(drive(&mut court, true)
        .unwrap_err()
        .contains("timeout refused"));
    assert_eq!(court.landed(), [d58_op::OPEN_DISPUTE]);
    court.rival_timeout = Some(true);
    let result = drive(&mut court, true).unwrap();
    assert_eq!(result.fault_kind, FaultKind::WorkerTimeoutY);
    assert_eq!(result.verdict, Verdict::SlashWorker);
    assert_eq!(
        court.landed(),
        [
            d58_op::OPEN_DISPUTE,
            d58_op::CLAIM_TIMEOUT,
            d58_op::CLOSE_DISPUTE
        ]
    );
}

#[test]
fn honest_cell_exonerates_without_submitting_a_failed_resolve() {
    let (sk, model, ev, expected) = signed_case_fixture();
    let worker = Keypair::new_from_array(sk.to_bytes());
    let challenger = Keypair::new();
    let id = Address::new_from_array([0xDD; 32]);
    let mut court = Court::new(id, None);
    // The changed cell is (1,139). Challenge an honest row instead.
    let result = ev
        .challenger(&model)
        .unwrap()
        .drive_dispute58_with_executor(
            &ev,
            &expected,
            &mut court,
            id,
            &Dispute58Opening::Standalone {
                worker_open_sig: None,
            },
            &challenger,
            Dispute58Counterparty::InProcess {
                worker: &worker,
                strategy: WorkerCourtStrategy::BestDefense { lie_step: 0 },
            },
            5_005,
            10,
            Some((0, 0)),
            Some(CaseKind::CaseBMatmul),
        )
        .unwrap();
    assert_eq!(result.verdict, Verdict::ExonerateWorker);
    assert_eq!(result.fault_kind, FaultKind::ChallengerTimeoutStep);
    assert!(!court.attempts.contains(&d58_op::RESOLVE_CASE_B_STEP));
    assert_eq!(court.attempts, court.landed());
}

#[test]
fn unsigned_size_includes_real_signature_at_legacy_mtu() {
    let payer = Keypair::new();
    let program = Address::new_from_array([0xDD; 32]);
    let mut court = Court::new(program, None);
    let mut log = CourtTxLog::default();
    let mut ix = Instruction {
        program_id: program,
        accounts: vec![],
        data: vec![0xff; 512],
    };
    let signed_len = |ix: &Instruction| {
        let message = Message::new(std::slice::from_ref(ix), Some(&payer.pubkey()));
        let mut tx = Transaction::new_unsigned(message);
        let len = bincode::serialize(&tx).unwrap().len();
        assert_eq!(tx.signatures.len(), 1);
        tx.try_sign(&[&payer], solana_hash::Hash::new_from_array([7; 32]))
            .unwrap();
        assert_eq!(bincode::serialize(&tx).unwrap().len(), len);
        len
    };
    let width = ix.data.len() + DISPUTE58_LEGACY_TX_MTU - signed_len(&ix);
    ix.data.resize(width, 0);
    assert_eq!(signed_len(&ix), DISPUTE58_LEGACY_TX_MTU);
    // The sentinel opcode reaches the processor at the limit and fails
    // there. One extra byte must be refused before submit.
    assert!(matches!(
        court_send(
            &mut court,
            &mut log,
            std::slice::from_ref(&ix),
            &payer,
            "test"
        ),
        Err(DisputeTxError::Rejected(_))
    ));
    assert_eq!(court.attempts, [0xff]);
    ix.data.push(0);
    assert_eq!(signed_len(&ix), DISPUTE58_LEGACY_TX_MTU + 1);
    assert!(
        matches!(court_send(&mut court,&mut log,&[ix],&payer,"test"),Err(DisputeTxError::Transport(e)) if e.contains("MTU"))
    );
    assert_eq!(court.attempts, [0xff]);
}
