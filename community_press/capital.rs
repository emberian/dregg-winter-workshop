// Appended by check-capital to the retained-claim helper definitions.
// Fixed test keys and synthetic frames. Real D12 spend and PayWord witness
// construction, SDK mutations and ordered snapshots. No ZK proofs, auction,
// application approval, inference, encrypted delivery or consensus here.

type Note = DrgPool5Note;
fn owner(key: u8) -> Word {
    pool5_owner_root(&pool5_pk_prf(&[key; 32]), &ZERO)
}
fn standard(key: u8, amount: u64, salt: u8) -> Note {
    Note::standard(ASSET, amount, owner(key), [salt; 24])
}

// Independent inventory of openings, in leaf order including padding.
// Each spent input must correspond to the actual marker on the ledger.
struct Experiment<'a> {
    dir: &'a Path,
    pool: ChainShieldedPool,
    live: BTreeMap<u32, Note>,
    commits: usize,
    receipts: Vec<(Terms, Word, Vec<u8>, Vec<u8>)>,
}

struct Lease {
    index: u32,
    witness: Pool5PayWordSettleWitness,
    payer: u8,
}

impl Experiment<'_> {
    fn publish(&mut self, burns: &[(u32, Word)], outputs: &[Note]) {
        let mut host = LocalMarket::open(self.dir).unwrap();
        if let Some(prev) = host.pool() {
            for &(i, nf) in burns {
                assert!(!prev.is_nullifier_spent(&nf));
                assert!(self.pool.is_nullifier_spent(&nf));
                self.live.remove(&i).unwrap();
            }
        } else {
            assert_eq!(self.commits, 0);
        }
        let first = self.pool.tree().len() - outputs.len() as u32;
        for (j, &note) in outputs.iter().enumerate() {
            assert_eq!(note.asset_id, ASSET);
            assert!(self.live.insert(first + j as u32, note).is_none());
        }
        let pin = host.commit(self.pool.clone()).unwrap();
        drop(host);
        let reopened = LocalMarket::open(self.dir).unwrap();
        assert_eq!(reopened.pin(), Some(pin));
        self.pool = reopened.pool().unwrap().clone();
        for (&i, note) in &self.live {
            assert_eq!(self.pool.leaf_commitment(i.into()), Some(note.commitment()));
        }
        assert_eq!(self.live.values().map(|n| n.amount).sum::<u64>(), 250);
        assert_eq!(self.pool.vault_balance(&ASSET), 250);
        self.commits += 1;
    }

    fn transfer(&mut self, key: u8, inputs: &[u32], payment: Note) -> Result<u32, Pool5Error> {
        assert!((1..=2).contains(&inputs.len()));
        let first = self.pool.tree().len();
        let salt = first as u8;
        let total = inputs.iter().map(|i| self.live[i].amount).sum::<u64>();
        // On underfunding submit the impossible witness to the actual
        // conservation check. Never reduce the requested payment.
        let change = standard(key, total.saturating_sub(payment.amount), salt + 50);
        let outputs = [payment, change, standard(key, 0, salt + 100)];
        let frames = frames(true);
        let witness = Pool5SpendWitness {
            depth: 12,
            pool_root: self.pool.current_root(),
            pool_scope: self.pool.pool_scope(),
            tx_asset_id: ASSET,
            in_notes: std::array::from_fn(|j| {
                let i = inputs.get(j).copied().unwrap_or(0);
                let dummy = j >= inputs.len();
                Pool5InputWitness {
                    note: if dummy {
                        standard(key, 0, salt + 150)
                    } else {
                        self.live[&i]
                    },
                    is_dummy: dummy,
                    leaf_idx: i.into(),
                    sk_spend: [key; 32],
                    guardian_policy_root: ZERO,
                    path: self.pool.tree().opening(i).unwrap().0,
                }
            }),
            out_notes: outputs,
            pub_out: 0,
            reveal_pub_asset_when_zero: false,
            binding: pool5_spend_binding(&[1; 32], &[3; 32], &ZERO, &ZERO, 0, &memo(&frames)),
        };
        let (stmt, _) = witness.build_statement_and_trace()?;
        let (indices, _) = self.pool.apply_spend_transition(&stmt).unwrap();
        assert_eq!(indices, [first, first + 1, first + 2]);
        for f in frames {
            self.pool.publish_memo(f);
        }
        assert!(self.pool.apply_spend_transition(&stmt).is_err());
        let burns: Vec<_> = inputs.iter().copied().zip([stmt.nf0, stmt.nf1]).collect();
        self.publish(&burns, &outputs);
        Ok(first)
    }

    fn fund(
        &mut self,
        from: u8,
        to: u8,
        input: u32,
        cap: u64,
        ticks: u32,
    ) -> Result<Lease, Pool5Error> {
        let id = self.pool.tree().len() as u8;
        let scope = self.pool.pool_scope();
        let mut payer =
            ShieldedPayWordPayer::new([id; 32], scope, cap, 2, 500, owner(to), owner(from))
                .unwrap();
        let terms = *payer.terms();
        let deposit_amt = terms.registered_amount().unwrap();
        let chan_secret = [id + 1; 32];
        let salt_in = [id; 24];
        let channel = terms.channel_note(ASSET, deposit_amt, &chan_secret, salt_in);
        let index = self.transfer(from, &[input], channel)?;
        let mut worker = ShieldedPayWordVerifier::new(terms, scope, 16).unwrap();
        for i in 1..=ticks {
            let tick = payer.issue_tick(i).unwrap().to_wire_bytes();
            assert_eq!(worker.verify_wire_tick(&tick).unwrap(), 1);
            assert!(worker.verify_wire_tick(&tick).is_err());
        }
        let voucher = worker.current_voucher();
        let witness = Pool5PayWordSettleWitness {
            depth: 12,
            max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
            pool_root: self.pool.current_root(),
            pool_scope: scope,
            asset_id: ASSET,
            deposit_amt,
            salt_in,
            leaf_idx: index.into(),
            chan_secret,
            terms,
            path: self.pool.tree().opening(index).unwrap().0,
            k: voucher.tick.into(),
            tick_preimage: voucher.preimage,
            payee_salt: [id + 200; 24],
            auth_sk: [to; 32],
            auth_guardian_policy_root: ZERO,
            binding: binding(scope, &frames(u64::from(ticks) < cap)),
        };
        Ok(Lease {
            index,
            witness,
            payer: from,
        })
    }

    // If the caller wins the timeout race the worker receives nothing.
    fn settle(&mut self, lease: Lease, timeout_wins: bool) -> u32 {
        let w = lease.witness;
        let terms = w.terms;
        let due = w.k * terms.unit_price;
        let (claim, _) = w.build_statement_and_trace().unwrap();
        claim.check_onchain_invariants(450).unwrap();
        claim.check_onchain_invariants(500).unwrap();
        let refund_frames = frames(false);
        let alt = Pool5PayWordSettleWitness {
            auth_sk: [lease.payer; 32],
            k: 0,
            tick_preimage: terms.pay_root,
            binding: pool5_payword_binding(
                &[1; 32],
                &[3; 32],
                &w.pool_scope,
                500,
                PAYWORD_SETTLE_MODE_REFUND,
                &[79; 32],
                &[80; 32],
                &memo(&refund_frames),
            ),
            ..w.clone()
        };
        let (timeout, _) = alt.build_statement_and_trace().unwrap();
        assert_eq!(timeout.nf, claim.nf);
        assert!(timeout.check_onchain_invariants(499).is_err());
        timeout.check_onchain_invariants(500).unwrap();

        let before = self.pool.clone();
        let mut after = before.clone();
        let outputs;
        let first = before.tree().len();
        let envelopes = frames(due < w.deposit_amt);
        if timeout_wins {
            outputs = vec![terms.payer_refund_note(ASSET, w.deposit_amt, w.salt_in)];
            assert_eq!(outputs[0].commitment(), timeout.payer_refund_cm);
            after.sdk_claim_tail(&timeout, refund_frames).unwrap();
            assert!(after.sdk_claim_tail(&claim, envelopes).is_err());
        } else {
            let mut notes = vec![terms.payee_proceeds_note(ASSET, due, w.payee_salt)];
            if due < w.deposit_amt {
                notes.push(terms.payer_refund_note(ASSET, w.deposit_amt - due, w.salt_in));
            }
            outputs = notes;
            let t = Terms {
                base: before.export_ledger().unwrap().1,
                funding: self.live[&lease.index].commitment(),
                index: lease.index,
                reservation: [lease.index as u8; 32],
                channel: claim.nf,
                reserved: w.deposit_amt,
                due,
                ticks: w.k as u32,
            };
            let cms: Vec<_> = outputs.iter().map(Note::commitment).collect();
            let mut tree = before.tree().clone();
            for cm in &cms {
                tree.insert(*cm).unwrap();
            }
            let intent = retain_effect(t, w.pool_scope, first, tree.root(), &cms, &envelopes);
            let key = ExpandedSigningKey::<MlDsa44>::from_seed(&w.auth_sk.into());
            let pk = key.verifying_key().encode();
            let sig = key.sign_deterministic(&intent, CTX).unwrap().encode();
            assert_eq!(
                after.sdk_claim_tail(&claim, envelopes.clone()).unwrap(),
                (first, outputs.len())
            );
            assert!(after.sdk_claim_tail(&timeout, refund_frames).is_err());
            assert!(after.sdk_claim_tail(&claim, envelopes).is_err());
            assert_eq!(retain_since(&before, &after, t).unwrap(), intent);
            assert!(mldsa44_verify(&pk, &intent, CTX, &sig));
            self.receipts.push((
                t,
                after.export_ledger().unwrap().1,
                pk.to_vec(),
                sig.to_vec(),
            ));
        }
        self.pool = after;
        self.publish(&[(lease.index, claim.nf)], &outputs);
        first
    }
}

fn run(dir: &Path, price: u64, timeout: bool) {
    let mut trial = Experiment {
        dir,
        pool: ChainShieldedPool::new(DOMAIN, POOL5_QUAD_DEPTH).unwrap(),
        live: BTreeMap::new(),
        commits: 0,
        receipts: vec![],
    };
    // Post-auction opening balances only. No deposit after this point.
    let start = [standard(42, 140, 1), standard(41, 110, 2)];
    for n in start {
        trial.pool.deposit_note(n).unwrap();
    }
    trial.publish(&[], &start);
    let a = trial.fund(42, 43, 0, 5, 4).unwrap();
    let change = a.index + 1;
    let a_paid = trial.settle(a, false);
    let b = trial.fund(42, 43, change, 5, 4).unwrap();
    let b_paid = trial.settle(b, false);
    let supplier = trial
        .transfer(43, &[a_paid, b_paid], standard(44, price, 99))
        .unwrap();
    let primary = trial.fund(44, 45, supplier, 5, 1).unwrap();
    let free = primary.index + 1;
    let before = trial.pool.export_ledger().unwrap();
    let replacement = trial.fund(44, 46, free, 3, 3);
    if price == 15 {
        assert!(matches!(
            replacement,
            Err(Pool5Error::ConservationViolation)
        ));
        assert_eq!(trial.pool.export_ledger().unwrap(), before);
        let refund = trial.settle(primary, false) + 1;
        let lease = trial.fund(44, 46, refund, 3, 3).unwrap();
        trial.settle(lease, false);
    } else {
        let lease = replacement.unwrap();
        assert_eq!(trial.live[&(lease.index + 1)].amount, 0);
        trial.settle(lease, false);
        trial.settle(primary, timeout);
    }

    let balances = [41, 42, 43, 44, 45, 46].map(|k| {
        trial
            .live
            .values()
            .filter(|n| n.owner_root == owner(k))
            .map(|n| n.amount)
            .sum::<u64>()
    });
    let earned = if timeout { 0 } else { 2 };
    assert_eq!(
        balances,
        [110, 124, 16 - price, price - 6 - earned, earned, 6]
    );
    let host = LocalMarket::open(dir).unwrap();
    for (t, pin, pk, sig) in &trial.receipts {
        assert_eq!(recover(&host, *t, pk, sig).unwrap(), *pin);
        assert!(recover(
            &host,
            Terms {
                due: t.due + 1,
                ..*t
            },
            pk,
            sig
        )
        .is_err());
    }
    println!("supplier={price} free={} waited_for_refund={} timeout={timeout} balances={balances:?} snapshots={} recovered={} leaves={} checkpoint_bytes={} reserve={}",
        price-10,price==15,trial.commits,trial.receipts.len(),trial.pool.tree().len(),
        trial.pool.export_ledger().unwrap().0.len(),trial.pool.vault_balance(&ASSET));
}

fn main() {
    let root = std::path::PathBuf::from(std::env::args_os().nth(1).unwrap());
    std::fs::create_dir(&root).unwrap();
    println!("Local D12 witness traces and ordered effects only. Test keys, synthetic envelopes, no proof verification or inference.");
    run(&root.join("wait"), 15, false);
    run(&root.join("independent"), 16, false);
    run(&root.join("timeout"), 16, true);
}
