//! A local authenticated Pool5 snapshot funds two independent worker leases.
//! Reserve admission and test WebAuthn identities are fixtures. All transfers
//! from the discovered buyer note onward use the ordinary depth-12 circuits.
use dreggference_sdk::{
    dreggfi_router::{
        draw_os_bytes, seal_dreggfi_discovery_memo, seal_dreggfi_joinsplit_memo, AuctionDelivery,
        ChainShieldedPool, DreggFiClientWallet, PayWordStatus, WalletPublicDescriptor,
    },
    service_watch::{ServiceWatch, WatchAction},
};
use dreggference_wire::{
    pool5::{pool5_spend_binding, DrgPool5Note},
    pool5_discovery::TREE_POOL5_L1,
    pool5_joinsplit::pool5_joinsplit_memo_hash,
    pool5_payword::{
        pool5_payword_binding, prove_pool5_payword_settle_os, Pool5PayWordChannelTerms as Terms,
        Pool5PayWordSettlePublic, Pool5PayWordSettleWitness, PAYWORD_SETTLE_MODE_REFUND,
        PAYWORD_SETTLE_MODE_TICKS, POOL5_PAYWORD_DEFAULT_MAX_STEPS,
    },
    receipt::sha256,
    tab_voucher::TabTickFrame,
};
use dsig_solana_wire::{pcs::SolanaSecurityTier, prover::ProvedSlab};
use panzk_passkey::prf_custody::FaceIdPrfCustody;
use panzk_passkey_wasm::pool5::{
    DiscoveredPool5Note, Pool5DepthMode, Pool5ProofBundle, Pool5SpendRequest, Pool5VaultInput,
    WasmPool5Vault,
};

#[path = "exit_comparison.rs"]
mod exit_comparison;
#[path = "../../tests/support/auction.rs"]
mod fixture;
pub use fixture::auction;

pub const QUOTE: [u8; 32] = [9; 32];
const REPLACEMENT: [u8; 32] = [46; 32];
const WATCHER: [u8; 32] = [45; 32];
const BUYER: [u8; 32] = [42; 32];
const WORKERS: [[u8; 32]; 2] = [[43; 32], [44; 32]];
const CAP: u64 = 20;
const EXPIRY: u64 = 500;
const COLLECT: u64 = 450;

fn err(e: impl std::fmt::Debug) -> String {
    format!("network escrow: {e:?}")
}
fn require(ok: bool, msg: &str) -> Result<(), String> {
    if ok {
        Ok(())
    } else {
        Err(msg.to_owned())
    }
}
fn descriptor(prf: [u8; 32]) -> Result<WalletPublicDescriptor, String> {
    Ok(DreggFiClientWallet::from_webauthn_prf(prf, None)
        .map_err(err)?
        .descriptor())
}

pub fn buyer() -> Result<[u8; 32], String> {
    Ok(descriptor(BUYER)?.owner_root)
}
pub fn worker(i: usize) -> Result<[u8; 32], String> {
    Ok(descriptor(*WORKERS.get(i).ok_or("unknown worker")?)?.owner_root)
}

/// Share just the worker's own opening over its private channel. The preimage
/// required to claim a positive amount comes separately from the client.
#[derive(Clone, Copy)]
pub struct Opening {
    pub scope: [u8; 32],
    pub leaf: [u8; 32],
    pub secret: [u8; 32],
    pub salt: [u8; 24],
    pub terms: Terms,
    pub index: u32,
}

impl Opening {
    fn amount(&self) -> u64 {
        self.terms.max_ticks * self.terms.unit_price
    }
    fn note(&self) -> DrgPool5Note {
        self.terms
            .channel_note(QUOTE, self.amount(), &self.secret, self.salt)
    }
    fn watcher(&self, pool: &ChainShieldedPool) -> Result<ServiceWatch, String> {
        ServiceWatch::new(
            pool,
            self.scope,
            self.terms,
            &self.note(),
            self.index.into(),
            &self.secret,
            400,
        )
    }
}

pub struct Escrow {
    host: ChainShieldedPool,
    openings: [Opening; 2],
    buyer: WalletPublicDescriptor,
    workers: [WalletPublicDescriptor; 2],
    seller_delivery: AuctionDelivery,
    change_memo: usize,
    tier: SolanaSecurityTier,
}

#[derive(Debug)]
pub struct Balances {
    pub paid: [u64; 2],
    pub buyer: u64,
    pub seller: u64,
    pub mixed_buyer: u64,
    pub idle_buyer: u64,
}

fn single(
    recipient: &WalletPublicDescriptor,
    scope: &[u8; 32],
    note: &DrgPool5Note,
    index: u32,
) -> Result<Vec<u8>, String> {
    seal_dreggfi_discovery_memo(
        &recipient.ek_1024,
        &recipient.dir_id,
        scope,
        note,
        index.into(),
        &[],
    )
    .map_err(err)
}

fn unspent(pool: &ChainShieldedPool, n: &DiscoveredPool5Note) -> bool {
    n.note.asset_id == QUOTE
        && pool.leaf_commitment(n.leaf_idx) == Some(n.note.commitment())
        && !pool.is_nullifier_spent(&n.nullifier)
}

/// Verify the cap before spending. Each funded note binds its own endpoint,
/// rate and maximum. All three commitments appear in the same spend.
pub fn fund(
    mut host: ChainShieldedPool,
    [seller_delivery, delivery]: [AuctionDelivery; 2],
    terms: [Terms; 2],
    tier: SolanaSecurityTier,
    award: &super::admission::Award,
) -> Result<Escrow, String> {
    let buyer = descriptor(BUYER)?;
    let workers = [descriptor(WORKERS[0])?, descriptor(WORKERS[1])?];
    let scope = host.pool_scope();
    let mut remaining = CAP;
    require(terms[0].pay_root != terms[1].pay_root, "reused endpoint")?;
    let make = |i: usize| -> Result<Opening, String> {
        let t = terms[i];
        require(
            (1..=POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64).contains(&t.max_ticks)
                && t.unit_price > 0
                && t.expiry_slot == EXPIRY
                && t.payee_owner_root == workers[i].owner_root
                && t.payer_refund_owner_root == buyer.owner_root,
            "lease does not match buyer, worker, limit or expiry",
        )?;
        let amount = t
            .max_ticks
            .checked_mul(t.unit_price)
            .ok_or("lease amount overflow")?;
        let secret = draw_os_bytes().map_err(err)?;
        let salt = draw_os_bytes().map_err(err)?;
        let leaf = t.channel_note(QUOTE, amount, &secret, salt).commitment();
        Ok(Opening {
            scope,
            leaf,
            secret,
            salt,
            terms: t,
            index: host.tree().len() + i as u32,
        })
    };
    let openings = [make(0)?, make(1)?];
    require(
        award.plan.request.scope == scope && award.plan.request.asset == QUOTE,
        "wrong award scope or asset",
    )?;
    for o in &openings {
        remaining = remaining
            .checked_sub(o.amount())
            .ok_or("aggregate lease cap exceeded")?;
    }
    let wallet = WasmPool5Vault::open(BUYER, None)?;
    let pair = fixture::scan_pair(&host, delivery, &wallet)?;
    let [goods, quote] = pair.as_slice() else {
        return Err("missing encrypted auction delivery".into());
    };
    require(
        (goods.note.asset_id, goods.note.amount) == (fixture::GOODS, 10)
            && !host.is_nullifier_spent(&goods.nullifier)
            && unspent(&host, quote)
            && quote.note.amount == 140
            && host.vault_balance(&QUOTE) == 250,
        "unexpected auction proceeds",
    )?;
    let reserved = CAP - remaining;
    require(
        reserved == award.plan.reserved && award.plan.request.buyer == buyer.owner_root,
        "award differs from funded total or buyer",
    )?;
    // Only after verifying the wallet's inputs and budget may the operators
    // hold capacity. No spend proof is attempted until both have signed.
    let held = award.verify(openings, 400)?;
    let change = DrgPool5Note::standard(
        QUOTE,
        quote
            .note
            .amount
            .checked_sub(reserved)
            .ok_or("insufficient auction proceeds")?,
        buyer.owner_root,
        draw_os_bytes().map_err(err)?,
    );
    let memo = single(&buyer, &scope, &change, host.tree().len() + 2)?;
    let hash = pool5_joinsplit_memo_hash(&[&memo]);
    let req = Pool5SpendRequest {
        mode: Pool5DepthMode::ProductionD12,
        tier,
        pool_root: host.current_root(),
        pool_scope: scope,
        tx_asset_id: QUOTE,
        inputs: [
            Pool5VaultInput {
                note: quote.note,
                is_dummy: false,
                leaf_idx: quote.leaf_idx,
                path: host
                    .tree()
                    .opening(quote.leaf_idx as u32)
                    .ok_or("missing quote opening")?
                    .0,
            },
            Pool5VaultInput::dummy(12, buyer.owner_root, draw_os_bytes().map_err(err)?),
        ],
        outputs: [openings[0].note(), openings[1].note(), change],
        pub_out: 0,
        reveal_pub_asset_when_zero: false,
        binding: pool5_spend_binding(&[1; 32], &[3; 32], &[0; 32], &[0; 32], 0, &hash),
    };
    let proof = wallet.prove_spend(&req, &draw_os_bytes().map_err(err)?)?;
    proof.verify(tier)?;
    let stmt = proof.statement;
    require(
        stmt.pool_scope == scope
            && stmt.pool_root == host.current_root()
            && stmt.nf0 == quote.nullifier
            && stmt.pub_out == 0
            && stmt.binding == req.binding
            && stmt.cm_out == req.outputs.map(|n| n.commitment()),
        "funding statement mismatch",
    )?;
    let ([a, b, c], _) = host.apply_spend_transition(&stmt).map_err(err)?;
    require(
        [a, b] == openings.map(|o| o.index)
            && c == a + 2
            && host.is_nullifier_spent(&quote.nullifier),
        "funding append mismatch",
    )?;
    let change_memo = host.published_memos().len();
    host.publish_memo(memo);
    eprintln!(
        "Pool5 {tier:?}: recovered 140 quote; reserved {} + {}, change {}, funding proof {} B",
        openings[0].amount(),
        openings[1].amount(),
        change.amount,
        proof.proof_bytes.len()
    );
    let funded = Escrow {
        host,
        openings,
        buyer,
        workers,
        seller_delivery,
        change_memo,
        tier,
    };
    award.activate(held, &funded, 400)?;
    Ok(funded)
}

// Settlement proofs can be prepared independently at the funded root.
// They carry no payer or worker custody material.
struct Claim {
    delegation: (Vec<u8>, [u8; 32]),
    statement: Pool5PayWordSettlePublic,
    proof: ProvedSlab,
    envelopes: Vec<Vec<u8>>,
    memo_hash: [u8; 32],
    ticks: u32,
    due: u64,
}

/// A separate history closed while the successor had earned nothing.
/// Retain the closed snapshot to check that a later claim cannot land there.
/// The original funded pool can continue serving, never this closed copy.
pub struct IdleSuccessor {
    pub paid: [u64; 2],
    pub buyer: u64,
    pub seller: u64,
    source_frame: [u8; 32],
    source: Claim,
    timeout: Claim,
    closed: ChainShieldedPool,
}

impl Claim {
    fn apply(
        &self,
        pool: &mut ChainShieldedPool,
        tier: SolanaSecurityTier,
        slot: u64,
    ) -> Result<(), String> {
        pool.settle_payword(
            &self.statement,
            &self.proof,
            tier,
            slot,
            [79; 32],
            [80; 32],
            self.envelopes.clone(),
        )
        .map_err(err)?;
        Ok(())
    }
}

impl Escrow {
    pub fn pool(&self) -> &ChainShieldedPool {
        &self.host
    }

    pub fn opening(&self, i: usize) -> Result<Opening, String> {
        let o = *self.openings.get(i).ok_or("unknown worker")?;
        require(
            self.host.pool_scope() == o.scope
                && self
                    .host
                    .live_payword_leaf(&o.terms, &o.note(), o.index.into(), &o.secret)
                    == Some(o.leaf),
            "lease no longer live",
        )?;
        Ok(o)
    }

    // A timeout branch models the absence of service. Never discard known
    // earnings merely because an acknowledgement was lost.
    fn prepare(&self, i: usize, frame: Option<&[u8]>) -> Result<Claim, String> {
        let o = self.opening(i)?;
        let mut watch = o.watcher(&self.host)?;
        let (ticks, preimage, mode, signer) = match frame {
            Some(bytes) => {
                watch.accept(bytes)?;
                let f = TabTickFrame::from_wire_bytes(bytes).map_err(err)?;
                (f.tick, f.preimage, PAYWORD_SETTLE_MODE_TICKS, WORKERS[i])
            }
            None => {
                // Explicit counterfactual branch where no service was authorized.
                watch.confirm_idle()?;
                (0, o.terms.pay_root, PAYWORD_SETTLE_MODE_REFUND, BUYER)
            }
        };
        let due = u64::from(ticks) * o.terms.unit_price;
        if ticks == 0 {
            require(
                watch.plan(&self.host, EXPIRY - 1)? == WatchAction::Wait,
                "premature timeout proposal",
            )?;
        }
        let action = watch.plan(&self.host, if ticks == 0 { EXPIRY } else { COLLECT })?;
        let expected = if ticks == 0 {
            WatchAction::Refund { amount: o.amount() }
        } else {
            WatchAction::Collect { ticks, amount: due }
        };
        require(action == expected, "watch refused settlement request")?;
        let delegation = watch.seal_for(&descriptor(WATCHER)?)?;
        let outputs = [
            o.terms
                .payee_proceeds_note(QUOTE, due, draw_os_bytes().map_err(err)?),
            o.terms.payer_refund_note(QUOTE, o.amount() - due, o.salt),
        ];
        let first = self.host.tree().len();
        let envelopes = if ticks == 0 {
            vec![single(&self.buyer, &o.scope, &outputs[1], first)?]
        } else if due == o.amount() {
            vec![single(&self.workers[i], &o.scope, &outputs[0], first)?]
        } else {
            let pay =
                seal_dreggfi_joinsplit_memo(&self.workers[i], &o.scope, &outputs, TREE_POOL5_L1, 0)
                    .map_err(err)?;
            let mut refund =
                seal_dreggfi_joinsplit_memo(&self.buyer, &o.scope, &outputs, TREE_POOL5_L1, 1)
                    .map_err(err)?;
            // Deliberately bind a correctly framed but undecryptable memo
            // before proving, to force recovery from the authenticated leaf.
            if i == 1 {
                refund[100] ^= 1;
            }
            vec![pay, refund]
        };
        let memo_hash =
            pool5_joinsplit_memo_hash(&envelopes.iter().map(Vec::as_slice).collect::<Vec<_>>());
        let custody = FaceIdPrfCustody::from_prf_secret(signer).map_err(err)?;
        let witness = Pool5PayWordSettleWitness {
            depth: 12,
            max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
            pool_root: self.host.current_root(),
            pool_scope: o.scope,
            asset_id: QUOTE,
            deposit_amt: o.amount(),
            salt_in: o.salt,
            leaf_idx: o.index.into(),
            chan_secret: o.secret,
            terms: o.terms,
            path: self
                .host
                .tree()
                .opening(o.index)
                .ok_or("missing lease path")?
                .0,
            k: ticks.into(),
            tick_preimage: preimage,
            payee_salt: outputs[0].salt,
            auth_sk: *custody.sk_spend(),
            auth_guardian_policy_root: [0; 32],
            binding: pool5_payword_binding(
                &[1; 32],
                &[3; 32],
                &o.scope,
                o.terms.expiry_slot,
                mode,
                &[79; 32],
                &[80; 32],
                &memo_hash,
            ),
        };
        let (statement, proof) = prove_pool5_payword_settle_os(&witness, self.tier).map_err(err)?;
        Ok(Claim {
            delegation,
            statement,
            proof,
            envelopes,
            memo_hash,
            ticks,
            due,
        })
    }

    fn deliver(
        &self,
        pool: &mut ChainShieldedPool,
        i: usize,
        claim: &Claim,
    ) -> Result<Option<AuctionDelivery>, String> {
        let o = self.openings[i];
        let (slot, expected) = if claim.ticks == 0 {
            (EXPIRY + 1, WatchAction::Refund { amount: o.amount() })
        } else {
            (
                COLLECT,
                WatchAction::Collect {
                    ticks: claim.ticks,
                    amount: claim.due,
                },
            )
        };
        // The settler forwards only the proof and a sealed watch record.
        // No payment frame is required to resume observation or publish.
        let custody = FaceIdPrfCustody::from_prf_secret(WATCHER).map_err(err)?;
        let mut watch = ServiceWatch::resume(
            pool,
            slot,
            o.terms,
            &custody,
            &claim.delegation.0,
            claim.delegation.1,
        )?;
        require(
            watch.submit(pool, slot)? == expected,
            "watch and proof disagree",
        )?;
        require(
            watch.submit(pool, slot)? == WatchAction::Recheck,
            "uncertain submission was repeated",
        )?;

        // The scheduler leaves before the ledger applies the submission.
        // Its successor receives neither a payment word nor the opening.
        let (sealed, pin) = watch.seal_for(&descriptor(REPLACEMENT)?)?;
        drop(watch);
        let successor = FaceIdPrfCustody::from_prf_secret(REPLACEMENT).map_err(err)?;
        let mut invalid = pin;
        invalid[0] ^= 1;
        require(
            ServiceWatch::resume(pool, slot, o.terms, &successor, &sealed, invalid).is_err(),
            "watch handoff accepted an unpinned slot",
        )?;
        let mut replacement = ServiceWatch::resume(pool, slot, o.terms, &successor, &sealed, pin)?;
        require(
            replacement.plan(pool, slot)? == WatchAction::Recheck,
            "replacement watcher lost the pending submission",
        )?;
        // Deliberately lose the host's reply. The public append and spent
        // channel nullifier survive. A watch alone never authorizes a spend.
        let first_leaf = pool.tree().len();
        let first_memo = pool.published_memos().len();
        claim.apply(pool, self.tier, slot)?;
        require(
            replacement.plan(pool, slot + 1)? == WatchAction::Closed
                && pool.is_nullifier_spent(&claim.statement.nf),
            "lost claim was not reconciled",
        )?;
        require(
            replacement.plan(&self.host, slot + 1).is_err(),
            "closed watch accepted an obsolete snapshot",
        )?;
        let count = pool.tree().len() - first_leaf;
        require(
            count as usize == claim.envelopes.len()
                && pool.published_memos().len() == first_memo + claim.envelopes.len(),
            "wrong append count",
        )?;
        if claim.ticks == 0 {
            return Ok(None);
        }
        let receipt = AuctionDelivery {
            first_leaf,
            first_memo,
            memo_hash: claim.memo_hash,
        };
        if i == 1 && count == 2 {
            let buyer = WasmPool5Vault::open(BUYER, None)?;
            require(
                fixture::scan_pair(pool, receipt, &buyer)?.is_empty(),
                "expected unreadable buyer memo",
            )?;
        }
        Ok(Some(receipt))
    }

    fn recovered(&self, pool: &ChainShieldedPool, claims: [&Claim; 2]) -> Result<u64, String> {
        let vault = WasmPool5Vault::open(BUYER, None)?;
        let payer = DreggFiClientWallet::from_webauthn_prf(BUYER, None).map_err(err)?;
        let change = vault.scan_pool5_discovery_memos(
            &pool.pool_scope(),
            &[&pool.published_memos()[self.change_memo]],
        );
        let [note] = change.as_slice() else {
            return Err("buyer change unavailable".into());
        };
        require(unspent(pool, note), "unreserved change already spent")?;
        let mut amount = note.note.amount;
        for (o, c) in self.openings.iter().zip(claims) {
            // The buyer's reconstruction only uses the live ledger, funding
            // opening and custody. Expected claim data below are a cross-check.
            match payer
                .payword_status(pool, &o.terms, &o.note(), o.index.into(), &o.secret)
                .map_err(err)?
            {
                PayWordStatus::Refund {
                    ticks,
                    output,
                    spent: false,
                } if ticks == u64::from(c.ticks)
                    && output.note.amount == o.amount() - c.due
                    && output.commitment == c.statement.payer_refund_cm =>
                {
                    amount = amount
                        .checked_add(output.note.amount)
                        .ok_or("refund overflow")?;
                }
                PayWordStatus::Exhausted if c.due == o.amount() => {}
                _ => return Err("refund recovery failed".into()),
            }
        }
        Ok(amount)
    }

    // Both proofs come from the common funding root. Comparing alternate
    // schedules reuses proof bytes. Only one resulting pool is committed.
    fn schedule(&self, order: [usize; 2], claims: [&Claim; 2]) -> Result<Schedule, String> {
        let mut pool = self.host.clone();
        let mut receipts = [None; 2];
        for i in order {
            receipts[i] = self.deliver(&mut pool, i, claims[i])?;
        }
        // Scan against the final root, including the other claimant's appends.
        let mut paid = [0, 0];
        for (i, receipt) in receipts.iter().enumerate() {
            if let Some(delivery) = receipt {
                let wallet = WasmPool5Vault::open(WORKERS[i], None)?;
                let n = reopen(&pool, &wallet, delivery, claims[i].envelopes.len())?;
                require(
                    n.note.amount == claims[i].due
                        && n.note.owner_root == self.openings[i].terms.payee_owner_root
                        && n.commitment == claims[i].statement.payee_proceeds_cm,
                    "worker claim differs from delivered note",
                )?;
                paid[i] = n.note.amount;
            }
        }
        let buyer = self.recovered(&pool, claims)?;
        require(
            paid[0] + paid[1] + buyer == 140 && pool.vault_balance(&QUOTE) == 250,
            "quote conservation",
        )?;
        Ok(Schedule {
            pool,
            paid,
            buyer,
            receipts,
        })
    }

    /// Fork at the paid handoff, before the successor receives a challenge.
    /// Only A supplies a payment. The buyer exercises B's expiry path.
    pub fn idle_successor(&self, frame_a: &[u8]) -> Result<IdleSuccessor, String> {
        let source = self.prepare(0, Some(frame_a))?;
        let timeout = self.prepare(1, None)?;
        require(
            timeout
                .apply(&mut self.host.clone(), self.tier, EXPIRY - 1)
                .is_err(),
            "early successor refund accepted",
        )?;
        let Schedule {
            pool,
            paid,
            buyer,
            receipts,
        } = self.schedule([0, 1], [&source, &timeout])?;
        require(
            receipts[0].is_some()
                && receipts[1].is_none()
                && paid == [source.due, 0]
                && source.due > 0
                && timeout.statement.payee_proceeds_cm == [0; 32]
                && buyer == 140 - source.due,
            "idle successor changed the source payout",
        )?;
        let seller = self.seller_proceeds(&pool)?.note.amount;
        Ok(IdleSuccessor {
            paid,
            buyer,
            seller,
            source_frame: sha256(&[frame_a]),
            source,
            timeout,
            closed: pool,
        })
    }

    fn seller_proceeds(&self, pool: &ChainShieldedPool) -> Result<DiscoveredPool5Note, String> {
        let wallet = WasmPool5Vault::open([41; 32], None)?;
        let [goods, proceeds]: [DiscoveredPool5Note; 2] =
            fixture::scan_pair(pool, self.seller_delivery, &wallet)?
                .try_into()
                .map_err(|_| "seller pair unavailable")?;
        require(
            (goods.note.asset_id, goods.note.amount) == (fixture::GOODS, 0)
                && unspent(pool, &proceeds)
                && proceeds.note.amount == 110,
            "seller credit changed",
        )?;
        Ok(proceeds)
    }

    /// Compare the alternative branch with continued service from the same
    /// funded snapshot. Reuse A's exact proof and the buyer's B timeout.
    pub fn settle(
        &mut self,
        frames: [&[u8]; 2],
        branch: IdleSuccessor,
    ) -> Result<Balances, String> {
        let IdleSuccessor {
            source_frame,
            source,
            timeout,
            closed: mut mixed,
            paid: mixed_paid,
            buyer: mixed_buyer,
            ..
        } = branch;
        require(
            source_frame == sha256(&[frames[0]])
                && source.statement.pool_root == self.host.current_root()
                && timeout.statement.pool_root == self.host.current_root(),
            "paid handoff changed before settlement",
        )?;
        for i in [0, 1] {
            let mut watch = self.opening(i)?.watcher(&self.host)?;
            require(
                watch.accept(frames[1 - i]).is_err(),
                "worker crossover accepted",
            )?;
            watch.accept(frames[i])?;
            require(watch.confirm_idle().is_err(), "known work relabelled idle")?;
        }
        let earned = [source, self.prepare(1, Some(frames[1]))?];
        let idle = [self.prepare(0, None)?, timeout];
        for i in [0, 1] {
            require(
                earned[i].statement.nf == idle[i].statement.nf,
                "claim and timeout must conflict",
            )?;
        }
        require(
            idle[0]
                .apply(&mut self.host.clone(), self.tier, EXPIRY - 1)
                .is_err(),
            "early source timeout accepted",
        )?;
        require(
            earned[0].statement.nf != earned[1].statement.nf,
            "worker claims conflict",
        )?;
        let collect = [&earned[0], &earned[1]];
        let Schedule {
            pool: mut next,
            paid,
            buyer,
            receipts,
        } = self.schedule([0, 1], collect)?;
        let Schedule {
            paid: reverse_paid,
            buyer: reverse_buyer,
            ..
        } = self.schedule([1, 0], collect)?;
        require(
            (paid, buyer) == (reverse_paid, reverse_buyer),
            "claim order changed payouts",
        )?;
        let Schedule {
            paid: idle_paid,
            buyer: idle_buyer,
            ..
        } = self.schedule([0, 1], [&idle[0], &idle[1]])?;
        require(
            mixed_paid == [paid[0], 0] && idle_paid == [0, 0] && idle_buyer == 140,
            "timeout balances disagree",
        )?;
        require(
            earned[0].apply(&mut next, self.tier, COLLECT).is_err()
                && idle[0].apply(&mut next, self.tier, EXPIRY).is_err()
                && earned[1].apply(&mut mixed, self.tier, EXPIRY + 1).is_err(),
            "spent lease accepted again",
        )?;

        let proceeds = self.seller_proceeds(&next)?;
        let seller = proceeds.note.amount;
        if earned[1].due < self.openings[1].amount() {
            eprintln!(
                "Worker B bound an unreadable memo. Buyer recovered {} quote from B's ledger leaf.",
                self.openings[1].amount() - earned[1].due
            );
        }
        // Only exit from the selected history. B must obtain a new path after A exits.
        let destinations = [0, 1].map(|i| ExitDestination {
            owner: self.workers[i].owner_root,
            token: [91 + i as u8; 32],
        });
        for i in 0..2 {
            let receipt = receipts[i].as_ref().ok_or("missing paid delivery")?;
            let count = earned[i].envelopes.len();
            let other = WasmPool5Vault::open(WORKERS[1 - i], None)?;
            require(
                reopen(&next, &other, receipt, count).is_err(),
                "other operator decrypted proceeds",
            )?;
            drop(other);
            let destination = &destinations[i];
            let wallet = WasmPool5Vault::open(WORKERS[i], None)?;
            let note = reopen(&next, &wallet, receipt, count)?;
            let exit =
                prove_worker_exit(&next, self.tier, wallet, &note, None, destination, paid[i])?;
            if i == 0
                && std::env::var_os("DREGG_COMPARE_EXITS").as_deref()
                    == Some(std::ffi::OsStr::new("1"))
            {
                self.compare_exits(&next, collect, &receipts, &exit, destination, buyer)?;
            }
            // The equal amounts make a swapped operator a meaningful negative control.
            require(
                exit.apply(&mut next, self.tier, &destinations[1 - i], paid[i])
                    .is_err(),
                "worker exit accepted another operator's destination",
            )?;
            exit.apply(&mut next, self.tier, destination, paid[i])?;
            eprintln!(
                "Worker {} withdrew {} quote, vault {}, replay refused, proof {} B",
                i + 1,
                paid[i],
                next.vault_balance(&QUOTE),
                exit.proof.proof_bytes.len()
            );
        }
        require(
            self.recovered(&next, collect)? == buyer && unspent(&next, &proceeds),
            "worker exit changed another recipient's balance",
        )?;
        self.host = next;
        eprintln!("Settlement: worker ticks [{}, {}], proof bytes [{}, {}], claim order independent. Replacement watcher reconciled lost replies from channel nullifiers.",
            earned[0].ticks,earned[1].ticks,earned[0].proof.proof_bytes.len(),earned[1].proof.proof_bytes.len());
        eprintln!("Reopened balances: workers {paid:?}, buyer {buyer}, seller {seller}; buyer with B idle {mixed_buyer}, both idle {idle_buyer}.");
        Ok(Balances {
            paid,
            buyer,
            seller,
            mixed_buyer,
            idle_buyer,
        })
    }
}

struct Schedule {
    pool: ChainShieldedPool,
    paid: [u64; 2],
    buyer: u64,
    receipts: [Option<AuctionDelivery>; 2],
}

// No voucher, channel secret or prior wallet state enters this scan.
fn reopen(
    pool: &ChainShieldedPool,
    wallet: &WasmPool5Vault,
    delivery: &AuctionDelivery,
    count: usize,
) -> Result<DiscoveredPool5Note, String> {
    let mut notes = match count {
        2 => fixture::scan_pair(pool, *delivery, wallet)?,
        1 => {
            let memo = pool
                .published_memos()
                .get(delivery.first_memo)
                .ok_or("missing worker memo")?;
            require(
                pool5_joinsplit_memo_hash(&[memo]) == delivery.memo_hash,
                "wrong single memo",
            )?;
            wallet.scan_pool5_discovery_memos(&pool.pool_scope(), &[memo])
        }
        _ => return Err("unexpected worker delivery size".into()),
    };
    require(notes.len() == 1, "expected one worker note")?;
    let mut n = notes.pop().ok_or("missing worker proceeds")?;
    // Single-output memos may predict a position before a competing append.
    n.leaf_idx = delivery.first_leaf.into();
    n.nullifier = wallet.compute_nullifier(&n.commitment, n.leaf_idx, &pool.pool_scope());
    require(
        n.note.owner_root == wallet.owner_root()
            && n.note.commitment() == n.commitment
            && unspent(pool, &n),
        "worker proceeds missing or spent",
    )?;
    Ok(n)
}

// Per-operator fixture inputs. Only this wallet sees its own decrypted
// note and path. The host receives a proof and independent payout pins.
struct ExitDestination {
    owner: [u8; 32],
    token: [u8; 32],
}
impl ExitDestination {
    fn binding(&self) -> [u8; 32] {
        pool5_spend_binding(&[1; 32], &[3; 32], &self.owner, &self.token, 0, &[0; 32])
    }
}
struct WorkerExit {
    proof: Pool5ProofBundle,
    nullifier: [u8; 32],
    second: Option<[u8; 32]>,
    outputs: [[u8; 32]; 3],
}

fn worker_input(
    pool: &ChainShieldedPool,
    wallet: &WasmPool5Vault,
    n: &DiscoveredPool5Note,
) -> Result<Pool5VaultInput, String> {
    require(
        n.note.owner_root == wallet.owner_root()
            && n.note.is_standard()
            && n.note.amount > 0
            && n.note.commitment() == n.commitment
            && unspent(pool, n)
            && wallet.compute_nullifier(&n.commitment, n.leaf_idx, &pool.pool_scope())
                == n.nullifier,
        "exit requires an unspent note from this operator",
    )?;
    let index = u32::try_from(n.leaf_idx).map_err(err)?;
    Ok(Pool5VaultInput {
        note: n.note,
        is_dummy: false,
        leaf_idx: n.leaf_idx,
        path: pool
            .tree()
            .opening(index)
            .ok_or("missing worker opening")?
            .0,
    })
}

fn prove_worker_exit(
    pool: &ChainShieldedPool,
    tier: SolanaSecurityTier,
    wallet: WasmPool5Vault,
    note: &DiscoveredPool5Note,
    second: Option<&DiscoveredPool5Note>,
    destination: &ExitDestination,
    amount: u64,
) -> Result<WorkerExit, String> {
    require(
        destination.owner == wallet.owner_root(),
        "worker destination owner mismatch",
    )?;
    require(
        note.note
            .amount
            .checked_add(second.map_or(0, |n| n.note.amount))
            == Some(amount)
            && second.is_none_or(|n| n.nullifier != note.nullifier && n.leaf_idx != note.leaf_idx),
        "wrong amount or repeated input",
    )?;
    let owner = wallet.owner_root();
    let zero = || -> Result<_, String> {
        Ok(DrgPool5Note::standard(
            QUOTE,
            0,
            owner,
            draw_os_bytes().map_err(err)?,
        ))
    };
    let req = Pool5SpendRequest {
        mode: Pool5DepthMode::ProductionD12,
        tier,
        pool_root: pool.current_root(),
        pool_scope: pool.pool_scope(),
        tx_asset_id: QUOTE,
        inputs: [
            worker_input(pool, &wallet, note)?,
            match second {
                Some(n) => worker_input(pool, &wallet, n)?,
                None => Pool5VaultInput::dummy(12, owner, draw_os_bytes().map_err(err)?),
            },
        ],
        outputs: [zero()?, zero()?, zero()?],
        pub_out: amount,
        reveal_pub_asset_when_zero: false,
        binding: destination.binding(),
    };
    Ok(WorkerExit {
        proof: wallet.prove_spend(&req, &draw_os_bytes().map_err(err)?)?,
        nullifier: note.nullifier,
        second: second.map(|n| n.nullifier),
        outputs: req.outputs.map(|n| n.commitment()),
    })
}

impl WorkerExit {
    fn apply(
        &self,
        pool: &mut ChainShieldedPool,
        tier: SolanaSecurityTier,
        destination: &ExitDestination,
        amount: u64,
    ) -> Result<(), String> {
        let proof = &self.proof;
        let stmt = &proof.statement;
        require(
            proof.mode == Pool5DepthMode::ProductionD12
                && stmt.pool_root == pool.current_root()
                && stmt.pool_scope == pool.pool_scope()
                && stmt.binding == destination.binding()
                && stmt.nf0 == self.nullifier
                && self.second.is_none_or(|n| n == stmt.nf1)
                && (stmt.pub_asset, stmt.pub_out) == (QUOTE, amount)
                && stmt.cm_out == self.outputs,
            "withdrawal statement mismatch",
        )?;
        proof.verify(tier)?;
        let remaining = pool
            .vault_balance(&QUOTE)
            .checked_sub(amount)
            .ok_or("worker overdraft")?;
        pool.apply_spend_transition(stmt).map_err(err)?;
        let root = pool.current_root();
        require(
            pool.is_nullifier_spent(&self.nullifier)
                && pool.is_nullifier_spent(&stmt.nf1)
                && pool.apply_spend_transition(stmt).is_err()
                && pool.current_root() == root
                && pool.vault_balance(&QUOTE) == remaining,
            "worker withdrawal was not applied exactly once",
        )?;
        Ok(())
    }
}
