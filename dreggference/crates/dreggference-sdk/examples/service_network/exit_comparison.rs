//! DREGG_COMPARE_EXITS=1 fragments A's actual payout on a fork of the
//! settled ledger. One wallet owns both notes. No extra work or deposit.
use super::*;
use dreggference_sdk::dreggfi_router::DreggFiRouterError;
use dreggference_wire::pool5::{Pool5Error, Pool5SpendPublic};

// Competing statements are checked on their successful branches first.
fn conflict(p: &mut ChainShieldedPool, s: &Pool5SpendPublic) -> Result<(), String> {
    let view = |p: &ChainShieldedPool| {
        (
            p.current_root(),
            p.tree().len(),
            p.spent_nullifier_count(),
            p.vault_balance(&QUOTE),
            p.published_memos().len(),
        )
    };
    let before = view(p);
    require(
        p.is_known_root(&s.pool_root)
            && matches!(
                p.apply_spend_transition(s),
                Err(DreggFiRouterError::Pool5(Pool5Error::NullifierAlreadySpent))
            )
            && view(p) == before,
        "wrong conflict or mutated ledger",
    )
}

fn split(
    pool: &mut ChainShieldedPool,
    recipient: &WalletPublicDescriptor,
    receipt: &AuctionDelivery,
    claim: &Claim,
    tier: SolanaSecurityTier,
) -> Result<(AuctionDelivery, Pool5ProofBundle), String> {
    let wallet = WasmPool5Vault::open(WORKERS[0], None)?;
    let earned = reopen(pool, &wallet, receipt, claim.envelopes.len())?;
    require(
        earned.commitment == claim.statement.payee_proceeds_cm
            && earned.note.amount == claim.due
            && claim.due > 1,
        "cannot fragment these proceeds",
    )?;
    let make = |amount| -> Result<_, String> {
        Ok(DrgPool5Note::standard(
            QUOTE,
            amount,
            recipient.owner_root,
            draw_os_bytes().map_err(err)?,
        ))
    };
    let pair = [make(1)?, make(claim.due - 1)?];
    let scope = pool.pool_scope();
    let seal = |slot| {
        seal_dreggfi_joinsplit_memo(recipient, &scope, &pair, TREE_POOL5_L1, slot).map_err(err)
    };
    let memos = [seal(0)?, seal(1)?];
    let memo_hash = pool5_joinsplit_memo_hash(&[&memos[0], &memos[1]]);
    let req = Pool5SpendRequest {
        mode: Pool5DepthMode::ProductionD12,
        tier,
        pool_root: pool.current_root(),
        pool_scope: scope,
        tx_asset_id: QUOTE,
        inputs: [
            worker_input(pool, &wallet, &earned)?,
            Pool5VaultInput::dummy(12, recipient.owner_root, draw_os_bytes().map_err(err)?),
        ],
        outputs: [pair[0], pair[1], make(0)?],
        pub_out: 0,
        reveal_pub_asset_when_zero: false,
        binding: pool5_spend_binding(&[1; 32], &[3; 32], &[0; 32], &[0; 32], 0, &memo_hash),
    };
    let proof = wallet.prove_spend(&req, &draw_os_bytes().map_err(err)?)?;
    proof.verify(tier)?;
    let s = &proof.statement;
    require(
        s.pool_scope == scope
            && s.pool_root == pool.current_root()
            && s.nf0 == earned.nullifier
            && s.pub_out == 0
            && s.binding == req.binding
            && s.cm_out == req.outputs.map(|n| n.commitment()),
        "split differs from request",
    )?;
    let balance = pool.vault_balance(&QUOTE);
    let ([a, b, c], _) = pool.apply_spend_transition(s).map_err(err)?;
    require(
        b == a + 1
            && c == b + 1
            && pool.vault_balance(&QUOTE) == balance
            && pool.is_nullifier_spent(&earned.nullifier),
        "split altered reserves",
    )?;
    let delivery = AuctionDelivery {
        first_leaf: a,
        first_memo: pool.published_memos().len(),
        memo_hash,
    };
    for memo in memos {
        pool.publish_memo(memo);
    }
    conflict(pool, s)?;
    Ok((delivery, proof))
}

fn scan(
    pool: &ChainShieldedPool,
    receipt: AuctionDelivery,
) -> Result<[DiscoveredPool5Note; 2], String> {
    let wallet = WasmPool5Vault::open(WORKERS[0], None)?;
    fixture::scan_pair(pool, receipt, &wallet)?
        .try_into()
        .map_err(|_| "missing split receipts".into())
}

impl Escrow {
    pub(super) fn compare_exits(
        &self,
        settled: &ChainShieldedPool,
        claims: [&Claim; 2],
        receipts: &[Option<AuctionDelivery>; 2],
        direct: &WorkerExit,
        destination: &ExitDestination,
        buyer: u64,
    ) -> Result<(), String> {
        let a = receipts[0].as_ref().ok_or("missing A delivery")?;
        let b = receipts[1].as_ref().ok_or("missing B delivery")?;
        let mut fragmented = settled.clone();
        let (receipt, split_proof) =
            split(&mut fragmented, &self.workers[0], a, claims[0], self.tier)?;
        let amount = claims[0].due;
        let balance = settled.vault_balance(&QUOTE);
        let wallet = || WasmPool5Vault::open(WORKERS[0], None);
        let other = || WasmPool5Vault::open(WORKERS[1], None);
        require(
            fixture::scan_pair(&fragmented, receipt, &other()?)?.is_empty(),
            "another operator read the split",
        )?;
        let [x, y] = scan(&fragmented, receipt)?;
        require(
            (x.note.amount, y.note.amount) == (1, amount - 1),
            "wrong split amounts",
        )?;
        let foreign = reopen(&fragmented, &other()?, b, claims[1].envelopes.len())?;
        require(
            worker_input(&fragmented, &wallet()?, &foreign).is_err(),
            "cross-operator combination accepted",
        )?;

        // An unsplit exit and fragmentation compete for A's original earnings.
        let mut baseline = settled.clone();
        direct.apply(&mut baseline, self.tier, destination, amount)?;
        conflict(&mut baseline, &split_proof.statement)?;
        conflict(&mut fragmented, &direct.proof.statement)?;
        // All three candidate proofs use the same initial root and destination.
        let both = prove_worker_exit(
            &fragmented,
            self.tier,
            wallet()?,
            &x,
            Some(&y),
            destination,
            amount,
        )?;
        let mut combined = fragmented.clone();
        both.apply(&mut combined, self.tier, destination, amount)?;
        let [left, right] = scan(&fragmented, receipt)?;
        let solo = |n: &DiscoveredPool5Note| {
            prove_worker_exit(
                &fragmented,
                self.tier,
                wallet()?,
                n,
                None,
                destination,
                n.note.amount,
            )
        };
        let first = solo(&left)?;
        let second = solo(&right)?;
        let mut separate = fragmented.clone();
        first.apply(&mut separate, self.tier, destination, left.note.amount)?;
        conflict(&mut separate, &both.proof.statement)?;
        let [spent, live] = scan(&separate, receipt)?;
        require(
            !unspent(&separate, &spent) && unspent(&separate, &live),
            "first solo withdrawal consumed the other note",
        )?;
        // Apply the already verified second statement at the historical
        // root retained after the first append, in both orders.
        let mut reverse = fragmented.clone();
        second.apply(&mut reverse, self.tier, destination, right.note.amount)?;
        conflict(&mut reverse, &both.proof.statement)?;
        for (pool, exit) in [(&mut separate, &second), (&mut reverse, &first)] {
            pool.apply_spend_transition(&exit.proof.statement)
                .map_err(err)?;
            conflict(pool, &exit.proof.statement)?;
            conflict(&mut combined, &exit.proof.statement)?;
        }
        for pool in [&combined, &separate, &reverse] {
            let [spent_x, spent_y] = scan(pool, receipt)?;
            let untouched = reopen(pool, &other()?, b, claims[1].envelopes.len())?;
            require(
                pool.is_nullifier_spent(&spent_x.nullifier)
                    && pool.is_nullifier_spent(&spent_y.nullifier)
                    && pool.vault_balance(&QUOTE) == balance - amount
                    && pool.vault_balances() == baseline.vault_balances()
                    && untouched.commitment == foreign.commitment
                    && self.recovered(pool, claims)? == buyer
                    && self.seller_proceeds(pool)?.note.amount == 110,
                "exit changed another balance or failed to consume both notes",
            )?;
        }
        eprintln!("Worker A fragmentation control, quote {}+{}: private split {} B (separate setup), unsplit exit {} B, two-input exit {} B, two solo exits {}+{}={} B. Both orders and competing spends checked. Vault {}.",
          x.note.amount,y.note.amount,split_proof.proof_bytes.len(),direct.proof.proof_bytes.len(),
          both.proof.proof_bytes.len(),first.proof.proof_bytes.len(),second.proof.proof_bytes.len(),
          first.proof.proof_bytes.len()+second.proof.proof_bytes.len(),combined.vault_balance(&QUOTE));
        Ok(())
    }
}
