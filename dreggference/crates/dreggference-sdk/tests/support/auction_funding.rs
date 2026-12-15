//! Pool-backed variant of the cleartext auction fixture. Debit proofs pay
//! into a local reservation. The ledger stages changes until the whole book
//! admits, clears or refunds. No SPL custody or hidden issuance is implied.
use super::{
    auction::{book, Book, GOODS},
    fixture_tier, withdraw, AuctionDelivery, ChainShieldedPool, DiscoveredPool5Note, DrgPool5Note,
    Pool5DepthMode, Pool5SpendRequest, Pool5VaultInput, WasmPool5Vault, QUOTE,
};
use dreggference_sdk::dreggfi_router::draw_os_bytes;
use dsig_dark_coord::dark_fba::funded::{
    recovery::{CommittedBatch, RefundOpening},
    Holdings,
};
use dsig_dark_coord::dark_fba::DarkFbaClearingCert;
use dsig_field::keccak::Keccak256;
use panzk_passkey::prf_custody::compute_dir_id;
use panzk_passkey_wasm::pool5::Pool5ProofBundle;

type Word = [u8; 32];

fn reserve(held: Holdings) -> (Word, u64) {
    if held.goods > 0 {
        (GOODS, held.goods)
    } else {
        (QUOTE, held.quote)
    }
}

// Each owner approves its own slot and the common terms. The escrow
// destination has a different binding domain from an ordinary withdrawal.
fn scope(pool: Word) -> Word {
    Keccak256::new()
        .update(b"Pool5/FBA/v1")
        .update(&pool)
        .update(&GOODS)
        .update(&QUOTE)
        .finalize()
}

fn binding(pool: Word, book: &Book, i: usize) -> Word {
    let lock = book.locks[i];
    Keccak256::new()
        .update(b"Pool5/FBA/debit/v1")
        .update(&scope(pool))
        .update(&book.address)
        .update(&book.recipients[i].dir_id)
        .update(&book.terms.lot.to_le_bytes())
        .update(&book.terms.base.to_le_bytes())
        .update(&book.terms.step.to_le_bytes())
        .update(&[i as u8])
        .update(&lock.order.to_wire_bytes().unwrap())
        .update(&lock.held.key)
        .update(&lock.held.owner)
        .update(&lock.held.goods.to_le_bytes())
        .update(&lock.held.quote.to_le_bytes())
        .update(&lock.expiry.to_le_bytes())
        .finalize()
}

struct Escrow {
    host: ChainShieldedPool,
    live: CommittedBatch,
    directories: [Word; 2],
}

impl Escrow {
    fn admit(
        initial: &ChainShieldedPool,
        book: &Book,
        debits: &[Pool5ProofBundle; 2],
        salts: &[Word; 2],
        now: u64,
    ) -> Result<(Self, Vec<RefundOpening>), String> {
        let mut host = initial.clone();
        let pool = host.pool_scope();
        let (live, openings) = CommittedBatch::admit(
            scope(pool),
            book.address,
            book.salt,
            book.terms,
            &book.locks,
            salts,
        )
        .map_err(|e| format!("{e:?}"))?;
        for (i, proof) in debits.iter().enumerate() {
            let stmt = &proof.statement;
            let lock = book.locks[i];
            if now >= lock.expiry
                || book.recipients[i].owner_root != lock.held.owner
                || proof.mode != Pool5DepthMode::ProductionD12
                || (stmt.pub_asset, stmt.pub_out) != reserve(lock.held)
                || stmt.pub_out == 0
                || stmt.binding != binding(pool, book, i)
            {
                return Err("wrong auction debit".into());
            }
            book.recipients[i].verify().map_err(|e| format!("{e:?}"))?;
            proof.verify(fixture_tier())?;
            host.apply_spend_transition(stmt)
                .map_err(|e| format!("{e:?}"))?;
        }
        let directories = book.recipients.each_ref().map(|r| r.dir_id);
        Ok((
            Self {
                host,
                live,
                directories,
            },
            openings,
        ))
    }

    fn clear(
        &mut self,
        book: &Book,
        cert: &DarkFbaClearingCert,
        now: u64,
    ) -> Result<Vec<AuctionDelivery>, String> {
        if self.directories != book.recipients.each_ref().map(|r| r.dir_id) {
            return Err("changed auction discovery key".into());
        }
        // Only commit the staged delivery after the live reservation map
        // has checked the exact book, terms, owners, balances and deadlines.
        let mut staged = self.host.clone();
        let deliveries = staged
            .settle_funded_auction(
                book.salt,
                book.terms,
                &book.locks,
                cert,
                now,
                [GOODS, QUOTE],
                &book.recipients,
            )
            .map_err(|e| format!("{e:?}"))?;
        self.live
            .settle(book.salt, book.terms, &book.locks, cert, now)
            .map_err(|e| format!("{e:?}"))?;
        self.host = staged;
        Ok(deliveries)
    }

    // The caller has no choice of payee or amount. No book, delivery
    // service, custodian key or other wallet is needed on this path.
    fn recover(&mut self, opening: &RefundOpening, now: u64) -> Result<u32, String> {
        let mut staged = self.host.clone();
        let (index, _) = staged
            .deposit_note(refund_note(opening))
            .map_err(|e| format!("{e:?}"))?;
        self.live
            .recover(opening, now)
            .map_err(|e| format!("{e:?}"))?;
        self.host = staged;
        Ok(index)
    }
}

fn refund_note(opening: &RefundOpening) -> DrgPool5Note {
    let (asset, amount) = reserve(opening.held);
    let salt = Keccak256::new()
        .update(b"Pool5/FBA/refund/v1")
        .update(&opening.held.key)
        .update(&opening.salt)
        .finalize();
    DrgPool5Note::standard(
        asset,
        amount,
        opening.held.owner,
        salt[..24].try_into().unwrap(),
    )
}

pub fn backed_auction() -> (ChainShieldedPool, [AuctionDelivery; 2]) {
    let mut book = book().unwrap();
    let mut initial = ChainShieldedPool::new(book.domain, 12).unwrap();
    let deposits = [0, 1].map(|i| {
        let held = book.locks[i].held;
        let (asset, amount) = reserve(held);
        let note = DrgPool5Note::standard(asset, amount, held.owner, draw_os_bytes().unwrap());
        (note, initial.deposit_note(note).unwrap().0)
    });
    let debits = [0, 1].map(|i| {
        let wallet = WasmPool5Vault::open([41 + i as u8; 32], None).unwrap();
        let (note, idx) = deposits[i];
        let request = Pool5SpendRequest {
            mode: Pool5DepthMode::ProductionD12,
            tier: fixture_tier(),
            pool_root: initial.current_root(),
            pool_scope: initial.pool_scope(),
            tx_asset_id: note.asset_id,
            inputs: [
                Pool5VaultInput {
                    note,
                    is_dummy: false,
                    leaf_idx: idx.into(),
                    path: initial.tree().opening(idx).unwrap().0,
                },
                Pool5VaultInput::dummy(12, note.owner_root, draw_os_bytes().unwrap()),
            ],
            outputs: std::array::from_fn(|_| {
                DrgPool5Note::standard(note.asset_id, 0, note.owner_root, draw_os_bytes().unwrap())
            }),
            pub_out: note.amount,
            reveal_pub_asset_when_zero: false,
            binding: binding(initial.pool_scope(), &book, i),
        };
        let proof = wallet
            .prove_spend(&request, &draw_os_bytes().unwrap())
            .unwrap();
        eprintln!(
            "auction reserve {} {:?} {} bytes",
            note.amount,
            request.tier,
            proof.proof_bytes.len()
        );
        proof
    });
    let salts = [0, 1].map(|_| draw_os_bytes().unwrap());
    // The second party never approved an extended lock. The first
    // party's debit must remain unapplied after this failure.
    book.locks[1].expiry += 1;
    assert_eq!(
        Escrow::admit(&initial, &book, &debits, &salts, 6)
            .err()
            .as_deref(),
        Some("wrong auction debit")
    );
    assert_eq!(initial.spent_nullifier_count(), 0);
    book.locks[1].expiry -= 1;
    let (mut funded, openings) = Escrow::admit(&initial, &book, &debits, &salts, 6).unwrap();
    assert_eq!(funded.host.spent_nullifier_count(), 4);
    assert_eq!(
        (
            funded.host.vault_balance(&GOODS),
            funded.host.vault_balance(&QUOTE)
        ),
        (0, 0)
    );
    for debit in &debits {
        assert!(funded
            .host
            .apply_spend_transition(&debit.statement)
            .is_err());
    }
    // Fork at admission for a unilateral refund control. Neither run
    // can execute the competing terminal branch on its own ledger.
    let (mut idle, records) = Escrow::admit(&initial, &book, &debits, &salts, 6).unwrap();
    let cert = book.clear().unwrap();
    // A valid directory descriptor for the same spend root still needs
    // explicit approval. Changing only the discovery key loses delivery.
    let seller = book.recipients[0].clone();
    book.recipients[0].ek_1024 = book.recipients[1].ek_1024;
    book.recipients[0].dir_id = compute_dir_id(&seller.pk_prf, &book.recipients[0].ek_1024);
    book.recipients[0].verify().unwrap();
    assert_eq!(
        funded.clear(&book, &cert, 7).unwrap_err(),
        "changed auction discovery key"
    );
    book.recipients[0] = seller;
    let issued = funded.clear(&book, &cert, 7).unwrap();
    for opening in &openings {
        assert!(funded.recover(opening, 8).is_err());
    }
    assert_eq!(funded.host.tree().len(), 2 + 2 * 3 + 4);
    assert_eq!(funded.host.published_memos().len(), 4);
    assert!(idle.clear(&book, &cert, 8).is_err());
    let pending = idle.host.current_root();
    assert!(idle.recover(&records[1], 7).is_err());
    assert_eq!(idle.host.current_root(), pending);
    drop((book, cert, debits, initial));
    for i in [1, 0] {
        let opening = &records[i];
        let leaf_idx = idle.recover(opening, 8).unwrap().into();
        assert!(idle.recover(opening, 9).is_err());
        let wallet = WasmPool5Vault::open([41 + i as u8; 32], None).unwrap();
        let note = refund_note(opening);
        let commitment = note.commitment();
        assert_eq!(idle.host.leaf_commitment(leaf_idx), Some(commitment));
        let recovered = DiscoveredPool5Note {
            note,
            leaf_idx,
            commitment,
            memo_index: 0,
            app_metadata: Vec::new(),
            nullifier: wallet.compute_nullifier(&commitment, leaf_idx, &idle.host.pool_scope()),
        };
        withdraw(&mut idle.host, &wallet, &recovered, None, 30 + i as u8);
    }
    assert_eq!(
        (
            idle.host.vault_balance(&GOODS),
            idle.host.vault_balance(&QUOTE)
        ),
        (0, 0)
    );
    (funded.host, issued.try_into().unwrap())
}
