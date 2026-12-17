//! Spend an opened workshop receipt without a public withdrawal. The first
//! two outputs use paired discovery frames. The third is zero-value padding.
//! The caller authenticates the host snapshot and the supplier descriptor.
use super::{
    entropy, tree, ChainDomain, DrgPool5Note, Pool5DepthMode, Pool5SpendPublic, Pool5SpendRequest,
    Pool5VaultInput, Result, SolanaSecurityTier, WasmPool5Vault, QUOTE, TREE_POOL5_L1,
};
use dreggference_sdk::dreggfi_router::{
    ledger::split_change,
    local_market::{circulation_binding, private_payment_binding},
    ChainShieldedPool,
};
use dreggference_wire::pool5::POOL5_QUAD_DEPTH;
use panzk_passkey_wasm::pool5::{seal_pool5_joinsplit_memo, Pool5WalletDescriptor};

fn domain() -> ChainDomain {
    ChainDomain::Solana {
        cluster_genesis: [2; 32],
        program_id: [1; 32],
        pool_id: [3; 32],
    }
}

fn check_pool(pool: &ChainShieldedPool) -> Result<()> {
    if pool.depth() != POOL5_QUAD_DEPTH || pool.pool_scope() != domain().pool_scope() {
        return Err("expected the workshop D12 pool".into());
    }
    Ok(())
}

fn check_input(
    input: &Pool5VaultInput,
    vault: &WasmPool5Vault,
    root: [u8; 32],
) -> Result<[u8; 32]> {
    if input.is_dummy
        || input.note.owner_root != vault.owner_root()
        || !input.note.is_standard()
        || input.note.asset_id != QUOTE
        || input.note.amount == 0
    {
        return Err("expected an owned positive quote note".into());
    }
    let cm = input.note.commitment();
    tree::check_path(cm, input.leaf_idx.try_into()?, root, &input.path)?;
    Ok(vault.compute_nullifier(&cm, input.leaf_idx, &domain().pool_scope()))
}

/// Replace an old inclusion path (for example, from [super::RetainedNote::open])
/// at the original index. A later occurrence of the same commitment cannot
/// substitute for that receipt.
pub fn refresh(
    pool: &ChainShieldedPool,
    vault: &WasmPool5Vault,
    mut input: Pool5VaultInput,
) -> Result<Pool5VaultInput> {
    check_pool(pool)?;
    if pool.leaf_commitment(input.leaf_idx) != Some(input.note.commitment()) {
        return Err("receipt absent from its ordered position".into());
    }
    input.path = pool
        .tree()
        .opening(input.leaf_idx.try_into()?)
        .ok_or("missing receipt path")?
        .0;
    let nf = check_input(&input, vault, pool.current_root())?;
    if pool.is_nullifier_spent(&nf) {
        return Err("receipt already spent".into());
    }
    Ok(input)
}

fn seal(
    supplier: &Pool5WalletDescriptor,
    worker: &Pool5WalletDescriptor,
    pair: &[DrgPool5Note; 2],
) -> Result<Vec<Vec<u8>>> {
    let scope = domain().pool_scope();
    [supplier, worker]
        .into_iter()
        .enumerate()
        .map(|(slot, dest)| {
            Ok(seal_pool5_joinsplit_memo(
                &dest.ek_1024,
                &dest.dir_id,
                &scope,
                pair,
                TREE_POOL5_L1,
                slot as u8,
                &entropy()?,
            )?)
        })
        .collect()
}

/// Pay a distinct supplier and return positive change to the worker. Returns
/// the checked statement, raw D12 proof and ordered encrypted frames. The
/// vault verifies the proof locally before releasing it for authorization.
#[allow(clippy::type_complexity)]
pub fn prove(
    input: Pool5VaultInput,
    worker: &WasmPool5Vault,
    supplier: &Pool5WalletDescriptor,
    amount: u64,
    root: [u8; 32],
    tier: SolanaSecurityTier,
) -> Result<(Pool5SpendPublic, Vec<u8>, Vec<Vec<u8>>)> {
    prove_with(input, worker, supplier, amount, root, tier, true)
}
/// Ordinary onward spend, without a retained operator ticket.
pub fn prove_payment(
    input: Pool5VaultInput,
    worker: &WasmPool5Vault,
    supplier: &Pool5WalletDescriptor,
    amount: u64,
    root: [u8; 32],
    tier: SolanaSecurityTier,
) -> Result<(Pool5SpendPublic, Vec<u8>, Vec<Vec<u8>>)> {
    prove_with(input, worker, supplier, amount, root, tier, false)
}

fn prove_with(
    input: Pool5VaultInput,
    worker: &WasmPool5Vault,
    supplier: &Pool5WalletDescriptor,
    amount: u64,
    root: [u8; 32],
    tier: SolanaSecurityTier,
    retained: bool,
) -> Result<(Pool5SpendPublic, Vec<u8>, Vec<Vec<u8>>)> {
    let nf0 = check_input(&input, worker, root)?;
    supplier.verify()?;
    let owner = worker.descriptor();
    if supplier.owner_root == owner.owner_root || supplier.dir_id == owner.dir_id {
        return Err("expected an independent supplier wallet".into());
    }
    // Dreggference.D12Room.split64 decides the split and gives the change.
    let change = split_change(input.note.amount, amount)
        .ok_or("payment and worker change must both be positive")?;
    let pair = [
        DrgPool5Note::standard(QUOTE, amount, supplier.owner_root, entropy()?),
        DrgPool5Note::standard(QUOTE, change, owner.owner_root, entropy()?),
    ];
    let frames = seal(supplier, &owner, &pair)?;
    let scope = domain().pool_scope();
    let dummy = Pool5VaultInput::dummy(POOL5_QUAD_DEPTH, owner.owner_root, entropy()?);
    let nf1 = worker.compute_nullifier(
        &dummy.note.commitment(),
        dreggference_wire::pool5::pool5_input_index(dummy.leaf_idx, true),
        &scope,
    );
    let request = Pool5SpendRequest {
        mode: Pool5DepthMode::ProductionD12,
        tier,
        pool_scope: scope,
        pool_root: root,
        tx_asset_id: QUOTE,
        inputs: [input, dummy],
        outputs: [
            pair[0],
            pair[1],
            DrgPool5Note::standard(QUOTE, 0, owner.owner_root, entropy()?),
        ],
        pub_out: 0,
        reveal_pub_asset_when_zero: false,
        binding: if retained {
            circulation_binding(domain(), &frames)?
        } else {
            private_payment_binding(domain(), &frames)?
        },
    };
    let expected = Pool5SpendPublic {
        pool_scope: scope,
        pool_root: root,
        nf0,
        nf1,
        cm_out: request.outputs.map(|note| note.commitment()),
        pub_out: 0,
        pub_asset: [0; 32],
        binding: request.binding,
    };
    let proved = worker.prove_spend(&request, &entropy()?)?;
    if proved.statement != expected {
        return Err("proved spend differs from the requested private payment".into());
    }
    Ok((expected, proved.proof_bytes, frames))
}

/// Recover slot 0 (supplier) or 1 (worker change) from the authenticated
/// append coordinates, ordered frame hash and current ledger alone. Compare
/// the returned amount with the invoice before treating it as payment.
pub fn discover(
    pool: &ChainShieldedPool,
    vault: &WasmPool5Vault,
    first: u32,
    first_memo: usize,
    memo_hash: [u8; 32],
    slot: u8,
) -> Result<Pool5VaultInput> {
    check_pool(pool)?;
    if slot > 1 || first.checked_add(2).is_none_or(|i| i >= pool.tree().len()) {
        return Err("invalid private spend output position".into());
    }
    let Some([pay, change, ..]) = pool.published_memos().get(first_memo..) else {
        return Err("missing circulation frames".into());
    };
    let cm = |i: u32| {
        pool.leaf_commitment(i.into())
            .ok_or("missing payment commitment")
    };
    let path = |i| pool.tree().opening(i).ok_or("missing payment path");
    let commitments = [cm(first)?, cm(first + 1)?];
    let payment_path = path(first)?.0;
    let change_path = path(first + 1)?.0;
    let notes = vault.scan_pool5_joinsplit_memos(
        &pool.pool_scope(),
        TREE_POOL5_L1,
        &pool.current_root(),
        first.into(),
        &commitments,
        [&payment_path, &change_path],
        &memo_hash,
        [pay, change],
    )?;
    let [found] = notes.as_slice() else {
        return Err("expected one private payment for this wallet".into());
    };
    if found.memo_index != usize::from(slot)
        || found.leaf_idx != u64::from(first) + u64::from(slot)
        || found.note.asset_id != QUOTE
        || found.note.amount == 0
        || pool.is_nullifier_spent(&found.nullifier)
    {
        return Err("wrong or spent private payment".into());
    }
    Ok(Pool5VaultInput {
        note: found.note,
        is_dummy: false,
        leaf_idx: found.leaf_idx,
        path: if slot == 0 { payment_path } else { change_path },
    })
}

#[test]
fn recover_private_outputs_across_later_appends() -> Result<()> {
    use super::pool5_joinsplit_memo_hash;

    let worker = WasmPool5Vault::open([44; 32], None)?;
    let supplier = WasmPool5Vault::open([45; 32], None)?.descriptor();
    let pair = [
        DrgPool5Note::standard(QUOTE, 7, supplier.owner_root, [1; 24]),
        DrgPool5Note::standard(QUOTE, 3, worker.owner_root(), [2; 24]),
    ];
    let frames = seal(&supplier, &worker.descriptor(), &pair)?;
    let hash = pool5_joinsplit_memo_hash(&[&frames[0], &frames[1]]);
    let mut pool = ChainShieldedPool::new(domain(), POOL5_QUAD_DEPTH).unwrap();
    // Exercise discovery in isolation. The ordered ledger verifies proofs
    // before applying a spend. Here only its public append is a fixture.
    pool.deposit_note(DrgPool5Note::standard(
        QUOTE,
        10,
        worker.owner_root(),
        [3; 24],
    ))
    .unwrap();
    let mut spend = Pool5SpendPublic {
        pool_scope: pool.pool_scope(),
        pool_root: pool.current_root(),
        nf0: [7; 32],
        nf1: [8; 32],
        cm_out: [pair[0].commitment(), pair[1].commitment(), [9; 32]],
        pub_asset: [0; 32],
        pub_out: 0,
        binding: circulation_binding(domain(), &frames)?,
    };
    pool.apply_spend_transition(&spend).unwrap();
    for frame in frames {
        pool.publish_memo(frame);
    }
    let change = discover(&pool, &worker, 1, 0, hash, 1)?;
    assert_eq!(change.note, pair[1]);
    pool.deposit_note(DrgPool5Note::standard(QUOTE, 2, [4; 32], [5; 24]))
        .unwrap();
    assert!(check_input(&change, &worker, pool.current_root()).is_err());
    assert_eq!(
        refresh(&pool, &worker, change)?,
        discover(&pool, &worker, 1, 0, hash, 1)?
    );

    let receiver = WasmPool5Vault::open([45; 32], None)?;
    let payment = discover(&pool, &receiver, 1, 0, hash, 0)?;
    assert_eq!(payment.note, pair[0]);
    assert!(discover(&pool, &worker, 1, 0, hash, 0).is_err());
    assert!(discover(&pool, &receiver, 0, 0, hash, 0).is_err());
    assert!(discover(&pool, &receiver, 1, 0, [0; 32], 0).is_err());
    assert!(discover(&pool, &receiver, u32::MAX, 0, hash, 0).is_err());

    spend.pool_root = pool.current_root();
    spend.nf0 = check_input(&payment, &receiver, spend.pool_root)?;
    spend.nf1 = [10; 32];
    spend.cm_out = [[11; 32], [12; 32], [13; 32]];
    pool.apply_spend_transition(&spend).unwrap();
    assert!(discover(&pool, &receiver, 1, 0, hash, 0).is_err());
    assert!(refresh(&pool, &receiver, payment).is_err());
    assert_eq!(discover(&pool, &worker, 1, 0, hash, 1)?.note, pair[1]);
    Ok(())
}
