//! Fresh operator reads the authenticated post-claim ledger and discovers
//! its note. It needs neither the lease opening nor the buyer's custody.
use super::*;
use dreggference_sdk::dreggfi_router::draw_os_bytes;
use dreggference_wire::{pool5::DrgPool5Note, pool5_discovery::TREE_POOL5_L1};
use panzk_passkey_wasm::pool5::{
    DiscoveredPool5Note, Pool5SpendRequest, Pool5VaultInput, WasmPool5Vault,
};

fn entropy<const N: usize>() -> Result<[u8; N]> {
    Ok(draw_os_bytes().map_err(|e| format!("exit entropy: {e:?}"))?)
}

pub(super) fn prove(dir: &Path) -> Result<()> {
    let mut input = std::io::stdin().lock();
    let pool = reopen(&dir.join("settled.bin"), fixed(&mut input)?)?;
    let delivery = read_delivery(&mut input)?;
    let amount = u64::from_le_bytes(fixed(&mut input)?);
    let vault = WasmPool5Vault::open(fund::escrow::worker_prf()?, None)?;
    let note = discover(&pool, &vault, delivery, amount, false, false)?;
    let first = delivery.first_leaf;
    let owner = vault.owner_root();
    let zero = || -> Result<_> { Ok(DrgPool5Note::standard(QUOTE, 0, owner, entropy()?)) };
    let request = Pool5SpendRequest {
        mode: Pool5DepthMode::ProductionD12,
        tier: tier(),
        pool_scope: pool.pool_scope(),
        pool_root: pool.current_root(),
        tx_asset_id: QUOTE,
        inputs: [
            Pool5VaultInput {
                note: note.note,
                is_dummy: false,
                leaf_idx: note.leaf_idx,
                path: pool.tree().opening(first).ok_or("missing path")?.0,
            },
            Pool5VaultInput::dummy(12, owner, entropy()?),
        ],
        outputs: [zero()?, zero()?, zero()?],
        pub_out: amount,
        reveal_pub_asset_when_zero: false,
        binding: destination(),
    };
    let start = Instant::now();
    let proof = vault.prove_spend(&request, &entropy()?)?;
    let stmt = &proof.statement;
    if stmt.nf0 != note.nullifier || stmt.cm_out != request.outputs.map(|n| n.commitment()) {
        return Err("proof differs from discovered note or expected outputs".into());
    }
    eprintln!(
        "worker reopened one encrypted receipt, proved D12 exit in {:?} ({} B)",
        start.elapsed(),
        proof.proof_bytes.len()
    );
    let mut out = std::io::stdout().lock();
    for field in [stmt.nf0, stmt.nf1].into_iter().chain(stmt.cm_out) {
        out.write_all(&field)?;
    }
    out.write_all(&proof.proof_bytes)?;
    Ok(())
}

fn read_delivery(input: &mut impl Read) -> Result<AuctionDelivery> {
    Ok(AuctionDelivery {
        memo_hash: fixed(input)?,
        first_leaf: u32::from_le_bytes(fixed(input)?),
        first_memo: u32::from_le_bytes(fixed(input)?) as usize,
    })
}

fn discover(
    pool: &Pool,
    vault: &WasmPool5Vault,
    delivery: AuctionDelivery,
    amount: u64,
    refund_side: bool,
    spent: bool,
) -> Result<DiscoveredPool5Note> {
    let first = delivery.first_leaf;
    let second = first.checked_add(1).ok_or("claim index overflow")?;
    let frames = pool
        .published_memos()
        .get(delivery.first_memo..)
        .ok_or("missing claim")?;
    let cm = |i: u32| pool.leaf_commitment(i.into()).ok_or("missing output");
    let path = |i| pool.tree().opening(i).ok_or("missing inclusion path");
    let mut notes = match frames {
        [pay] if !refund_side && pool5_joinsplit_memo_hash(&[pay]) == delivery.memo_hash => {
            // Sealing a single-output memo precedes ledger ordering. A
            // concurrent deposit may take its suggested position. Only the
            // exact committed append and wallet-owned note define this exit.
            let mut found = vault.scan_pool5_discovery_memos(&pool.pool_scope(), &[pay]);
            if let [note] = found.as_mut_slice() {
                if note.commitment != cm(first)? || note.note.commitment() != note.commitment {
                    return Err("delivery differs from ordered worker output".into());
                }
                note.leaf_idx = u64::from(first);
                note.nullifier =
                    vault.compute_nullifier(&note.commitment, note.leaf_idx, &pool.pool_scope());
            }
            found
        }
        [pay, refund] => vault.scan_pool5_joinsplit_memos(
            &pool.pool_scope(),
            TREE_POOL5_L1,
            &pool.current_root(),
            first.into(),
            &[cm(first)?, cm(second)?],
            [&path(first)?.0, &path(second)?.0],
            &delivery.memo_hash,
            [pay, refund],
        )?,
        _ => return Err("unexpected claim delivery".into()),
    };
    let [note] = notes.as_slice() else {
        return Err("expected one receipt for this wallet".into());
    };
    let owner = vault.owner_root();
    let position = first + u32::from(refund_side);
    if note.leaf_idx != u64::from(position)
        || note.note.owner_root != owner
        || !note.note.is_standard()
        || note.note.commitment() != cm(position)?
        || note.commitment != cm(position)?
        || note.note.asset_id != QUOTE
        || amount == 0
        || vault.compute_nullifier(&note.commitment, note.leaf_idx, &pool.pool_scope())
            != note.nullifier
        || pool.is_nullifier_spent(&note.nullifier) != spent
    {
        return Err("unexpected recipient, amount or nullifier status".into());
    }

    if note.note.amount != amount {
        return Err("wrong earned quote or refund".into());
    }
    Ok(notes.pop().ok_or("missing receipt")?)
}

// Confirmation checks the entire transition from a pinned predecessor.
// The pin must arrive through the receiver's authenticated host channel.
fn framed(input: &mut impl Read, limit: usize) -> Result<Vec<u8>> {
    let len = u32::from_le_bytes(fixed(input)?) as usize;
    if len == 0 || len > limit {
        return Err("missing or oversized confirmation record".into());
    }
    let mut bytes = vec![0; len];
    input.read_exact(&mut bytes)?;
    Ok(bytes)
}

fn verify_exit(
    mut predecessor: Pool,
    expected_nf: Word,
    amount: u64,
    response: &[u8],
    candidate: &[u8],
    terminal: Word,
) -> Result<()> {
    let mut proof = response;
    let statement = Pool5SpendPublic {
        pool_root: predecessor.current_root(),
        pool_scope: predecessor.pool_scope(),
        nf0: fixed(&mut proof)?,
        nf1: fixed(&mut proof)?,
        cm_out: [fixed(&mut proof)?, fixed(&mut proof)?, fixed(&mut proof)?],
        pub_asset: QUOTE,
        pub_out: amount,
        binding: destination(),
    };
    if statement.nf0 != expected_nf {
        return Err("withdrawal consumed another note".into());
    }
    verify_pool5_proof(
        Pool5DepthMode::ProductionD12,
        &statement,
        tier(),
        tier(),
        proof,
    )?;
    let balance = predecessor
        .vault_balance(&QUOTE)
        .checked_sub(amount)
        .ok_or("vault overdraft")?;
    predecessor
        .apply_spend_transition(&statement)
        .map_err(|e| format!("receiver refused exit: {e:?}"))?;
    let (expected_bytes, expected_pin) = predecessor.export_ledger()?;
    if predecessor.vault_balance(&QUOTE) != balance
        || expected_pin != terminal
        || expected_bytes != candidate
    {
        return Err("candidate differs from verified withdrawal".into());
    }
    Ok(())
}

// Before proving return the decrypted receipt's nullifier. Confirmation also
// consumes a framed predecessor and proof; the candidate occupies the remainder.
// Its ACK means a verified candidate, not that the host durably committed it.
pub(super) fn inspect(spent: bool) -> Result<()> {
    let mut input = std::io::stdin().lock();
    let pin = fixed(&mut input)?;
    let delivery = read_delivery(&mut input)?;
    let amount = u64::from_le_bytes(fixed(&mut input)?);
    let vault = WasmPool5Vault::open(fund::escrow::worker_prf()?, None)?;
    if !spent {
        let pool = Pool::reopen_ledger(&bounded(input, MAX_LEDGER_BYTES)?, pin)?;
        let note = discover(&pool, &vault, delivery, amount, false, false)?;
        std::io::stdout().write_all(&note.nullifier)?;
        return Ok(());
    }
    let expected_nf: Word = fixed(&mut input)?;
    let predecessor_pin = fixed(&mut input)?;
    let predecessor = Pool::reopen_ledger(&framed(&mut input, MAX_LEDGER_BYTES)?, predecessor_pin)?;
    let note = discover(&predecessor, &vault, delivery, amount, false, false)?;
    if note.nullifier != expected_nf {
        return Err("withdrawal consumed another note".into());
    }
    let response = framed(&mut input, MAX_PROOF)?;
    let candidate = bounded(input, MAX_LEDGER_BYTES)?;
    verify_exit(
        predecessor,
        note.nullifier,
        amount,
        &response,
        &candidate,
        pin,
    )?;
    std::io::stdout().write_all(&pin)?;
    Ok(())
}

#[test]
fn single_receipt_uses_ordered_position_after_an_unrelated_insert() {
    use dreggference_sdk::dreggfi_router::{seal_dreggfi_discovery_memo, DreggFiClientWallet};
    let mut pool = Pool::new(
        ChainDomain::Solana {
            cluster_genesis: [2; 32],
            program_id: [1; 32],
            pool_id: [3; 32],
        },
        12,
    )
    .unwrap();
    let vault = WasmPool5Vault::open([45; 32], None).unwrap();
    let wallet = DreggFiClientWallet::from_webauthn_prf([45; 32], None)
        .unwrap()
        .descriptor();
    let note = DrgPool5Note::standard(QUOTE, 3, wallet.owner_root, [5; 24]);
    let scope = pool.pool_scope();
    let memo = seal_dreggfi_discovery_memo(&wallet.ek_1024, &wallet.dir_id, &scope, &note, 0, &[])
        .unwrap();
    let delivery = AuctionDelivery {
        first_leaf: 1,
        first_memo: 0,
        memo_hash: pool5_joinsplit_memo_hash(&[&memo]),
    };
    pool.deposit_note(DrgPool5Note::standard(QUOTE, 7, [4; 32], [6; 24]))
        .unwrap();
    pool.deposit_note(note).unwrap();
    pool.publish_memo(memo);
    let found = discover(&pool, &vault, delivery, 3, false, false).unwrap();
    assert_eq!(found.leaf_idx, 1);
    assert_eq!(
        found.nullifier,
        vault.compute_nullifier(&found.commitment, 1, &scope)
    );
    assert!(discover(
        &pool,
        &vault,
        AuctionDelivery {
            first_leaf: 0,
            ..delivery
        },
        3,
        false,
        false
    )
    .is_err());
    let other = WasmPool5Vault::open([43; 32], None).unwrap();
    assert!(discover(&pool, &other, delivery, 3, false, false).is_err());
}

#[test]
fn receiver_rejects_unproved_spent_marker_candidate() {
    let mut pool = Pool::new(
        ChainDomain::Solana {
            cluster_genesis: [2; 32],
            program_id: [1; 32],
            pool_id: [3; 32],
        },
        12,
    )
    .unwrap();
    pool.deposit_note(DrgPool5Note::standard(QUOTE, 4, [4; 32], [5; 24]))
        .unwrap();
    let (before, before_pin) = pool.export_ledger().unwrap();
    let statement = Pool5SpendPublic {
        pool_root: pool.current_root(),
        pool_scope: pool.pool_scope(),
        nf0: [5; 32],
        nf1: [6; 32],
        cm_out: [[7; 32], [8; 32], [9; 32]],
        pub_asset: QUOTE,
        pub_out: 4,
        binding: destination(),
    };
    // A host can fabricate a structurally valid snapshot with spent markers.
    pool.apply_spend_transition(&statement).unwrap();
    let (candidate, terminal) = pool.export_ledger().unwrap();
    assert!(Pool::reopen_ledger(&candidate, terminal)
        .unwrap()
        .is_nullifier_spent(&statement.nf0));
    let response: Vec<u8> = [statement.nf0, statement.nf1]
        .into_iter()
        .chain(statement.cm_out)
        .flatten()
        .collect();
    assert!(verify_exit(
        Pool::reopen_ledger(&before, before_pin).unwrap(),
        statement.nf0,
        4,
        &response,
        &candidate,
        terminal
    )
    .is_err());
}

// Fixture-only buyer. The independent worker exit never needs this key.
pub(super) fn buyer(dir: &Path) -> Result<()> {
    let mut input = std::io::stdin().lock();
    let pin = fixed(&mut input)?;
    let delivery = read_delivery(&mut input)?;
    let pool = reopen(&dir.join("withdrawn.bin"), pin)?;
    let first = delivery.first_leaf;
    let change = pool
        .published_memos()
        .get(
            delivery
                .first_memo
                .checked_sub(1)
                .ok_or("missing change index")?,
        )
        .ok_or("missing buyer delivery")?;
    let vault = WasmPool5Vault::open([42; 32], None)?;
    let remainder = discover(&pool, &vault, delivery, 6, true, false)?;
    let notes = vault.scan_pool5_discovery_memos(&pool.pool_scope(), &[change]);
    let [saved] = notes.as_slice() else {
        return Err("missing buyer change".into());
    };
    if saved.note.owner_root != vault.owner_root()
        || saved.note.asset_id != QUOTE
        || saved.note.amount != 130
        || pool.leaf_commitment(saved.leaf_idx) != Some(saved.note.commitment())
        || pool.is_nullifier_spent(&saved.nullifier)
        || saved.leaf_idx >= u64::from(first)
    {
        return Err("buyer change not spendable".into());
    }
    let total = saved.note.amount + remainder.note.amount;
    std::io::stdout().write_all(&total.to_le_bytes())?;
    Ok(())
}
