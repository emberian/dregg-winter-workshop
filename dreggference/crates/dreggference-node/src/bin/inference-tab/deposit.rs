//! Direct public deposit of a native Devnet channel. Its note preimage,
//! depositor and amount are public on chain. The seed, channel secret,
//! payee / refund credentials and prompts never enter the transaction.
use super::*;
use dreggference_sdk::{coreceipt_flash::ix_deposit_pool5_note, pool_tab::zk_vk_frozen};
use dreggference_wire::{
    coreceipt_flash::DepositPool5NoteArgs,
    pool5::{pool5_off, POOL5_QUAD_ZERO_HASHES},
    pool5_payword::pool5_payword_d12_vk,
    pool_spend::quad_path_root,
};
use dsig_solana_wire::wire::{VK_DIGEST, VK_HEADER_BYTES, VK_MAGIC, VK_PHASE};
use solana_signature::Signature;
use solana_signer::{Signer, SignerError};
use std::cell::OnceCell;

// A generic RPC send can obtain another blockhash if no status appears
// before expiry. A deposit using that hash would be a second debit.
// Allow only the first signed message and retain its lookup ID before
// returning the signature to the broadcaster.
struct OneDeposit<'a> {
    key: &'a dyn Signer,
    dir: &'a Path,
    issued: OnceCell<(Vec<u8>, Signature)>,
}

impl Signer for OneDeposit<'_> {
    fn try_pubkey(&self) -> std::result::Result<Address, SignerError> {
        self.key.try_pubkey()
    }
    fn is_interactive(&self) -> bool {
        self.key.is_interactive()
    }
    fn try_sign_message(&self, message: &[u8]) -> std::result::Result<Signature, SignerError> {
        if let Some((first, signature)) = self.issued.get() {
            if first == message {
                return Ok(*signature);
            }
            return Err(SignerError::Custom(
                "deposit already authorized. Reconcile deposit.signature before any new order"
                    .into(),
            ));
        }
        let signature = self.key.try_sign_message(message)?;
        save(
            self.dir,
            "deposit.signature",
            signature.to_string().as_bytes(),
            false,
        )
        .map_err(|_| SignerError::Custom("cannot persist deposit ID".into()))?;
        self.issued
            .set((message.to_vec(), signature))
            .map_err(|_| SignerError::Custom("duplicate deposit authorization".into()))?;
        Ok(signature)
    }
}

pub(super) fn state(pool: &FundingPool, rpc: &mut RpcChainClient) -> Result<Pool5State<Vec<u8>>> {
    let (pk, bump) = pool5_pda(&pool.program, &pool.pool_id);
    let account = rpc.get_account_info(&pk)?.ok_or("missing Devnet pool")?;
    let state = Pool5State::load(account.data).ok_or("invalid Pool5 data")?;
    if account.owner != pool.program
        || account.executable
        || state.bump() != bump
        || *state.pool_id() != pool.pool_id
        || state.pool_scope(pool.program.as_array()) != pool.scope
        || state.verifier_program() != pool.verifier.as_array()
        || state.payword_vk_digest() != &pool.payword_vk
        || usize::from(state.depth()) != POOL5_QUAD_DEPTH
        || state.min_security_tier() != SolanaSecurityTier::Everyday80.tag()
    {
        return Err("unexpected Devnet D12 deployment".into());
    }
    Ok(state)
}

pub(super) fn check(pool: &FundingPool, rpc: &mut RpcChainClient) -> Result<()> {
    if rpc.verify_not_mainnet()? != GENESIS {
        return Err("wrong Devnet genesis".into());
    }
    state(pool, rpc)?;
    for addr in [pool.program, pool.verifier] {
        if !rpc.get_account_info(&addr)?.is_some_and(|a| a.executable) {
            return Err("missing executable".into());
        }
    }
    let vk = rpc
        .get_account_info(&VK.parse()?)?
        .ok_or("missing PayWord registration")?;
    if vk.owner != pool.verifier
        || vk.executable
        || !zk_vk_frozen(&vk.data)
        || !vk.data.starts_with(VK_MAGIC)
        || vk.data.get(VK_DIGEST..VK_PHASE) != Some(pool.payword_vk.as_slice())
        || vk.data.get(VK_HEADER_BYTES..) != Some(pool5_payword_d12_vk().0.as_slice())
    {
        return Err("wrong or unfinished PayWord registration".into());
    }
    Ok(())
}

// At an append, earlier children come from the frontier and every later
// child is empty. Confirm the resulting root independently on the network.
fn opening(state: &Pool5State<Vec<u8>>, index: u32, leaf: Word) -> Result<Opening> {
    if index >= state.capacity() || usize::from(state.depth()) != POOL5_QUAD_DEPTH {
        return Err("expected room for a D12 channel".into());
    }
    let siblings = std::array::from_fn(|lvl| {
        let pos = ((index >> (2 * lvl)) & 3) as usize;
        std::array::from_fn(|i| {
            let at = pool5_off::FRONTIER + lvl * 96 + i * 32;
            Hex(if i < pos {
                state.as_bytes()[at..at + 32]
                    .try_into()
                    .expect("Pool5State checked length")
            } else {
                POOL5_QUAD_ZERO_HASHES[lvl]
            })
        })
    });
    Ok(Opening {
        version: 1,
        index: index.into(),
        commitment: leaf,
        siblings,
    })
}

#[allow(clippy::too_many_arguments)]
pub(super) fn fund(
    dir: &Path,
    pool: &FundingPool,
    rpc: &mut RpcChainClient,
    worker: [u8; 32],
    buyer: &WalletPublicDescriptor,
    payer_path: &Path,
    ticks: u64,
) -> Result<()> {
    if !valid_ticks(ticks) {
        return Err("unsupported lease size".into());
    }
    if dir.join("seed").try_exists()? || dir.join("grant.json").try_exists()? {
        return Err("reservation already exists, refusing another deposit".into());
    }
    check(pool, rpc)?;
    let raw: Zeroizing<Vec<u8>> = Zeroizing::new(private_json(payer_path)?);
    let payer =
        solana_keypair::Keypair::try_from(raw.as_slice()).map_err(|_| "invalid local fee payer")?;
    let seed = Zeroizing::new(draw_os_bytes::<32>().map_err(|_| "entropy")?);
    let slot = rpc.get_slot()?;
    let terms = Terms::open_registered(
        &seed,
        ticks,
        PRICE,
        slot.checked_add(LEASE_SLOTS).ok_or("slot overflow")?,
        worker,
        buyer.owner_root,
    )
    .map_err(|_| "invalid terms")?;
    let amount = terms.registered_amount().map_err(|_| "invalid lease")?;
    let secret = Zeroizing::new(draw_os_bytes::<32>().map_err(|_| "entropy")?);
    let salt = Zeroizing::new(draw_os_bytes::<24>().map_err(|_| "entropy")?);
    let note = terms.channel_note(pool.asset, amount, &secret, *salt);
    let request = Request::new(pool, &terms, amount, &secret, &salt);
    let current = state(pool, rpc)?;
    if current.capacity() - current.next_leaf_index() < 3 {
        return Err("pool near capacity".into());
    }
    let mut grant = Grant {
        opening: opening(&current, current.next_leaf_index(), request.commitment)?,
        request,
        buyer: RefundContact {
            pk_prf: Hex(buyer.pk_prf),
            dir_id: Hex(buyer.dir_id),
            ek_1024: Hex(buyer.ek_1024),
        },
    };
    let (checked, _) = grant.check(pool, worker, ticks)?;
    if checked != terms || checked.max_ticks != ticks || amount != PRICE * ticks {
        return Err("reservation did not commit the requested number of ticks".into());
    }
    let ix = ix_deposit_pool5_note(
        &pool.program,
        &payer.pubkey(),
        &pool.pool_id,
        &DepositPool5NoteArgs { note, decimals: 0 },
        None,
    );
    // Retain the credentials and exact opening first, even on ambiguous RPC failure.
    save(dir, "seed", &*seed, false)?;
    save(
        dir,
        "grant.json",
        &Zeroizing::new(serde_json::to_vec(&grant)?),
        false,
    )?;
    save(dir, "slot", &slot.to_le_bytes(), false)?;
    rpc.set_compute_unit_price(None);
    let once = OneDeposit {
        key: &payer,
        dir,
        issued: OnceCell::new(),
    };
    let receipt = rpc.send_and_confirm(&[ix], &once, &[&once])?;
    if once
        .issued
        .get()
        .is_none_or(|(_, sig)| sig.to_string() != receipt.signature)
    {
        return Err("deposit signature mismatch. Retain the original order".into());
    }
    eprintln!(
        "Devnet deposit {} at slot {}, {} lamports reserved through slot {}",
        receipt.signature, receipt.slot, amount, terms.expiry_slot
    );
    let after = state(pool, rpc)?;
    if !after.is_known_root(&quad_path_root(&grant.request.commitment.0, &grant.path())) {
        // A concurrent append may have beaten our transaction. For the last
        // append the earlier frontier children still match its insertion.
        let last = after
            .next_leaf_index()
            .checked_sub(1)
            .ok_or("empty pool after deposit")?;
        grant.opening = opening(&after, last, grant.request.commitment)?;
        if after.current_root() != quad_path_root(&grant.request.commitment.0, &grant.path()) {
            return Err("deposit landed amid competing appends. Refresh opening from public history, never redeposit".into());
        }
        save(
            dir,
            "grant.json",
            &Zeroizing::new(serde_json::to_vec(&grant)?),
            true,
        )?;
    }
    let confirmed = grant.observe(pool, rpc, terms, receipt.slot)?;
    save(dir, "slot", &confirmed.to_le_bytes(), true)?;
    Ok(())
}

#[test]
fn frontier_matches_tree_through_quad_boundaries() {
    use dreggference_wire::pool5::{Pool5Params, SparsePool5Tree, POOL5_STATE_LEN};
    let mut state = Pool5State::init(
        vec![0; POOL5_STATE_LEN],
        &Pool5Params {
            pool_id: [1; 32],
            cluster_genesis: [2; 32],
            verifier_program: [3; 32],
            spend_vk_digest: [4; 32],
            coreceipt_fill_vk_digest: [5; 32],
            payword_vk_digest: [6; 32],
            joinsplit_vk_digest: [7; 32],
            association_vk_digest: [8; 32],
            depth: 12,
            bump: 255,
            min_security_tier: 1,
        },
    )
    .unwrap();
    let mut tree = SparsePool5Tree::new(12).unwrap();
    for i in 1u32..=257 {
        let mut leaf = [0; 32];
        leaf[..4].copy_from_slice(&i.to_le_bytes());
        let before = opening(&state, i - 1, Hex(leaf)).unwrap();
        let (_, root) = state.insert_leaf(leaf).unwrap();
        assert_eq!(tree.insert(leaf).unwrap().1, root);
        let (path, _) = tree.opening(i - 1).unwrap();
        let after = opening(&state, i - 1, Hex(leaf)).unwrap();
        for (lvl, step) in path.iter().enumerate() {
            assert_eq!(before.siblings[lvl].map(|w| w.0), step.siblings);
            assert_eq!(after.siblings[lvl].map(|w| w.0), step.siblings);
        }
    }
}

#[test]
fn deposit_retries_cannot_authorize_another_blockhash() {
    // Inert stand-in for the local signer. No keys or network calls.
    struct Stub;
    impl Signer for Stub {
        fn try_pubkey(&self) -> std::result::Result<Address, SignerError> {
            Ok(Address::from([9; 32]))
        }
        fn is_interactive(&self) -> bool {
            false
        }
        fn try_sign_message(&self, _: &[u8]) -> std::result::Result<Signature, SignerError> {
            Ok(Signature::from([42; 64]))
        }
    }
    let tmp = tempfile::tempdir().unwrap();
    let payer = || OneDeposit {
        key: &Stub,
        dir: tmp.path(),
        issued: OnceCell::new(),
    };
    let first = payer();
    let sig = first.try_sign_message(b"one").unwrap();
    assert_eq!(
        fs::read_to_string(tmp.path().join("deposit.signature")).unwrap(),
        sig.to_string()
    );
    assert_eq!(first.try_sign_message(b"one").unwrap(), sig);
    assert!(first.try_sign_message(b"two").is_err());
    assert!(payer().try_sign_message(b"two").is_err());
}
