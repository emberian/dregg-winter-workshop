// SPDX-License-Identifier: AGPL-3.0-or-later
//! The buyer's one-signature deposit of a PayWord channel into Pool5
//! (`DEPOSIT_POOL5_NOTE`, opcode 97) and its frontier opening.
//!
//! The note preimage, the depositor and the amount are public on chain. The
//! channel secret, the payer seed, the payee and refund credentials and the
//! prompts never enter the transaction. The depositor pays from its own funds:
//! native SOL, or its token account of the pool's asset.
//!
//! The deposit is signed once. A generic RPC send can fetch another blockhash
//! when no status appears before expiry, and a deposit under that hash would be
//! a second debit, so [`deposit`] lets the signer authorize only the first
//! message and retains its signature (`deposit.signature`) before it returns
//! the signature to the broadcaster. It also retains the grant (`grant.json`)
//! before sending, so an ambiguous RPC failure never loses the opening.
use super::{
    wallet::{save, Grant, Hex, Opening, RefundContact, Request, Word},
    FundingPool,
};
use crate::{
    chain::{ChainClient, RpcChainClient},
    paid_service::LiveLease,
};
use dreggference_sdk::{
    coreceipt_flash::{ix_deposit_pool5_note, pool5_pda},
    dreggfi_router::WalletPublicDescriptor,
    pool_tab::zk_vk_frozen,
};
use dreggference_wire::{
    coreceipt_flash::DepositPool5NoteArgs,
    pool5::{pool5_off, Pool5State, POOL5_QUAD_DEPTH, POOL5_QUAD_ZERO_HASHES},
    pool5_payword::{pool5_payword_d12_vk, Pool5PayWordChannelTerms as Terms},
    pool_spend::quad_path_root,
};
use dsig_solana_wire::{
    pcs::SolanaSecurityTier,
    wire::{VK_DIGEST, VK_HEADER_BYTES, VK_MAGIC, VK_PHASE},
};
use solana_address::Address;
use solana_signature::Signature;
use solana_signer::{Signer, SignerError};
use std::{cell::OnceCell, path::Path};
use zeroize::Zeroizing;
type Result<T> = std::result::Result<T, String>;

fn chain(e: crate::chain::ChainError) -> String {
    e.to_string()
}

struct OneDeposit<'a> {
    key: &'a dyn Signer,
    dir: &'a Path,
    /// The file in `dir` that keeps the signature.
    name: &'a str,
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
        save(self.dir, self.name, signature.to_string().as_bytes(), false)
        .map_err(|_| SignerError::Custom("cannot persist deposit ID".into()))?;
        self.issued
            .set((message.to_vec(), signature))
            .map_err(|_| SignerError::Custom("duplicate deposit authorization".into()))?;
        Ok(signature)
    }
}

/// The RPC must serve the cluster whose genesis the pool's scope binds.
pub fn check_cluster(pool: &FundingPool, rpc: &mut RpcChainClient) -> Result<()> {
    let genesis: Address = rpc
        .verify_not_mainnet()
        .map_err(chain)?
        .parse()
        .map_err(|_| "unreadable genesis hash")?;
    pool.check_genesis(genesis.as_array())
        .map_err(|_| "RPC serves another cluster than the deployment")?;
    Ok(())
}

/// The pool account of `pool`, once it is the depth-12 deployment the
/// description names.
pub fn state(pool: &FundingPool, rpc: &mut RpcChainClient) -> Result<Pool5State<Vec<u8>>> {
    let (pk, bump) = pool5_pda(&pool.program, &pool.pool_id);
    let account = rpc
        .get_account_info(&pk)
        .map_err(chain)?
        .ok_or("missing Pool5 pool")?;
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
        return Err("unexpected D12 Pool5 deployment".into());
    }
    Ok(state)
}

/// The cluster, the pool, both programs and the frozen PayWord key account `vk`.
pub fn check(pool: &FundingPool, vk: Address, rpc: &mut RpcChainClient) -> Result<()> {
    check_cluster(pool, rpc)?;
    state(pool, rpc)?;
    for addr in [pool.program, pool.verifier] {
        if !rpc
            .get_account_info(&addr)
            .map_err(chain)?
            .is_some_and(|a| a.executable)
        {
            return Err("missing executable".into());
        }
    }
    let vk = rpc
        .get_account_info(&vk)
        .map_err(chain)?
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

/// The opening of `leaf` appended at `index`: earlier children come from the
/// pool's frontier and every later child is empty. The resulting root is
/// confirmed independently against the pool after the append.
pub fn opening(state: &Pool5State<Vec<u8>>, index: u32, leaf: Word) -> Result<Opening> {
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

/// Where the deposited asset comes from: the depositor's token account of the
/// pool's asset, its token program and the mint's decimals. `None` in
/// [`deposit`] is native SOL.
#[derive(Clone, Copy)]
pub struct TokenSource {
    pub account: Address,
    pub program: Address,
    pub decimals: u8,
}

/// A confirmed deposit, admitted on the cluster.
pub struct Funded {
    pub grant: Grant,
    pub lease: LiveLease,
    /// Confirmed bank at which the channel was admitted.
    pub slot: u64,
    pub signature: String,
}

/// Deposit the channel of `terms` worth `amount` under the buyer's `secret`
/// and `salt`, paid and signed by `payer`, then admit it on the cluster.
/// `dir` is the buyer's private order directory: it must not already hold a
/// grant. The grant names `buyer` as the refund contact.
#[allow(clippy::too_many_arguments)]
pub fn deposit(
    dir: &Path,
    pool: &FundingPool,
    rpc: &mut RpcChainClient,
    payer: &dyn Signer,
    terms: Terms,
    amount: u64,
    secret: &[u8; 32],
    salt: &[u8; 24],
    buyer: &WalletPublicDescriptor,
    source: Option<TokenSource>,
) -> Result<Funded> {
    if dir
        .join("grant.json")
        .try_exists()
        .map_err(|e| e.to_string())?
    {
        return Err("reservation already exists, refusing another deposit".into());
    }
    check_cluster(pool, rpc)?;
    let note = terms.channel_note(pool.asset, amount, secret, *salt);
    let request = Request::new(pool, &terms, amount, secret, salt);
    let current = state(pool, rpc)?;
    if current.capacity() - current.next_leaf_index() < 3 {
        return Err("pool near capacity".into());
    }
    let mut grant = Grant {
        opening: opening(&current, current.next_leaf_index(), request.commitment)?,
        request,
        buyer: RefundContact::of(buyer),
    };
    let (checked, _) =
        grant.check_lease(pool, terms.payee_owner_root, terms.unit_price, terms.max_ticks)?;
    if checked != terms {
        return Err("reservation did not commit the agreed terms".into());
    }
    let ix = ix_deposit_pool5_note(
        &pool.program,
        &payer.pubkey(),
        &pool.pool_id,
        &DepositPool5NoteArgs {
            note,
            decimals: source.map_or(0, |s| s.decimals),
        },
        source.as_ref().map(|s| (&s.account, &s.program)),
    );
    let encode = |g: &Grant| serde_json::to_vec(g).map(Zeroizing::new).map_err(|e| e.to_string());
    save(dir, "grant.json", &encode(&grant)?, false)?;
    rpc.set_compute_unit_price(None);
    let once = OneDeposit {
        key: payer,
        dir,
        name: "deposit.signature",
        issued: OnceCell::new(),
    };
    let receipt = rpc.send_and_confirm(&[ix], &once, &[&once]).map_err(chain)?;
    if once
        .issued
        .get()
        .is_none_or(|(_, sig)| sig.to_string() != receipt.signature)
    {
        return Err("deposit signature mismatch. Retain the original order".into());
    }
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
        save(dir, "grant.json", &encode(&grant)?, true)?;
    }
    let (lease, slot) = grant.admit(pool, rpc, terms, receipt.slot)?;
    Ok(Funded {
        grant,
        lease,
        slot,
        signature: receipt.signature,
    })
}

/// The openings of `leaves` appended in order to `state`, each at the root right after its own
/// append, which the pool keeps among its recent roots.
pub fn append_openings(state: &Pool5State<Vec<u8>>, leaves: &[[u8; 32]]) -> Result<Vec<Opening>> {
    let mut state = Pool5State::load(state.as_bytes().to_vec()).ok_or("invalid Pool5 data")?;
    let mut out = Vec::with_capacity(leaves.len());
    for leaf in leaves {
        out.push(opening(&state, state.next_leaf_index(), Hex(*leaf))?);
        state.insert_leaf(*leaf).map_err(|e| format!("{e:?}"))?;
    }
    Ok(out)
}

/// Deposit (`97`) the standard `note` from `payer`'s native SOL, signed once (the signature is
/// kept in `dir/name`). Returns the note's opening and the transaction signature; the opening's
/// root is checked among the pool's recent roots after confirmation.
pub fn deposit_note(
    dir: &Path,
    name: &str,
    pool: &FundingPool,
    rpc: &mut RpcChainClient,
    payer: &dyn Signer,
    note: dreggference_wire::pool5::DrgPool5Note,
) -> Result<(Opening, String)> {
    check_cluster(pool, rpc)?;
    if note.asset_id != pool.asset {
        return Err("the note is in another asset than the pool's".into());
    }
    let before = state(pool, rpc)?;
    let ix = ix_deposit_pool5_note(
        &pool.program,
        &payer.pubkey(),
        &pool.pool_id,
        &DepositPool5NoteArgs { note, decimals: 0 },
        None,
    );
    rpc.set_compute_unit_price(None);
    let once = OneDeposit {
        key: payer,
        dir,
        name,
        issued: OnceCell::new(),
    };
    let receipt = rpc.send_and_confirm(&[ix], &once, &[&once]).map_err(chain)?;
    let cm = note.commitment();
    let [opening] = append_openings(&before, &[cm])?
        .try_into()
        .map_err(|_| "one opening")?;
    let after = state(pool, rpc)?;
    if !after.is_known_root(&quad_path_root(&cm, &opening.path())) {
        return Err("deposit landed amid competing appends. Refresh its opening from public history".into());
    }
    Ok((opening, receipt.signature))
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
        name: "deposit.signature",
        issued: OnceCell::new(),
    };
    let first = payer();
    let sig = first.try_sign_message(b"one").unwrap();
    assert_eq!(
        std::fs::read_to_string(tmp.path().join("deposit.signature")).unwrap(),
        sig.to_string()
    );
    assert_eq!(first.try_sign_message(b"one").unwrap(), sig);
    assert!(first.try_sign_message(b"two").is_err());
    assert!(payer().try_sign_message(b"two").is_err());
}
