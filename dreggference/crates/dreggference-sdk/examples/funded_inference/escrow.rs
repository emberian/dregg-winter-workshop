//! Local ledger adapter. The test PRFs and trusted reserves are fixtures.
//! Funding and collection use the same depth-12 proofs as the SDK lifecycle.
use super::{tier, QUOTE};
use dreggference_sdk::dreggfi_router::{
    draw_os_bytes, seal_dreggfi_discovery_memo, seal_dreggfi_joinsplit_memo, AuctionDelivery,
    ChainShieldedPool, DreggFiClientWallet, PayWordStatus, WalletPublicDescriptor,
};
use dreggference_wire::{
    pool5::{pool5_spend_binding, DrgPool5Note},
    pool5_discovery::TREE_POOL5_L1,
    pool5_joinsplit::pool5_joinsplit_memo_hash,
    pool5_payword::{
        pool5_payword_binding, prove_pool5_payword_settle_os, Pool5PayWordChannelTerms,
        Pool5PayWordSettleWitness, ShieldedPayWordVerifier, PAYWORD_SETTLE_MODE_REFUND,
        PAYWORD_SETTLE_MODE_TICKS, POOL5_PAYWORD_DEFAULT_MAX_STEPS,
    },
};
use panzk_passkey::prf_custody::FaceIdPrfCustody;
use panzk_passkey_wasm::pool5::{
    DiscoveredPool5Note, Pool5DepthMode, Pool5SpendRequest, Pool5VaultInput, WasmPool5Vault,
};

#[path = "../../tests/support/auction.rs"]
mod fixture;

#[allow(dead_code)]
#[path = "operator_wallet.rs"]
pub(crate) mod operator_wallet;

// Shared examples remain buyer 42 unless their entry point explicitly opts in.
static LOCAL_BUYER: std::sync::OnceLock<u8> = std::sync::OnceLock::new();

/// Native fixture entry points call this before any mode dispatch. Separate
/// processes can select independent buyers without changing other examples.
#[allow(dead_code)]
pub(super) fn configure_buyer_from_env() -> Result<(), String> {
    let id = match std::env::var("DREGG_LOCAL_BUYER") {
        Err(std::env::VarError::NotPresent) => 42,
        Ok(value) => parse_buyer(&value)?,
        Err(_) => return Err("DREGG_LOCAL_BUYER must be 42 or 44".into()),
    };
    if *LOCAL_BUYER.get_or_init(|| id) != id {
        return Err("local buyer identity already configured".into());
    }
    Ok(())
}

/// The wallet PRF secret in the owner-only 32-byte file named by `var`, or
/// `None` when `var` is unset. A deployed buyer or operator names its own
/// wallet this way; the numbered fixture wallets serve the local workshop only.
pub(crate) fn prf_file(var: &str) -> Result<Option<[u8; 32]>, String> {
    let Some(path) = std::env::var_os(var) else {
        return Ok(None);
    };
    let bad = |what: &str| format!("{var}: {what}");
    let meta = std::fs::symlink_metadata(&path).map_err(|e| bad(&e.to_string()))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if meta.permissions().mode() & 0o077 != 0 {
            return Err(bad("wallet secret must be owner-only"));
        }
    }
    if !meta.is_file() || meta.len() != 32 {
        return Err(bad("expected a regular file of 32 bytes"));
    }
    let prf: [u8; 32] = std::fs::read(&path)
        .map_err(|e| bad(&e.to_string()))?
        .try_into()
        .map_err(|_| bad("expected 32 bytes"))?;
    if prf == [0; 32] {
        return Err(bad("empty wallet secret"));
    }
    Ok(Some(prf))
}

/// Buyer-owned operations only. Positive-tick collection uses its own key.
pub(super) fn buyer_prf() -> Result<[u8; 32], String> {
    if let Some(prf) = prf_file("DREGG_BUYER_PRF")? {
        return Ok(prf);
    }
    Ok([*LOCAL_BUYER.get_or_init(|| 42); 32])
}

fn parse_buyer(value: &str) -> Result<u8, String> {
    match value {
        "42" => Ok(42),
        "44" => Ok(44),
        _ => Err("DREGG_LOCAL_BUYER must be 42 or 44".into()),
    }
}
/// Independent fixture settlement keys. The operator and exit processes
/// choose their own key; a buyer selects a public descriptor by owner root.
pub(crate) fn worker_prf() -> Result<[u8; 32], String> {
    if let Some(prf) = prf_file("DREGG_WORKER_PRF")? {
        return Ok(prf);
    }
    match std::env::var("DREGG_LOCAL_WORKER").as_deref() {
        Err(std::env::VarError::NotPresent) | Ok("43") => Ok([43; 32]),
        Ok("45") => Ok([45; 32]),
        _ => Err("DREGG_LOCAL_WORKER must be 43 or 45".into()),
    }
}

pub(super) fn worker_descriptor(owner: [u8; 32]) -> Result<WalletPublicDescriptor, String> {
    if let Some(prf) = prf_file("DREGG_WORKER_PRF")? {
        let d = descriptor(prf)?;
        if d.owner_root == owner {
            return Ok(d);
        }
    }
    for id in [43, 45] {
        let d = match operator_wallet::payee(id) {
            Some(known) => known.clone(),
            None => descriptor([id; 32])?,
        };
        if d.owner_root == owner {
            return Ok(d);
        }
    }
    Err("unknown local worker payout".into())
}
fn reserve(terms: &Pool5PayWordChannelTerms) -> Result<u64, String> {
    if terms.expiry_slot <= 450 {
        return Err("lease must cover the local collection slot".into());
    }
    terms.registered_amount().map_err(err)
}

pub struct Escrow {
    pub scope: [u8; 32],
    pub leaf: [u8; 32],
    pub secret: [u8; 32],
    pub salt: [u8; 24],
    host: ChainShieldedPool,
    index: u32,
    change_memo: usize,
    #[allow(dead_code)]
    pub recovered_quote: u64,
    buyer: WalletPublicDescriptor,
    worker: WalletPublicDescriptor,
}

fn err(e: impl std::fmt::Debug) -> String {
    format!("local Pool5: {e:?}")
}

pub(super) fn descriptor(id: [u8; 32]) -> Result<WalletPublicDescriptor, String> {
    Ok(DreggFiClientWallet::from_webauthn_prf(id, None)
        .map_err(err)?
        .descriptor())
}

#[allow(dead_code)]
pub(super) fn worker_root() -> Result<[u8; 32], String> {
    Ok(descriptor(worker_prf()?)?.owner_root)
}
#[allow(dead_code)]
pub(super) fn buyer_root() -> Result<[u8; 32], String> {
    Ok(descriptor(buyer_prf()?)?.owner_root)
}
fn seal_single(
    who: &WalletPublicDescriptor,
    scope: &[u8; 32],
    note: &DrgPool5Note,
    index: u64,
) -> Result<Vec<u8>, String> {
    seal_dreggfi_discovery_memo(&who.ek_1024, &who.dir_id, scope, note, index, &[]).map_err(err)
}

fn recovered(host: &ChainShieldedPool, notes: &[DiscoveredPool5Note]) -> Result<u64, String> {
    let [n] = notes else {
        return Err("expected one discovered output".into());
    };
    if n.note.asset_id != QUOTE
        || host.leaf_commitment(n.leaf_idx) != Some(n.note.commitment())
        || host.is_nullifier_spent(&n.nullifier)
    {
        return Err("missing, spent or unexpected output".into());
    }
    Ok(n.note.amount)
}

pub fn auction() -> Result<(ChainShieldedPool, AuctionDelivery), String> {
    auction_on(None)
}

pub fn auction_on(
    pool: Option<ChainShieldedPool>,
) -> Result<(ChainShieldedPool, AuctionDelivery), String> {
    let (host, [_, delivery]) = fixture::auction_on(pool, buyer_prf()?[0])?;
    // The ready screen reports decrypted, spendable auction outputs.
    buyer_quote(&host, delivery, &WasmPool5Vault::open(buyer_prf()?, None)?)?;
    Ok((host, delivery))
}

fn buyer_quote(
    host: &ChainShieldedPool,
    delivery: AuctionDelivery,
    wallet: &WasmPool5Vault,
) -> Result<DiscoveredPool5Note, String> {
    let pair = fixture::scan_pair(host, delivery, wallet)?;
    let [goods, quote] = pair.as_slice() else {
        return Err("missing auction proceeds".into());
    };
    if (goods.note.asset_id, goods.note.amount) != (fixture::GOODS, 10)
        || recovered(host, std::slice::from_ref(quote))?
            != dreggference_sdk::provider_market::workshop::EXPECTED_PROCEEDS
    {
        return Err("unexpected partial fill".into());
    }
    if host.is_nullifier_spent(&goods.nullifier) || host.vault_balance(&QUOTE) < quote.note.amount {
        return Err("unexpected auction ledger".into());
    }
    Ok(pair.into_iter().nth(1).expect("pair checked above"))
}

pub fn fund(
    host: ChainShieldedPool,
    delivery: AuctionDelivery,
    terms: Pool5PayWordChannelTerms,
) -> Result<Escrow, String> {
    fund_with_opening(
        host,
        delivery,
        terms,
        draw_os_bytes().map_err(err)?,
        draw_os_bytes().map_err(err)?,
    )
}

/// A selected provider can sign the proposed leaf before the buyer spends.
pub fn fund_with_opening(
    host: ChainShieldedPool,
    delivery: AuctionDelivery,
    terms: Pool5PayWordChannelTerms,
    secret: [u8; 32],
    salt: [u8; 24],
) -> Result<Escrow, String> {
    let (bank, ()) = fund_authorized(host, delivery, terms, secret, salt, |amount| {
        let change = amount
            .amount()
            .checked_sub(reserve(&terms)?)
            .ok_or("insufficient auction proceeds")?;
        Ok(((), change))
    })?;
    Ok(bank)
}
/// Only buyer_quote can admit a fresh balance. In particular the buyer CLI
/// cannot pass a quoted price, a JSON report or a prior receipt in its place.
pub(super) struct Proceeds(u64);
impl Proceeds {
    pub(super) fn amount(&self) -> u64 {
        self.0
    }
}

/// Reopen the exact workshop funding snapshot. The auction appends the
/// seller pair then the buyer pair. The next spend appends the channel and
/// its change, with one new discovery memo. Do not use the later live tip.
#[allow(dead_code)]
pub(super) fn verify_reserve_source(
    pool: &ChainShieldedPool,
    index: u32,
    terms: &Pool5PayWordChannelTerms,
) -> Result<u64, String> {
    let first_leaf = index.checked_sub(2).ok_or("missing buyer auction pair")?;
    let memos = pool.published_memos();
    let first_memo = memos.len().checked_sub(3).ok_or("missing funding memos")?;
    let frames = &memos[first_memo..];
    let delivery = AuctionDelivery {
        first_leaf,
        first_memo,
        memo_hash: pool5_joinsplit_memo_hash(&[&frames[0], &frames[1]]),
    };
    let wallet = WasmPool5Vault::open(buyer_prf()?, None)?;
    let pair = fixture::scan_pair(pool, delivery, &wallet)?;
    let [goods, quote] = pair.as_slice() else {
        return Err("missing original auction delivery".into());
    };
    let remaining = wallet.scan_pool5_discovery_memos(&pool.pool_scope(), &[&frames[2]]);
    let change = recovered(pool, &remaining)?;
    if (goods.note.asset_id, goods.note.amount) != (fixture::GOODS, 10)
        || quote.note.asset_id != QUOTE
        || quote.leaf_idx + 1 != u64::from(index)
        || !pool.is_nullifier_spent(&quote.nullifier)
        || remaining[0].leaf_idx != u64::from(index) + 1
        || change.checked_add(reserve(terms)?) != Some(quote.note.amount)
    {
        return Err("historical auction debit or change mismatch".into());
    }
    Ok(quote.note.amount)
}

/// Pass the actual decrypted, unspent auction proceeds to the local buyer.
/// Its authorized remainder must equal the D12 change before proving the spend.
pub(super) fn fund_authorized<T>(
    host: ChainShieldedPool,
    delivery: AuctionDelivery,
    terms: Pool5PayWordChannelTerms,
    secret: [u8; 32],
    salt: [u8; 24],
    approve: impl FnOnce(Proceeds) -> Result<(T, u64), String>,
) -> Result<(Escrow, T), String> {
    let wallet = WasmPool5Vault::open(buyer_prf()?, None)?;
    let quote = buyer_quote(&host, delivery, &wallet)?;
    let (approval, change) = approve(Proceeds(quote.note.amount))?;
    if change.checked_add(reserve(&terms)?) != Some(quote.note.amount) {
        return Err("approved remainder differs from Pool5 change".into());
    }
    Ok((
        fund_input(host, terms, secret, salt, wallet, quote)?,
        approval,
    ))
}

/// The original channel is immutable. Spend its buyer change into an
/// independent lease, using the current path and rejecting reuse.
#[allow(dead_code)]
pub(super) fn fund_change(
    host: ChainShieldedPool,
    funded: &ChainShieldedPool,
    index: u32,
    terms: Pool5PayWordChannelTerms,
) -> Result<Escrow, String> {
    let wallet = WasmPool5Vault::open(buyer_prf()?, None)?;
    let memo = funded
        .published_memos()
        .last()
        .ok_or("missing change memo")?;
    let mut notes = wallet.scan_pool5_discovery_memos(&host.pool_scope(), &[memo]);
    if host.pool_scope() != funded.pool_scope()
        || recovered(&host, &notes)? != 130
        || notes[0].leaf_idx != u64::from(index) + 1
    {
        return Err("expected the original unspent buyer change".into());
    }
    fund_input(
        host,
        terms,
        draw_os_bytes().map_err(err)?,
        draw_os_bytes().map_err(err)?,
        wallet,
        notes.remove(0),
    )
}

fn fund_input(
    mut host: ChainShieldedPool,
    terms: Pool5PayWordChannelTerms,
    secret: [u8; 32],
    salt: [u8; 24],
    wallet: WasmPool5Vault,
    quote: DiscoveredPool5Note,
) -> Result<Escrow, String> {
    let buyer = descriptor(buyer_prf()?)?;
    let worker = worker_descriptor(terms.payee_owner_root)?;
    let reserved = reserve(&terms)?;
    if secret == [0; 32] || terms.payer_refund_owner_root != buyer.owner_root {
        return Err("unexpected channel terms".into());
    }
    let scope = host.pool_scope();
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
    let memo = seal_single(&buyer, &scope, &change, u64::from(host.tree().len()) + 1)?;
    let hash = pool5_joinsplit_memo_hash(&[&memo]);
    let security = tier();
    let req = Pool5SpendRequest::fund_registered_payword_channel(
        Pool5DepthMode::ProductionD12,
        security,
        host.current_root(),
        scope,
        QUOTE,
        [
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
        &terms,
        &secret,
        salt,
        change,
        DrgPool5Note::standard(QUOTE, 0, buyer.owner_root, draw_os_bytes().map_err(err)?),
        pool5_spend_binding(&[1; 32], &[3; 32], &[0; 32], &[0; 32], 0, &hash),
    )?;
    let bundle = wallet.prove_spend(&req, &draw_os_bytes().map_err(err)?)?;
    bundle.verify(security)?;
    let stmt = bundle.statement;
    if stmt.pool_scope != scope
        || stmt.pool_root != host.current_root()
        || stmt.pub_out != 0
        || stmt.nf0 != quote.nullifier
        || stmt.binding != req.binding
        || stmt.cm_out != req.outputs.map(|note| note.commitment())
    {
        return Err("funding statement mismatch".into());
    }
    let before = host.vault_balance(&QUOTE);
    let ([index, _, _], _) = host.apply_spend_transition(&stmt).map_err(err)?;
    if host.vault_balance(&QUOTE) != before || !host.is_nullifier_spent(&quote.nullifier) {
        return Err("funding did not consume the recovered quote exactly".into());
    }
    let change_memo = host.published_memos().len();
    host.publish_memo(memo);
    let leaf = host
        .live_payword_leaf(&terms, &req.outputs[0], index.into(), &secret)
        .ok_or("channel was not funded")?;
    Ok(Escrow {
        scope,
        leaf,
        secret,
        salt,
        host,
        index,
        change_memo,
        recovered_quote: quote.note.amount,
        buyer,
        worker,
    })
}

impl Escrow {
    /// Public ledger state for independent replay. Channel openings and
    /// private wallet inputs stay outside the exported history.
    #[allow(dead_code)]
    pub(super) fn funded_pool(&self) -> &ChainShieldedPool {
        &self.host
    }

    /// Transfer the funded ledger without cloning the tree or encrypted history.
    #[allow(dead_code)]
    pub(super) fn into_funded_pool(self) -> ChainShieldedPool {
        self.host
    }

    pub fn live_leaf(&self, terms: Pool5PayWordChannelTerms) -> Result<[u8; 32], String> {
        let channel = terms.channel_note(QUOTE, reserve(&terms)?, &self.secret, self.salt);
        if self.scope != self.host.pool_scope()
            || self
                .host
                .live_payword_leaf(&terms, &channel, self.index.into(), &self.secret)
                != Some(self.leaf)
        {
            return Err("channel already consumed or opening mismatch".into());
        }
        Ok(self.leaf)
    }

    pub fn collect(
        &mut self,
        terms: Pool5PayWordChannelTerms,
        frame: &[u8],
    ) -> Result<(u64, u64), String> {
        // A restarted worker retains only the cumulative DTIK0001.
        let mut verifier =
            ShieldedPayWordVerifier::new(terms, self.scope, POOL5_PAYWORD_DEFAULT_MAX_STEPS as u32)
                .map_err(err)?;
        verifier.verify_wire_tick(frame).map_err(err)?;
        let v = verifier.current_voucher();
        self.settle(terms, v.tick.into(), v.preimage)
    }

    pub fn refund(&mut self, terms: Pool5PayWordChannelTerms) -> Result<u64, String> {
        self.settle(terms, 0, terms.pay_root)
            .map(|(_, total)| total)
    }

    fn settle(
        &mut self,
        terms: Pool5PayWordChannelTerms,
        k: u64,
        preimage: [u8; 32],
    ) -> Result<(u64, u64), String> {
        self.live_leaf(terms)?;
        let claim = self.opening()?.prove(terms, k, preimage)?;
        self.apply_claim(terms, k, claim)
    }

    pub(super) fn opening(&self) -> Result<Opening, String> {
        Ok(Opening {
            secret: self.secret,
            salt: self.salt,
            scope: self.scope,
            index: self.index,
            root: self.host.current_root(),
            first: self.host.tree().len(),
            path: self
                .host
                .tree()
                .opening(self.index)
                .ok_or("missing channel opening")?
                .0,
            buyer: self.buyer.clone(),
            worker: self.worker.clone(),
        })
    }

    pub(super) fn apply_claim(
        &mut self,
        terms: Pool5PayWordChannelTerms,
        k: u64,
        claim: Claim,
    ) -> Result<(u64, u64), String> {
        self.live_leaf(terms)?;
        if k > terms.max_ticks {
            return Err("tick beyond lease".into());
        }
        let channel = terms.channel_note(QUOTE, reserve(&terms)?, &self.secret, self.salt);
        let due = k * terms.unit_price;
        let Claim {
            stmt,
            proof,
            envelopes,
        } = claim;
        let hash =
            pool5_joinsplit_memo_hash(&envelopes.iter().map(Vec::as_slice).collect::<Vec<_>>());
        let slot = if k == 0 { terms.expiry_slot } else { 450 };
        let (recipient, account, security) = ([79; 32], [80; 32], tier());
        let mut pool = self.host.clone();
        let first_memo = pool.published_memos().len();
        let (first_leaf, count) = pool
            .settle_payword(&stmt, &proof, security, slot, recipient, account, envelopes)
            .map_err(err)?;
        let paid = if k == 0 {
            0
        } else {
            let reopened = WasmPool5Vault::open(worker_prf()?, None)?;
            let notes = if count == 2 {
                fixture::scan_pair(
                    &pool,
                    AuctionDelivery {
                        first_leaf,
                        first_memo,
                        memo_hash: hash,
                    },
                    &reopened,
                )?
            } else {
                reopened
                    .scan_pool5_discovery_memos(&self.scope, &[&pool.published_memos()[first_memo]])
            };
            recovered(&pool, &notes)?
        };
        let reopened = DreggFiClientWallet::from_webauthn_prf(buyer_prf()?, None).map_err(err)?;
        let refund = match reopened
            .payword_status(&pool, &terms, &channel, self.index.into(), &self.secret)
            .map_err(err)?
        {
            PayWordStatus::Refund {
                ticks,
                output,
                spent: false,
            } if ticks == k => output.note.amount,
            PayWordStatus::Exhausted if due == reserve(&terms)? => 0,
            _ => return Err("unexpected buyer refund status".into()),
        };
        let change = WasmPool5Vault::open(buyer_prf()?, None)?
            .scan_pool5_discovery_memos(&self.scope, &[&pool.published_memos()[self.change_memo]]);
        let total = recovered(&pool, &change)?
            .checked_add(refund)
            .ok_or("buyer balance overflow")?;
        if paid != due
            || paid.checked_add(total) != Some(self.recovered_quote)
            || pool.vault_balances() != self.host.vault_balances()
        {
            return Err("reopened balances do not conserve auction proceeds".into());
        }
        self.host = pool;
        Ok((paid, total))
    }
}

pub(super) struct Claim {
    pub stmt: dreggference_wire::pool5_payword::Pool5PayWordSettlePublic,
    pub proof: dsig_solana_wire::prover::ProvedSlab,
    pub envelopes: Vec<Vec<u8>>,
}

/// Provisioned to the payee before service. Includes the channel opening,
/// public wallet descriptors and Merkle path, never the payer's spending key.
pub(super) struct Opening {
    pub secret: [u8; 32],
    pub salt: [u8; 24],
    pub scope: [u8; 32],
    pub index: u32,
    pub first: u32,
    pub root: [u8; 32],
    pub path: Vec<dreggference_wire::pool_spend::QuadStep>,
    pub buyer: WalletPublicDescriptor,
    pub worker: WalletPublicDescriptor,
}
impl Opening {
    pub(super) fn prove(
        self,
        terms: Pool5PayWordChannelTerms,
        k: u64,
        preimage: [u8; 32],
    ) -> Result<Claim, String> {
        self.prove_with_wallet(terms, k, preimage, None)
    }

    pub(super) fn prove_with_wallet(
        self,
        terms: Pool5PayWordChannelTerms,
        k: u64,
        preimage: [u8; 32],
        wallet: Option<&[u8; 32]>,
    ) -> Result<Claim, String> {
        let reserved = reserve(&terms)?;
        if k > terms.max_ticks
            || self.worker.owner_root != terms.payee_owner_root
            || self.buyer.owner_root != terms.payer_refund_owner_root
        {
            return Err("opening disagrees with channel".into());
        }
        let due = k * terms.unit_price;
        let payee_salt = draw_os_bytes().map_err(err)?;
        let outputs = [
            terms.payee_proceeds_note(QUOTE, due, payee_salt),
            terms.payer_refund_note(QUOTE, reserved - due, self.salt),
        ];
        // Retain public descriptors at funding. Even an offline buyer can
        // receive a refund, and timeout requires no worker credentials.
        let first = self.first;
        // The circuit suppresses zero-value leaves. Only two positive
        // outputs use the V3 pair transport.
        let envelopes = match due {
            0 => vec![seal_single(
                &self.buyer,
                &self.scope,
                &outputs[1],
                first.into(),
            )?],
            amount if amount == reserved => vec![seal_single(
                &self.worker,
                &self.scope,
                &outputs[0],
                first.into(),
            )?],
            _ => vec![
                seal_dreggfi_joinsplit_memo(&self.worker, &self.scope, &outputs, TREE_POOL5_L1, 0)
                    .map_err(err)?,
                seal_dreggfi_joinsplit_memo(&self.buyer, &self.scope, &outputs, TREE_POOL5_L1, 1)
                    .map_err(err)?,
            ],
        };
        let hash =
            pool5_joinsplit_memo_hash(&envelopes.iter().map(Vec::as_slice).collect::<Vec<_>>());
        let (signer, mode) = if k == 0 {
            (buyer_prf()?, PAYWORD_SETTLE_MODE_REFUND)
        } else {
            let worker = match wallet {
                Some(key) => *key,
                None => worker_prf()?,
            };
            if descriptor(worker)?.owner_root != self.worker.owner_root {
                return Err("wrong local worker for this claim".into());
            }
            (worker, PAYWORD_SETTLE_MODE_TICKS)
        };
        let custody = FaceIdPrfCustody::from_prf_secret(signer).map_err(err)?;
        let recipient = [79; 32];
        let account = [80; 32];
        let wit = Pool5PayWordSettleWitness {
            depth: 12,
            max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
            pool_root: self.root,
            pool_scope: self.scope,
            asset_id: QUOTE,
            deposit_amt: reserved,
            salt_in: self.salt,
            leaf_idx: self.index.into(),
            chan_secret: self.secret,
            terms,
            path: self.path,
            k,
            tick_preimage: preimage,
            payee_salt,
            auth_sk: *custody.sk_spend(),
            auth_guardian_policy_root: [0; 32],
            binding: pool5_payword_binding(
                &[1; 32],
                &[3; 32],
                &self.scope,
                terms.expiry_slot,
                mode,
                &recipient,
                &account,
                &hash,
            ),
        };
        let security = tier();
        let (stmt, proof) = prove_pool5_payword_settle_os(&wit, security).map_err(err)?;
        Ok(Claim {
            stmt,
            proof,
            envelopes,
        })
    }
}

#[cfg(test)]
mod buyer_identity_tests {
    use super::*;

    #[test]
    fn explicit_fixture_buyers_are_distinct_and_invalid_ids_refused() {
        assert_eq!(parse_buyer("42").unwrap(), 42);
        assert_eq!(parse_buyer("44").unwrap(), 44);
        for invalid in ["", "43", "044", " 44", "44 "] {
            assert!(parse_buyer(invalid).is_err());
        }
        let first = fixture::book_for_buyer(42).unwrap();
        let second = fixture::book_for_buyer(44).unwrap();
        assert_ne!(
            first.recipients[1].owner_root,
            second.recipients[1].owner_root
        );
        assert_eq!(
            first.recipients[0].owner_root,
            second.recipients[0].owner_root
        );
        assert_eq!(
            fixture::book().unwrap().recipients[1].owner_root,
            first.recipients[1].owner_root
        );
        assert_ne!(first.address, second.address);
        assert_ne!(first.salt, second.salt);
        for lock in &first.locks {
            assert!(second.locks.iter().all(|b| b.held.key != lock.held.key));
        }
        assert!(fixture::book_for_buyer(43).is_err());
        for worker in [43, 45] {
            let owner = descriptor([worker; 32]).unwrap().owner_root;
            assert_eq!(worker_descriptor(owner).unwrap().owner_root, owner);
        }
        assert!(worker_descriptor(first.recipients[1].owner_root).is_err());
    }

    #[test]
    fn shared_auction_recovers_both_buyers_and_refuses_reissue() -> Result<(), String> {
        for [a, b] in [[42, 44], [44, 42]] {
            let (mut pool, [_, left]) = fixture::auction_on(None, a)?;
            // An unrelated deposit changes the ledger root and makes the
            // subsequent delivery's leaf and memo positions diverge.
            pool.deposit_note(DrgPool5Note::standard(
                QUOTE,
                13,
                descriptor([46; 32])?.owner_root,
                [88; 24],
            ))
            .map_err(err)?;
            let (bytes, pin) = pool.export_ledger()?;
            let reopened = ChainShieldedPool::reopen_ledger(&bytes, pin)?;
            let (pool, [_, right]) = fixture::auction_on(Some(reopened), b)?;
            assert_eq!(pool.vault_balance(&QUOTE), 513);
            assert_eq!(pool.vault_balance(&fixture::GOODS), 20);
            assert_eq!(right.first_leaf as usize, right.first_memo + 1);
            let (bytes, pin) = pool.export_ledger()?;
            for (buyer, own, other) in [(a, left, right), (b, right, left)] {
                let wallet = WasmPool5Vault::open([buyer; 32], None)?;
                let reopened = ChainShieldedPool::reopen_ledger(&bytes, pin)?;
                assert_eq!(buyer_quote(&reopened, own, &wallet)?.note.amount, 140);
                assert!(buyer_quote(&reopened, other, &wallet).is_err());
                assert!(fixture::auction_on(Some(reopened), buyer).is_err());
            }
        }
        Ok(())
    }
}
