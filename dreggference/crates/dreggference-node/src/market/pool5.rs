//! The market on a Pool5 pool on chain (`market.ledger = {"solana_pool5": {}}`).
//!
//! * The buyer funds the channel it reserved with a deposit (`97`) from its
//!   own Solana account into the pool the network description names
//!   ([`fund`]). Its wallet is `DREGG_BUYER_PRF` (the refund owner and the
//!   channel's refund contact) and its account the keypair `DREGG_BUYER_PAYER`.
//!   The channel secret, salt and payer seed are drawn by the buyer.
//! * The operator admits the lease from the buyer's grant by reading the pool,
//!   its vault and the channel's nullifier at one confirmed bank ([`admit`]),
//!   and releases its capacity once that nullifier exists ([`spent`]).
//! * The worker keeps its earnings in the pool with a retained exit ticket
//!   (`118`, [`retain`]) and spends them onward or withdraws them through the
//!   ticket's release (`119`, [`release`]). The ticket names the operator's
//!   Solana key (`DREGG_OPERATOR_PAYER`, which also pays the fees), whose
//!   registered `OperatorNodeIdentity` pins the receipt key in the operator's
//!   offer directory (`DREGG_OPERATOR_OFFER/worker.key`) that approves both.
//!   The worker's wallet is `DREGG_WORKER_PRF`.
//!
//! Nothing here writes a shared ledger directory: the chain orders every
//! funding, collection and release.
use super::{escrow, funding, net, LiveLease, ReservationRequest, Result};
use dreggference_node::{
    chain::{
        payword::{Action, Job, Ledger, Onward, Progress, Route, SponsorBook},
        ChainClient, RpcChainClient,
    },
    inference_funding::{
        deposit::{self, Funded},
        wallet::{private_json, save, Grant, Hex, Word as HexWord},
        Deployment, FundingObserver,
    },
    market_authority::{Purchase, PurchaseBook},
    paid_service::{market_rpc::Activate, unix::funding_peer::Observation, SettlementPackage},
    receipt_pq::ReceiptPqKey,
};
use dreggference_sdk::{
    coreceipt_flash::pool5_nullifier_pda, dreggfi_router::WalletPublicDescriptor,
    pool5_ledger::{pool5_ticket_pda, read_ticket},
};
use dreggference_wire::{
    dregg_id::ed448::Ed448SigningKey,
    pool5::{DrgPool5Note, Pool5InputWitness, Pool5SpendWitness, POOL5_QUAD_DEPTH},
    pool5_payword::Pool5PayWordChannelTerms as Terms,
    receipt::sha256,
};
use panzk_passkey::prf_custody::FaceIdPrfCustody;
use serde::{Deserialize, Serialize};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;
use std::{
    num::NonZeroUsize,
    path::{Path, PathBuf},
};

type Word = [u8; 32];

/// The pool of this network, when its channels settle on chain.
pub(super) fn deployment() -> Option<&'static Deployment> {
    net().pool5.as_ref()
}

fn pool() -> Result<&'static Deployment> {
    deployment().ok_or_else(|| "this network settles on no Pool5 pool".into())
}

fn chain() -> Result<RpcChainClient> {
    Ok(net().chain()?)
}

fn keypair(var: &str) -> Result<Keypair> {
    let path = std::env::var_os(var).ok_or_else(|| format!("set {var} to an owner-only Solana keypair file"))?;
    let raw: zeroize::Zeroizing<Vec<u8>> = zeroize::Zeroizing::new(private_json(Path::new(&path))?);
    Ok(Keypair::try_from(raw.as_slice()).map_err(|_| format!("{var}: invalid keypair"))?)
}

fn required(var: &str) -> Result<()> {
    if std::env::var_os(var).is_none() {
        return Err(format!("set {var}: a Pool5 network has no fixture wallets").into());
    }
    Ok(())
}

/// The buyer's spendable funds, which the mandate debits the reservation
/// from: the note it holds (`DREGG_BUYER_NOTE`), or else the lamports of its
/// paying account.
pub(super) fn balance() -> Result<u64> {
    required("DREGG_BUYER_PRF")?;
    if let Some(note) = std::env::var_os("DREGG_BUYER_NOTE") {
        let held: HeldNote = private_json(Path::new(&note))?;
        return Ok(held.amount);
    }
    let payer = keypair("DREGG_BUYER_PAYER")?;
    Ok(chain()?.get_lamports(&payer.pubkey())?)
}

/// A note a wallet holds in the pool: its preimage, as a standard note of
/// the pool's asset, and its opening at the root right after its append.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct HeldNote {
    amount: u64,
    owner: HexWord,
    salt: Hex<24>,
    opening: dreggference_node::inference_funding::wallet::Opening,
}

impl HeldNote {
    fn note(&self, asset: Word) -> Result<DrgPool5Note> {
        let note = DrgPool5Note::standard(asset, self.amount, self.owner.0, self.salt.0);
        if note.commitment() != self.opening.commitment.0 {
            return Err("held note does not open its commitment".into());
        }
        Ok(note)
    }
}

fn draw_salt() -> Result<[u8; 24]> {
    Ok(dreggference_sdk::dreggfi_router::draw_os_bytes::<24>().map_err(|e| format!("{e:?}"))?)
}

fn owner_word(text: &str) -> Result<Word> {
    hex::decode(text)
        .ok()
        .and_then(|b| b.try_into().ok())
        .ok_or_else(|| "OWNER is 32 bytes of hex (a wallet's owner root)".into())
}

/// `--deposit OWNER AMOUNT OUT`: deposit (`97`) a note of `AMOUNT` lamports
/// for the wallet whose owner root is `OWNER`, from `DREGG_BUYER_PAYER`, and
/// write the note it holds to `OUT` (new, owner-only).
pub(super) fn deposit_note(args: &[String]) -> Result<()> {
    let [_, owner, amount, out] = args else {
        return Err("usage: --deposit OWNER AMOUNT OUT".into());
    };
    let pool = pool()?;
    let out = Path::new(out);
    let dir = out.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let name = out.file_name().and_then(|n| n.to_str()).ok_or("invalid OUT")?;
    if out.try_exists()? {
        return Err("OUT already holds a note".into());
    }
    let salt = draw_salt()?;
    let (owner, amount) = (owner_word(owner)?, amount.parse::<u64>()?);
    let note = DrgPool5Note::standard(pool.pool.asset, amount, owner, salt);
    let (opening, signature) = deposit::deposit_note(
        dir,
        &format!("{name}.signature"),
        &pool.pool,
        &mut chain()?,
        &keypair("DREGG_BUYER_PAYER")?,
        note,
    )?;
    let held = HeldNote { amount, owner: Hex(owner), salt: Hex(salt), opening };
    save(dir, name, &serde_json::to_vec(&held)?, false)?;
    println!("{}", serde_json::json!({"deposited": amount, "index": held.opening.index, "signature": signature}));
    Ok(())
}

/// Spend the held `note` of this wallet (`DREGG_BUYER_PRF`) privately (`98`) into `outputs`
/// (the first two; the third is a zero note), with fees from `DREGG_BUYER_PAYER`. Returns the
/// openings of the three appended outputs and the confirming signature.
fn spend_held(
    held: &HeldNote,
    outputs: [DrgPool5Note; 2],
    journal: &Path,
) -> Result<Vec<dreggference_node::inference_funding::wallet::Opening>> {
    let pool = pool()?;
    let spend_vk = pool.spend_vk.ok_or("the network description names no solana.spend_vk")?;
    let prf = escrow::buyer_prf()?;
    let custody = FaceIdPrfCustody::from_prf_secret(prf).map_err(|e| format!("wallet: {e:?}"))?;
    let owner = escrow::descriptor(prf)?.owner_root;
    let asset = pool.pool.asset;
    let note = held.note(asset)?;
    if held.owner.0 != owner {
        return Err("the held note belongs to another wallet".into());
    }
    let path = held.opening.path().to_vec();
    let root = dreggference_wire::pool_spend::quad_path_root(&note.commitment(), &path);
    // The dummy input sits at the spent note's own index: a path is checked against the digits
    // of its index for either input.
    let input = |note, is_dummy| Pool5InputWitness {
        note,
        is_dummy,
        leaf_idx: held.opening.index,
        sk_spend: *custody.sk_spend(),
        guardian_policy_root: [0; 32],
        path: path.clone(),
    };
    let [first, second] = outputs;
    let witness = Pool5SpendWitness {
        depth: POOL5_QUAD_DEPTH,
        pool_root: root,
        pool_scope: pool.pool.scope,
        tx_asset_id: asset,
        in_notes: [
            input(note, false),
            input(DrgPool5Note::standard(asset, 0, owner, draw_salt()?), true),
        ],
        out_notes: [first, second, DrgPool5Note::standard(asset, 0, owner, draw_salt()?)],
        pub_out: 0,
        reveal_pub_asset_when_zero: false,
        binding: [0; 32],
    };
    let payer = keypair("DREGG_BUYER_PAYER")?;
    let job = Job::prove_spend(route(pool, spend_vk, payer.pubkey().to_bytes()), &witness, super::tier(), 0)?;
    let mut rpc = chain()?;
    let before = deposit::state(&pool.pool, &mut rpc)?;
    let outputs = job.spent_outputs()?;
    let openings = deposit::append_openings(&before, &outputs)?;
    let signature = settle(&job, &payer, journal)?;
    eprintln!("Private spend confirmed: {signature}");
    let after = deposit::state(&pool.pool, &mut rpc)?;
    for (cm, o) in outputs.iter().zip(&openings) {
        if !after.is_known_root(&dreggference_wire::pool_spend::quad_path_root(cm, &o.path())) {
            return Err("the spend landed amid competing appends; refresh its openings from public history".into());
        }
    }
    Ok(openings)
}

/// `--pay NOTE OWNER AMOUNT OUT CHANGE`: pay `AMOUNT` of the held `NOTE` privately (`98`) to the
/// wallet whose owner root is `OWNER`. `OUT` is the note the payee then holds, `CHANGE` this
/// wallet's change (both new, owner-only).
pub(super) fn pay(args: &[String]) -> Result<()> {
    let [_, note, owner, amount, out, change] = args else {
        return Err("usage: --pay NOTE OWNER AMOUNT OUT CHANGE".into());
    };
    required("DREGG_BUYER_PRF")?;
    let pool = pool()?;
    let (out, change) = (Path::new(out), Path::new(change));
    if out.try_exists()? || change.try_exists()? {
        return Err("OUT or CHANGE already holds a note".into());
    }
    let held: HeldNote = private_json(Path::new(note))?;
    let (payee, amount) = (owner_word(owner)?, amount.parse::<u64>()?);
    let rest = held.amount.checked_sub(amount).ok_or("payment exceeds the held note")?;
    let own = escrow::descriptor(escrow::buyer_prf()?)?.owner_root;
    let salts = [draw_salt()?, draw_salt()?];
    let asset = pool.pool.asset;
    let notes = [
        DrgPool5Note::standard(asset, amount, payee, salts[0]),
        DrgPool5Note::standard(asset, rest, own, salts[1]),
    ];
    let journal = Path::new(note).with_extension("pay-book");
    let mut openings = spend_held(&held, notes, &journal)?.into_iter();
    let write = |path: &Path, owner: Word, amount: u64, salt: [u8; 24], opening| -> Result<()> {
        let dir = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
        let name = path.file_name().and_then(|n| n.to_str()).ok_or("invalid note path")?;
        let held = HeldNote { amount, owner: Hex(owner), salt: Hex(salt), opening };
        Ok(save(dir, name, &serde_json::to_vec(&held)?, false)?)
    };
    write(out, payee, amount, salts[0], openings.next().ok_or("missing output")?)?;
    write(change, own, rest, salts[1], openings.next().ok_or("missing output")?)?;
    println!("{}", serde_json::json!({"paid": amount, "change": rest}));
    Ok(())
}

/// Fund the accepted channel from the buyer's held note (`DREGG_BUYER_NOTE`) by a private spend
/// (`98`): the channel worth `amount` and the change, kept in `dir/change.note`. Writes the
/// order's `grant.json` as a deposit does, then admits the channel on the cluster.
fn fund_from_note(
    dir: &Path,
    terms: Terms,
    amount: u64,
    secret: &Word,
    salt: &[u8; 24],
) -> Result<Funded> {
    let note = std::env::var_os("DREGG_BUYER_NOTE").ok_or("no held note")?;
    let held: HeldNote = private_json(Path::new(&note))?;
    let pool = pool()?;
    let asset = pool.pool.asset;
    let buyer = escrow::descriptor(escrow::buyer_prf()?)?;
    let rest = held.amount.checked_sub(amount).ok_or("the held note is less than the reservation")?;
    let change_salt = draw_salt()?;
    let channel = terms.channel_note(asset, amount, secret, *salt);
    let change = DrgPool5Note::standard(asset, rest, buyer.owner_root, change_salt);
    let request = dreggference_node::inference_funding::wallet::Request::new(&pool.pool, &terms, amount, secret, salt);
    if request.commitment.0 != channel.commitment() {
        return Err("channel note differs from its request".into());
    }
    let mut openings = spend_held(&held, [channel, change], &dir.join("funding-book"))?.into_iter();
    let grant = Grant {
        request,
        opening: openings.next().ok_or("missing channel output")?,
        buyer: dreggference_node::inference_funding::wallet::RefundContact::of(&buyer),
    };
    save(dir, "grant.json", &serde_json::to_vec(&grant)?, false)?;
    let change = HeldNote {
        amount: rest,
        owner: Hex(buyer.owner_root),
        salt: Hex(change_salt),
        opening: openings.next().ok_or("missing change output")?,
    };
    save(dir, "change.note", &serde_json::to_vec(&change)?, false)?;
    let (lease, slot) = grant.admit(&pool.pool, &mut chain()?, terms, 0)?;
    Ok(Funded { grant, lease, slot, signature: String::new() })
}

/// Deposit the accepted channel from the buyer's own account and admit it on
/// the cluster. `dir` is the order directory: it keeps `grant.json`,
/// `deposit.signature` and the confirmed bank slot (`funded.slot`).
pub(super) fn fund(
    dir: &Path,
    terms: Terms,
    amount: u64,
    secret: &Word,
    salt: &[u8; 24],
) -> Result<Funded> {
    required("DREGG_BUYER_PRF")?;
    let pool = pool()?;
    if std::env::var_os("DREGG_BUYER_NOTE").is_some() {
        let funded = fund_from_note(dir, terms, amount, secret, salt)?;
        save(dir, "funded.slot", &funded.slot.to_le_bytes(), false)?;
        eprintln!("Funded {amount} from the held note, confirmed at slot {}", funded.slot);
        return Ok(funded);
    }
    let payer = keypair("DREGG_BUYER_PAYER")?;
    let buyer = escrow::descriptor(escrow::buyer_prf()?)?;
    let mut rpc = chain()?;
    let funded = deposit::deposit(
        dir, &pool.pool, &mut rpc, &payer, terms, amount, secret, salt, &buyer, None,
    )?;
    save(dir, "funded.slot", &funded.slot.to_le_bytes(), false)?;
    eprintln!(
        "Deposited {amount} into pool {} ({}), confirmed at slot {}",
        hex::encode(pool.pool.pool_id),
        funded.signature,
        funded.slot
    );
    Ok(funded)
}

fn grant(dir: &Path, r: &ReservationRequest) -> Result<(Grant, Terms)> {
    let grant: Grant = private_json(&dir.join("grant.json"))?;
    check(grant, r)
}

fn check(grant: Grant, r: &ReservationRequest) -> Result<(Grant, Terms)> {
    let (terms, _) = grant.check_lease(
        &pool()?.pool,
        r.terms.payee_owner_root,
        r.terms.unit_price,
        r.terms.max_ticks,
    )?;
    if terms != r.terms || grant.opening.commitment.0 != r.leaf {
        return Err("grant differs from the accepted channel".into());
    }
    Ok((grant, terms))
}

/// The buyer's lease of a funded order, reopened. A live order is admitted
/// again on the cluster no earlier than the bank of its funding; a closed
/// order's controller is replayed from the lease as the wallet recorded it.
pub(super) fn reopen(dir: &Path, r: &ReservationRequest, read_only: bool) -> Result<LiveLease> {
    let (grant, terms) = grant(dir, r)?;
    let floor = u64::from_le_bytes(
        std::fs::read(dir.join("funded.slot"))?
            .try_into()
            .map_err(|_| "invalid funded.slot")?,
    );
    if read_only {
        // The live run dated every statement of its controller at a network slot no later than
        // now and before the channel's expiry: a retained result replays at that slot.
        let now = net().now()?;
        let slot = floor.max(now).min(terms.expiry_slot.saturating_sub(1));
        return Ok(grant.recorded(&pool()?.pool, slot)?);
    }
    Ok(grant.admit(&pool()?.pool, &mut chain()?, terms, floor)?.0)
}

/// The operator's activation: the buyer's grant, carried whole so the operator
/// can admit the channel and later collect it.
pub(super) fn activation(dir: &Path, r: &ReservationRequest, challenge: Vec<u8>) -> Result<Activate> {
    let (grant, _) = grant(dir, r)?;
    Ok(Activate {
        pin: [0; 32],
        index: grant.opening.index,
        secret: grant.request.channel_secret.0,
        salt: grant.request.channel_salt.0,
        challenge,
        grant: serde_json::to_vec(&grant)?,
    })
}

/// Admit the lease of an activation on the cluster. Returns the lease, the
/// observation the capacity book keeps (pinned to the pool root the channel
/// opens under) and the checked grant, which the
/// operator retains beside the job for its collection.
pub(super) fn admit(r: &ReservationRequest, a: &Activate) -> Result<(LiveLease, Observation, Vec<u8>)> {
    if a.grant.len() > 16 << 10 {
        return Err("oversized grant".into());
    }
    let (grant, terms) = check(serde_json::from_slice(&a.grant)?, r)?;
    if grant.opening.index != a.index
        || grant.request.channel_secret.0 != a.secret
        || grant.request.channel_salt.0 != a.salt
    {
        return Err("activation differs from its grant".into());
    }
    let (lease, slot) = grant.admit(&pool()?.pool, &mut chain()?, terms, 0)?;
    if slot >= terms.expiry_slot {
        return Err("lease expired before activation".into());
    }
    // The session the lease opens is checked at the market clock, whose last slot read may
    // not have reached the bank the funding was just read at.
    net().clock()?.witness(slot);
    // The observation's pin is the pool root the grant's opening reaches, which
    // the admission just read on the cluster.
    let root = dreggference_wire::pool_spend::quad_path_root(&grant.opening.commitment.0, &grant.path());
    let obs = funding::inspect(r, root, a.index, a.secret, a.salt)?;
    Ok((lease, obs, a.grant.clone()))
}

/// Whether the channel of `obs` is closed on chain: its nullifier exists, by a
/// worker's collection or the buyer's timeout.
pub(super) fn spent(obs: &Observation) -> Result<bool> {
    let pool = pool()?;
    let marker = pool5_nullifier_pda(&pool.pool.program, &pool.pool.pool_id, &obs.nf).0;
    Ok(chain()?.get_account_info(&marker)?.is_some())
}

/// `--refund ORDER`: once the channel of `ORDER` has expired unspent, return
/// its whole reservation to the buyer as a shielded refund note (`102` in
/// refund mode), paid from the buyer's account. The public binding names an
/// unrelated address, so the refund does not name the buyer's owner.
pub(super) fn refund(args: &[String]) -> Result<()> {
    let [_, dir] = args else {
        return Err("usage: --refund ORDER".into());
    };
    required("DREGG_BUYER_PRF")?;
    let pool = pool()?;
    let dir = Path::new(dir);
    let _lock = super::close::lock(dir)?;
    if dir.join("refund.json").try_exists()? {
        return Err("channel already refunded".into());
    }
    let grant: Grant = private_json(&dir.join("grant.json"))?;
    let prf = escrow::buyer_prf()?;
    let buyer = escrow::descriptor(prf)?;
    let terms = grant.request.terms(grant.opening.commitment)?;
    if terms.payer_refund_owner_root != buyer.owner_root {
        return Err("the order refunds another wallet".into());
    }
    let custody = FaceIdPrfCustody::from_prf_secret(prf).map_err(|e| format!("buyer wallet: {e:?}"))?;
    let floor = u64::from_le_bytes(
        std::fs::read(dir.join("funded.slot"))?
            .try_into()
            .map_err(|_| "invalid funded.slot")?,
    );
    let mut rpc = chain()?;
    let (witness, slot) = pool.pool.timeout_witness(
        &mut rpc,
        floor,
        grant.opening.index,
        terms,
        grant.request.channel_secret.0,
        grant.request.channel_salt.0,
        &grant.path(),
        &custody,
        [0; 32],
        [0; 32],
    )?;
    let first = deposit::state(&pool.pool, &mut rpc)?.next_leaf_index();
    let recipient = dreggference_sdk::dreggfi_router::draw_os_bytes::<32>().map_err(|e| format!("{e:?}"))?;
    let package = SettlementPackage::timeout(
        route(pool, pool.vk, recipient),
        &witness,
        &buyer,
        first.into(),
        super::tier(),
    )?;
    package.job.verify()?;
    let signature = settle(&package.job, &keypair("DREGG_BUYER_PAYER")?, &dir.join("refund-book"))?;
    let report = serde_json::json!({
        "refunded": witness.deposit_amt, "observed_slot": slot, "first_output": first,
        "signature": signature,
    });
    save(dir, "refund.json", &serde_json::to_vec(&report)?, false)?;
    println!("{report}");
    Ok(())
}

/// The operator's receipt key, which its registered identity pins.
fn operator_key() -> Result<ReceiptPqKey> {
    let seed = super::operator_claim::operator_seed()?;
    Ok(ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed(*seed)))
}

fn route(pool: &Deployment, vk: Address, recipient: Word) -> Route {
    Route {
        program: pool.pool.program.to_bytes(),
        pool_id: pool.pool.pool_id,
        verifier: pool.pool.verifier.to_bytes(),
        vk: vk.to_bytes(),
        recipient,
        recipient_token: None,
        memo_hash: [0; 32],
    }
}

/// Drive a job to its confirmed arm with the operator's account paying fees,
/// journaled in `book` (created once with the account's balance as budget).
/// Returns the confirming transaction's signature.
fn settle(job: &Job, payer: &Keypair, book: &Path) -> Result<String> {
    let mut rpc = chain()?;
    if !book.try_exists()? {
        SponsorBook::create(book, payer.pubkey(), rpc.get_lamports(&payer.pubkey())?)?;
    }
    let last = job.run(
        &mut rpc,
        payer,
        book,
        Action::Settle,
        NonZeroUsize::new(5_000).expect("nonzero"),
        |_| {},
    )?;
    match last {
        Progress::Confirmed { signature, .. } => Ok(signature),
        last => Err(format!("settlement stopped at {last:?}; rerun to resume").into()),
    }
}

/// A worker's retained earnings: the ticket and the proceeds note it holds.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Retained {
    channel: HexWord,
    effect: HexWord,
    payee_salt: Hex<24>,
    amount: u64,
    proceeds_index: u64,
    /// The proceeds note's opening under the root right after it was appended.
    siblings: [[HexWord; 3]; POOL5_QUAD_DEPTH],
}

fn job_dir(state: &Path, leaf: &str) -> Result<PathBuf> {
    let leaf: Word = bs58::decode(leaf)
        .into_vec()
        .ok()
        .and_then(|v| v.try_into().ok())
        .ok_or("LEAF is the base58 channel leaf")?;
    Ok(state.join("jobs").join(bs58::encode(leaf).into_string()))
}

/// `--retain STATE LEAF`: collect the worker's paid ticks of the channel
/// `LEAF` served from `STATE`, keeping the proceeds in the pool under a
/// retained exit ticket (`118`). Prints the ticket and the amount.
pub(super) fn retain(args: &[String]) -> Result<()> {
    let [_, state, leaf] = args else {
        return Err("usage: --retain STATE LEAF".into());
    };
    required("DREGG_WORKER_PRF")?;
    let pool = pool()?;
    let dir = job_dir(Path::new(state), leaf)?;
    let _lock = super::close::lock(&dir)?;
    if dir.join("retained.json").try_exists()? {
        return Err("earnings already retained".into());
    }
    let grant: Grant = private_json(&dir.join("grant.json"))?;
    let prf = escrow::worker_prf()?;
    let payee = escrow::descriptor(prf)?;
    let (terms, buyer) =
        grant.check_lease(&pool.pool, payee.owner_root, grant_price(&grant)?, POOL5_MAX)?;
    let custody = FaceIdPrfCustody::from_prf_secret(prf).map_err(|e| format!("worker wallet: {e:?}"))?;
    let mut rpc = chain()?;
    let receipt = pool.pool.for_collection(
        &mut rpc,
        0,
        grant.opening.index,
        terms,
        grant.request.channel_secret.0,
        grant.request.channel_salt.0,
        &grant.path(),
    )?;
    let worker = receipt.recover_worker(payee.owner_root, terms.unit_price, &dir.join("worker"))?;
    let tick = worker.voucher().tick;
    let digest = worker.paid_digest().ok_or("no acknowledged payment")?;
    let operator = keypair("DREGG_OPERATOR_PAYER")?;
    let effect = sha256(&[b"dreggference/market/retained/v1", &grant.opening.commitment.0]);
    let payee_salt: [u8; 24] = match std::fs::read(dir.join("retain.salt")) {
        Ok(salt) => salt.try_into().map_err(|_| "invalid retain.salt")?,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            let salt = dreggference_sdk::dreggfi_router::draw_os_bytes::<24>()
                .map_err(|e| format!("{e:?}"))?;
            save(&dir, "retain.salt", &salt, false)?;
            salt
        }
        Err(e) => return Err(e.into()),
    };
    let before = deposit::state(&pool.pool, &mut rpc)?;
    let first = before.next_leaf_index();
    let mut package = worker.prepare_claim(
        &receipt,
        tick,
        digest,
        &custody,
        [0; 32],
        payee_salt,
        route(pool, pool.vk, [0; 32]),
        [Some(&payee), Some(&buyer)],
        first.into(),
        super::tier(),
        &dir.join("retain.json"),
        Some(Ledger::retain(operator.pubkey().to_bytes(), effect, pool.genesis.to_bytes())),
    )?;
    package.job.approve_retain(&operator_key()?)?;
    let signature = settle(&package.job, &operator, &Path::new(state).join("sponsor-book"))?;
    let channel = package.job.ledger().ok_or("not a retained collection")?.channel;
    let ticket = pool5_ticket_pda(&pool.pool.program, &pool.pool.pool_id, &channel);
    let held = rpc
        .get_account_info(&ticket)?
        .and_then(|a| read_ticket(&a.data))
        .ok_or("retained ticket missing after confirmation")?;
    let amount = u64::from(tick)
        .checked_mul(terms.unit_price)
        .ok_or("earnings overflow")?;
    let proceeds = terms.payee_proceeds_note(pool.pool.asset, amount, payee_salt);
    if held.first_output != first {
        return Err("collection landed amid competing appends; refresh the proceeds opening from public history".into());
    }
    let opening = deposit::opening(&before, first, Hex(proceeds.commitment()))?;
    let retained = Retained {
        channel: Hex(channel),
        effect: Hex(effect),
        payee_salt: Hex(payee_salt),
        amount,
        proceeds_index: first.into(),
        siblings: opening.siblings,
    };
    save(&dir, "retained.json", &serde_json::to_vec(&retained)?, false)?;
    println!(
        "{}",
        serde_json::json!({"ticket": ticket.to_string(), "channel": hex::encode(channel),
            "proceeds_index": first, "amount": amount, "ticks": tick, "signature": signature})
    );
    Ok(())
}

const POOL5_MAX: u64 = dreggference_wire::pool5_payword::POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64;

fn grant_price(grant: &Grant) -> Result<u64> {
    Ok(grant.request.unit_price.parse()?)
}

/// What an onward purchase pays for and the buyer's grant that admits it
/// (`PurchaseBook::admit`), as the buyer's agent hands it to the worker.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OnwardFile {
    /// Owner root of the seller's note.
    seller: String,
    amount: u64,
    buyer: String,
    agent: String,
    grant: String,
    offer: String,
    model_id: u64,
    order: String,
    tag: String,
    now_unix_s: u64,
}

fn hex_bytes(field: &str, text: &str) -> Result<Vec<u8>> {
    hex::decode(text).map_err(|_| format!("onward {field}: not hex").into())
}

fn hex_word(field: &str, text: &str) -> Result<Word> {
    hex_bytes(field, text)?
        .try_into()
        .map_err(|_| format!("onward {field}: expected 32 bytes").into())
}

/// `--release STATE LEAF withdraw RECIPIENT AMOUNT` or
/// `--release STATE LEAF onward PURCHASE_JSON`: spend the retained earnings of
/// `LEAF` through the ticket's release (`119`). A withdrawal pays `AMOUNT`
/// lamports to the Solana account `RECIPIENT`; an onward purchase pays the
/// seller a note, once the operator's purchase book admits it under the
/// buyer's grant. The rest returns to the worker as a change note.
pub(super) fn release(args: &[String]) -> Result<()> {
    let (state, leaf, onward) = match args {
        [_, state, leaf, kind, recipient, amount] if kind == "withdraw" => {
            (state, leaf, Err((recipient.parse::<Address>()?, amount.parse::<u64>()?)))
        }
        [_, state, leaf, kind, file] if kind == "onward" => {
            let file: OnwardFile = serde_json::from_slice(&std::fs::read(file)?)?;
            (state, leaf, Ok(file))
        }
        _ => {
            return Err("usage: --release STATE LEAF (withdraw RECIPIENT AMOUNT | onward PURCHASE_JSON)".into())
        }
    };
    required("DREGG_WORKER_PRF")?;
    let pool = pool()?;
    let spend_vk = pool.spend_vk.ok_or("the network description names no solana.spend_vk")?;
    let state = Path::new(state);
    let dir = job_dir(state, leaf)?;
    let _lock = super::close::lock(&dir)?;
    if dir.join("released.json").try_exists()? {
        return Err("retained earnings already released".into());
    }
    let retained: Retained = private_json(&dir.join("retained.json"))?;
    let prf = escrow::worker_prf()?;
    let custody = FaceIdPrfCustody::from_prf_secret(prf).map_err(|e| format!("worker wallet: {e:?}"))?;
    let owner = escrow::descriptor(prf)?.owner_root;
    let grant: Grant = private_json(&dir.join("grant.json"))?;
    let terms = grant.request.terms(grant.opening.commitment)?;
    let asset = pool.pool.asset;
    let proceeds = terms.payee_proceeds_note(asset, retained.amount, retained.payee_salt.0);
    let path: Vec<_> = dreggference_node::inference_funding::wallet::Opening {
        version: 1,
        commitment: Hex(proceeds.commitment()),
        index: retained.proceeds_index,
        siblings: retained.siblings,
    }
    .path()
    .to_vec();
    let root = dreggference_wire::pool_spend::quad_path_root(&proceeds.commitment(), &path);
    let draw = || {
        dreggference_sdk::dreggfi_router::draw_os_bytes::<24>().map_err(|e| format!("{e:?}"))
    };
    let operator = keypair("DREGG_OPERATOR_PAYER")?;
    // An onward purchase moves no lamports; its binding names the operator's
    // own account as the recipient.
    let (pay, pub_out, recipient) = match &onward {
        Ok(o) => (o.amount, 0, operator.pubkey().to_bytes()),
        Err((to, amount)) => (0, *amount, to.to_bytes()),
    };
    let change = retained
        .amount
        .checked_sub(pay)
        .and_then(|c| c.checked_sub(pub_out))
        .ok_or("release exceeds the retained earnings")?;
    let seller_note = match &onward {
        Ok(o) => DrgPool5Note::standard(asset, pay, hex_word("seller", &o.seller)?, draw()?),
        Err(_) => DrgPool5Note::standard(asset, 0, owner, draw()?),
    };
    // The dummy input sits at the proceeds' own index, as its path requires.
    let input = |note, is_dummy| Pool5InputWitness {
        note,
        is_dummy,
        leaf_idx: retained.proceeds_index,
        sk_spend: *custody.sk_spend(),
        guardian_policy_root: [0; 32],
        path: path.clone(),
    };
    let witness = Pool5SpendWitness {
        depth: POOL5_QUAD_DEPTH,
        pool_root: root,
        pool_scope: pool.pool.scope,
        tx_asset_id: asset,
        in_notes: [
            input(proceeds, false),
            input(DrgPool5Note::standard(asset, 0, owner, draw()?), true),
        ],
        out_notes: [
            seller_note,
            DrgPool5Note::standard(asset, change, owner, draw()?),
            DrgPool5Note::standard(asset, 0, owner, draw()?),
        ],
        pub_out,
        reveal_pub_asset_when_zero: false,
        binding: [0; 32],
    };
    let ledger = Ledger::release(
        operator.pubkey().to_bytes(),
        retained.channel.0,
        retained.effect.0,
        pool.genesis.to_bytes(),
        None,
    );
    let mut job = Job::prove_release(route(pool, spend_vk, recipient), &witness, super::tier(), 0, ledger)?;
    let mut book = state_book(state)?;
    let left = match &onward {
        Ok(o) => {
            let agent: dreggference_node::market_authority::PublicKey = hex_bytes("agent", &o.agent)?
                .try_into()
                .map_err(|_| "onward agent: not an ML-DSA-44 key")?;
            let record = dregg_authmesh::GrantRecord::from_bytes(&hex_bytes("grant", &o.grant)?)
                .map_err(|e| format!("onward grant: {e:?}"))?;
            let purchase = Purchase {
                offer: hex_word("offer", &o.offer)?,
                model_id: o.model_id,
                order: hex_word("order", &o.order)?,
                amount: o.amount,
            };
            let host = dreggference_wire::service_offer::authority::host_id(
                &pool.pool.program.to_bytes(),
                &pool.genesis.to_bytes(),
            );
            job.approve_release(
                &operator_key()?,
                &mut book,
                Some(Onward {
                    host: &host,
                    buyer: &hex_word("buyer", &o.buyer)?,
                    agent: &agent,
                    record: &record,
                    purchase: &purchase,
                    tag: &hex_bytes("tag", &o.tag)?,
                    now_unix_s: o.now_unix_s,
                }),
            )?
        }
        Err(_) => job.approve_release(&operator_key()?, &mut book, None)?,
    };
    store_book(state, &book)?;
    let signature = settle(&job, &operator, &state.join("sponsor-book"))?;
    let report = serde_json::json!({
        "released": hex::encode(retained.channel.0), "signature": signature,
        "paid": pay, "withdrawn": pub_out, "change": change, "cap_left": left,
        "outputs": witness.out_notes.iter().map(|n| hex::encode(n.commitment())).collect::<Vec<_>>(),
    });
    save(&dir, "released.json", &serde_json::to_vec(&report)?, false)?;
    println!("{report}");
    Ok(())
}

/// The operator's purchase book (`STATE/purchases.bin`), which the open-run
/// admission of `rpc` keeps too.
fn state_book(state: &Path) -> Result<PurchaseBook> {
    match std::fs::read(state.join("purchases.bin")) {
        Ok(bytes) => Ok(bincode::deserialize(&bytes)?),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(PurchaseBook::default()),
        Err(e) => Err(e.into()),
    }
}

fn store_book(state: &Path, book: &PurchaseBook) -> Result<()> {
    Ok(save(state, "purchases.bin", &bincode::serialize(book)?, true)?)
}

/// `--owner`: print the owner root of this wallet (`DREGG_BUYER_PRF`), which a
/// payer names in `deposit` and `pay`.
pub(super) fn owner(args: &[String]) -> Result<()> {
    let [_] = args else {
        return Err("usage: --owner".into());
    };
    pool()?;
    required("DREGG_BUYER_PRF")?;
    let wallet: WalletPublicDescriptor = escrow::descriptor(escrow::buyer_prf()?)?;
    println!("{}", hex::encode(wallet.owner_root));
    Ok(())
}
