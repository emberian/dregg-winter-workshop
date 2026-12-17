//! A Devnet-only, one-lease PayWord wallet and worker mailbox.
//! The verified buyer alone handles the payer seed. Only `fund` signs a
//! transaction. A separate, budgeted sponsor consumes settlement packages.
#[path = "inference-tab/deposit.rs"]
mod deposit;
#[path = "devnet/helius.rs"]
mod helius;
#[path = "inference-tab/inspect.rs"]
mod inspect;
#[path = "inference-tab/recovery.rs"]
mod recovery;
#[path = "paid-inference/wallet.rs"]
mod wallet;

use dreggference_node::{
    chain::{payword::Route, ChainClient, RpcChainClient},
    inference_funding::{Deployment, FundingObserver, FundingPool},
    paid_service::SettlementPackage,
};
use dreggference_sdk::{
    coreceipt_flash::pool5_pda,
    dreggfi_router::{draw_os_bytes, WalletPublicDescriptor},
};
use dreggference_wire::{
    pool5::{Pool5State, POOL5_QUAD_DEPTH},
    pool5_payword::{Pool5PayWordChannelTerms as Terms, ShieldedPayWordVerifier},
    pool_spend::QuadStep,
};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use panzk_passkey::prf_custody::FaceIdPrfCustody;
use serde::{Deserialize, Serialize};
use solana_address::Address;
use std::{
    env,
    fs::{self, File},
    io::{self, IsTerminal, Write},
    path::Path,
};
use wallet::{hex, private_bytes, private_json, Hex, Opening, Request, Word};
use zeroize::Zeroizing;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

const USAGE: &str =
    "inference-tab wallet DIR                         Create owner.prf and print public owner
inference-tab config DIR WORKER_OWNER_HEX [SPONSOR_KEY_HEX]
  Pin the Solana deployment of the network description named by DREGG_NETWORK
  and the worker offer. Every later command reads the same description. An operator also names its fee sponsor's public key
  and address, which the supervisor reads from the same file.
inference-tab check DIR                           Check worker and Devnet deployment
inference-tab fund DIR --devnet-payer KEYPAIR --max-lamports LIMIT [--tokens COUNT]
  Reserve 1 to 4 paid tokens (default 1) in a single Devnet SOL channel.
  Each token costs four one-lamport ticks, one per 24 projections. The cap excludes
  transaction fees and vault rent. Requires new buyer state. Never retry a
  deposit after an interruption. Use grant to check its original opening.
inference-tab grant DIR                           Print private grant to pipe
inference-tab buyer DIR                           Pipe checked buyer secrets locally
inference-tab admit DIR                           Verify grant from pipe, ACK tick 0
inference-tab deliver DIR                         Verify 108-byte frame, ACK its tick
inference-tab collect DIR                         Prove worker's last earned tick
inference-tab refund DIR                          Prove buyer's timeout at expiry
inference-tab inspect DIR                         Report confirmed lease status as JSON
inference-tab refresh DIR                         Refresh a stale funding opening
inference-tab proceeds DIR [START_INDEX]          Locate a positive private output
Append --helius to use a private ~/.helius-key for Devnet RPC.
Settlement proof output is DIR/settlement.json. Use payword-settlement separately.";

const TICKS_PER_TOKEN: u64 = 4;
const MAX_TICKS: u64 = 16;
const _: () =
    assert!(MAX_TICKS <= dreggference_wire::pool5_payword::POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64);
const PRICE: u64 = 1;
const LEASE_SLOTS: u64 = 12_000;

fn valid_ticks(ticks: u64) -> bool {
    (TICKS_PER_TOKEN..=MAX_TICKS).contains(&ticks) && ticks.is_multiple_of(TICKS_PER_TOKEN)
}

fn purchased_ticks(tokens: u64, ceiling: u64, available_ticks: u64) -> Result<u64> {
    let ticks = tokens
        .checked_mul(TICKS_PER_TOKEN)
        .filter(|&t| valid_ticks(t) && t <= available_ticks)
        .ok_or("expected 1 to 4 paid tokens within the service limit")?;
    if ticks * PRICE > ceiling {
        return Err("lease exceeds local lamport cap".into());
    }
    Ok(ticks)
}

// The supervisor independently closes its monotonic timer at 600 s. With
// 8,000 slots at admission even 100 ms slots would leave 2,000 slots for
// settlement. This is a risk policy, not a bound on chain progress.
fn check_window(expiry: u64, slot: u64, start: u64, now: u64) -> Result<()> {
    if expiry.saturating_sub(slot) < 8_000 || now.checked_sub(start).is_none_or(|age| age > 600) {
        return Err("outside reserved service window".into());
    }
    Ok(())
}

fn now() -> Result<u64> {
    Ok(std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)?
        .as_secs())
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Config {
    rpc_url: String,
    program: String,
    verifier: String,
    pool_id: String,
    vk: String,
    worker_owner: Word,
    unit_price: u64,
    max_ticks: u64,
    // The operator's supervisor reads this. The wallet only carries it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    sponsor_key: Option<Word>,
}

fn word(s: &str) -> Result<Word> {
    Ok(serde_json::from_str(&serde_json::to_string(s)?)?)
}

impl Config {
    fn new(deployment: &Deployment, worker_owner: Word) -> Self {
        Self {
            rpc_url: deployment.rpc.clone(),
            program: deployment.pool.program.to_string(),
            verifier: deployment.pool.verifier.to_string(),
            pool_id: hex(&deployment.pool.pool_id),
            vk: deployment.vk.to_string(),
            worker_owner,
            unit_price: PRICE,
            max_ticks: MAX_TICKS,
            sponsor_key: None,
        }
    }

    /// The pool of `deployment`, which must be the one this wallet was configured for.
    fn pool(&self, deployment: &Deployment) -> Result<FundingPool> {
        if self.program != deployment.pool.program.to_string()
            || self.verifier != deployment.pool.verifier.to_string()
            || self.vk != deployment.vk.to_string()
            || self.pool_id != hex(&deployment.pool.pool_id)
            || self.worker_owner.0 == [0; 32]
            || self.unit_price != PRICE
            || !valid_ticks(self.max_ticks)
            || self.rpc_url != deployment.rpc
        {
            return Err(
                "wallet configured for another deployment, or unexpected worker terms".into(),
            );
        }
        Ok(deployment.pool)
    }
}

/// The RPC must serve the cluster whose genesis the pool's scope binds.
fn check_cluster(pool: &FundingPool, rpc: &mut RpcChainClient) -> Result<()> {
    let genesis: Address = rpc
        .verify_not_mainnet()?
        .parse()
        .map_err(|_| "unreadable genesis hash")?;
    pool.check_genesis(genesis.as_array())
        .map_err(|_| "RPC serves another cluster than the deployment")?;
    Ok(())
}

fn save(dir: &Path, name: &str, bytes: &[u8], replace: bool) -> Result<()> {
    let mut file = tempfile::NamedTempFile::new_in(dir)?;
    file.write_all(bytes)?;
    file.as_file().sync_all()?;
    let target = dir.join(name);
    if replace {
        file.persist(target)?;
    } else {
        file.persist_noclobber(target)?;
    }
    File::open(dir)?.sync_all()?;
    Ok(())
}

fn read32(dir: &Path, name: &str) -> Result<Zeroizing<[u8; 32]>> {
    let raw = private_bytes(&dir.join(name))?;
    let value = Zeroizing::new(<[u8; 32]>::try_from(raw.as_slice())?);
    if *value == [0; 32] {
        return Err("empty wallet material".into());
    }
    Ok(value)
}

fn owner(dir: &Path) -> Result<(FaceIdPrfCustody, WalletPublicDescriptor)> {
    let key = FaceIdPrfCustody::from_prf_secret(*read32(dir, "owner.prf")?)
        .map_err(|_| "invalid wallet")?;
    let desc = WalletPublicDescriptor {
        pk_prf: key.pk_prf(),
        guardian_policy_root: [0; 32],
        owner_root: key.owner_root(&[0; 32]),
        dir_id: key.dir_id(),
        ek_1024: *key.mlkem1024_encapsulation_key(),
    };
    Ok((key, desc))
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct RefundContact {
    pk_prf: Word,
    dir_id: Word,
    ek_1024: Hex<1568>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Grant {
    request: Request,
    opening: Opening,
    buyer: RefundContact,
}

impl Grant {
    fn check(
        &self,
        pool: &FundingPool,
        worker: [u8; 32],
        max_ticks: u64,
    ) -> Result<(Terms, WalletPublicDescriptor)> {
        let r = &self.request;
        let o = &self.opening;
        let terms = r.terms(o.commitment)?;
        if o.version != 1
            || o.index >= 1 << 24
            || r.program.0 != pool.program.to_bytes()
            || r.pool_id.0 != pool.pool_id
            || r.verifier.0 != pool.verifier.to_bytes()
            || r.scope.0 != pool.scope
            || r.asset.0 != pool.asset
            || terms.payee_owner_root != worker
            || !valid_ticks(terms.max_ticks)
            || terms.max_ticks > max_ticks
            || terms.unit_price != PRICE
            || terms.payer_refund_owner_root == worker
        {
            return Err("lease differs from local worker, price or pool".into());
        }
        let buyer = WalletPublicDescriptor {
            pk_prf: self.buyer.pk_prf.0,
            guardian_policy_root: [0; 32],
            owner_root: terms.payer_refund_owner_root,
            dir_id: self.buyer.dir_id.0,
            ek_1024: self.buyer.ek_1024.0,
        };
        buyer
            .verify()
            .map_err(|_| "invalid buyer delivery descriptor")?;
        Ok((terms, buyer))
    }

    fn path(&self) -> [QuadStep; POOL5_QUAD_DEPTH] {
        let o = &self.opening;
        std::array::from_fn(|i| QuadStep {
            position: ((o.index >> (2 * i)) & 3) as u8,
            siblings: o.siblings[i].map(|w| w.0),
        })
    }

    fn observe(
        &self,
        pool: &FundingPool,
        rpc: &mut RpcChainClient,
        terms: Terms,
        floor: u64,
    ) -> Result<u64> {
        Ok(pool
            .admit(
                rpc,
                floor,
                self.opening.index,
                terms,
                self.request.channel_secret.0,
                self.request.channel_salt.0,
                &self.path(),
            )?
            .1)
    }

    // The service maximum and the amount authorized for this specific
    // purchase can differ. The prefix always comes from the committed terms.
    fn buyer_prefix(
        &self,
        seed: &[u8; 32],
        pool: &FundingPool,
        terms: Terms,
        slot: u64,
        out: &mut impl Write,
    ) -> Result<()> {
        let opened = Terms::open_registered(
            seed,
            terms.max_ticks,
            terms.unit_price,
            terms.expiry_slot,
            terms.payee_owner_root,
            terms.payer_refund_owner_root,
        )
        .map_err(|_| "invalid payer seed")?;
        if opened != terms || terms != self.request.terms(self.opening.commitment)? {
            return Err("payer seed or funded terms mismatch".into());
        }
        for w in [
            seed,
            &pool.scope,
            &self.opening.commitment.0,
            &terms.payee_owner_root,
            &terms.payer_refund_owner_root,
            &terms.pay_root,
        ] {
            out.write_all(w)?;
        }
        for n in [terms.max_ticks, terms.unit_price, terms.expiry_slot, slot] {
            out.write_all(&n.to_le_bytes())?;
        }
        Ok(())
    }

    fn credit(&self, dir: &Path, tick: u8) -> Result<()> {
        let mut credit = self.opening.commitment.0.to_vec();
        credit.push(tick);
        save(dir, "credit", &credit, true)
    }
}

fn tick(terms: Terms, scope: [u8; 32], frame: &[u8]) -> Result<u8> {
    let mut check = ShieldedPayWordVerifier::new(terms, scope, terms.max_ticks.try_into()?)
        .map_err(|_| "bad lease")?;
    check
        .verify_wire_tick(frame)
        .map_err(|_| "invalid voucher")?;
    Ok(check.current_voucher().tick.try_into()?)
}

fn deliver(dir: &Path, grant: &Grant, terms: Terms, frame: &[u8]) -> Result<u8> {
    let scope = grant.request.scope.0;
    let next = tick(terms, scope, frame)?;
    if dir.join("settlement.json").try_exists()? {
        return Err("lease already closed".into());
    }
    let prior = if dir.join("earned").try_exists()? {
        let old = private_bytes(&dir.join("earned"))?;
        if old.as_slice() == frame {
            // Also repairs a crash between voucher and credit publication.
            grant.credit(dir, next)?;
            return Ok(next);
        }
        tick(terms, scope, &old)?
    } else {
        0
    };
    if next != prior + 1 {
        return Err("expected next cumulative tick".into());
    }
    save(dir, "earned", frame, true)?;
    grant.credit(dir, next)?;
    Ok(next)
}

#[allow(clippy::too_many_arguments)]
fn settle(
    dir: &Path,
    pool: &FundingPool,
    vk: Address,
    rpc: &mut RpcChainClient,
    grant: &Grant,
    terms: Terms,
    buyer: &WalletPublicDescriptor,
    collect: bool,
    first: u64,
    floor: u64,
) -> Result<()> {
    if dir.join("settlement.json").try_exists()? {
        return Err("settlement already prepared. Reuse the original package".into());
    }
    let (key, me) = owner(dir)?;
    let (r, o) = (&grant.request, &grant.opening);
    let path = grant.path();
    // Opcode 102 only appends private notes. Its public binding address
    // pins the advertised operator on sponsored claims. A timeout uses an
    // unrelated address so the buyer owner stays private.
    let route = Route {
        program: pool.program.to_bytes(),
        pool_id: pool.pool_id,
        verifier: pool.verifier.to_bytes(),
        vk: vk.to_bytes(),
        recipient: if collect {
            me.owner_root
        } else {
            draw_os_bytes().map_err(|_| "entropy")?
        },
        recipient_token: None,
        memo_hash: [0; 32],
    };
    let tier = SolanaSecurityTier::Everyday80;
    let package = if collect {
        let frame = private_bytes(&dir.join("earned"))?;
        let n = tick(terms, pool.scope, &frame)?;
        let lease = pool.for_collection(
            rpc,
            floor,
            o.index,
            terms,
            r.channel_secret.0,
            r.channel_salt.0,
            &path,
        )?;
        lease.prepare(
            &frame,
            n.into(),
            &key,
            [0; 32],
            recovery::salt(dir)?,
            route,
            [Some(&me), Some(buyer)],
            first,
            tier,
        )?
    } else {
        let (w, _) = pool.timeout_witness(
            rpc,
            floor,
            o.index,
            terms,
            r.channel_secret.0,
            r.channel_salt.0,
            &path,
            &key,
            [0; 32],
            [0; 32],
        )?;
        SettlementPackage::timeout(route, &w, &me, first, tier)?
    };
    package.job.verify()?;
    package.save_new(&dir.join("settlement.json"))?;
    eprintln!("Saved verified settlement.json. Submission requires a separate fee sponsor.");
    Ok(())
}

fn run(args: &[String]) -> Result<()> {
    let (args, helius) = match args {
        [args @ .., flag] if flag == "--helius" => (args, true),
        _ => (args, false),
    };
    let [cmd, dir, rest @ ..] = args else {
        return Err(USAGE.into());
    };
    let dir = Path::new(dir);
    let meta = fs::symlink_metadata(dir)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if !meta.is_dir() || meta.permissions().mode() & 0o077 != 0 {
            return Err("expected private directory (0700)".into());
        }
    }
    let _lock = File::open(dir)?;
    _lock.try_lock()?;
    match (cmd.as_str(), rest) {
        ("wallet", []) => {
            let prf = Zeroizing::new(draw_os_bytes::<32>().map_err(|_| "entropy")?);
            save(dir, "owner.prf", &*prf, false)?;
            println!("{}", hex(&owner(dir)?.1.owner_root));
            return Ok(());
        }
        ("config", [worker, sponsor @ ..]) if sponsor.len() <= 1 => {
            let deployment = Deployment::from_env()?;
            let mut cfg = Config::new(&deployment, word(worker)?);
            if let [key] = sponsor {
                cfg.sponsor_key = Some(word(key)?);
            }
            cfg.pool(&deployment)?;
            return save(dir, "deployment.json", &serde_json::to_vec(&cfg)?, false);
        }
        ("fund", [payer, _, limit, _, tail @ ..])
            if payer == "--devnet-payer"
                && limit == "--max-lamports"
                && (tail.is_empty() || matches!(tail, [flag, _] if flag=="--tokens")) => {}
        (
            "grant" | "buyer" | "admit" | "deliver" | "collect" | "refund" | "check" | "refresh"
            | "proceeds" | "inspect",
            [],
        ) => {}
        ("proceeds", [_]) => {}
        _ => return Err(USAGE.into()),
    }
    let cfg: Config = private_json(&dir.join("deployment.json"))?;
    let deployment = Deployment::from_env()?;
    let pool = cfg.pool(&deployment)?;
    let mut rpc = RpcChainClient::new(if helius {
        helius::helius_endpoint()?
    } else {
        cfg.rpc_url
    })
    .map_err(|_| "invalid Devnet RPC")?;
    let worker = cfg.worker_owner.0;
    let me = owner(dir)?.1;
    let is_worker = matches!(cmd.as_str(), "admit" | "deliver" | "collect" | "check")
        || (matches!(cmd.as_str(), "refresh" | "proceeds" | "inspect") && me.owner_root == worker);
    if is_worker != (me.owner_root == worker) {
        return Err("wrong wallet for this role".into());
    }
    if cmd == "check" {
        return deposit::check(&pool, deployment.vk, &mut rpc);
    }
    if cmd == "fund" {
        return deposit::fund(
            dir,
            &pool,
            deployment.vk,
            &mut rpc,
            worker,
            &me,
            Path::new(&rest[1]),
            purchased_ticks(
                rest.get(5).map(|s| s.parse()).transpose()?.unwrap_or(1),
                rest[3].parse()?,
                cfg.max_ticks,
            )?,
        );
    }
    let bytes = if cmd == "admit" {
        private_bytes(Path::new("-"))?
    } else {
        private_bytes(&dir.join("grant.json"))?
    };
    if bytes.len() > 16384 {
        return Err("oversized grant".into());
    }
    let mut grant: Grant = serde_json::from_slice(&bytes).map_err(|_| "bad grant")?;
    let (terms, buyer) = grant.check(&pool, worker, cfg.max_ticks)?;
    if !is_worker && me != buyer {
        return Err("different buyer wallet".into());
    }
    if is_worker
        && dir.file_name().and_then(|s| s.to_str()) != Some(&hex(&grant.opening.commitment.0))
    {
        return Err("expected one private worker directory per funded commitment".into());
    }
    if cmd == "refresh" {
        return recovery::refresh(dir, &pool, &mut rpc, &mut grant, terms, is_worker);
    }
    if cmd == "proceeds" {
        return recovery::proceeds(
            dir,
            &pool,
            deployment.vk,
            &mut rpc,
            &grant,
            terms,
            is_worker,
            rest.first().map(|v| v.parse()).transpose()?,
        );
    }
    let floor = if dir.join("slot").try_exists()? {
        u64::from_le_bytes(private_bytes(&dir.join("slot"))?.as_slice().try_into()?)
    } else {
        0
    };
    if cmd == "inspect" {
        let status = inspect::status(&pool, &mut rpc, &grant, terms, floor)?;
        println!("{}", serde_json::to_string(&status)?);
        return Ok(());
    }
    if matches!(cmd.as_str(), "collect" | "refund") {
        let first = deposit::state(&pool, &mut rpc)?.next_leaf_index().into();
        return settle(
            dir,
            &pool,
            deployment.vk,
            &mut rpc,
            &grant,
            terms,
            &buyer,
            cmd == "collect",
            first,
            floor,
        );
    }
    if io::stdout().is_terminal() {
        return Err("use a private output pipe".into());
    }
    // Once admitted, service uses the local custody journal. A slow RPC
    // cannot lose a valid tick or stall the credit pipe. Collection still
    // independently observes backing and the unspent nullifier.
    if cmd == "deliver" {
        let start = u64::from_le_bytes(
            private_bytes(&dir.join("admitted"))?
                .as_slice()
                .try_into()?,
        );
        check_window(terms.expiry_slot, floor, start, now()?)?;
        let frame = private_bytes(Path::new("-"))?;
        let n = deliver(dir, &grant, terms, &frame)?;
        io::stdout().write_all(&[n])?;
        return Ok(());
    }
    let slot = grant.observe(&pool, &mut rpc, terms, floor)?;
    save(dir, "slot", &slot.to_le_bytes(), true)?;
    let mut out = io::stdout().lock();
    match cmd.as_str() {
        "grant" => out.write_all(&bytes)?,
        "buyer" => {
            let seed = read32(dir, "seed")?;
            grant.buyer_prefix(&seed, &pool, terms, slot, &mut out)?;
        }
        "admit" => {
            let start = now()?;
            check_window(terms.expiry_slot, slot, start, start)?;
            save(dir, "admitted", &start.to_le_bytes(), false)?;
            save(dir, "grant.json", &bytes, false)?;
            grant.credit(dir, 0)?;
            out.write_all(&[0])?;
        }
        _ => unreachable!(),
    }
    out.flush()?;
    Ok(())
}

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    if args == ["--help"] {
        println!("{USAGE}");
        return;
    }
    if let Err(e) = run(&args) {
        eprintln!("inference-tab: {e}");
        std::process::exit(1);
    }
}

#[cfg(test)]
#[path = "inference-tab/tests.rs"]
mod tests;
