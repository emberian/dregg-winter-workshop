//! Cold local collection. The worker never opens the buyer journal, model or
//! result. Supply the independently retained funded pin and acknowledged tick.
//! The host orders one directory. A copied ledger has no independent finality.
use super::{codec, escrow, LiveLease, PaidWorker, Result, quote};
use dreggference_sdk::{
    dreggfi_router::{
        ledger::MAX_LEDGER_BYTES, local_market::LocalMarket, ChainShieldedPool as Pool,
        DreggFiClientWallet, PayWordStatus,
    },
    service_bill::{Bill, LeaseUsage},
};
use dreggference_wire::{pool5::pool5_nullifier, pool5_payword::Pool5PayWordChannelTerms as Terms};
use std::{
    fs::File,
    io::{Read, Write},
    path::{Path, PathBuf},
};

pub(super) fn retain(dir: &Path, name: &str, bytes: &[u8]) -> Result<()> {
    let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
    tmp.write_all(bytes)?;
    tmp.as_file().sync_all()?;
    tmp.persist_noclobber(dir.join(name))?;
    File::open(dir)?.sync_all()?;
    Ok(())
}

/// The channel expiry the buyer chose when it wrote this order's tender. The
/// opening binds it: `codec::read_opening` rebuilds the funded leaf from it.
pub(super) const EXPIRY: &str = "expiry.slot";
pub(super) fn expiry(dir: &Path) -> Result<u64> {
    let bytes: [u8; 8] = read(&dir.join(EXPIRY), 8)?
        .try_into()
        .map_err(|_| "invalid order expiry record")?;
    Ok(u64::from_le_bytes(bytes))
}
use dreggference_node::paid_service::r1::PILOT_EXPIRY;
pub(super) fn read(path: &Path, limit: usize) -> Result<Vec<u8>> {
    if !path.symlink_metadata()?.is_file() {
        return Err("expected a regular file".into());
    }
    let mut bytes = vec![];
    File::open(path)?
        .take(limit as u64 + 1)
        .read_to_end(&mut bytes)?;
    if bytes.is_empty() || bytes.len() > limit {
        return Err("invalid checkpoint size".into());
    }
    Ok(bytes)
}

// A single workshop directory has one service writer. A worker claim
// and an expired payer refund compete for the same channel nullifier.
pub(super) fn lock(dir: &Path) -> Result<File> {
    let lock = File::options()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(dir.join("service.lock"))?;
    lock.try_lock()?;
    Ok(lock)
}

pub(super) fn run(args: &[String]) -> Result<()> {
    let (args, export) = match args {
        [mode, _, _, _, _, _, path] if mode == "--export-notice" => {
            (&args[..6], Some(Path::new(path)))
        }
        [mode, ..] if mode == "--export-notice" => {
            return Err(
                "expected export-notice ORDER CAPACITY PRICE TICKS FUNDED_PIN NEW_FILE.notice"
                    .into(),
            )
        }
        _ => (args, None),
    };
    let [mode, dir, cap, rate, tick, trusted] = args else {
        return Err("expected (--collect | --balance | --recover-balance) DIR CAPACITY PRICE EXPECTED_TICK FUNDED_PIN or --timeout DIR CAPACITY PRICE SLOT FUNDED_PIN".into());
    };
    // A timeout names the slot the caller observed. That tells a manual clock
    // the network has reached it. A chain clock takes it only once the
    // cluster has, and the refund is then proved at the cluster's slot.
    let (tick, slot) = if mode == "--timeout" {
        (0u32, super::net().clock()?.tell(tick.parse::<u64>()?)?)
    } else {
        (tick.parse::<u32>()?, 0)
    };
    let dir = Path::new(dir);
    let pin: [u8; 32] = bs58::decode(trusted)
        .into_vec()?
        .try_into()
        .map_err(|_| "wrong ledger pin size")?;
    // Consume stdin before taking the shared host lock. A piped withdrawal
    // must be able to advance the ledger before it writes its terminal pin.
    let mut terminal = [0; 32];
    if mode == "--balance" || mode == "--retained-balance" {
        let mut input = std::io::stdin().lock();
        input.read_exact(&mut terminal)?;
        if input.read(&mut [0])? != 0 {
            return Err("unexpected trailing terminal pin".into());
        }
    }
    let _service_lock = lock(dir)?;
    let ledger = read(&dir.join("funded.bin"), MAX_LEDGER_BYTES)?;
    let pool = Pool::reopen_ledger(&ledger, pin)?;
    let (opening, terms) = codec::read_opening(dir, cap.parse()?, rate.parse()?, expiry(dir)?)?;
    let index = u64::from(opening.index);
    if (mode == "--collect" && tick == 0)
        || u64::from(tick) > terms.max_ticks
        || opening.root != pool.current_root()
        || opening.first != pool.tree().len()
    {
        return Err("wrong order, tick or funded ledger".into());
    }
    let amount = terms
        .registered_amount()
        .map_err(|_| "invalid reservation")?;
    let due = u64::from(tick)
        .checked_mul(terms.unit_price)
        .ok_or("earnings overflow")?;
    let channel = terms.channel_note(quote(), amount, &opening.secret, opening.salt);
    if pool.live_payword_leaf(&terms, &channel, index, &opening.secret)
        != Some(channel.commitment())
        || pool.pool_scope() != opening.scope
    {
        return Err("wrong funded lease".into());
    }
    let nf = pool5_nullifier(
        &terms.channel_key(&opening.secret),
        &channel.commitment(),
        index,
        &opening.scope,
    );
    // The retained pin authenticates the buyer's exact funding checkpoint.
    // A newer order can have extended it before this worker asks for payment.
    let market = std::env::var_os("DREGG_MARKET_ROOT")
        .map(|root| LocalMarket::open(Path::new(&root)))
        .transpose()?;
    let marker = dir.join("market.pin");
    if marker.try_exists()? && (market.is_none() || read(&marker, 32)? != pin) {
        return Err("shared purchase needs its original market and funding pin".into());
    }
    if let Some(host) = &market {
        if !host.contains(pin)? {
            return Err("funding checkpoint is outside the accepted market history".into());
        }
    }
    let order = Order {
        dir,
        pool,
        opening,
        terms,
        nf,
    };
    match mode.as_str() {
        "--timeout" => {
            let terminal = order.timeout(slot, market, super::shared_market)?;
            std::io::stdout().lock().write_all(&terminal)?;
            Ok(())
        }
        "--collect" => order.collect(tick, due, market),
        "--balance" | "--retained-balance" => order.balance(
            tick,
            due,
            amount,
            market,
            terminal,
            false,
            mode == "--retained-balance",
            None,
        ),
        "--recover-balance" | "--recover-retained-balance" | "--export-notice" => {
            // The worker may have settled elsewhere and lost the reply.
            // Resolve only the receipt from ordered history. The funding
            // pin and expected tick remain independent buyer inputs.
            let host = market.ok_or("balance recovery requires DREGG_MARKET_ROOT")?;
            let accepted = host
                .first_spend(nf)?
                .ok_or("no accepted close for this channel")?;
            order.balance(
                tick,
                due,
                amount,
                Some(host),
                accepted,
                false,
                mode == "--recover-retained-balance",
                export,
            )
        }
        _ => Err("unknown close mode".into()),
    }
}

/// The encrypted buyer keeps the funding pin, nullifier and total
/// independently of the proof producer. Its unit is 24 projections.
pub(super) fn encrypted_balance(dir: &Path, authority: &Path, retained: bool) -> Result<()> {
    let a = read(authority, 72)?;
    if a.len() != 72 {
        return Err("invalid exit authority".into());
    }
    let pin: Word = a[..32].try_into()?;
    let nf: Word = a[32..64].try_into()?;
    let due = u64::from_le_bytes(a[64..].try_into()?);
    let mut terminal = [0; 32];
    let mut input = std::io::stdin().lock();
    input.read_exact(&mut terminal)?;
    if input.read(&mut [0])? != 0 {
        return Err("unexpected trailing terminal pin".into());
    }
    let market =
        super::shared_market()?.ok_or("shared encrypted receipt requires DREGG_MARKET_ROOT")?;
    // Renewal moves only the proof root. The opening still belongs to
    // the original funding pin and its exact leaf, nullifier and terms.
    let original: Word = read(&dir.join("claim.pin"), 32)?
        .try_into()
        .map_err(|_| "wrong encrypted funding pin length")?;
    let pool = market.snapshot(original)?;
    let (opening, terms) = codec::read_opening(dir, 5, 2, PILOT_EXPIRY)?;
    let amount = terms
        .registered_amount()
        .map_err(|_| "invalid private reservation")?;
    let channel = terms.channel_note(quote(), amount, &opening.secret, opening.salt);
    let idx = opening.index.into();
    let leaf = pool
        .live_payword_leaf(&terms, &channel, idx, &opening.secret)
        .ok_or("unknown encrypted lease")?;
    if pool.current_root() != opening.root
        || pool.pool_scope() != opening.scope
        || pool5_nullifier(
            &terms.channel_key(&opening.secret),
            &leaf,
            idx,
            &opening.scope,
        ) != nf
        || due == 0
        || due % terms.unit_price != 0
        || due > amount
    {
        return Err("wrong encrypted order".into());
    }
    if pin != original {
        check_renewal(&market, dir, pin, idx, leaf, nf)?;
    }
    let order = Order {
        dir,
        pool,
        opening,
        terms,
        nf,
    };
    order.balance(
        (due / terms.unit_price).try_into()?,
        due,
        amount,
        Some(market),
        terminal,
        true,
        retained,
        None,
    )
}

fn check_renewal(
    market: &LocalMarket,
    dir: &Path,
    pin: Word,
    index: u64,
    leaf: Word,
    nf: Word,
) -> Result<()> {
    if read(&dir.join("renewed.pin"), 32)? != pin {
        return Err("wrong encrypted renewal pin".into());
    }
    let renewed = market.snapshot(pin)?;
    if renewed.leaf_commitment(index) != Some(leaf) || renewed.is_nullifier_spent(&nf) {
        return Err("renewal does not contain the live funding commitment".into());
    }
    Ok(())
}

/// A stopped, noncompact primary has a buyer-held opening and a separate
/// 64-byte funding pin. Never take the PayWord seed or open the worker's wallet.
/// Caller holds the private order and controller directory locks.
pub(crate) fn refund_idle_r1(initial: &Path, root: &Path) -> Result<()> {
    use dreggference_node::{
        paid_service::r1_group,
        slot_clock::{SlotClock, SLOT_MS},
    };
    use dreggference_sdk::service_watch::{ServiceWatch, WatchAction};
    use std::time::Duration;

    escrow::configure_buyer_from_env()?;
    let buyer = initial.join("buyer");
    let _lock = lock(&buyer)?;
    let pin = read(&initial.join("pin"), 64)?;
    let funded: Word = read(&buyer.join("claim.pin"), 32)?
        .try_into()
        .map_err(|_| "bad R1 pin")?;
    if pin.len() != 64 || pin[..32] != funded {
        return Err("missing independent R1 funding authority".into());
    }
    let nf: Word = pin[32..].try_into()?;
    let market = LocalMarket::open(root)?;
    let pool = market.snapshot(funded)?;
    let (opening, terms) = codec::read_opening(&buyer, 5, 2, PILOT_EXPIRY)?;
    let amount = terms
        .registered_amount()
        .map_err(|_| "wrong R1 reservation")?;
    let channel = terms.channel_note(quote(), amount, &opening.secret, opening.salt);
    let index = u64::from(opening.index);
    let leaf = channel.commitment();
    if terms.payer_refund_owner_root != escrow::buyer_root()?
        || pool.current_root() != opening.root
        || pool.tree().len() != opening.first
        || opening.scope != super::net().scope()
        || pool5_nullifier(
            &terms.channel_key(&opening.secret),
            &leaf,
            index,
            &opening.scope,
        ) != nf
    {
        return Err("wrong R1 owner or funding".into());
    }
    // This local D12 pilot admits work at 450. Conservatively start the
    // fixture clock there on every cold wait. Never advance from an EOF
    // directly to expiry. A deployed host needs its own authoritative clock.
    const ADMISSION: u64 = 450;
    let clock = SlotClock::wall(ADMISSION);
    let mut watch = ServiceWatch::new(
        &pool,
        opening.scope,
        terms,
        &channel,
        index,
        &opening.secret,
        ADMISSION,
    )?;
    let live = market.pool().ok_or("empty R1 market")?;
    let (terminal, market, opening) = if watch.plan(live, ADMISSION)? == WatchAction::Closed {
        let refund = terms
            .payer_refund_note(quote(), amount, opening.salt)
            .commitment();
        (refund_receipt(&market, nf, refund)?.1, market, opening)
    } else {
        drop(market);
        eprintln!(
            "R1 owner waiting for local expiry at slot {}",
            terms.expiry_slot
        );
        while clock.now() < terms.expiry_slot {
            std::thread::sleep(Duration::from_millis(SLOT_MS));
        }
        let market = LocalMarket::open(root)?;
        // Absence of a voucher is insufficient: the idle decision must
        // win against the original, possibly unacknowledged, first group.
        r1_group::retire_unissued(&buyer, leaf, funded)?;
        watch.confirm_idle()?;
        let slot = clock.now();
        let action = watch.submit(market.pool().ok_or("missing R1 head")?, slot)?;
        if action != (WatchAction::Refund { amount }) && action != WatchAction::Closed {
            return Err("R1 refund not due".into());
        }
        let order = Order {
            dir: &buyer,
            pool: pool.clone(),
            opening,
            terms,
            nf,
        };
        let terminal = order.timeout(slot, Some(market), || Ok(Some(LocalMarket::open(root)?)))?;
        let market = LocalMarket::open(root)?;
        let (opening, restored) = codec::read_opening(&buyer, 5, 2, PILOT_EXPIRY)?;
        if restored != terms || opening.root != pool.current_root() {
            return Err("R1 opening changed during settlement".into());
        }
        (terminal, market, opening)
    };
    Order {
        dir: &buyer,
        pool,
        opening,
        terms,
        nf,
    }
    .balance(0, 0, amount, Some(market), terminal, true, false, None)
}

struct Order<'a> {
    dir: &'a Path,
    pool: Pool,
    opening: escrow::Opening,
    terms: Terms,
    nf: [u8; 32],
}

type Word = [u8; 32];

// A proof can be prepared long after funding. Reopen against the actual
// head so single-output discovery hints match the anticipated append index.
fn refresh(opening: &mut escrow::Opening, terms: Terms, pool: &Pool) -> Result<()> {
    let amount = terms.registered_amount().map_err(|_| "invalid capacity")?;
    let note = terms.channel_note(quote(), amount, &opening.secret, opening.salt);
    if pool.pool_scope() != opening.scope
        || pool.live_payword_leaf(&terms, &note, opening.index.into(), &opening.secret)
            != Some(note.commitment())
    {
        return Err("funded channel missing or consumed at selected head".into());
    }
    let (path, root) = pool
        .tree()
        .opening(opening.index)
        .ok_or("missing current channel path")?;
    opening.path = path;
    opening.root = root;
    opening.first = pool.tree().len();
    Ok(())
}

fn worker_journal(dir: &Path, leaf: Word, payee: Word, shared: bool) -> Result<(PathBuf, bool)> {
    let pin = dir.join("operator.pin");
    let Some(state) = std::env::var_os("DREGG_OPERATOR_DIR") else {
        if pin.try_exists()? {
            return Err("supply the selected operator directory".into());
        }
        return Ok((dir.join("worker"), false));
    };
    let state = PathBuf::from(state);
    if shared || pin.try_exists()? {
        let operator = read(&pin, 32)?;
        let descriptor = String::from_utf8(read(&state.join("provider"), 8192)?)?;
        let mut fields = descriptor.trim_end().rsplitn(3, char::is_whitespace);
        let key = |field: Option<&str>| -> Result<Word> {
            let key = field.ok_or("incomplete operator descriptor")?;
            if key.len() > 44 {
                return Err("oversized operator pin".into());
            }
            Ok(bs58::decode(key)
                .into_vec()?
                .try_into()
                .map_err(|_| "wrong operator pin size")?)
        };
        if key(fields.next())? != payee
            || key(fields.next())?.as_slice() != operator
            || fields.next().is_none_or(str::is_empty)
        {
            return Err("operator identity or payout differs from funded award".into());
        }
    }
    Ok((
        state
            .join("jobs")
            .join(bs58::encode(leaf).into_string())
            .join("worker"),
        true,
    ))
}

// Locate the unique accepted transition after losing the local refund file
// or its acknowledgment. Never reinterpret another later order as this one.
fn refund_receipt(market: &LocalMarket, nf: Word, expected: Word) -> Result<(Vec<u8>, Word)> {
    let pin = market.first_spend(nf)?.ok_or("missing refund transition")?;
    let prior = market.predecessor(pin)?.ok_or("no refund predecessor")?;
    let before = market.snapshot(prior)?;
    let pool = market.snapshot(pin)?;
    if pool.leaf_commitment(before.tree().len().into()) != Some(expected)
        || before.vault_balance(&quote()) != pool.vault_balance(&quote())
    {
        return Err("a different close already consumed this channel".into());
    }
    Ok(pool.export_ledger()?)
}

// Reuse a timeout across unrelated appends. After root eviction the
// order holder may re-prove the same refund on the same unspent leaf.
// Preserve the earlier proof for recovery if replacement is interrupted.
fn timeout_claim(
    dir: &Path,
    host: &Pool,
    mut opening: escrow::Opening,
    terms: Terms,
    nf: Word,
) -> Result<escrow::Claim> {
    let path = dir.join("timeout-claim.bin");
    let replacing = path.try_exists()?;
    if replacing {
        let saved = read(&path, 16 << 20)?;
        let claim = codec::parse(&saved)?;
        let amount = terms
            .registered_amount()
            .map_err(|_| "invalid reservation")?;
        if claim.stmt.nf != nf
            || claim.stmt.pool_scope != host.pool_scope()
            || claim.stmt.expiry_slot != terms.expiry_slot
            || claim.stmt.payer_refund_cm
                != terms
                    .payer_refund_note(quote(), amount, opening.salt)
                    .commitment()
            || claim.stmt.settle_mode
                != dreggference_wire::pool5_payword::PAYWORD_SETTLE_MODE_REFUND
        {
            return Err("wrong refund claim".into());
        }
        if host.is_nullifier_spent(&nf) || host.is_known_root(&claim.stmt.pool_root) {
            return Ok(claim);
        }
        let archive = format!(
            "timeout-{}.bin",
            bs58::encode(claim.stmt.pool_root).into_string()
        );
        if !dir.join(&archive).try_exists()? {
            retain(dir, &archive, &saved)?;
        } else if read(&dir.join(&archive), 16 << 20)? != saved {
            return Err("conflicting archived timeout".into());
        }
    }
    refresh(&mut opening, terms, host)?;
    let mut bytes = Vec::new();
    codec::write_claim(opening.prove(terms, 0, terms.pay_root)?, &mut bytes)?;
    if replacing {
        let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
        tmp.write_all(&bytes)?;
        tmp.as_file().sync_all()?;
        tmp.persist(&path)?;
        File::open(dir)?.sync_all()?;
    } else {
        retain(dir, "timeout-claim.bin", &bytes)?;
    }
    Ok(codec::parse(&bytes)?)
}

impl Order<'_> {
    fn timeout(
        self,
        slot: u64,
        mut market: Option<LocalMarket>,
        reopen: impl Fn() -> Result<Option<LocalMarket>>,
    ) -> Result<Word> {
        let Self {
            dir,
            pool,
            opening,
            terms,
            nf,
        } = self;
        let exit = dir.join("exit");
        if terms.payer_refund_owner_root != escrow::buyer_root()? {
            return Err("wrong buyer".into());
        }
        if slot < terms.expiry_slot {
            return Err("lease has not expired".into());
        }
        if exit.join("claim.bin").try_exists()? || exit.join("settled.bin").try_exists()? {
            return Err("worker claim already submitted locally".into());
        }
        let amount = terms
            .registered_amount()
            .map_err(|_| "invalid reservation")?;
        let refund = terms
            .payer_refund_note(quote(), amount, opening.salt)
            .commitment();
        let mut original = Some(opening);
        let mut local = Some(pool);
        let mut retries = 0;
        let (bytes, terminal) = loop {
            // The order lock protects our immutable proof and private opening.
            // Release the common ledger lock before proving or verifying.
            let (mut host, expected) = match market.take() {
                Some(m) => {
                    let tip = m.pool().ok_or("empty market")?;
                    if tip.is_nullifier_spent(&nf) {
                        break refund_receipt(&m, nf, refund)?;
                    }
                    (tip.clone(), Some(m.pin().ok_or("missing market head")?))
                }
                None => (local.take().ok_or("missing local ledger")?, None),
            };
            let input = match original.take() {
                Some(o) => o,
                None => {
                    let (o, t) = codec::read_opening(
                        dir,
                        terms.max_ticks,
                        terms.unit_price,
                        terms.expiry_slot,
                    )?;
                    if t != terms {
                        return Err("lease changed during timeout retry".into());
                    }
                    o
                }
            };
            let claim = timeout_claim(dir, &host, input, terms, nf)?;
            if claim.stmt.nf != nf || claim.stmt.payer_refund_cm != refund {
                return Err("timeout retry changed the authorized refund".into());
            }
            host.settle_payword(
                &claim.stmt,
                &claim.proof,
                super::tier(),
                slot,
                [79; 32],
                [80; 32],
                claim.envelopes,
            )
            .map_err(|e| format!("timeout refused: {e:?}"))?;
            let record = host.export_ledger()?;
            if let Some(old) = expected {
                let mut current = reopen()?.ok_or("shared market unavailable")?;
                if current.pin() != Some(old) {
                    if !current.contains(old)? {
                        return Err("market lost the retained timeout predecessor".into());
                    }
                    if current.pool().is_some_and(|p| p.is_nullifier_spent(&nf)) {
                        break refund_receipt(&current, nf, refund)?;
                    }
                    if retries >= 3 {
                        return Err("market advanced repeatedly; retry the retained timeout".into());
                    }
                    retries += 1;
                    market = Some(current);
                    continue;
                }
                if current.commit(host)? != record.1 {
                    return Err("wrong refund commitment".into());
                }
            }
            break record;
        };
        if !dir.join("refunded.bin").try_exists()? {
            retain(dir, "refunded.bin", &bytes)?;
        }
        if read(&dir.join("refunded.bin"), MAX_LEDGER_BYTES)? != bytes {
            return Err("conflicting timeout ledger".into());
        }
        Ok(terminal)
    }

    fn collect(self, tick: u32, due: u64, market: Option<LocalMarket>) -> Result<()> {
        let Self {
            dir,
            pool,
            mut opening,
            terms,
            nf,
        } = self;
        let index = u64::from(opening.index);
        let exit = dir.join("exit");
        if dir.join("timeout-claim.bin").try_exists()? || dir.join("refunded.bin").try_exists()? {
            return Err("payer refund already submitted locally".into());
        }
        if terms.payee_owner_root != escrow::worker_root()? {
            return Err("wrong worker".into());
        }
        // Never block on the exit lock while holding the shared ledger.
        if !exit.try_exists()? {
            std::fs::create_dir(&exit)?;
            File::open(dir)?.sync_all()?;
        }
        let _exit_lock = File::options()
            .write(true)
            .create(true)
            .truncate(false)
            .open(exit.join("exit.lock"))?;
        _exit_lock.try_lock()?;
        let mut package = exit.clone();
        let mut renewing = false;
        let pool = if let Some(m) = &market {
            let current = m.pool().ok_or("empty market")?;
            let pointer = exit.join("renewed.pin");
            let marker = if pointer.try_exists()? {
                pointer
            } else {
                exit.join("claim.pin")
            };
            if marker.try_exists()? {
                let selected: Word = read(&marker, 32)?
                    .try_into()
                    .map_err(|_| "wrong claim pin size")?;
                let previous = m.snapshot(selected)?;
                if current.is_nullifier_spent(&nf)
                    || current.is_known_root(&previous.current_root())
                {
                    if marker == exit.join("renewed.pin") {
                        package =
                            exit.join(format!("renewal-{}", bs58::encode(selected).into_string()));
                        if read(&package.join("claim.pin"), 32)? != selected {
                            return Err("conflicting renewed claim".into());
                        }
                    }
                    previous
                } else {
                    // Only an unspent, evicted claim can move to a fresh proof.
                    renewing = true;
                    current.clone()
                }
            } else {
                current.clone()
            }
        } else {
            pool
        };
        if market
            .as_ref()
            .and_then(LocalMarket::pool)
            .is_some_and(|host| host.is_nullifier_spent(&nf))
            && !package.join("claim.bin").try_exists()?
        {
            return Err("lease already consumed".into());
        }
        refresh(&mut opening, terms, &pool)?;
        let (ledger, pin) = pool.export_ledger()?;
        let shared = market.is_some();
        drop(market);
        let lease = LiveLease::admit_local(
            &pool,
            opening.scope,
            quote(),
            index,
            terms,
            opening.secret,
            opening.salt,
            super::net().fresh()?,
        )?;
        let leaf = pool
            .leaf_commitment(index)
            .ok_or("missing lease commitment")?;
        let mut recovered;
        let frame = if let Some(path) = std::env::var_os("DREGG_OPERATOR_PAYMENT") {
            if std::env::var_os("DREGG_OPERATOR_DIR").is_some() {
                return Err("select a journal or a signed operator export".into());
            }
            let word = |name: &str| -> Result<Word> {
                read(&dir.join(name), 32)?
                    .try_into()
                    .map_err(|_| "wrong order pin".into())
            };
            super::operator_claim::import(
                Path::new(&path),
                word("operator.pin")?,
                pool.pool_scope(),
                leaf,
                terms,
                tick,
                word("reservation.pin")?,
            )?
        } else {
            let (path, resident) = worker_journal(dir, leaf, terms.payee_owner_root, shared)?;
            recovered =
                PaidWorker::recover(&lease, terms.payee_owner_root, terms.unit_price, &path)?;
            if resident {
                super::frontier::recover_for_claim(
                    &path,
                    &mut recovered,
                    terms.payee_owner_root,
                    terms.unit_price,
                    tick,
                )?
            } else {
                recovered.paid_frame().ok_or("worker holds no paid frame")?
            }
        };
        if frame.tick != tick {
            return Err("worker journal differs from retained tick".into());
        }
        super::operator_claim::bind_claim(&exit, &frame)?;
        if renewing {
            package = exit.join(format!("renewal-{}", bs58::encode(pin).into_string()));
            if !package.try_exists()? {
                std::fs::create_dir(&package)?;
                File::open(&exit)?.sync_all()?;
            }
        }
        let path = package.join("claim.bin");
        let prior = package.join("ledger.bin");
        if !prior.try_exists()? {
            if shared && !package.join("claim.pin").try_exists()? {
                retain(&package, "claim.pin", &pin)?;
            }
            retain(&package, "ledger.bin", &ledger)?;
        }
        if read(&prior, MAX_LEDGER_BYTES)? != ledger {
            return Err("conflicting funding checkpoint".into());
        }
        if !path.try_exists()? {
            let mut bytes = Vec::new();
            codec::write_claim(
                opening.prove(terms, tick.into(), frame.preimage)?,
                &mut bytes,
            )?;
            retain(&package, "claim.bin", &bytes)?;
        }
        let claim = codec::parse(&read(&path, 16 << 20)?)?;
        if claim.stmt.nf != nf || claim.stmt.pool_root != pool.current_root() {
            return Err("saved claim belongs to another channel".into());
        }
        if renewing {
            let guard = super::shared_market()?.ok_or("missing ordered ledger")?;
            let head = guard.pool().ok_or("empty market")?;
            if head.is_nullifier_spent(&nf) || !head.is_known_root(&pool.current_root()) {
                return Err("ledger advanced during renewal, retry collection".into());
            }
            let mut tmp = tempfile::NamedTempFile::new_in(&exit)?;
            tmp.write_all(&pin)?;
            tmp.as_file().sync_all()?;
            tmp.persist(exit.join("renewed.pin"))?;
            File::open(&exit)?.sync_all()?;
        }
        // The independent earned_exit host verifies the proof and opens the
        // worker amount before publishing any effects.
        std::io::stdout()
            .lock()
            .write_all(&[pin.as_slice(), &nf, &due.to_le_bytes()].concat())?;
        Ok(())
    }

    fn balance(
        self,
        tick: u32,
        due: u64,
        amount: u64,
        market: Option<LocalMarket>,
        terminal: Word,
        encrypted: bool,
        retained: bool,
        export: Option<&Path>,
    ) -> Result<()> {
        let Self {
            dir,
            pool,
            opening,
            terms,
            nf,
        } = self;
        let index = u64::from(opening.index);
        let channel = terms.channel_note(quote(), amount, &opening.secret, opening.salt);
        let status = if retained {
            if tick == 0 || market.is_none() {
                return Err("retained collection requires a positive tick and ordered host".into());
            }
            "local_worker_retained"
        } else if tick == 0 {
            "local_timeout_refunded"
        } else {
            "local_worker_withdrawn"
        };
        // Validate only the ordered transition that spent our channel. Test
        // current spendability after any unrelated intervening appends.
        let check = |before: &Pool, after: &Pool| -> Result<()> {
            if retained {
                if before.chain() != pool.chain()
                    || before.leaf_commitment(index) != Some(channel.commitment())
                {
                    return Err("wrong retained funding".into());
                }
                after.retained_claim_since(before, nf, due < amount)?;
                return Ok(());
            }
            if after.chain() != pool.chain()
                || before.is_nullifier_spent(&nf)
                || !after.is_nullifier_spent(&nf)
                || after.vault_balance(&quote()).checked_add(due)
                    != Some(before.vault_balance(&quote()))
            {
                return Err("wrong withdrawal ledger".into());
            }
            Ok(())
        };
        let closed = if let Some(m) = market {
            // The host commits before publishing the per-order receipt.
            // A lost reply or absent local file must not strand the buyer.
            let pin = m
                .predecessor(terminal)?
                .ok_or("missing accepted close predecessor")?;
            let before = m.snapshot(pin)?;
            let head = m.pool().ok_or("empty market")?;
            if m.pin() == Some(terminal) {
                check(&before, head)?;
            } else {
                check(&before, &m.snapshot(terminal)?)?;
            }
            // Drop the directory lock before decrypting or writing stdout.
            head.clone()
        } else {
            let path = if tick == 0 {
                dir.join("refunded.bin")
            } else {
                dir.join("exit/withdrawn.bin")
            };
            let local = Pool::reopen_ledger(&read(&path, MAX_LEDGER_BYTES)?, terminal)?;
            check(&pool, &local)?;
            local
        };
        let buyer = DreggFiClientWallet::from_webauthn_prf(escrow::buyer_prf()?, None)
            .map_err(|e| format!("{e:?}"))?;
        let refund = match buyer
            .payword_status(&closed, &terms, &channel, index, &opening.secret)
            .map_err(|e| format!("{e:?}"))?
        {
            PayWordStatus::Refund {
                ticks,
                output,
                spent: false,
            } if ticks == u64::from(tick) => output.note.amount,
            PayWordStatus::Exhausted if due == amount => 0,
            _ => return Err("missing or conflicting refund".into()),
        };
        // Locate the funding change by its proven output position. Unrelated
        // later deliveries must neither replace nor obscure the buyer's change.
        let envelopes: Vec<_> = pool.published_memos().iter().map(Vec::as_slice).collect();
        let change = buyer.scan_chain_memos_fmd(&closed, &envelopes);
        let note = change
            .discovered_notes
            .iter()
            .find(|n| n.leaf_idx == index + 1)
            .ok_or("missing buyer change")?;
        if note.note.asset_id != quote()
            || note.leaf_idx != index + 1
            || closed.is_nullifier_spent(&note.nullifier)
        {
            return Err("wrong or spent buyer change".into());
        }
        let recovered = amount
            .checked_add(note.note.amount)
            .ok_or("recovered quote overflow")?;
        let remaining = refund
            .checked_add(note.note.amount)
            .ok_or("buyer balance overflow")?;
        let bill = Bill::reconcile(
            recovered,
            0,
            remaining,
            tick.into(),
            &[LeaseUsage { terms, paid: due }],
        )?;
        let accounting: serde_json::Value = serde_json::from_str(&bill.json_accounting()?)?;
        let unit = if encrypted {
            "24_projections"
        } else {
            "verified_token"
        };
        let charge = dreggference_sdk::calltree_delivery::settlement_reference(
            pool.pool_scope(),
            channel.commitment(),
            terminal,
            status,
            unit,
            &bill,
        )?;
        if let Some(path) = export {
            return super::notice::export(dir, path, charge, due, channel.commitment(), tick);
        }
        println!(
            "{}",
            serde_json::json!({"funding":"local_auction","settlement":status,"unit":unit,"charge":charge,"accounting":accounting})
        );
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5_payword::ShieldedPayWordPayer;

    #[test]
    fn timeout_receipt_survives_unrelated_insertions() -> Result<()> {
        use dreggference_wire::pool5::DrgPool5Note;
        let (pool, delivery) = escrow::auction()?;
        let scope = pool.pool_scope();
        let payer = ShieldedPayWordPayer::new(
            [23; 32],
            scope,
            3,
            4,
            500,
            escrow::worker_root()?,
            escrow::buyer_root()?,
        )
        .map_err(|e| format!("{e:?}"))?;
        let terms = *payer.terms();
        let bank = escrow::fund(pool, delivery, terms)?;
        let order = tempfile::tempdir()?;
        codec::provision(order.path(), bank.opening()?, terms)?;
        let restore = || codec::read_opening(order.path(), 3, 4, 500).map(|pair| pair.0);
        let opening = restore()?;
        let channel = terms.channel_note(quote(), 12, &opening.secret, opening.salt);
        let nf = pool5_nullifier(
            &terms.channel_key(&opening.secret),
            &channel.commitment(),
            opening.index.into(),
            &scope,
        );
        let source = tempfile::tempdir()?;
        let mut market = LocalMarket::open(source.path())?;
        let funding = market.commit(bank.into_funded_pool())?;
        let mut host = market.snapshot(funding)?;
        let original_root = opening.root;
        let opening_index = u64::from(opening.index);
        // This deposit belongs to a different participant and changes
        // both the append location and vault total before timeout.
        let insert = |pool: &mut Pool, id: u8| {
            pool.deposit_note(DrgPool5Note::standard(quote(), 7, [id; 32], [id; 24]))
                .map_err(|e| format!("{e:?}"))
        };
        let saved = timeout_claim(order.path(), &host, opening, terms, nf)?;
        let path = order.path().join("timeout-claim.bin");
        let before = std::fs::read(&path)?;
        insert(&mut host, 81)?;
        market.commit(host.clone())?;
        let live = timeout_claim(order.path(), &host, restore()?, terms, nf)?;
        assert_eq!(std::fs::read(&path)?, before);
        assert_eq!(live.stmt, saved.stmt);
        let mut fork = host.clone();
        fork.settle_payword(
            &live.stmt,
            &live.proof,
            super::super::tier(),
            500,
            [79; 32],
            [80; 32],
            live.envelopes,
        )
        .map_err(|e| format!("retained root unexpectedly rejected: {e:?}"))?;
        for id in 1..dreggference_wire::pool5::POOL5_RECENT_ROOTS_CAP {
            let mut salt = [0u8; 24];
            salt[..8].copy_from_slice(&(id as u64).to_le_bytes());
            host.deposit_note(DrgPool5Note::standard(quote(), 1, [91; 32], salt))
                .map_err(|e| format!("{e:?}"))?;
        }
        let prior = market.commit(host.clone())?;
        assert!(!host.is_known_root(&original_root));
        let claim = timeout_claim(order.path(), &host, restore()?, terms, nf)?;
        assert_eq!(claim.stmt.nf, saved.stmt.nf);
        assert_eq!(claim.stmt.payer_refund_cm, saved.stmt.payer_refund_cm);
        assert_eq!(claim.stmt.pool_root, host.current_root());
        assert_eq!(
            std::fs::read(order.path().join(format!(
                "timeout-{}.bin",
                bs58::encode(original_root).into_string()
            )))?,
            before
        );
        host.settle_payword(
            &claim.stmt,
            &claim.proof,
            super::super::tier(),
            500,
            [79; 32],
            [80; 32],
            claim.envelopes,
        )
        .map_err(|e| format!("{e:?}"))?;
        let terminal = market.commit(host.clone())?;
        insert(&mut host, 82)?;
        let current = market.commit(host)?;
        let (bytes, pin) = refund_receipt(&market, claim.stmt.nf, claim.stmt.payer_refund_cm)?;
        assert_eq!(pin, terminal);
        assert_eq!(market.predecessor(terminal)?, Some(prior));
        assert_eq!(market.pin(), Some(current));
        assert_eq!(
            Pool::reopen_ledger(&bytes, pin)?.vault_balance(&quote()),
            market.snapshot(prior)?.vault_balance(&quote())
        );
        assert!(refund_receipt(&market, claim.stmt.nf, [0; 32]).is_err());
        retain(order.path(), "renewed.pin", &prior)?;
        check_renewal(
            &market,
            order.path(),
            prior,
            opening_index,
            channel.commitment(),
            nf,
        )?;
        assert!(check_renewal(
            &market,
            order.path(),
            terminal,
            opening_index,
            channel.commitment(),
            nf
        )
        .is_err());
        assert!(check_renewal(&market, order.path(), prior, opening_index, [0; 32], nf).is_err());
        drop(market);
        assert!(!order.path().join("refunded.bin").exists());
        let balance = |pin| -> Result<()> {
            let host = LocalMarket::open(source.path())?;
            let pool = host.snapshot(funding)?;
            Order {
                dir: order.path(),
                pool,
                opening: restore()?,
                terms,
                nf,
            }
            .balance(0, 0, 12, Some(host), pin, false, false, None)
        };
        assert!(balance(prior).is_err());
        assert!(balance(current).is_err());
        balance(terminal)?;
        Ok(())
    }

    // A settlement-only control. The registered generation test is the
    // separate CLI run, with a real worker journal and no issued test frames.
    #[test]
    fn exact_capacity_suppresses_refund_and_wrong_order_fails() -> Result<()> {
        let (pool, delivery) = escrow::auction()?;
        let scope = pool.pool_scope();
        let mut payer = ShieldedPayWordPayer::new(
            [17; 32],
            scope,
            2,
            7,
            500,
            escrow::worker_root()?,
            escrow::buyer_root()?,
        )
        .map_err(|e| format!("{e:?}"))?;
        let terms = *payer.terms();
        let mut bank = escrow::fund(pool, delivery, terms)?;
        let dir = tempfile::tempdir()?;
        codec::provision(dir.path(), bank.opening()?, terms)?;
        assert!(codec::read_opening(dir.path(), 2, 6, 500).is_err());
        let (opening, actual) = codec::read_opening(dir.path(), 2, 7, 500)?;
        assert_eq!(actual, terms);
        let index = opening.index;
        let secret = opening.secret;
        let salt = opening.salt;
        let frame = payer.issue_tick(2).map_err(|e| format!("{e:?}"))?;
        let mut bytes = Vec::new();
        codec::write_claim(opening.prove(terms, 2, frame.preimage)?, &mut bytes)?;
        let claim = codec::parse(&bytes)?;
        assert_eq!(claim.envelopes.len(), 1);
        assert!(codec::parse(&bytes[..bytes.len() - 1]).is_err());
        let mut bad = bytes.clone();
        bad.push(0);
        assert!(codec::parse(&bad).is_err());
        // Exercise the independent wallet process when its example is built.
        if let Some(exe) = std::env::var_os("DREGG_EARNED_EXIT") {
            use std::process::{Command, Stdio};
            let (ledger, pin) = bank.funded_pool().export_ledger()?;
            retain(dir.path(), "ledger.bin", &ledger)?;
            retain(dir.path(), "claim.bin", &bytes)?;
            let mut child = Command::new(exe)
                .arg("--withdraw")
                .arg(dir.path())
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()?;
            let authority = [pin.as_slice(), &claim.stmt.nf, &14u64.to_le_bytes()].concat();
            child.stdin.take().unwrap().write_all(&authority)?;
            let output = child.wait_with_output()?;
            assert!(output.status.success());
            let terminal = Pool::reopen_ledger(
                &read(&dir.path().join("withdrawn.bin"), MAX_LEDGER_BYTES)?,
                output.stdout.try_into().map_err(|_| "wrong pin length")?,
            )?;
            assert_eq!(terminal.vault_balance(&quote()), 236);
        }
        assert_eq!(bank.apply_claim(terms, 2, claim)?, (14, 126));
        assert!(bank.apply_claim(terms, 2, codec::parse(&bytes)?).is_err());
        assert!(LiveLease::admit_local(
            bank.funded_pool(),
            scope,
            quote(),
            index.into(),
            terms,
            secret,
            salt,
            450
        )
        .is_err());
        Ok(())
    }
}
