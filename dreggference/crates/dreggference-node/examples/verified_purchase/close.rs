//! Cold local collection. The worker never opens the buyer journal, model or
//! result. Supply the independently retained funded pin and acknowledged tick.
//! The host orders one directory. A copied ledger has no independent finality.
use super::{codec, escrow, LiveLease, PaidWorker, Result, QUOTE};
use dreggference_sdk::{
    dreggfi_router::{
        ledger::MAX_LEDGER_BYTES, ChainShieldedPool as Pool, DreggFiClientWallet, PayWordStatus,
    },
    service_bill::{Bill, LeaseUsage},
};
use dreggference_wire::{pool5::pool5_nullifier, pool5_payword::Pool5PayWordChannelTerms as Terms};
use std::{
    fs::File,
    io::{Read, Write},
    path::Path,
};

pub(super) fn retain(dir: &Path, name: &str, bytes: &[u8]) -> Result<()> {
    let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
    tmp.write_all(bytes)?;
    tmp.as_file().sync_all()?;
    tmp.persist_noclobber(dir.join(name))?;
    File::open(dir)?.sync_all()?;
    Ok(())
}

fn read(path: &Path, limit: usize) -> Result<Vec<u8>> {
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
    let [mode, dir, cap, rate, tick, trusted] = args else {
        return Err("expected (--collect | --balance) DIR CAPACITY PRICE EXPECTED_TICK FUNDED_PIN or --timeout DIR CAPACITY PRICE SLOT FUNDED_PIN".into());
    };
    let timeout = mode == "--timeout";
    let (tick, slot) = if timeout {
        (0u32, tick.parse::<u64>()?)
    } else {
        (tick.parse::<u32>()?, 450)
    };
    let dir = Path::new(dir);
    let pin: [u8; 32] = bs58::decode(trusted)
        .into_vec()?
        .try_into()
        .map_err(|_| "wrong ledger pin size")?;
    let _service_lock = lock(dir)?;
    let ledger = read(&dir.join("funded.bin"), MAX_LEDGER_BYTES)?;
    let pool = Pool::reopen_ledger(&ledger, pin)?;
    let (opening, terms) = codec::read_opening(dir, cap.parse()?, rate.parse()?, 500)?;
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
    let channel = terms.channel_note(QUOTE, amount, &opening.secret, opening.salt);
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
    let order = Order {
        dir,
        pool,
        opening,
        terms,
        nf,
    };
    match mode.as_str() {
        "--timeout" => order.timeout(slot),
        "--collect" => order.collect(&ledger, pin, tick, due),
        "--balance" => order.balance(tick, due, amount),
        _ => Err("unknown close mode".into()),
    }
}

struct Order<'a> {
    dir: &'a Path,
    pool: Pool,
    opening: escrow::Opening,
    terms: Terms,
    nf: [u8; 32],
}

impl Order<'_> {
    fn timeout(self, slot: u64) -> Result<()> {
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
        let path = dir.join("timeout-claim.bin");
        if !path.try_exists()? {
            let mut bytes = vec![];
            codec::write_claim(opening.prove(terms, 0, terms.pay_root)?, &mut bytes)?;
            retain(dir, "timeout-claim.bin", &bytes)?;
        }
        let claim = codec::parse(&read(&path, 16 << 20)?)?;
        if claim.stmt.nf != nf
            || claim.stmt.settle_mode
                != dreggference_wire::pool5_payword::PAYWORD_SETTLE_MODE_REFUND
        {
            return Err("wrong refund claim".into());
        }
        let mut host = pool;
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
        let (bytes, terminal) = host.export_ledger()?;
        if !dir.join("refunded.bin").try_exists()? {
            retain(dir, "refunded.bin", &bytes)?;
        }
        if read(&dir.join("refunded.bin"), MAX_LEDGER_BYTES)? != bytes {
            return Err("conflicting timeout ledger".into());
        }
        std::io::stdout().lock().write_all(&terminal)?;
        Ok(())
    }

    fn collect(self, ledger: &[u8], pin: [u8; 32], tick: u32, due: u64) -> Result<()> {
        let Self {
            dir,
            pool,
            opening,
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
        let lease = LiveLease::admit_local(
            &pool,
            opening.scope,
            QUOTE,
            index,
            terms,
            opening.secret,
            opening.salt,
            450,
        )?;
        let worker_journal = match std::env::var_os("DREGG_OPERATOR_DIR") {
            Some(operator_dir) => {
                let channel = terms.channel_note(
                    QUOTE,
                    terms.registered_amount().map_err(|e| format!("{e:?}"))?,
                    &opening.secret,
                    opening.salt,
                );
                std::path::PathBuf::from(operator_dir)
                    .join("jobs")
                    .join(bs58::encode(channel.commitment()).into_string())
                    .join("worker")
            }
            None => dir.join("worker"),
        };
        let worker = PaidWorker::recover(
            &lease,
            terms.payee_owner_root,
            terms.unit_price,
            &worker_journal,
        )?;
        let frame = worker.paid_frame().ok_or("worker holds no paid frame")?;
        if frame.tick != tick {
            return Err("worker journal differs from retained tick".into());
        }
        if !exit.try_exists()? {
            std::fs::create_dir(&exit)?;
            File::open(dir)?.sync_all()?;
        }
        let prior = exit.join("ledger.bin");
        if !prior.try_exists()? {
            retain(&exit, "ledger.bin", ledger)?;
        }
        if read(&prior, MAX_LEDGER_BYTES)? != ledger {
            return Err("conflicting funding checkpoint".into());
        }
        let path = exit.join("claim.bin");
        if !path.try_exists()? {
            let mut bytes = Vec::new();
            codec::write_claim(
                opening.prove(terms, tick.into(), frame.preimage)?,
                &mut bytes,
            )?;
            retain(&exit, "claim.bin", &bytes)?;
        }
        let claim = codec::parse(&read(&path, 16 << 20)?)?;
        if claim.stmt.nf != nf || claim.stmt.pool_root != pool.current_root() {
            return Err("saved claim belongs to another channel".into());
        }
        // The independent earned_exit host verifies the proof and opens the
        // worker amount before publishing any effects.
        std::io::stdout()
            .lock()
            .write_all(&[pin.as_slice(), &nf, &due.to_le_bytes()].concat())?;
        Ok(())
    }

    fn balance(self, tick: u32, due: u64, amount: u64) -> Result<()> {
        let Self {
            dir,
            pool,
            opening,
            terms,
            nf,
        } = self;
        let index = u64::from(opening.index);
        let channel = terms.channel_note(QUOTE, amount, &opening.secret, opening.salt);
        let exit = dir.join("exit");
        let mut terminal = [0; 32];
        let mut input = std::io::stdin().lock();
        input.read_exact(&mut terminal)?;
        if input.read(&mut [0])? != 0 {
            return Err("unexpected trailing terminal pin".into());
        }
        let (path, status) = if tick == 0 {
            (dir.join("refunded.bin"), "local_timeout_refunded")
        } else {
            (exit.join("withdrawn.bin"), "local_worker_withdrawn")
        };
        let closed = Pool::reopen_ledger(&read(&path, MAX_LEDGER_BYTES)?, terminal)?;
        if closed.chain() != pool.chain()
            || !closed.is_nullifier_spent(&nf)
            || closed.vault_balance(&QUOTE).checked_add(due) != Some(pool.vault_balance(&QUOTE))
        {
            return Err("wrong withdrawal ledger".into());
        }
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
        if note.note.asset_id != QUOTE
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
        println!(
            "{}",
            serde_json::json!({"funding":"local_auction","settlement":status,"accounting":accounting})
        );
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5_payword::ShieldedPayWordPayer;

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
            assert_eq!(terminal.vault_balance(&QUOTE), 236);
        }
        assert_eq!(bank.apply_claim(terms, 2, claim)?, (14, 126));
        assert!(bank.apply_claim(terms, 2, codec::parse(&bytes)?).is_err());
        assert!(LiveLease::admit_local(
            bank.funded_pool(),
            scope,
            QUOTE,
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
