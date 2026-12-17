// SPDX-License-Identifier: AGPL-3.0-or-later
//! Host operations for Lease.worker and Lease.relay. A caller supplies
//! either a worker permit over the precise voucher, or an independently
//! authenticated transaction hash. A relay has no access to the key.
use super::*;
use crate::Permit;

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Settlement {
    pub hash: Word,
    pub tick: u64,
    pub wei: u128,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Claim {
    gas: u64,
    nonce: u64,
    hash: String,
    wire: Option<String>,
}

impl Claim {
    fn read(dir: &Path) -> Result<Self> {
        let row: Self = serde_json::from_slice(&read(&dir.join("claim.json"), 2048)?)?;
        ensure!(
            (21000..=program::MAX_GAS).contains(&row.gas),
            "bad gas reservation"
        );
        fixed::<32>(&row.hash)?;
        Ok(row)
    }

    fn raw(&self) -> Result<Vec<u8>> {
        let v = unhex(self.wire.as_deref().context("signed bytes required")?)?;
        ensure!(encode(&keccak(&v)) == self.hash, "mismatched claim digest");
        Ok(v)
    }

    fn verify(&self, bank: &Bank, data: &[u8]) -> Result<()> {
        transaction::check_wire(bank, data, self.gas, self.nonce, &self.raw()?)
    }

    fn publish(&self, dir: &Path) -> Result<()> {
        let path = dir.join("claim.json");
        ensure!(!path.try_exists()?, "selection already published");
        atomic_write(&path, &serde_json::to_vec(self)?)
    }
}

fn idle(bank: &Bank) -> Result<u64> {
    let count = |tag| -> Result<_> {
        qty(&bank.rpc(
            "eth_getTransactionCount",
            json!([encode(&bank.worker), tag]),
        )?)
    };
    let nonce = count("latest")?;
    ensure!(nonce == count("pending")?, "signer has pending transaction");
    Ok(nonce.try_into()?)
}

/// Serial use of the signer is protected by a lock on root/leases. Only
/// a safely expired, unexported selection may return an unused nonce.
/// Its entire fee reservation stays charged to the lifetime limit.
fn accounting(leases: &Path) -> Result<(u64, u64)> {
    let mut reserved = 0u64;
    let mut issued = Vec::new();
    for entry in fs::read_dir(leases)? {
        let entry = entry?;
        let name = entry.file_name();
        let Some(id) = name.to_str() else { continue };
        if id.len() != 64 || !id.bytes().all(|x| x.is_ascii_hexdigit()) {
            continue;
        }
        ensure!(entry.file_type()?.is_dir(), "expected lease directory");
        let dir = entry.path();
        let escaped = outstanding(&dir)?;
        if !dir.join("claim.json").try_exists()? {
            ensure!(!escaped, "submission without claim");
            continue;
        }
        let selected = Claim::read(&dir)?;
        reserved = reserved
            .checked_add(selected.gas * program::MAX_FEE)
            .context("lifetime fee overflow")?;
        ensure!(reserved <= program::BUDGET, "lifetime fee budget exceeded");
        let expiry = dir.join("expired.json");
        if expiry.try_exists()? {
            let record: Value = serde_json::from_slice(&read(&expiry, 1024)?)?;
            if !record["nonce_used"]
                .as_bool()
                .context("missing nonce outcome")?
            {
                ensure!(!escaped, "unresolved nonce still reserved");
                continue;
            }
        }
        issued.push(selected.nonce);
    }
    issued.sort_unstable();
    ensure!(
        issued.iter().copied().eq(0..issued.len() as u64),
        "missing or duplicated signer nonce"
    );
    Ok((reserved, issued.len() as u64))
}

fn outstanding(dir: &Path) -> Result<bool> {
    Ok(dir.join("handoff.json").try_exists()? || dir.join("submitted.json").try_exists()?)
}

pub(super) fn capacity(bank: &Bank, root: &Path) -> Result<u64> {
    let (reserved, issued) = accounting(&root.join("leases"))?;
    let balance = qty(&bank.rpc("eth_getBalance", json!([encode(&bank.worker), "latest"]))?)?;
    let (_, base) = bank.head()?;
    ensure!(
        program::capacity(base, reserved, balance),
        "insufficient fee headroom"
    );
    let current = idle(bank)?;
    ensure!(issued == current, "signer at unexpected nonce");
    Ok(current)
}

pub(super) fn calldata(channel: &Word, voucher: &[u8]) -> Vec<u8> {
    [
        &keccak(b"collect(bytes32,bytes)")[..4],
        channel,
        &word(64),
        &word(108),
        voucher,
        &[0u8; 20],
    ]
    .concat()
}

pub(super) fn signer_key(bank: &Bank, root: &Path) -> Result<Word> {
    let path = root.join("signer.key");
    ensure!(
        path.symlink_metadata()?.permissions().mode() & 0o077 == 0,
        "signer key must be private"
    );
    let key: Word = read(&path, 32)?
        .try_into()
        .map_err(|_| anyhow!("signer key length"))?;
    ensure!(address(&key)? == bank.worker, "unexpected signer");
    Ok(key)
}

fn signed(bank: &Bank, root: &Path, data: &[u8], gas: u64, nonce: u64) -> Result<Claim> {
    ensure!(
        (21000..=program::MAX_GAS).contains(&gas),
        "refused gas estimate"
    );
    let key = signer_key(bank, root)?;
    let raw = sign_transaction(&key, bank.chain, &bank.contract, 0, data, gas, nonce)?;
    let selected = Claim {
        gas,
        nonce,
        hash: encode(&keccak(&raw)),
        wire: Some(encode(&raw)),
    };
    selected.verify(bank, data)?;
    Ok(selected)
}

fn settlement(bank: &Bank, claim: &Claim, tick: u64) -> Result<Settlement> {
    Ok(Settlement {
        hash: fixed(&claim.hash)?,
        tick,
        wei: bank.price as u128 * tick as u128,
    })
}

pub(super) fn receipt(bank: &Bank, hash: &str) -> Result<Option<Value>> {
    let record = bank.rpc("eth_getTransactionReceipt", json!([hash]))?;
    if record.is_null() {
        return Ok(None);
    }
    ensure!(
        text(&record["transactionHash"])? == hash
            && fixed::<20>(text(&record["from"])?)? == bank.worker
            && fixed::<20>(text(&record["to"])?)? == bank.contract
            && qty(&record["status"])? <= 1,
        "receipt mismatch"
    );
    let header = bank.rpc(
        "eth_getBlockByNumber",
        json!([record["blockNumber"], false]),
    )?;
    let i = usize::try_from(qty(&record["transactionIndex"])?)?;
    ensure!(
        fixed::<32>(text(&record["blockHash"])?)? != [0; 32]
            && header["number"] == record["blockNumber"]
            && header["hash"] == record["blockHash"]
            && header["transactions"][i] == hash,
        "receipt outside canonical block"
    );
    Ok(Some(record))
}

#[derive(Clone, Copy)]
enum Role<'a> {
    Worker {
        root: &'a Path,
        permit: &'a Permit,
        cut: bool,
    },
    Relay(&'a Word),
    Service(&'a Path),
}

struct Attempt<'a> {
    role: Role<'a>,
    dir: &'a Path,
    bank: &'a Bank,
    channel: Word,
    lease: Option<Lease>,
    stamp: u64,
    voucher: Vec<u8>,
    data: Vec<u8>,
    tick: u64,
    nonce: u64,
    gas: u64,
    claim: Option<Claim>,
    observed: Option<Value>,
    output: Option<Settlement>,
    interrupted: Option<Word>,
}

impl<'a> Attempt<'a> {
    fn new(role: Role<'a>, dir: &'a Path, bank: &'a Bank, channel: Word) -> Self {
        Self {
            role,
            dir,
            bank,
            channel,
            lease: None,
            stamp: 0,
            voucher: vec![],
            data: vec![],
            tick: 0,
            nonce: 0,
            gas: 0,
            claim: None,
            observed: None,
            output: None,
            interrupted: None,
        }
    }

    fn root(&self) -> Result<&'a Path> {
        match self.role {
            Role::Worker { root, .. } | Role::Service(root) => Ok(root),
            Role::Relay(_) => bail!("relay lacks worker authority"),
        }
    }

    fn allowed(&self) -> Result<()> {
        match self.role {
            Role::Worker { permit, .. } => permit.check(&self.channel, self.tick, &self.voucher),
            Role::Service(_) => {
                ordinary(self.dir)?;
                let credit = read(&self.dir.join("credit"), 33)?;
                let last = u64::from(*credit.get(32).context("missing credit")?);
                ensure!(
                    credit.len() == 33
                        && credit[..32] == self.channel
                        && (self.tick == last || self.tick == last + 1)
                        && read(&self.dir.join("earned"), 108)? == self.voucher,
                    "credit and earned voucher disagree"
                );
                Ok(())
            }
            Role::Relay(pin) => {
                ensure!(
                    *pin == fixed::<32>(&self.claim()?.hash)?,
                    "wrong independent selection"
                );
                Ok(())
            }
        }
    }

    fn claim(&self) -> Result<&Claim> {
        self.claim.as_ref().context("missing selected transaction")
    }

    fn lease(&self) -> Result<&Lease> {
        self.lease.as_ref().context("missing lease observation")
    }

    fn still_live(&self) -> Result<bool> {
        let present = self.bank.lease(&self.channel)?;
        ensure!(self.lease()?.same_terms(&present), "opening displaced");
        if self.bank.chain == SEPOLIA {
            ensure!(
                self.bank.safe_lease(&self.channel)? == present,
                "opening not yet safe"
            );
        }
        let now = self.bank.head()?.0.max(now()?);
        Ok(!present.closed && now.saturating_add(program::SUBMIT_MARGIN) < present.expiry)
    }

    fn dispatch(&mut self, op: program::WorkerOp) -> Result<bool> {
        use program::WorkerOp::*;
        let bank = self.bank;
        let dir = self.dir;
        Ok(match op {
            Finished => {
                // Always authenticate payment again, even after a local
                // settled marker. A transferred marker has no authority.
                match self.role {
                    Role::Service(_) => service::finished(dir)?,
                    Role::Worker { .. } => dir.join("expired.json").try_exists()?,
                    Role::Relay(_) => false,
                }
            }
            Early => {
                let early = dir.join("early.json").try_exists()?;
                ensure!(
                    !early || matches!(self.role, Role::Service(_)),
                    "unexpected provisional lease"
                );
                early
            }
            ConfirmEarly => {
                self.lease = bank.confirm_early(dir, &self.channel)?;
                self.lease.is_some()
            }
            Orphaned | Unearned => {
                ensure!(
                    !dir.join("claim.json").try_exists()?,
                    "cannot abandon a selected claim"
                );
                let name = if op == Orphaned {
                    "orphaned.json"
                } else {
                    "unearned.json"
                };
                atomic_write(&dir.join(name), br#"{"paid":false}"#)?;
                true
            }
            Earned => dir.join("earned").try_exists()?,
            Claim => dir.join("claim.json").try_exists()?,
            Pin => {
                self.stamp = bank.pin()?.0;
                true
            }
            Latest => {
                self.lease = Some(bank.lease(&self.channel)?);
                true
            }
            VerifyVoucher => {
                self.voucher = read(&dir.join("earned"), 108)?;
                self.tick = tick_of(&self.voucher)?;
                self.lease()?
                    .verify(&self.voucher, self.tick, &bank.owner)?;
                self.data = calldata(&self.channel, &self.voucher);
                true
            }
            ExpiredUnpaid => self.lease()?.paid == 0 && self.stamp >= self.lease()?.expiry,
            PinsMatch => self.lease()?.same_terms(&bank.safe_lease(&self.channel)?),
            ReadClaim => {
                let row = super::collection::Claim::read(dir)?;
                if row.wire.is_some() {
                    row.verify(bank, &self.data)?;
                } else {
                    self.root()?;
                }
                self.claim = Some(row);
                self.allowed()?;
                // Repeating a selection-only request after losing its reply
                // must return the existing pin without ever sending.
                if matches!(self.role, Role::Worker { cut: true, .. }) {
                    ensure!(
                        self.claim()?.wire.is_some() && self.still_live()?,
                        "selection unavailable for handoff"
                    );
                    self.interrupted = Some(fixed(&self.claim()?.hash)?);
                    bail!("stop at existing selection");
                }
                true
            }
            CanSelect => {
                self.allowed()?;
                self.still_live()?
            }
            Capacity => {
                self.nonce = capacity(bank, self.root()?)?;
                true
            }
            Estimate => {
                let tx = json!({"from":encode(&bank.worker),"to":encode(&bank.contract),"data":encode(&self.data)});
                let estimate = u64::try_from(qty(&bank.rpc("eth_estimateGas", json!([tx]))?)?)?;
                self.gas = estimate.checked_mul(5).context("gas overflow")?.div_ceil(4);
                self.gas <= program::MAX_GAS
            }
            Margin | LatestMargin => self.still_live()?,
            Sign => {
                self.allowed()?;
                self.claim = Some(signed(
                    bank,
                    self.root()?,
                    &self.data,
                    self.gas,
                    self.nonce,
                )?);
                true
            }
            PersistClaim => {
                self.allowed()?;
                ensure!(self.still_live()?, "cannot publish expired selection");
                self.claim()?.publish(dir)?;
                if matches!(self.role, Role::Worker { cut: true, .. }) {
                    self.interrupted = Some(fixed(&self.claim()?.hash)?);
                    bail!("stop at durable selection");
                }
                true
            }
            Receipt => {
                self.observed = receipt(bank, &self.claim()?.hash)?;
                self.observed.is_some()
            }
            OpenForRetry => !self.lease()?.closed && self.stamp < self.lease()?.expiry,
            Known => {
                let tx = bank.rpc("eth_getTransactionByHash", json!([self.claim()?.hash]))?;
                if !tx.is_null() {
                    ensure!(
                        tx["hash"] == self.claim()?.hash,
                        "unexpected transaction lookup"
                    );
                }
                !tx.is_null()
            }
            IdleNonce => {
                self.nonce = idle(bank)?;
                true
            }
            NonceEqual => self.nonce == self.claim()?.nonce,
            NonceMatches => idle(bank)? == self.claim()?.nonce,
            HasWire => self.claim()?.wire.is_some(),
            RestoreWire => {
                let old = self.claim()?;
                let restored = signed(bank, self.root()?, &self.data, old.gas, old.nonce)?;
                ensure!(restored.hash == old.hash, "legacy hash differs");
                self.claim = Some(restored);
                true
            }
            ExactWire => {
                self.claim()?.verify(bank, &self.data)?;
                true
            }
            Broadcast => {
                self.allowed()?;
                ensure!(self.still_live()?, "stale selected transaction");
                let row = self.claim()?;
                // The node may accept an RPC after this process has already
                // timed out. Mark before dispatch, as for an exported wire.
                if !matches!(self.role, Role::Relay(_)) {
                    atomic_write(
                        &dir.join("submitted.json"),
                        &serde_json::to_vec(&json!({"hash":row.hash}))?,
                    )?;
                }
                request(
                    &bank.client,
                    &bank.url,
                    "eth_sendRawTransaction",
                    json!([row.wire]),
                )? == row.hash
            }
            Wait => {
                std::thread::sleep(if bank.chain == SEPOLIA {
                    Duration::from_secs(10)
                } else {
                    Duration::from_millis(200)
                });
                true
            }
            Succeeded => {
                let row = self.claim()?;
                // A worker-only hash journal also needs a byte-level
                // transaction match before recognizing a receipt.
                if row.wire.is_none() {
                    let raw = bank.rpc("eth_getRawTransactionByHash", json!([row.hash]))?;
                    let bytes = unhex(text(&raw)?)?;
                    ensure!(encode(&keccak(&bytes)) == row.hash, "wrong transaction");
                    transaction::check_wire(bank, &self.data, row.gas, row.nonce, &bytes)?;
                }
                qty(&self.observed.as_ref().context("missing receipt")?["status"])? == 1
            }
            PaidSafe => {
                let paid = bank.safe_lease(&self.channel)?;
                let tx = self.observed.as_ref().context("missing receipt")?;
                paid.closed
                    && paid.paid == self.tick
                    && paid.same_terms(self.lease()?)
                    && qty(&tx["blockNumber"])? <= bank.safe_head()?.0 as u128
            }
            Settled => {
                let payment = settlement(bank, self.claim()?, self.tick)?;
                let marked = dir.join("settled.json");
                let payload = json!({"hash":self.claim()?.hash,"tick":self.tick,"wei":payment.wei.to_string()});
                if !matches!(self.role, Role::Relay(_)) {
                    if marked.try_exists()? {
                        let old: Value = serde_json::from_slice(&read(&marked, 1024)?)?;
                        ensure!(old == payload, "inconsistent settlement marker");
                    } else {
                        atomic_write(&marked, &serde_json::to_vec(&payload)?)?;
                    }
                }
                self.output = Some(payment);
                true
            }
            SafeDeadline => bank.safe_head()?.1 >= self.lease()?.expiry,
            UnpaidSafe => {
                let lease = bank.safe_lease(&self.channel)?;
                lease.paid == 0 && lease.same_terms(self.lease()?)
            }
            RevertedSafe => {
                let tx = self.observed.as_ref().context("missing revert receipt")?;
                self.nonce
                    == self
                        .claim()?
                        .nonce
                        .checked_add(1)
                        .context("nonce overflow")?
                    && qty(&tx["status"])? == 0
                    && qty(&tx["blockNumber"])? <= bank.safe_head()?.0 as u128
            }
            ExpireUsed | ExpireUnused => {
                let used = op == ExpireUsed;
                ensure!(
                    used || (!outstanding(dir)?
                        && self.claim.as_ref().is_none_or(|x| x.wire.is_some())),
                    "possibly submitted or exported nonce still reserved"
                );
                atomic_write(
                    &dir.join("expired.json"),
                    &serde_json::to_vec(&json!({"nonce_used":used}))?,
                )?;
                true
            }
        })
    }
}

fn ordinary(dir: &Path) -> Result<()> {
    ensure!(
        !dir.join("conditional.json").try_exists()? && !dir.join("decision.json").try_exists()?,
        "conditional decision required"
    );
    Ok(())
}

pub(super) fn service_attempt(bank: &Bank, root: &Path, channel: &Word) -> Result<()> {
    let leases = root.join("leases");
    let _signer = lock(&leases)?;
    let dir = leases.join(hex::encode(channel));
    let _lease = lock(&dir)?;
    ordinary(&dir)?;
    let mut attempt = Attempt::new(Role::Service(root), &dir, bank, *channel);
    ensure!(
        program::worker(|op| attempt.dispatch(op))?,
        "service collection pending or refused"
    );
    Ok(())
}

/// Serialize the dedicated signer across all of its leases and hold the
/// lease against overlapping delivery and export.
fn worker_attempt(
    bank: &Bank,
    root: &Path,
    channel: &Word,
    permit: &Permit,
    cut: bool,
) -> Result<(Option<Settlement>, Option<Word>)> {
    ensure!(bank.chain == CHAIN, "conditional pilot is Anvil only");
    let leases = root.join("leases");
    let _signer = lock(&leases)?;
    let dir = leases.join(hex::encode(channel));
    let _lease = lock(&dir)?;
    let mut op = Attempt::new(Role::Worker { root, permit, cut }, &dir, bank, *channel);
    let result = program::worker(|step| op.dispatch(step));
    if let Some(hash) = op.interrupted {
        ensure!(cut && result.is_err(), "unexpected interrupted claim");
        return Ok((None, Some(hash)));
    }
    ensure!(result?, "worker pending or refused");
    Ok((op.output, None))
}

/// A successful attempt can also end unearned or expired, with no payment.
pub fn collect(
    bank: &Bank,
    root: &Path,
    channel: &Word,
    permit: &Permit,
) -> Result<Option<Settlement>> {
    Ok(worker_attempt(bank, root, channel, permit, false)?.0)
}

/// Stop between the durable publication and the first broadcast. Useful
/// for handing the exact selected bytes to a separate relay process.
pub fn select_only(bank: &Bank, root: &Path, channel: &Word, permit: &Permit) -> Result<Word> {
    worker_attempt(bank, root, channel, permit, true)?
        .1
        .context("no fresh selection")
}

/// Read-only recovery after payment, including after a payer refund.
/// No signing key, fee reservation, or live grant renewal is needed.
pub fn settled(bank: &Bank, root: &Path, channel: &Word, permit: &Permit) -> Result<Settlement> {
    ensure!(bank.chain == CHAIN, "conditional pilot is Anvil only");
    let dir = root.join("leases").join(hex::encode(channel));
    let _lease = lock(&dir)?;
    bank.pin()?;
    let lease = bank.lease(channel)?;
    let voucher = read(&dir.join("earned"), 108)?;
    let tick = tick_of(&voucher)?;
    permit.check(channel, tick, &voucher)?;
    lease.verify(&voucher, tick, &bank.owner)?;
    ensure!(
        lease.closed && lease.paid == tick,
        "lease not paid at this tick"
    );
    let row = Claim::read(&dir)?;
    row.verify(bank, &calldata(channel, &voucher))?;
    let paid = receipt(bank, &row.hash)?.context("missing payment receipt")?;
    ensure!(
        qty(&paid["status"])? == 1 && bank.lease(channel)? == lease,
        "unconfirmed receipt"
    );
    settlement(bank, &row, tick)
}

/// Publish the transfer marker first. Even a crash during export leaves
/// the dedicated nonce reserved. Hand the returned hash to a relay over
/// a separately authenticated channel.
pub fn export_claim(dir: &Path, dest: &Path) -> Result<Word> {
    let _guard = lock(dir)?;
    let id = dir
        .file_name()
        .and_then(|s| s.to_str())
        .context("missing lease id")?;
    let channel = fixed::<32>(&format!("0x{id}"))?;
    channel_dir(dir, &channel)?;
    channel_dir(dest, &channel)?;
    ensure!(
        !dest.try_exists()?
            && !dir.join("settled.json").try_exists()?
            && !dir.join("expired.json").try_exists()?,
        "terminal or existing export"
    );
    let row = Claim::read(dir)?;
    row.raw()?;
    let voucher = read(&dir.join("earned"), 108)?;
    tick_of(&voucher)?;
    atomic_write(
        &dir.join("handoff.json"),
        &serde_json::to_vec(&json!({"hash":row.hash}))?,
    )?;
    let parent = dest.parent().context("missing handoff directory")?;
    let stage = private_stage(parent)?;
    row.publish(stage.path())?;
    atomic_write(&stage.path().join("earned"), &voucher)?;
    fs::rename(stage.path(), dest)?;
    File::open(parent)?.sync_all()?;
    fixed(&row.hash)
}

/// Only the relay alphabet is available to this operation. It has no
/// authority to select a different transaction or change the beneficiary.
pub fn relay(bank: &Bank, dir: &Path, hash: &Word) -> Result<Settlement> {
    ensure!(bank.chain == CHAIN, "relay pilot is Anvil only");
    let _guard = lock(dir)?;
    let id = dir
        .file_name()
        .and_then(|s| s.to_str())
        .context("missing relay lease id")?;
    let channel = fixed::<32>(&format!("0x{id}"))?;
    channel_dir(dir, &channel)?;
    let mut op = Attempt::new(Role::Relay(hash), dir, bank, channel);
    ensure!(
        program::relay(|step| op.dispatch(step.into()))?,
        "relay pending or refused"
    );
    op.output.context("expected relay settlement")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unanswered_broadcast_cannot_return_the_reserved_nonce() -> Result<()> {
        let base = tempfile::tempdir()?;
        let dir = base.path().join(hex::encode([0xab; 32]));
        fs::create_dir(&dir)?;
        let claim = Claim {
            hash: encode(&[1; 32]),
            nonce: 0,
            gas: 21_000,
            wire: Some("0x02".into()),
        };
        claim.publish(&dir)?;
        let total = 21_000 * program::MAX_FEE;
        assert_eq!(accounting(base.path())?, (total, 1));
        atomic_write(&dir.join("expired.json"), br#"{"nonce_used":false}"#)?;
        assert_eq!(accounting(base.path())?, (total, 0));
        // Either signature disclosure invalidates an "unused" marker,
        // even if no transaction has been observed on chain.
        for name in ["submitted.json", "handoff.json"] {
            let pin = dir.join(name);
            atomic_write(&pin, b"{}")?;
            assert!(accounting(base.path()).is_err());
            fs::remove_file(pin)?;
        }
        atomic_write(&dir.join("expired.json"), br#"{"nonce_used":true}"#)?;
        assert_eq!(accounting(base.path())?, (total, 1));
        Ok(())
    }
}
