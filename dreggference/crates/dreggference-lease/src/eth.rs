// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Ethereum host for the Lean delivery, collection and relay programs.
//! The R1 pilot and fixtures use loopback Anvil. Only the separate service
//! entry point permits an operator-configured Sepolia provider. The RPC and
//! non-rollbackable operator directory are trusted. A missing RPC reply
//! always interrupts the activity.

use crate::program;
use anyhow::{anyhow, bail, ensure, Context, Result};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use sha3::{
    digest::{ExtendableOutput, Update},
    Keccak256, TurboShake256, TurboShake256Core,
};
use std::{
    fs::{self, File},
    io::{Read, Write},
    os::unix::fs::{DirBuilderExt, PermissionsExt},
    path::Path,
    time::{Duration, SystemTime, UNIX_EPOCH},
};

mod collection;
mod service;
mod statement;
#[cfg(test)]
mod tests;
mod transaction;
pub use collection::{collect, export_claim, relay, select_only, settled, Settlement};
pub use service::{collect_service, service_capacity, stage_service};
pub use statement::{statement, Statement};
pub use transaction::{address, recover_message, sign_message, sign_transaction};

pub type Word = [u8; 32];
pub type Address = [u8; 20];
const P12: &str = "85ebc83ab3f0120f07335bee6314ba852ffbfefc3971dfde7eea04f5d84fdbc3";
pub const MODEL_SHA: &str = "36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa";
const CHAIN: u64 = 31337;
const SEPOLIA: u64 = 11155111;
const MIN_REMAINING: u64 = 3600;

/// This directory can become a durable channel by rename. Preserve the
/// custody invariant even when the parent process started with umask 002.
pub(crate) fn private_stage(parent: &Path) -> Result<tempfile::TempDir> {
    Ok(tempfile::Builder::new()
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir_in(parent)?)
}

pub fn turbo(data: &[u8]) -> Word {
    let mut hash = TurboShake256::from_core(TurboShake256Core::new(0x1f));
    hash.update(data);
    let mut result = [0; 32];
    hash.finalize_xof_into(&mut result);
    result
}

pub fn keccak(data: &[u8]) -> Word {
    Keccak256::digest(data).into()
}

pub fn word(n: u128) -> Word {
    let mut out = [0; 32];
    out[16..].copy_from_slice(&n.to_be_bytes());
    out
}

pub fn pad(a: &Address) -> Word {
    let mut out = [0; 32];
    out[12..].copy_from_slice(a);
    out
}

pub fn encode(data: &[u8]) -> String {
    format!("0x{}", hex::encode(data))
}

fn unhex(raw: &str) -> Result<Vec<u8>> {
    Ok(hex::decode(
        raw.strip_prefix("0x").context("missing hex prefix")?,
    )?)
}

fn fixed<const N: usize>(raw: &str) -> Result<[u8; N]> {
    unhex(raw)?
        .try_into()
        .map_err(|_| anyhow!("wrong field length"))
}

fn text(value: &Value) -> Result<&str> {
    value.as_str().context("invalid RPC string")
}

pub fn qty(value: &Value) -> Result<u128> {
    let raw = text(value)?
        .strip_prefix("0x")
        .context("RPC quantity missing prefix")?;
    ensure!(
        raw == "0"
            || (!raw.starts_with('0')
                && !raw.is_empty()
                && raw.as_bytes().iter().all(u8::is_ascii_hexdigit)),
        "bad RPC quantity"
    );
    Ok(u128::from_str_radix(raw, 16)?)
}

fn number(raw: &[u8]) -> Result<u64> {
    ensure!(
        raw.len() == 32 && raw[..24] == [0; 24],
        "noncanonical uint64"
    );
    Ok(u64::from_be_bytes(raw[24..].try_into()?))
}

fn boolean(raw: &[u8]) -> Result<bool> {
    match number(raw)? {
        0 => Ok(false),
        1 => Ok(true),
        _ => bail!("noncanonical Boolean"),
    }
}

fn now() -> Result<u64> {
    Ok(SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs())
}

/// Write, sync, rename on the same mount, then sync the directory.
pub fn atomic_write(path: &Path, data: &[u8]) -> Result<()> {
    let dir = path.parent().context("missing directory")?;
    let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
    tmp.write_all(data)?;
    tmp.as_file().sync_all()?;
    tmp.persist(path).map_err(|e| e.error)?;
    File::open(dir)?.sync_all()?;
    Ok(())
}

fn read(path: &Path, max: usize) -> Result<Vec<u8>> {
    ensure!(path.symlink_metadata()?.is_file(), "expected regular file");
    let mut out = Vec::new();
    File::open(path)?
        .take((max + 1) as u64)
        .read_to_end(&mut out)?;
    ensure!(out.len() <= max, "oversized file");
    Ok(out)
}

fn lock(dir: &Path) -> Result<File> {
    let guard = File::open(dir)?;
    ensure!(guard.metadata()?.is_dir(), "expected directory");
    guard.lock()?;
    Ok(guard)
}

fn channel_dir(dir: &Path, channel: &Word) -> Result<()> {
    ensure!(
        dir.file_name().and_then(|x| x.to_str()) == Some(hex::encode(channel).as_str()),
        "lease path/channel mismatch"
    );
    Ok(())
}

fn loopback(url: &str) -> Result<()> {
    let tail = url
        .strip_prefix("http://127.0.0.1:")
        .context("loopback Anvil required")?;
    let port = tail.strip_suffix('/').unwrap_or(tail);
    ensure!(
        port.as_bytes().iter().all(u8::is_ascii_digit) && port.parse::<u16>()? > 0,
        "invalid Anvil port"
    );
    Ok(())
}

fn client() -> ureq::Agent {
    ureq::AgentBuilder::new()
        .try_proxy_from_env(false)
        .redirects(0)
        .timeout(Duration::from_secs(8))
        .build()
}

pub fn rpc(url: &str, method: &str, params: Value) -> Result<Value> {
    loopback(url)?;
    request(&client(), url, method, params)
}

fn request(agent: &ureq::Agent, url: &str, method: &str, params: Value) -> Result<Value> {
    bounded_request(agent, url, method, params, 512 << 10)
}

/// Read-only public activity feed. This endpoint is independent of the
/// settlement service's operator-selected provider, account and secrets.
pub fn read_sepolia(method: &str, params: Value) -> Result<Value> {
    static FEED: std::sync::LazyLock<ureq::Agent> = std::sync::LazyLock::new(client);
    ensure!(
        matches!(
            method,
            "eth_chainId"
                | "eth_getBlockByNumber"
                | "eth_getLogs"
                | "eth_getTransactionByHash"
                | "eth_getTransactionReceipt"
        ),
        "unsupported activity method"
    );
    bounded_request(
        &FEED,
        "https://ethereum-sepolia-rpc.publicnode.com",
        method,
        params,
        8 << 20,
    )
}

fn bounded_request(
    agent: &ureq::Agent,
    url: &str,
    method: &str,
    params: Value,
    limit: usize,
) -> Result<Value> {
    let body = json!({"jsonrpc":"2.0", "id":1,"method":method,"params":params});
    let reply = agent
        .post(url)
        .set("Content-Type", "application/json")
        .send_string(&body.to_string())
        .map_err(|_| anyhow!("RPC {method} unavailable"))?;
    ensure!(reply.status() == 200, "unexpected RPC status");
    let mut buf = Vec::new();
    reply
        .into_reader()
        .take((limit + 1) as u64)
        .read_to_end(&mut buf)?;
    ensure!(buf.len() <= limit, "RPC response too large");
    let mut result: Value = serde_json::from_slice(&buf)?;
    ensure!(
        result["id"] == 1 && result["jsonrpc"] == "2.0" && result.get("error").is_none(),
        "RPC {method} failed"
    );
    Ok(result
        .get_mut("result")
        .context("RPC omitted result")?
        .take())
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Deployment {
    chain_id: u64,
    rpc: String,
    worker: String,
    worker_owner: String,
    p12: String,
    escrow: String,
    code_hash: String,
    unit_price: String,
    #[serde(default)]
    early_ticks: u64,
}

#[derive(Clone)]
pub struct Bank {
    pub chain: u64,
    pub owner: Word,
    pub worker: Address,
    pub contract: Address,
    pub model: Word,
    pub price: u64,
    pub p12: Address,
    pub early_ticks: u64,
    code_hash: Word,
    url: String,
    client: ureq::Agent,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Lease {
    pub payer: Address,
    pub ticks: u64,
    pub expiry: u64,
    pub scope: Word,
    pub root: Word,
    pub paid: u64,
    pub closed: bool,
    pub refunded: bool,
}

impl Lease {
    pub fn verify(&self, voucher: &[u8], tick: u64, owner: &Word) -> Result<()> {
        ensure!(
            matches!(self.ticks, 4 | 8 | 12 | 16)
                && (1..=self.ticks).contains(&tick)
                && voucher.len() == 108,
            "wrong voucher length or tick"
        );
        let domain = turbo(
            &[
                &b"DRGPWDOM/1"[..],
                &self.ticks.to_le_bytes(),
                &1u64.to_le_bytes(),
                &self.expiry.to_le_bytes(),
                owner,
                &self.scope,
            ]
            .concat(),
        );
        let app = turbo(&[&b"DRGPAYW/v1"[..], &self.root, &domain].concat());
        ensure!(
            &voucher[..8] == b"DTIK0001"
                && voucher[8..40] == app
                && voucher[40..72] == self.scope
                && voucher[72..76] == (tick as u32).to_le_bytes(),
            "voucher terms mismatch"
        );
        let mut value: Word = voucher[76..].try_into()?;
        for _ in 0..tick {
            value = turbo(&[&b"DRGPW12\x01"[..], &domain, &value].concat());
        }
        ensure!(value == self.root, "voucher root mismatch");
        Ok(())
    }

    fn same_terms(&self, other: &Self) -> bool {
        (self.payer, self.ticks, self.expiry, self.scope, self.root)
            == (
                other.payer,
                other.ticks,
                other.expiry,
                other.scope,
                other.root,
            )
    }
}

impl Bank {
    pub fn open(root: &Path) -> Result<Self> {
        Self::load(root, false)
    }

    pub fn open_service(root: &Path) -> Result<Self> {
        Self::load(root, true)
    }

    fn load(root: &Path, service: bool) -> Result<Self> {
        let name = if service {
            "deployment.json"
        } else {
            "native-deployment.json"
        };
        let cfg: Deployment = serde_json::from_slice(&read(&root.join(name), 4096)?)
            .map_err(|_| anyhow!("invalid deployment configuration"))?;
        ensure!(service || cfg.chain_id == CHAIN, "local Anvil only");
        service::endpoint(cfg.chain_id, &cfg.rpc)?;
        ensure!(
            matches!(cfg.early_ticks, 0 | 4) && (service || cfg.early_ticks == 0),
            "unsupported provisional admission"
        );
        let bank = Self {
            chain: cfg.chain_id,
            url: cfg.rpc,
            owner: fixed(&format!("0x{}", cfg.worker_owner))?,
            worker: fixed(&cfg.worker)?,
            contract: fixed(&cfg.escrow)?,
            p12: fixed(&cfg.p12)?,
            code_hash: fixed(&cfg.code_hash)?,
            model: fixed(&format!("0x{}", MODEL_SHA))?,
            price: cfg.unit_price.parse()?,
            early_ticks: cfg.early_ticks,
            client: client(),
        };
        ensure!(
            bank.price > 0 && bank.worker != [0; 20] && bank.owner != [0; 32],
            "invalid lease pins"
        );
        bank.pin()?;
        Ok(bank)
    }

    pub fn rpc(&self, method: &str, params: Value) -> Result<Value> {
        if self.chain == CHAIN {
            loopback(&self.url)?;
        } else {
            ensure!(
                matches!(
                    method,
                    "eth_chainId"
                        | "eth_getCode"
                        | "eth_call"
                        | "eth_getBlockByNumber"
                        | "eth_getBalance"
                        | "eth_getTransactionCount"
                        | "eth_getTransactionByHash"
                        | "eth_getTransactionReceipt"
                        | "eth_getRawTransactionByHash"
                        | "eth_estimateGas"
                ),
                "unsupported read RPC"
            );
        }
        request(&self.client, &self.url, method, params)
    }

    fn safe(&self) -> &'static str {
        if self.chain == SEPOLIA {
            "safe"
        } else {
            "latest"
        }
    }

    fn call(&self, signature: &str, input: &[u8], at: &str) -> Result<Vec<u8>> {
        let data = [&keccak(signature.as_bytes())[..4], input].concat();
        let ret = self.rpc(
            "eth_call",
            json!([{"to":encode(&self.contract),"data":encode(&data)}, at]),
        )?;
        unhex(text(&ret)?)
    }

    fn code_at(&self, at: &str) -> Result<()> {
        for (addr, expected) in [
            (self.contract, self.code_hash),
            (self.p12, fixed(&format!("0x{P12}"))?),
        ] {
            let code = self.rpc("eth_getCode", json!([encode(&addr), at]))?;
            let raw = unhex(text(&code)?)?;
            ensure!(
                !raw.is_empty() && keccak(&raw) == expected,
                "runtime hash mismatch"
            );
        }
        Ok(())
    }

    pub fn pin(&self) -> Result<(u64, u64)> {
        ensure!(
            matches!(self.chain, CHAIN | SEPOLIA)
                && qty(&self.rpc("eth_chainId", json!([]))?)? == self.chain as u128
                && (self.chain == SEPOLIA
                    || text(&self.rpc("web3_clientVersion", json!([]))?)?
                        .to_lowercase()
                        .contains("anvil")),
            "wrong chain"
        );
        self.code_at(self.safe())?;
        for (name, val) in [
            ("worker()", pad(&self.worker)),
            ("workerOwner()", self.owner),
            ("p12()", pad(&self.p12)),
            ("modelSha256()", self.model),
            ("weiPerTick()", word(self.price as u128)),
        ] {
            ensure!(
                self.call(name, &[], self.safe())? == val,
                "contract getter mismatch: {name}"
            );
        }
        self.head()
    }

    fn head(&self) -> Result<(u64, u64)> {
        let latest = self.rpc("eth_getBlockByNumber", json!(["latest", false]))?;
        let stamp = u64::try_from(qty(&latest["timestamp"])?)?;
        if self.chain == SEPOLIA {
            let clock = now()?;
            ensure!(
                stamp.saturating_sub(clock) <= 60 && clock.saturating_sub(stamp) <= 180,
                "stale chain clock"
            );
        }
        Ok((stamp, qty(&latest["baseFeePerGas"])?.try_into()?))
    }

    pub fn lease(&self, channel: &Word) -> Result<Lease> {
        self.lease_at(channel, "latest")?.context("missing lease")
    }

    fn safe_lease(&self, channel: &Word) -> Result<Lease> {
        self.lease_at(channel, self.safe())?
            .context("missing safe lease")
    }

    fn lease_at(&self, channel: &Word, at: &str) -> Result<Option<Lease>> {
        let raw = self.call("leases(bytes32)", channel, at)?;
        if raw == [0; 256] {
            return Ok(None);
        }
        ensure!(
            raw.len() == 256 && raw[..12] == [0; 12],
            "noncanonical lease"
        );
        let lease = Lease {
            payer: raw[12..32].try_into()?,
            ticks: number(&raw[32..64])?,
            expiry: number(&raw[64..96])?,
            scope: raw[96..128].try_into()?,
            root: raw[128..160].try_into()?,
            paid: number(&raw[160..192])?,
            closed: boolean(&raw[192..224])?,
            refunded: boolean(&raw[224..256])?,
        };
        ensure!(
            lease.payer != [0; 20]
                && lease.payer != self.worker
                && lease.scope != [0; 32]
                && lease.root != [0; 32]
                && keccak(&[lease.scope, lease.root].concat()) == *channel
                && matches!(lease.ticks, 4 | 8 | 12 | 16)
                && lease.paid <= lease.ticks
                && (lease.closed || (!lease.refunded && lease.paid == 0)),
            "lease terms mismatch"
        );
        Ok(Some(lease))
    }

    pub fn authenticate(&self, channel: &Word, secret: &Word) -> Result<Lease> {
        let (stamp, _) = self.pin()?;
        let lease = self.lease(channel)?;
        self.check_scope(&lease, secret, stamp)?;
        self.established(channel, &lease)?;
        Ok(lease)
    }

    fn check_scope(&self, lease: &Lease, secret: &Word, stamp: u64) -> Result<()> {
        ensure!(
            *secret != [0; 32]
                && !lease.closed
                && lease.expiry.saturating_sub(now()?.max(stamp)) >= MIN_REMAINING,
            "missing secret or unavailable opening"
        );
        let mut tag = [0; 32];
        let label = b"DRGFI/ETH/DTIK/v1";
        tag[..label.len()].copy_from_slice(label);
        let scope = keccak(
            &[
                tag,
                word(self.chain as u128),
                pad(&self.contract),
                pad(&lease.payer),
                pad(&self.worker),
                self.owner,
                self.model,
                Sha256::digest(secret).into(),
                word(self.price as u128),
            ]
            .concat(),
        );
        ensure!(scope == lease.scope, "admission scope mismatch");
        Ok(())
    }
}

fn tick_of(voucher: &[u8]) -> Result<u64> {
    ensure!(voucher.len() == 108, "invalid voucher length");
    Ok(u32::from_le_bytes(voucher[72..76].try_into()?) as u64)
}

/// Consume admission once. Private staging prevents a half-created lease
/// from becoming visible if capacity or authentication fails.
pub fn admit(bank: &Bank, root: &Path, channel: &Word, secret: &Word) -> Result<Lease> {
    ensure!(bank.chain == CHAIN, "conditional pilot is Anvil only");
    let lease = bank.authenticate(channel, secret)?;
    let leases = root.join("leases");
    if !leases.try_exists()? {
        fs::DirBuilder::new().mode(0o700).create(&leases)?;
        File::open(root)?.sync_all()?;
    }
    let _guard = lock(&leases)?;
    collection::capacity(bank, root)?;
    let dest = leases.join(hex::encode(channel));
    ensure!(!dest.try_exists()?, "lease already admitted");
    let stage = private_stage(&leases)?;
    atomic_write(
        &stage.path().join("credit"),
        &[channel.as_slice(), &[0]].concat(),
    )?;
    fs::rename(stage.path(), dest)?;
    File::open(leases)?.sync_all()?;
    Ok(lease)
}

enum DeliveryEvidence<'a> {
    Live(u64),
    Service(u64, &'a Lease),
    Checked(&'a crate::Permit),
}

pub fn deliver_service(
    bank: &Bank,
    dir: &Path,
    channel: &Word,
    voucher: &[u8],
    answered: u64,
    admitted: &Lease,
) -> Result<u64> {
    delivery(
        bank,
        dir,
        channel,
        voucher,
        DeliveryEvidence::Service(answered, admitted),
    )
}

/// Live progress is maintained by the worker's transport.
pub fn deliver(
    bank: &Bank,
    dir: &Path,
    channel: &Word,
    voucher: &[u8],
    answered: u64,
) -> Result<u64> {
    delivery(
        bank,
        dir,
        channel,
        voucher,
        DeliveryEvidence::Live(answered),
    )
}

/// A cold answer requires a capability from the independently checked
/// request and durable result. The caller cannot supply a reply count.
pub fn deliver_verified(
    bank: &Bank,
    dir: &Path,
    channel: &Word,
    voucher: &[u8],
    checked: &crate::Permit,
) -> Result<u64> {
    delivery(
        bank,
        dir,
        channel,
        voucher,
        DeliveryEvidence::Checked(checked),
    )
}

fn delivery(
    bank: &Bank,
    dir: &Path,
    channel: &Word,
    voucher: &[u8],
    evidence: DeliveryEvidence<'_>,
) -> Result<u64> {
    use program::DeliveryOp::*;
    channel_dir(dir, channel)?;
    let _guard = lock(dir)?;
    // Admission and delivery share this directory lock. Once a conditional
    // tick is armed, a stream counter is no longer its authorization.
    if !matches!(evidence, DeliveryEvidence::Service(_, _)) {
        ensure!(bank.chain == CHAIN, "conditional pilot is Anvil only");
    }
    if !matches!(evidence, DeliveryEvidence::Checked(_)) {
        ensure!(
            !dir.join("conditional.json").try_exists()?
                && !dir.join("decision.json").try_exists()?,
            "conditional tick requires checked release"
        );
    }
    let tick = tick_of(voucher)?;
    let (stamp, _) = bank.pin()?;
    let lease = bank.lease(channel)?;
    if let DeliveryEvidence::Service(_, admitted) = evidence {
        ensure!(
            *admitted == lease && !lease.refunded,
            "lease changed after admission"
        );
    }
    let credit = dir.join("credit");
    let earned = dir.join("earned");
    let prior = read(&credit, 33)?;
    ensure!(
        prior.len() == 33 && prior[..32] == *channel,
        "wrong credit identity"
    );
    if let DeliveryEvidence::Checked(permit) = evidence {
        permit.check(channel, tick, voucher)?;
        if u64::from(prior[32]) == tick {
            lease.verify(voucher, tick, &bank.owner)?;
            ensure!(
                read(&earned, 108)? == voucher,
                "different voucher for credited tick"
            );
            return Ok(tick);
        }
    }
    ensure!(
        !dir.join("claim.json").try_exists()?,
        "claim already selected"
    );
    let accepted = program::deliver(|op| -> Result<bool> {
        match op {
            Answered => match evidence {
                DeliveryEvidence::Live(n) | DeliveryEvidence::Service(n, _) => {
                    return Ok(n == tick * 24)
                }
                DeliveryEvidence::Checked(permit) => permit.check(channel, tick, voucher)?,
            },
            Live => return Ok(!lease.closed && now()?.max(stamp) < lease.expiry),
            VerifyVoucher => lease.verify(voucher, tick, &bank.owner)?,
            Consecutive => return Ok(u64::from(prior[32]) + 1 == tick),
            PersistEarned => atomic_write(&earned, voucher)?,
            PersistCredit => atomic_write(&credit, &[channel.as_slice(), &[tick as u8]].concat())?,
            Acknowledge => {}
        }
        Ok(true)
    })?;
    ensure!(accepted, "delivery refused");
    Ok(tick)
}
