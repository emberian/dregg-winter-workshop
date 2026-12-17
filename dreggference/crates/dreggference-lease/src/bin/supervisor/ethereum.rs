//! Browser offer and grant binding for the single-slot ETH supervisor.
//! Durable admission, settlement and the delivery decision live in eth.
use anyhow::{anyhow, bail, ensure, Context, Result};
use dreggference_lease::eth::{self, encode, Address, Bank, Lease, Word};
use serde::{Deserialize, Deserializer};
use serde_json::{json, Value};
use std::{
    path::{Path, PathBuf},
    sync::{Arc, Mutex},
};
use tokio::task::spawn_blocking;

#[cfg(test)]
#[path = "eth_cases.rs"]
mod cases;

pub struct Backend {
    bank: Arc<Bank>,
    root: PathBuf,
    network: &'static str,
    // A new process may collect but cannot resume a live worker session.
    admitted: Mutex<Option<(Word, Lease)>>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Grant {
    version: u8,
    network: String,
    escrow: String,
    channel: String,
    admission_secret: String,
    // Absence selects established funds. Explicit null is malformed.
    #[serde(default, deserialize_with = "funding_tx")]
    funding_tx: Option<String>,
}

fn funding_tx<'de, D: Deserializer<'de>>(d: D) -> Result<Option<String>, D::Error> {
    String::deserialize(d).map(Some)
}

fn field<const N: usize>(s: &str) -> Result<[u8; N]> {
    let mut out = [0; N];
    hex::decode_to_slice(s.strip_prefix("0x").context("expected hex")?, &mut out)
        .map_err(|_| anyhow!("invalid grant field"))?;
    ensure!(out != [0; N], "zero grant field");
    Ok(out)
}

fn parse(
    bytes: &[u8],
    network: &str,
    escrow: Address,
    early: bool,
) -> Result<(Word, Word, Option<Word>)> {
    ensure!(bytes.len() <= 16384, "oversized grant");
    // Serde errors can quote input bytes. Keep the bearer out of errors.
    let grant: Grant = serde_json::from_slice(bytes).map_err(|_| anyhow!("invalid grant"))?;
    ensure!(
        grant.version == 1 && grant.network == network && field::<20>(&grant.escrow)? == escrow,
        "grant is for a different offer"
    );
    ensure!(early || grant.funding_tx.is_none(), "early grant disabled");
    Ok((
        field(&grant.channel)?,
        field(&grant.admission_secret)?,
        grant.funding_tx.as_deref().map(field).transpose()?,
    ))
}

impl Backend {
    pub fn open(root: PathBuf) -> Result<Self> {
        let bank = Arc::new(Bank::open_service(&root)?);
        let network = match bank.chain {
            31337 => "ethereum-anvil",
            11155111 => "ethereum-sepolia",
            _ => bail!("unsupported chain"),
        };
        Ok(Self {
            bank,
            root,
            network,
            admitted: Mutex::new(None),
        })
    }

    pub fn tailnet_allowed(&self) -> bool {
        self.bank.chain == 11155111
    }

    pub fn status(&self) -> &'static str {
        // The common supervisor gates the offer on readiness, an exclusive
        // worker slot, unchanged files and resolution of pending claims.
        "ready"
    }

    pub fn fields(&self) -> Value {
        let bank = &self.bank;
        let mut fields = json!({
            "network": self.network,
            "chain_id": bank.chain,
            "pool": encode(&bank.contract),
            "worker": encode(&bank.worker),
            "p12": encode(&bank.p12),
            "worker_owner": hex::encode(bank.owner),
            "unit_price": bank.price.to_string(),
            "max_ticks": super::TICK_CAPS.last().expect("nonempty tick schedule"),
            "ticks_per_token": super::TICKS_PER_TOKEN,
            "asset": hex::encode([0; 32]),
            "endpoint": "wss://fi-demo.dregg.pro/eth/bonsai",
        });
        if bank.early_ticks != 0 {
            fields["early_ticks"] = json!(bank.early_ticks);
        }
        fields
    }

    pub async fn check(&self) -> Result<()> {
        let (bank, root) = (self.bank.clone(), self.root.clone());
        spawn_blocking(move || eth::service_capacity(&bank, &root)).await?
    }

    pub async fn stage(&self, grant: &[u8], staging: &Path) -> Result<(String, u8)> {
        let (channel, secret, tx) = parse(
            grant,
            self.network,
            self.bank.contract,
            self.bank.early_ticks == 4,
        )?;
        let (bank, root, staging) = (self.bank.clone(), self.root.clone(), staging.to_owned());
        let lease = spawn_blocking(move || {
            eth::stage_service(&bank, &root, &staging, &channel, &secret, tx.as_ref())
        })
        .await??;
        let ticks = u8::try_from(lease.ticks)?;
        *self
            .admitted
            .lock()
            .map_err(|_| anyhow!("admission interrupted"))? = Some((channel, lease));
        Ok((hex::encode(channel), ticks))
    }

    fn channel(&self, dir: &Path) -> Result<Word> {
        let mut channel = [0; 32];
        let name = dir
            .file_name()
            .and_then(|s| s.to_str())
            .context("missing channel")?;
        hex::decode_to_slice(name, &mut channel)?;
        ensure!(
            dir == self.root.join("leases").join(hex::encode(channel))
                && dir.symlink_metadata()?.is_dir(),
            "invalid lease directory"
        );
        Ok(channel)
    }

    pub async fn deliver(&self, dir: &Path, voucher: &[u8], tick: u8, answered: u32) -> Result<()> {
        let channel = self.channel(dir)?;
        ensure!(
            voucher.len() == 108 && voucher[72..76] == u32::from(tick).to_le_bytes(),
            "unexpected tick"
        );
        let (live, lease) = self
            .admitted
            .lock()
            .map_err(|_| anyhow!("admission interrupted"))?
            .clone()
            .context("no live lease")?;
        ensure!(channel == live, "different live lease");
        let (bank, dir, voucher) = (self.bank.clone(), dir.to_owned(), voucher.to_vec());
        spawn_blocking(move || {
            eth::deliver_service(&bank, &dir, &channel, &voucher, u64::from(answered), &lease)
        })
        .await??;
        Ok(())
    }

    pub async fn collect(&self, dir: &Path) -> Result<()> {
        let channel = self.channel(dir)?;
        // Collection closes the live worker session even if settlement
        // needs another pass. No late frame can earn a tick after that.
        {
            let mut admitted = self
                .admitted
                .lock()
                .map_err(|_| anyhow!("admission interrupted"))?;
            if matches!(&*admitted, Some((live, _)) if *live == channel) {
                *admitted = None;
            }
        }
        let (bank, root) = (self.bank.clone(), self.root.clone());
        spawn_blocking(move || eth::collect_service(&bank, &root, &channel)).await?
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn binds_browser_grant_to_operator_and_provisional_policy() -> Result<()> {
        let escrow = [1; 20];
        let network = "ethereum-sepolia";
        let check =
            |g: &Value, early| parse(&serde_json::to_vec(g).unwrap(), network, escrow, early);
        let mut g = json!({"version":1, "network":network, "escrow":encode(&escrow),
            "channel":encode(&[2;32]), "admissionSecret":encode(&[3;32])});
        assert_eq!(check(&g, false)?, ([2; 32], [3; 32], None));
        let dup = g.to_string().replacen('{', r#"{"version":1,"#, 1);
        assert!(parse(dup.as_bytes(), network, escrow, false).is_err());
        for (k, v) in [
            ("version", json!(true)),
            ("network", json!("ethereum-anvil")),
            ("escrow", json!(encode(&[4; 20]))),
            ("admissionSecret", json!(encode(&[0; 32]))),
            ("channel", json!(encode(&[0; 32]))),
            ("fundingTx", Value::Null),
            ("fundingTx", json!("0xab")),
            ("unrecognized", json!(1)),
        ] {
            let mut wrong = g.clone();
            wrong[k] = v;
            assert!(check(&wrong, true).is_err(), "{k}");
        }
        g["fundingTx"] = json!(encode(&[4; 32]));
        assert!(check(&g, false).is_err());
        assert_eq!(check(&g, true)?.2, Some([4; 32]));
        Ok(())
    }
}
