//! Native, registered-model inference. Private openings, proofs and
//! approval stay off the status channel. The caller supplies an authenticated
//! local pool snapshot and clock. No transport observation confers finality.
pub mod checkpoint;
pub mod compact;
#[cfg(unix)]
pub mod r1;
#[cfg(unix)]
pub mod r1_group;
#[cfg(unix)]
pub mod r1_link;
mod client;
mod collection;
mod job;
#[cfg(unix)]
pub mod market_rpc;
#[cfg(unix)]
pub mod peer;
pub mod purchase;
pub mod session;
#[cfg(unix)]
pub mod unix;
pub use job::SettlementPackage;
mod worker;
use crate::bonsai_engine::{
    meter::RegisteredWorkerCache, BonsaiGgufModel, BonsaiRunConfig, StapledReplayModel,
};
pub use client::{ClientFrontier, FundingSummary, PaidClient};
use dreggference_wire::{
    pool5_payword::{Pool5PayWordChannelTerms, POOL5_PAYWORD_DEFAULT_MAX_STEPS},
    receipt::sha256,
};
use std::{
    fs,
    io::{Cursor, Write},
    path::Path,
    time::{SystemTime, UNIX_EPOCH},
};
pub use worker::PaidWorker;
use zeroize::Zeroize;

pub const REGISTERED: [u8; 32] = [
    0x24, 0xb2, 0x24, 0xa6, 0xf5, 0x03, 0xd0, 0x8b, 0xa6, 0x73, 0xe5, 0x63, 0x66, 0x04, 0xed, 0xb6,
    0xc1, 0x14, 0x85, 0x88, 0xed, 0x0d, 0x00, 0x0e, 0x35, 0x6d, 0xd9, 0xde, 0xcf, 0xaa, 0x1a, 0x8e,
];
pub const SHA256: &str = "36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa";

pub fn config() -> BonsaiRunConfig {
    BonsaiRunConfig {
        chunk_w: 8,
        ..Default::default()
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Only checked model bytes can create a verifier for paid service.
pub struct PaidVerifier<'a>(StapledReplayModel<'a>);

impl PaidVerifier<'_> {
    /// Quote the registered execution plan without creating a payment channel.
    pub fn plan_digest(&self) -> [u8; 32] {
        crate::bonsai_engine::meter::model_plan(&self.0, &config())
    }
}

pub struct PaidModel {
    weights: RegisteredWorkerCache,
}

impl PaidModel {
    /// The GGUF bytes and their ordered projection commitment are a pair
    /// registered independently of the provider. No fallback or path reopen.
    pub fn load(path: &Path) -> Result<Self, String> {
        let fixed = fs::metadata(path).map_err(|e| e.to_string())?;
        if !fixed.is_file() || fixed.len() != 429_183_456 {
            return Err("Expected the pinned 429183456-byte model".into());
        }
        let bytes = fs::read(path).map_err(|e| e.to_string())?;
        if hex(&sha256(&[&bytes])) != SHA256 {
            return Err(format!(
                "Wrong Ternary-Bonsai-2-2B-PTQ1_0.gguf SHA-256, expected {SHA256}"
            ));
        }
        let weights =
            BonsaiGgufModel::load_reader(Cursor::new(bytes), true).map_err(|e| e.to_string())?;
        if weights.layers.len() != 24 || weights.config.hidden_size != 2048 {
            return Err("Wrong Bonsai 2B architecture".into());
        }
        Ok(Self::from_weights(weights))
    }

    fn from_weights(weights: BonsaiGgufModel) -> Self {
        Self {
            weights: RegisteredWorkerCache::new(weights, config(), REGISTERED),
        }
    }

    pub(crate) fn model(&self) -> &BonsaiGgufModel {
        self.weights.model()
    }

    pub fn into_weights(self) -> BonsaiGgufModel {
        self.weights.into_model()
    }

    pub fn verifier(&self) -> Result<PaidVerifier<'_>, String> {
        self.weights
            .verifier(97)
            .map(PaidVerifier)
            .map_err(|e| e.to_string())
    }
}

/// An opening checked against the active ledger, distinct from an offer.
/// Re-admit against a fresh authenticated snapshot after disconnect.
pub struct LiveLease {
    index: u64,
    observed_slot: u64,
    scope: [u8; 32],
    leaf: [u8; 32],
    asset: [u8; 32],
    secret: [u8; 32],
    salt: [u8; 24],
    terms: Pool5PayWordChannelTerms,
}
impl Drop for LiveLease {
    fn drop(&mut self) {
        self.secret.zeroize();
        self.salt.zeroize();
    }
}
impl LiveLease {
    /// Capacity activation needs the observed commitment and terms, never the opening.
    pub(crate) fn reservation_binding(
        &self,
    ) -> ([u8; 32], [u8; 32], [u8; 32], Pool5PayWordChannelTerms, u64) {
        (
            self.scope,
            self.asset,
            self.leaf,
            self.terms,
            self.observed_slot,
        )
    }

    /// Trusted adapter boundary. The callback must check inclusion at index
    /// and non-consumption at one authenticated snapshot in expected_scope.
    /// Neither the worker nor a discovery memo can authorize this callback.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn admit_confirmed(
        expected_scope: [u8; 32],
        asset: [u8; 32],
        index: u64,
        terms: Pool5PayWordChannelTerms,
        secret: [u8; 32],
        salt: [u8; 24],
        check: impl FnOnce([u8; 32], [u8; 32], u64) -> Result<u64, String>,
    ) -> Result<(Self, u64), String> {
        let lease =
            Self::checked_opening(expected_scope, asset, index, terms, secret, salt, check)?;
        let slot = lease.observed_slot;
        if slot >= terms.expiry_slot {
            return Err("lease expired at the confirmed bank".into());
        }
        Ok((lease, slot))
    }

    // Keep the raw opening private. Only live admission or the payer-only
    // timeout path may consume it. The callback returns the actual bank
    // slot of the account batch, never the caller's lower bound.
    pub(crate) fn checked_opening(
        expected_scope: [u8; 32],
        asset: [u8; 32],
        index: u64,
        terms: Pool5PayWordChannelTerms,
        secret: [u8; 32],
        salt: [u8; 24],
        check: impl FnOnce([u8; 32], [u8; 32], u64) -> Result<u64, String>,
    ) -> Result<Self, String> {
        let amount = terms
            .unit_price
            .checked_mul(terms.max_ticks)
            .ok_or("unrepresentable reservation")?;
        if amount == 0
            || terms.max_ticks > POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64
            || index >= 1 << 24
            || expected_scope == [0; 32]
            || terms.payee_owner_root == [0; 32]
            || terms.payer_refund_owner_root == [0; 32]
        {
            return Err("invalid reservation, scope or deadline".into());
        }
        let leaf = terms
            .channel_note(asset, amount, &secret, salt)
            .commitment();
        let nf = dreggference_wire::pool5::pool5_nullifier(
            &terms.channel_key(&secret),
            &leaf,
            index,
            &expected_scope,
        );
        let slot = check(leaf, nf, amount)?;
        Ok(Self {
            index,
            observed_slot: slot,
            scope: expected_scope,
            leaf,
            asset,
            secret,
            salt,
            terms,
        })
    }
}

/// Public health and progress only. Never serialize an offer, prompt, token,
/// wallet address, channel identifier or payment into this file.
#[derive(Clone, Copy)]
pub struct ServiceStatus {
    ready: bool,
    verified_ticks: u32,
    phase: &'static str,
    max_ticks: u64,
}
impl ServiceStatus {
    pub fn json(self) -> String {
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
            .as_secs();
        format!(
            r#"{{"model":"Ternary-Bonsai-2-2B","model_commitment":"{}","ready":{},"verified_ticks":{},"phase":"{}","max_ticks":{},"updated_unix_s":{now}}}"#,
            hex(&REGISTERED),
            self.ready,
            self.verified_ticks,
            self.phase,
            self.max_ticks
        )
    }

    /// Call from the native wallet on transition and on its 15-second
    /// heartbeat. Readers must treat old snapshots as offline.
    pub fn publish(self, path: &Path) -> std::io::Result<()> {
        if !path.is_absolute() {
            return Err(std::io::Error::other("absolute status path required"));
        }
        let parent = path
            .parent()
            .ok_or_else(|| std::io::Error::other("invalid status path"))?;
        let mut file = tempfile::NamedTempFile::new_in(parent)?;
        file.write_all(self.json().as_bytes())?;
        file.as_file().sync_all()?;
        file.persist(path)?;
        Ok(())
    }
}
