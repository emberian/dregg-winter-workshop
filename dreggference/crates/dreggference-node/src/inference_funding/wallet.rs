// SPDX-License-Identifier: AGPL-3.0-or-later
//! The private wallet handoff of one funded PayWord channel: the channel's
//! terms and note ([`Request`]), its Pool5 opening ([`Opening`]) and the
//! buyer's refund contact, together a [`Grant`]. The buyer's wallet writes it
//! when it deposits the channel ([`super::deposit`]); the worker checks it
//! against the pool on chain before it serves. Never place the channel
//! opening, payer seed or owner credentials in an offer.
use super::{FundingObserver, FundingPool};
use crate::{chain::payword::sbf_key_digest, chain::RpcChainClient, paid_service::LiveLease};
use dreggference_sdk::dreggfi_router::WalletPublicDescriptor;
use dreggference_wire::{
    pool5::POOL5_QUAD_DEPTH,
    pool5_payword::{Pool5PayWordChannelTerms as Terms, POOL5_PAYWORD_DEFAULT_MAX_STEPS},
    pool_spend::QuadStep,
};
use serde::{de::DeserializeOwned, Deserialize, Deserializer, Serialize};
use std::{
    fs::{File, OpenOptions},
    io::{self, IsTerminal, Read, Write},
    path::Path,
};
use zeroize::{Zeroize, Zeroizing};
type Result<T> = std::result::Result<T, String>;

pub type Word = Hex<32>;

/// Fixed-width bytes, serialized as lowercase hex.
#[derive(Clone, Copy)]
pub struct Hex<const N: usize>(pub [u8; N]);

impl<'de, const N: usize> Deserialize<'de> for Hex<N> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        let raw = <&str>::deserialize(d)?;
        if raw.len() != 2 * N || !raw.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(serde::de::Error::custom("invalid fixed-width hex"));
        }
        let mut out = [0; N];
        for (i, byte) in out.iter_mut().enumerate() {
            *byte =
                u8::from_str_radix(&raw[2 * i..2 * i + 2], 16).map_err(serde::de::Error::custom)?;
        }
        Ok(Self(out))
    }
}

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

impl<const N: usize> Serialize for Hex<N> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> std::result::Result<S::Ok, S::Error> {
        s.serialize_str(&hex(&self.0))
    }
}

/// A leaf of the pool and its depth-12 quad path.
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Opening {
    pub version: u8,
    pub commitment: Word,
    pub index: u64,
    pub siblings: [[Word; 3]; POOL5_QUAD_DEPTH],
}

impl Opening {
    pub fn path(&self) -> [QuadStep; POOL5_QUAD_DEPTH] {
        std::array::from_fn(|i| QuadStep {
            position: ((self.index >> (2 * i)) & 3) as u8,
            siblings: self.siblings[i].map(|w| w.0),
        })
    }
}

/// The deployment, terms and private note of one channel.
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub version: u8,
    pub scope: Word,
    pub asset: Word,
    pub program: Word,
    pub pool_id: Word,
    pub verifier: Word,
    pub payword_vk: Word,
    pub pay_root: Word,
    pub payee_owner_root: Word,
    pub payer_refund_owner_root: Word,
    pub channel_secret: Word,
    pub channel_salt: Hex<24>,
    pub commitment: Word,
    pub note_preimage: Hex<135>,
    pub amount: String,
    pub max_ticks: String,
    pub unit_price: String,
    pub expiry_slot: String,
}
impl Drop for Request {
    fn drop(&mut self) {
        self.channel_secret.0.zeroize();
        self.channel_salt.0.zeroize();
        self.note_preimage.0.zeroize();
    }
}
impl Request {
    pub fn new(
        pool: &FundingPool,
        terms: &Terms,
        amount: u64,
        secret: &[u8; 32],
        salt: &[u8; 24],
    ) -> Self {
        let note = terms.channel_note(pool.asset, amount, secret, *salt);
        Self {
            version: 1,
            scope: Hex(pool.scope),
            asset: Hex(pool.asset),
            program: Hex(pool.program.to_bytes()),
            pool_id: Hex(pool.pool_id),
            verifier: Hex(pool.verifier.to_bytes()),
            payword_vk: Hex(pool.payword_vk),
            pay_root: Hex(terms.pay_root),
            payee_owner_root: Hex(terms.payee_owner_root),
            payer_refund_owner_root: Hex(terms.payer_refund_owner_root),
            channel_secret: Hex(*secret),
            channel_salt: Hex(*salt),
            commitment: Hex(note.commitment()),
            note_preimage: Hex(note.preimage()),
            amount: amount.to_string(),
            max_ticks: terms.max_ticks.to_string(),
            unit_price: terms.unit_price.to_string(),
            expiry_slot: terms.expiry_slot.to_string(),
        }
    }

    /// The channel's terms, once its note opens to `expected`.
    pub fn terms(&self, expected: Word) -> Result<Terms> {
        let number = |s: &str| s.parse::<u64>().map_err(|_| "bad wallet amount");
        let t = Terms {
            pay_root: self.pay_root.0,
            max_ticks: number(&self.max_ticks)?,
            unit_price: number(&self.unit_price)?,
            expiry_slot: number(&self.expiry_slot)?,
            payee_owner_root: self.payee_owner_root.0,
            payer_refund_owner_root: self.payer_refund_owner_root.0,
        };
        let amount = number(&self.amount)?;
        if self.version != 1
            || t.max_ticks > POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64
            || amount == 0
            || t.max_ticks.checked_mul(t.unit_price) != Some(amount)
            || self.payword_vk.0 != sbf_key_digest()
        {
            return Err("wrong channel parameters or deployment key".into());
        }
        let note = t.channel_note(
            self.asset.0,
            amount,
            &self.channel_secret.0,
            self.channel_salt.0,
        );
        if note.preimage() != self.note_preimage.0
            || note.commitment() != expected.0
            || self.commitment.0 != expected.0
        {
            return Err("request differs from wallet reservation".into());
        }
        Ok(t)
    }
}

/// The buyer's refund delivery descriptor.
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RefundContact {
    pub pk_prf: Word,
    pub dir_id: Word,
    pub ek_1024: Hex<1568>,
}

impl RefundContact {
    pub fn of(buyer: &WalletPublicDescriptor) -> Self {
        Self {
            pk_prf: Hex(buyer.pk_prf),
            dir_id: Hex(buyer.dir_id),
            ek_1024: Hex(buyer.ek_1024),
        }
    }
}

/// Everything a worker needs to check and serve one funded channel.
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Grant {
    pub request: Request,
    pub opening: Opening,
    pub buyer: RefundContact,
}

impl Grant {
    /// The channel's terms and the buyer's refund descriptor, once the grant
    /// names `pool`, pays `worker` at `unit_price` for at most `max_ticks` and
    /// refunds a different owner.
    pub fn check_lease(
        &self,
        pool: &FundingPool,
        worker: [u8; 32],
        unit_price: u64,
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
            || terms.max_ticks == 0
            || terms.max_ticks > max_ticks
            || terms.unit_price != unit_price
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

    pub fn path(&self) -> [QuadStep; POOL5_QUAD_DEPTH] {
        self.opening.path()
    }

    /// Admit the channel on the cluster at a confirmed bank no earlier than
    /// `floor`: the opening against the pool's root, the vault's backing and
    /// the unspent nullifier. Returns the lease and the bank slot.
    pub fn admit(
        &self,
        pool: &FundingPool,
        rpc: &mut RpcChainClient,
        terms: Terms,
        floor: u64,
    ) -> Result<(LiveLease, u64)> {
        pool.admit(
            rpc,
            floor,
            self.opening.index,
            terms,
            self.request.channel_secret.0,
            self.request.channel_salt.0,
            &self.path(),
        )
    }

    /// The lease of this channel as its wallet recorded it at `slot`, to replay
    /// a retained purchase after the channel closed. It checks only that the
    /// grant opens its own commitment; it reads no cluster, so it admits
    /// nothing and must never serve a new step.
    pub fn recorded(&self, pool: &FundingPool, slot: u64) -> Result<LiveLease> {
        let terms = self.request.terms(self.opening.commitment)?;
        LiveLease::checked_opening(
            pool.scope,
            pool.asset,
            self.opening.index,
            terms,
            self.request.channel_secret.0,
            self.request.channel_salt.0,
            |leaf, _, _| {
                if leaf != self.opening.commitment.0 {
                    return Err("grant opens another channel".into());
                }
                Ok(slot)
            },
        )
    }

    /// The bank slot at which [`Self::admit`] observed the channel.
    pub fn observe(
        &self,
        pool: &FundingPool,
        rpc: &mut RpcChainClient,
        terms: Terms,
        floor: u64,
    ) -> Result<u64> {
        Ok(self.admit(pool, rpc, terms, floor)?.1)
    }

    /// The payer's private prefix for a local buyer process: the seed, the
    /// channel's public words and its numbers, then the observed slot. The
    /// service maximum and the amount authorized for this purchase can
    /// differ; the prefix always comes from the committed terms.
    pub fn buyer_prefix(
        &self,
        seed: &[u8; 32],
        pool: &FundingPool,
        terms: Terms,
        slot: u64,
        out: &mut impl Write,
    ) -> std::result::Result<(), Box<dyn std::error::Error>> {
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

    /// Publish the worker's credit for `tick` of this channel.
    pub fn credit(&self, dir: &Path, tick: u8) -> Result<()> {
        let mut credit = self.opening.commitment.0.to_vec();
        credit.push(tick);
        save(dir, "credit", &credit, true)
    }
}

/// Write `bytes` to `dir/name` durably: a synced temporary file renamed into
/// place, then the directory synced. Without `replace` an existing file is kept
/// and the write is an error.
pub fn save(dir: &Path, name: &str, bytes: &[u8], replace: bool) -> Result<()> {
    let io = |e: std::io::Error| format!("{}: {e}", dir.join(name).display());
    let mut file = tempfile::NamedTempFile::new_in(dir).map_err(io)?;
    file.write_all(bytes).map_err(io)?;
    file.as_file().sync_all().map_err(io)?;
    let target = dir.join(name);
    if replace {
        file.persist(target).map_err(|e| io(e.error))?;
    } else {
        file.persist_noclobber(target).map_err(|e| io(e.error))?;
    }
    File::open(dir).and_then(|d| d.sync_all()).map_err(io)?;
    Ok(())
}

/// At most 1 MiB from an owner-only regular file, or from a pipe for `-`.
pub fn private_bytes(path: &Path) -> Result<Zeroizing<Vec<u8>>> {
    let input: Box<dyn Read> = if path == Path::new("-") {
        if io::stdin().is_terminal() {
            return Err("pipe private JSON or use a file".into());
        }
        Box::new(io::stdin())
    } else {
        let mut options = OpenOptions::new();
        options.read(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
        }
        let file = options.open(path).map_err(|_| "cannot open private JSON")?;
        let meta = file.metadata().map_err(|_| "cannot inspect private JSON")?;
        if !meta.is_file() {
            return Err("expected regular file".into());
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            if meta.permissions().mode() & 0o077 != 0 {
                return Err("private JSON must be owner-only".into());
            }
        }
        Box::new(file)
    };
    let mut data = Zeroizing::new(Vec::new());
    const MAX: u64 = 1 << 20;
    input
        .take(MAX + 1)
        .read_to_end(&mut data)
        .map_err(|_| "cannot read private JSON")?;
    if data.len() as u64 > MAX {
        return Err("private JSON exceeds 1 MiB".into());
    }
    Ok(data)
}

pub fn private_json<T: DeserializeOwned>(path: &Path) -> Result<T> {
    let data = private_bytes(path)?;
    serde_json::from_slice(&data).map_err(|e| {
        format!(
            "invalid private JSON at line {} column {}",
            e.line(),
            e.column()
        )
    })
}
