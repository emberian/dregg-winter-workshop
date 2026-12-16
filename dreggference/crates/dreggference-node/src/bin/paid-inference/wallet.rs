//! Private wallet handoff shared by both inference clients. Never place
//! the channel opening, payer seed or owner's credentials in an offer.
use dreggference_node::{chain::payword::sbf_key_digest, inference_funding::FundingPool};
use dreggference_wire::{
    pool5::POOL5_QUAD_DEPTH,
    pool5_payword::{Pool5PayWordChannelTerms as Terms, POOL5_PAYWORD_DEFAULT_MAX_STEPS},
};
use serde::{de::DeserializeOwned, Deserialize, Deserializer, Serialize};
use std::{
    fs::OpenOptions,
    io::{self, IsTerminal, Read},
    path::Path,
};
use zeroize::{Zeroize, Zeroizing};
type Result<T> = std::result::Result<T, String>;

pub(super) type Word = Hex<32>;

#[derive(Clone, Copy)]
pub(super) struct Hex<const N: usize>(pub(super) [u8; N]);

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

pub(super) fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

impl<const N: usize> Serialize for Hex<N> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> std::result::Result<S::Ok, S::Error> {
        s.serialize_str(&hex(&self.0))
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Opening {
    pub(super) version: u8,
    pub(super) commitment: Word,
    pub(super) index: u64,
    pub(super) siblings: [[Word; 3]; POOL5_QUAD_DEPTH],
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    pub(super) version: u8,
    pub(super) scope: Word,
    pub(super) asset: Word,
    pub(super) program: Word,
    pub(super) pool_id: Word,
    pub(super) verifier: Word,
    pub(super) payword_vk: Word,
    pub(super) pay_root: Word,
    pub(super) payee_owner_root: Word,
    pub(super) payer_refund_owner_root: Word,
    pub(super) channel_secret: Word,
    pub(super) channel_salt: Hex<24>,
    pub(super) commitment: Word,
    pub(super) note_preimage: Hex<135>,
    pub(super) amount: String,
    pub(super) max_ticks: String,
    pub(super) unit_price: String,
    pub(super) expiry_slot: String,
}
impl Drop for Request {
    fn drop(&mut self) {
        self.channel_secret.0.zeroize();
        self.channel_salt.0.zeroize();
        self.note_preimage.0.zeroize();
    }
}
impl Request {
    pub(super) fn new(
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

    pub(super) fn terms(&self, expected: Word) -> Result<Terms> {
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

pub(super) fn private_bytes(path: &Path) -> Result<Zeroizing<Vec<u8>>> {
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

pub(super) fn private_json<T: DeserializeOwned>(path: &Path) -> Result<T> {
    let data = private_bytes(path)?;
    serde_json::from_slice(&data).map_err(|e| {
        format!(
            "invalid private JSON at line {} column {}",
            e.line(),
            e.column()
        )
    })
}
