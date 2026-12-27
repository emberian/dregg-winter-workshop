// SPDX-License-Identifier: AGPL-3.0-or-later
//! Version 1. An order or exit uses the ledger's full one-time signature.
//! Only the final capsule can execute. Both encrypted parts must already
//! be in the consumed prefix, at most 2048 inbox positions back.

use super::*;
pub use panzk_zkvm::solana_squared::slot_encrypt::l1_epoch_envelope::forced_action as detached;

const WINDOW: u64 = 2048;
const MARKER: u32 = u32::MAX - 3;
const _: () = assert!(Signature::BYTES == 4440);

/// 01 || kind || fields || Signature::to_bytes [|| last]. Roots are four
/// little-endian u64s, the recipient is 32 raw bytes. No signer or second leg.
pub fn encode(action: &MempoolAction) -> Option<Vec<u8>> {
    let mut w = BinWriter::with_capacity(4610);
    w.u8(1);
    match action {
        MempoolAction::FissionOrder { owner_key, signer_pubkey_hex, sell, amount, least, fee, until, signature_hex }
            if signer_pubkey_hex.is_empty() => {
                let sig = hex::decode(signature_hex).ok()?;
                Signature::from_bytes(&sig)?;
                w.u8(1);
                w.root(owner_key);
                w.bool(*sell);
                for &n in [amount, least, fee, until] { w.u64(n); }
                w.raw(&sig);
            }
        MempoolAction::TransferOrExit {
            salt, from, from_new_commitment, to: None, to_new_commitment: None, to_new_vk: None,
            exit_recipient_hex: Some(to), lamports, asset, token_amount, fee, auth_hex, signer_pubkey_hex: None,
        } => {
            let auth = hex::decode(auth_hex).ok()?;
            w.u8(match Auth::signed_from(&auth)? {
                Auth::Signed(_) => 2,
                Auth::SignedUntil(..) => 3,
                _ => return None,
            });
            for r in [salt, from, from_new_commitment] { w.root(r); }
            w.fixed(&decode_hex_exact::<32>("recipient", to).ok()?);
            for &n in [lamports, asset, token_amount, fee] { w.u64(n); }
            w.raw(&auth);
        }
        _ => return None,
    }
    let bytes = w.finish();
    detached::is_action(&bytes).then_some(bytes)
}

fn decode(bytes: &[u8]) -> Option<MempoolAction> {
    if !detached::is_action(bytes) { return None; }
    let mut r = BinReader::new(&bytes[2..]);
    match bytes[1] {
        1 => Some(MempoolAction::FissionOrder {
            owner_key: r.root()?, signer_pubkey_hex: String::new(), sell: r.bool()?,
            amount: r.u64()?, least: r.u64()?, fee: r.u64()?, until: r.u64()?,
            signature_hex: { Signature::from_bytes(r.0)?; hex::encode(r.0) },
        }),
        2 | 3 => Some(MempoolAction::TransferOrExit {
            salt: r.root()?, from: r.root()?, from_new_commitment: r.root()?,
            to: None, to_new_commitment: None, to_new_vk: None,
            exit_recipient_hex: Some(hex::encode(r.fixed::<32>()?)),
            lamports: r.u64()?, asset: r.u64()?, token_amount: r.u64()?, fee: r.u64()?,
            auth_hex: { Auth::signed_from(r.0)?; hex::encode(r.0) }, signer_pubkey_hex: None,
        }),
        _ => None,
    }
}

/// Immutable across trial drafts. There is at most one part per index.
/// Age is measured in consumed entries, independent of batch boundaries.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Parts(Arc<BTreeMap<u64, (Hash, Arc<[u8]>)>>);

impl Parts {
    pub(super) fn prune(&mut self, next: u64) {
        let first = next.saturating_sub(WINDOW);
        if self.0.first_key_value().is_some_and(|(&i, _)| i < first) {
            *self = Self(Arc::new(Arc::make_mut(&mut self.0).split_off(&first)));
        }
    }

    pub(super) fn remember(&mut self, index: u64, payload: &[u8]) {
        Arc::make_mut(&mut self.0).insert(index, (detached::part_hash(payload), payload.into()));
    }

    pub(super) fn action(&self, vault: &Hash, index: u64, capsule: &[u8]) -> Option<MempoolAction> {
        let raw = detached::open(vault, capsule, |h| {
            self.0.range(index.saturating_sub(WINDOW)..index).rev()
                .find_map(|(_, (k, bytes))| (k == h).then_some(bytes.as_ref()))
        })?;
        decode(&raw)
    }

    pub(super) fn write(&self, w: &mut BinWriter) {
        if self.0.is_empty() { return; }
        w.u32(MARKER);
        w.u32(self.0.len() as u32);
        for (&index, (_, bytes)) in self.0.iter() {
            w.u64(index);
            w.bytes(bytes);
        }
    }

    pub(super) fn read(r: &mut BinReader<'_>, next: u64) -> Option<Self> {
        let mut parts = Self::default();
        if r.0.starts_with(&MARKER.to_le_bytes()) {
            r.u32()?;
            let n = r.u32()?;
            if n == 0 || u64::from(n) > WINDOW { return None; }
            for _ in 0..n {
                let i = r.u64()?;
                let bytes = r.slice(detached::PART_BYTES)?;
                if !(next.saturating_sub(WINDOW)..next).contains(&i) || !detached::is_part(bytes)
                    || parts.0.last_key_value().is_some_and(|(&prev, _)| prev >= i) { return None; }
                parts.remember(i, bytes);
            }
        }
        Some(parts)
    }
}
