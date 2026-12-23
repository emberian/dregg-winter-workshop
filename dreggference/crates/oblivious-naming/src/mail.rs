// SPDX-License-Identifier: AGPL-3.0-or-later
//! A payment link sealed to whoever a name pays. On a ledger where the payee signs too, a payer opens an account by a fresh seed, pays it, and
//! leaves the seed for the payee: here in an envelope that only the holder of the payment address opens. Nothing in an envelope says whose it is.
//!
//! The browser wallet (`dreggference/web/wallet-ext/wallet-wasm`) opens envelopes by this file.

use dsig_field::keccak::turboshake256;
use dsig_realcrypto::mlkem_diversified::{Address, Wallet, CT_BYTES};
use zeroize::Zeroizing;

/// The encapsulation, the seed under its key, and a tag.
pub const ENVELOPE_BYTES: usize = CT_BYTES + 32 + 32;

/// The keystream and the tag's key of one encapsulation.
fn keys(shared: &[u8; 32], ct: &[u8]) -> Zeroizing<[u8; 64]> {
    let mut out = Zeroizing::new([0; 64]);
    turboshake256(&Zeroizing::new([b"DRGNAME/MAIL/v1", &shared[..], ct].concat()), 0x1f, &mut out[..]);
    out
}

fn tag(key: &[u8], body: &[u8]) -> [u8; 32] {
    let mut out = [0; 32];
    turboshake256(&Zeroizing::new([b"DRGNAME/MAIL-TAG/v1", key, body].concat()), 0x1f, &mut out);
    out
}

/// Seal the seed of a link to `to`. `random` is for this envelope alone.
pub fn seal(to: &Address, seed: &[u8; 32], random: &[u8; 32]) -> Result<Vec<u8>, &'static str> {
    let (shared, ct) = dsig_realcrypto::mlkem_diversified::encapsulate(to, random).map_err(|_| "not a payment address")?;
    let (shared, mut out) = (Zeroizing::new(shared), ct.to_vec());
    let k = keys(&shared, &ct);
    let body: [u8; 32] = std::array::from_fn(|i| seed[i] ^ k[i]);
    out.extend(body);
    out.extend(tag(&k[32..], &body));
    Ok(out)
}

/// The seed in `envelope`, if it is sealed to an address of `wallet`.
pub fn open(wallet: &Wallet, envelope: &[u8]) -> Option<Zeroizing<[u8; 32]>> {
    let (ct, rest) = envelope.split_first_chunk::<CT_BYTES>()?;
    let (body, theirs) = rest.split_first_chunk::<32>()?;
    let shared = Zeroizing::new(wallet.decapsulate(ct)?.1);
    let k = keys(&shared, ct);
    let differs = tag(&k[32..], body).iter().zip(theirs).fold(0, |d, (a, b)| d | (a ^ b));
    (theirs.len() == 32 && differs == 0).then(|| Zeroizing::new(std::array::from_fn(|i| body[i] ^ k[i])))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_envelope_opens_for_its_payee_alone() {
        let [alice, bob] = [1, 2].map(|n| Wallet::from_seed(&[n; 32], &[n; 32]));
        let to = alice.address(&alice.index(&7u64.to_le_bytes()));
        let e = seal(&to, &[9; 32], &[5; 32]).unwrap();
        assert_eq!(e.len(), ENVELOPE_BYTES);
        assert_eq!(open(&alice, &e).as_deref(), Some(&[9; 32]));
        assert!(open(&bob, &e).is_none());
        for at in [0, CT_BYTES - 1, CT_BYTES, CT_BYTES + 32, ENVELOPE_BYTES - 1] {
            let mut x = e.clone();
            x[at] ^= 1;
            assert!(open(&alice, &x).is_none(), "byte {at}");
        }
        assert!(open(&alice, &e[..ENVELOPE_BYTES - 1]).is_none());
    }
}
