// SPDX-License-Identifier: Apache-2.0 OR MIT
//! EIP-191 mandates and the single EIP-1559 call selected by the worker.
//! Reconstruct expected bytes from independent inputs before accepting an
//! archived wire. Only the final three RLP elements come from the archive.

use super::{keccak, Address, Word};
use crate::program::MAX_FEE;
use anyhow::{ensure, Result};
use k256::ecdsa::{RecoveryId, Signature, SigningKey, VerifyingKey};
use rlp::{Rlp, RlpStream};

const TIP: u64 = 10_000_000;

fn eth_address(pk: &VerifyingKey) -> Address {
    let bytes = pk.to_encoded_point(false);
    keccak(&bytes.as_bytes()[1..])[12..].try_into().unwrap()
}

pub fn address(key: &Word) -> Result<Address> {
    Ok(eth_address(SigningKey::from_slice(key)?.verifying_key()))
}

fn sign(key: &Word, digest: Word) -> Result<(Signature, RecoveryId)> {
    let pair = SigningKey::from_slice(key)?.sign_prehash_recoverable(&digest)?;
    ensure!(pair.1.to_byte() <= 1, "unsupported ECDSA recovery id");
    Ok(pair)
}

fn recover(digest: Word, sig: &Signature, id: RecoveryId) -> Result<Address> {
    ensure!(
        sig.normalize_s().is_none() && id.to_byte() <= 1,
        "noncanonical signature"
    );
    let pk = VerifyingKey::recover_from_prehash(&digest, sig, id)?;
    Ok(eth_address(&pk))
}

fn message_hash(message: &[u8]) -> Word {
    let prefix = format!("\x19Ethereum Signed Message:\n{}", message.len());
    keccak(&[prefix.as_bytes(), message].concat())
}

pub fn sign_message(key: &Word, message: &[u8]) -> Result<[u8; 65]> {
    let (sig, id) = sign(key, message_hash(message))?;
    let mut bytes = [0; 65];
    bytes[..64].copy_from_slice(&sig.to_bytes());
    bytes[64] = 27 + id.to_byte();
    Ok(bytes)
}

pub fn recover_message(message: &[u8], encoded: &[u8]) -> Result<Address> {
    ensure!(
        encoded.len() == 65 && matches!(encoded[64], 27 | 28),
        "expected EIP-191 signature"
    );
    let sig = Signature::from_slice(&encoded[..64])?;
    recover(
        message_hash(message),
        &sig,
        RecoveryId::try_from(encoded[64] - 27)?,
    )
}

fn integer(bytes: &[u8]) -> &[u8] {
    &bytes[bytes.iter().position(|b| *b != 0).unwrap_or(bytes.len())..]
}

struct Tx<'a> {
    chain: u64,
    to: &'a Address,
    value: u128,
    data: &'a [u8],
    gas: u64,
    nonce: u64,
}

impl Tx<'_> {
    fn wire(&self, signed: Option<(&Signature, RecoveryId)>) -> Vec<u8> {
        let mut rlp = RlpStream::new_list(if signed.is_some() { 12 } else { 9 });
        rlp.append(&self.chain)
            .append(&self.nonce)
            .append(&TIP)
            .append(&MAX_FEE)
            .append(&self.gas)
            .append(&self.to.as_slice())
            .append(&self.value)
            .append(&self.data)
            .begin_list(0);
        if let Some((sig, id)) = signed {
            let fields = sig.to_bytes();
            rlp.append(&id.to_byte())
                .append(&integer(&fields[..32]))
                .append(&integer(&fields[32..]));
        }
        let mut out = vec![2];
        out.extend_from_slice(&rlp.out());
        out
    }
}

pub fn sign_transaction(
    key: &Word,
    chain: u64,
    to: &Address,
    value: u128,
    data: &[u8],
    gas: u64,
    nonce: u64,
) -> Result<Vec<u8>> {
    let tx = Tx {
        chain,
        to,
        value,
        data,
        gas,
        nonce,
    };
    let (sig, id) = sign(key, keccak(&tx.wire(None)))?;
    Ok(tx.wire(Some((&sig, id))))
}

pub(super) fn check_wire(
    bank: &super::Bank,
    data: &[u8],
    gas: u64,
    nonce: u64,
    raw: &[u8],
) -> Result<()> {
    let expected = Tx {
        chain: bank.chain,
        to: &bank.contract,
        value: 0,
        data,
        gas,
        nonce,
    };
    ensure!(raw.first() == Some(&2), "wrong transaction type");
    let rlp = Rlp::new(&raw[1..]);
    ensure!(
        rlp.is_list() && rlp.item_count()? == 12,
        "wrong transaction size"
    );
    let id = RecoveryId::try_from(rlp.val_at::<u8>(9)?)?;
    let mut bytes = [0; 64];
    for i in 0..2 {
        let part = rlp.at(i + 10)?.data()?;
        ensure!((1..=32).contains(&part.len()), "invalid scalar length");
        let end = (i + 1) * 32;
        bytes[end - part.len()..end].copy_from_slice(part);
    }
    let sig = Signature::from_slice(&bytes)?;
    ensure!(
        expected.wire(Some((&sig, id))) == raw,
        "claim differs from selected operation"
    );
    ensure!(
        recover(keccak(&expected.wire(None)), &sig, id)? == bank.worker,
        "unexpected claim signer"
    );
    Ok(())
}
