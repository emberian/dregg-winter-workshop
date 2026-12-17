//! One aggregate primitive for the native receiver and independent Lean SSZ runner.
//! The wire endpoint checks a signature, not finality or quorum policy.
use super::{require, Check, Word};
use blst::{
    min_pk::{AggregatePublicKey, PublicKey, Signature},
    BLST_ERROR,
};
use std::io::Read;

const PREFIX: usize = 2 + 32 + 96;
const LIMIT: usize = PREFIX + 512 * 48;

pub(super) fn verify(keys: &[&PublicKey], message: &Word, signature: &[u8]) -> Check<()> {
    require(!keys.is_empty() && keys.len() <= 512, "aggregate key count")?;
    let signature = Signature::from_bytes(signature).map_err(|_| "aggregate")?;
    let aggregate = AggregatePublicKey::aggregate(keys, true)
        .map_err(|_| "aggregate")?
        .to_public_key();
    require(
        signature.verify(
            true,
            message,
            b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_",
            &[],
            &aggregate,
            true,
        ) == BLST_ERROR::BLST_SUCCESS,
        "aggregate",
    )
}

fn request(input: &[u8]) -> Check<()> {
    require(
        input.len() >= PREFIX && input.len() <= LIMIT,
        "BLS request size",
    )?;
    let count = usize::from(u16::from_le_bytes([input[0], input[1]]));
    require(
        count > 0 && count <= 512 && input.len() == PREFIX + count * 48,
        "BLS request shape",
    )?;
    let message: Word = input[2..34].try_into().map_err(|_| "BLS message")?;
    let keys = input[PREFIX..]
        .as_chunks::<48>()
        .0
        .iter()
        .map(|key| PublicKey::from_bytes(key).map_err(|_| "aggregate"))
        .collect::<Check<Vec<_>>>()?;
    verify(
        &keys.iter().collect::<Vec<_>>(),
        &message,
        &input[34..PREFIX],
    )
}

pub(super) fn stdin() -> Result<(), String> {
    let mut input = Vec::with_capacity(LIMIT + 1);
    std::io::stdin()
        .lock()
        .take((LIMIT + 1) as u64)
        .read_to_end(&mut input)
        .map_err(|e| e.to_string())?;
    request(&input)?;
    println!("bls-ok");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn strict_envelope() {
        assert!(request(&[]).is_err());
        assert!(request(&vec![0; LIMIT + 1]).is_err());
        let mut input = vec![0; PREFIX + 48];
        assert!(request(&input).is_err());
        input[..2].copy_from_slice(&513u16.to_le_bytes());
        assert!(request(&input).is_err());
        input[..2].copy_from_slice(&1u16.to_le_bytes());
        assert!(request(&input).is_err()); // invalid group encodings
        input.push(0);
        assert!(request(&input).is_err());
    }
}
