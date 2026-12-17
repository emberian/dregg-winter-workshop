//! One aggregate primitive for the native receiver and independent Lean SSZ runner.
//! The wire endpoint checks a signature, not finality or quorum policy.
use super::{require, Check, Word};
#[cfg(not(target_arch = "wasm32"))]
use blst::{
    min_pk::{AggregatePublicKey, PublicKey, Signature},
    BLST_ERROR,
};
#[cfg(not(target_arch = "wasm32"))]
use std::io::Read;

#[cfg(not(target_arch = "wasm32"))]
pub(super) type Key = PublicKey;
#[cfg(target_arch = "wasm32")]
pub(super) type Key = [u8; 48];

#[cfg(target_arch = "wasm32")]
#[link(wasm_import_module = "desk")]
unsafe extern "C" {
    fn valid_eth(keys: *const u8, count: u32) -> u32;
    fn verify_eth(keys: *const u8, count: u32, message: *const u8, signature: *const u8) -> u32;
}

pub(super) fn decode(raw: &[Vec<u8>]) -> Check<Vec<Key>> {
    require(!raw.is_empty() && raw.len() <= 512, "public key count")?;
    require(raw.iter().all(|key| key.len() == 48), "public key width")?;
    #[cfg(not(target_arch = "wasm32"))]
    {
        raw.iter()
            .map(|bytes| {
                let key = PublicKey::from_bytes(bytes).map_err(|_| "public key")?;
                key.validate().map_err(|_| "public key subgroup")?;
                Ok(key)
            })
            .collect()
    }
    #[cfg(target_arch = "wasm32")]
    {
        let keys = raw
            .iter()
            .map(|key| key.as_slice().try_into().map_err(|_| "public key width"))
            .collect::<Check<Vec<Key>>>()?;
        // SAFETY: contiguous fixed-width keys live throughout this synchronous
        // import. The host must validate canonical, non-infinity subgroup points.
        require(
            unsafe { valid_eth(keys.as_ptr().cast(), keys.len() as u32) } == 1,
            "public key subgroup",
        )?;
        Ok(keys)
    }
}

#[cfg(not(target_arch = "wasm32"))]
const PREFIX: usize = 2 + 32 + 96;
#[cfg(not(target_arch = "wasm32"))]
const LIMIT: usize = PREFIX + 512 * 48;

pub(super) fn verify(keys: &[&Key], message: &Word, signature: &[u8]) -> Check<()> {
    require(!keys.is_empty() && keys.len() <= 512, "aggregate key count")?;
    require(signature.len() == 96, "aggregate signature width")?;
    #[cfg(not(target_arch = "wasm32"))]
    {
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
    #[cfg(target_arch = "wasm32")]
    {
        let contiguous: Vec<Key> = keys.iter().map(|key| **key).collect();
        // SAFETY: exact live spans: 48*count, 32 and 96 bytes. The trusted
        // synchronous host verifies ETH POP with subgroup checks and preserves
        // repeated selected key positions. No pointers may be retained.
        require(
            unsafe {
                verify_eth(
                    contiguous.as_ptr().cast(),
                    contiguous.len() as u32,
                    message.as_ptr(),
                    signature.as_ptr(),
                )
            } == 1,
            "aggregate",
        )
    }
}

#[cfg(not(target_arch = "wasm32"))]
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
    let raw = input[PREFIX..]
        .as_chunks::<48>()
        .0
        .iter()
        .map(|key| key.to_vec())
        .collect::<Vec<_>>();
    let keys = decode(&raw)?;
    verify(
        &keys.iter().collect::<Vec<_>>(),
        &message,
        &input[34..PREFIX],
    )
}

#[cfg(not(target_arch = "wasm32"))]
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

#[cfg(all(test, not(target_arch = "wasm32")))]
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
