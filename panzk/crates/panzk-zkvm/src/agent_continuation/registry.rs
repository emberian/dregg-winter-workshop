//! Restorable verifier identities for suspended tool calls. The two kernel
//! pins are rebuilt from the compiler bundle shipped with dsig-hypergraph.
//! A custom kernel needs its own durable registration source.

use super::{BinZkProfile, Digest50, ToolKernels, TwistPageVk, ZkPcsMode};
use crate::wire::{MAX_WIRE_BYTES, WireError, WireReader, WireWriter};
use dsig_hypergraph::kernel_receipt::{KernelDigest, ReceiptError, pinned};
use std::collections::BTreeMap;

const MAGIC: &[u8; 8] = b"AGREG001";
const MAX_KEYS: usize = 65_536;
const MAX_SEGMENTS: usize = 4096;

type PageKeys = BTreeMap<Digest50, TwistPageVk>;

/// Refuse a modified kernel even if the change is to derived metadata
/// outside its digest (e.g. the chain's hiding layout).
fn write_pin<K: PartialEq>(
    w: &mut WireWriter,
    entries: &BTreeMap<KernelDigest, K>,
    load: fn() -> Result<K, ReceiptError>,
    digest: fn(&K) -> KernelDigest,
) -> Result<(), String> {
    w.flag(!entries.is_empty());
    if !entries.is_empty() {
        let builtin = load().map_err(|e| e.to_string())?;
        let expected = digest(&builtin);
        for (key, kernel) in entries {
            if *key != expected || kernel != &builtin {
                return Err(format!("unsupported agent kernel {key:02x?}"));
            }
        }
        w.raw(&expected);
    }
    Ok(())
}

fn read_pin<K>(
    r: &mut WireReader<'_>,
    load: fn() -> Result<K, ReceiptError>,
    digest: fn(&K) -> KernelDigest,
) -> Result<BTreeMap<KernelDigest, K>, WireError> {
    let mut map = BTreeMap::new();
    if r.flag()? {
        let expected: KernelDigest = r.arr()?;
        let kernel = load().map_err(WireError::nested)?;
        if digest(&kernel) != expected {
            return Err(WireError::Nested(format!(
                "unknown agent kernel {expected:02x?}"
            )));
        }
        map.insert(expected, kernel);
    }
    Ok(map)
}

fn validate_page(key: &Digest50, vk: &TwistPageVk) -> Result<(), WireError> {
    let layout = vk.layout().map_err(WireError::nested)?;
    dsig_slab::twist::TwistCo::new(
        &layout,
        &vk.prefix,
        vk.params.clone(),
        dsig_twist::Init::Zero,
    )
    .map_err(WireError::nested)?;
    if vk.digest() != *key {
        return Err(WireError::Invalid("Twist page digest"));
    }
    Ok(())
}

fn write_page(w: &mut WireWriter, key: &Digest50, vk: &TwistPageVk) -> Result<(), WireError> {
    if vk.segments.len() > MAX_SEGMENTS
        || vk.prefix.len() > MAX_WIRE_BYTES
        || !(1..=30).contains(&vk.params.log_k)
        || !(1..=30).contains(&vk.params.log_t)
        || vk.params.digits != vec![1; vk.params.log_k]
    {
        return Err(WireError::Invalid("Twist page parameters"));
    }
    validate_page(key, vk)?;
    w.raw(key);
    w.u8(vk.profile.id());
    let ZkPcsMode::Uniform = vk.mode;
    w.u8(2);
    w.u8(vk.params.log_k as u8);
    w.u8(vk.params.log_t as u8);
    w.blob(vk.prefix.as_bytes());
    w.u32(vk.segments.len() as u32);
    for (name, vars) in &vk.segments {
        if name.len() > MAX_WIRE_BYTES.saturating_sub(w.bytes.len()) {
            return Err(WireError::Limit("Twist segment name"));
        }
        w.blob(name.as_bytes());
        w.u8(*vars as u8); // Layout admits only 6..=40.
    }
    Ok(())
}

fn text(r: &mut WireReader<'_>) -> Result<String, WireError> {
    String::from_utf8(r.blob(MAX_WIRE_BYTES)?.to_vec())
        .map_err(|_| WireError::Invalid("Twist layout name"))
}

fn read_page(r: &mut WireReader<'_>) -> Result<(Digest50, TwistPageVk), WireError> {
    let key = r.arr()?;
    let profile = BinZkProfile::from_id(r.u8()?).ok_or(WireError::Invalid("Twist profile"))?;
    if r.u8()? != 2 {
        return Err(WireError::Invalid("Twist PCS mode"));
    }
    let log_k = r.u8()? as usize;
    let log_t = r.u8()? as usize;
    let params = dsig_slab::twist::params(log_k, log_t).map_err(WireError::nested)?;
    let prefix = text(r)?;
    let n = r.count(5, MAX_SEGMENTS)?;
    let mut segments = Vec::with_capacity(n);
    for _ in 0..n {
        segments.push((text(r)?, r.u8()? as usize));
    }
    let vk = TwistPageVk {
        segments,
        prefix,
        params,
        profile,
        mode: ZkPcsMode::Uniform,
    };
    validate_page(&key, &vk)?;
    Ok((key, vk))
}

impl ToolKernels {
    /// Encode the registry independently of the mutable agent slots.
    pub(crate) fn registry_bytes(&self, vks: &PageKeys) -> Result<Vec<u8>, String> {
        let mut w = WireWriter::new();
        w.raw(MAGIC);
        write_pin(
            &mut w,
            &self.regions,
            pinned::catena_group_delta,
            super::RegionKernel::digest,
        )?;
        write_pin(
            &mut w,
            &self.chains,
            pinned::lora_memory,
            super::ChainKernel::digest,
        )?;
        if vks.len() > MAX_KEYS {
            return Err("too many Twist page keys".into());
        }
        w.u32(vks.len() as u32);
        for (key, vk) in vks {
            write_page(&mut w, key, vk).map_err(|e| e.to_string())?;
            if w.bytes.len() > MAX_WIRE_BYTES {
                return Err("agent registry too large".into());
            }
        }
        Ok(w.finish())
    }

    pub(crate) fn from_registry_bytes(bytes: &[u8]) -> Result<(Self, PageKeys), String> {
        Self::read_registry(bytes).map_err(|e| e.to_string())
    }

    fn read_registry(bytes: &[u8]) -> Result<(Self, PageKeys), WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(MAGIC.len())? != MAGIC {
            return Err(WireError::Invalid("agent registry version"));
        }
        let regions = read_pin(
            &mut r,
            pinned::catena_group_delta,
            super::RegionKernel::digest,
        )?;
        let chains = read_pin(&mut r, pinned::lora_memory, super::ChainKernel::digest)?;
        let mut vks = PageKeys::new();
        for _ in 0..r.count(62, MAX_KEYS)? {
            let (key, vk) = read_page(&mut r)?;
            if vks.last_key_value().is_some_and(|(prev, _)| *prev >= key) {
                return Err(WireError::Invalid("Twist registry order"));
            }
            vks.insert(key, vk);
        }
        r.end()?;
        Ok((Self { regions, chains }, vks))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verifier_registry_preserves_both_kernel_pins_and_page_layouts() {
        let mut tools = ToolKernels::new();
        let region = tools.register_region(pinned::catena_group_delta().unwrap());
        let chain = tools.register_chain(pinned::lora_memory().unwrap());
        let mut pages = PageKeys::new();
        for profile in [
            BinZkProfile::Everyday80,
            BinZkProfile::Standard128,
            BinZkProfile::Qrom148,
        ] {
            let mut vk = TwistPageVk::ram("a/b", 4, 5, profile, ZkPcsMode::Uniform).unwrap();
            vk.segments.insert(1, ("extra".to_owned(), 7));
            pages.insert(vk.digest(), vk);
        }
        let wire = tools.registry_bytes(&pages).unwrap();
        let (decoded, restored) = ToolKernels::from_registry_bytes(&wire).unwrap();
        assert_eq!(decoded.region(&region), tools.region(&region));
        assert_eq!(decoded.chain(&chain), tools.chain(&chain));
        assert_eq!(restored, pages);
        assert_eq!(wire, decoded.registry_bytes(&restored).unwrap());

        for i in [0, 8, 9, 41, 42, 74, 78, 128, 129, 130, 131, wire.len() - 1] {
            let mut changed = wire.clone();
            changed[i] ^= 1;
            assert!(ToolKernels::from_registry_bytes(&changed).is_err(), "{i}");
        }
        assert!(ToolKernels::from_registry_bytes(&wire[..wire.len() - 1]).is_err());
        let mut trailing = wire;
        trailing.push(0);
        assert!(ToolKernels::from_registry_bytes(&trailing).is_err());
    }

    #[test]
    fn verifier_registry_refuses_drift_and_noncanonical_page_sets() {
        let mut tools = ToolKernels::new();
        let mut kernel = pinned::catena_group_delta().unwrap();
        let original = kernel.digest();
        kernel.circuit.range_lookups += 1;
        assert_eq!(original, tools.register_region(kernel));
        assert!(tools.registry_bytes(&PageKeys::new()).is_err());

        let mut tools = ToolKernels::new();
        let mut chain = pinned::lora_memory().unwrap();
        let original = chain.digest();
        chain.step.layout.segments.reverse();
        assert_eq!(original, tools.register_chain(chain));
        assert!(tools.registry_bytes(&PageKeys::new()).is_err());

        let tools = ToolKernels::new();
        let mut vk =
            TwistPageVk::ram("a", 6, 4, BinZkProfile::Everyday80, ZkPcsMode::Uniform).unwrap();
        let key = vk.digest();
        let mut wire = tools
            .registry_bytes(&PageKeys::from([(key, vk.clone())]))
            .unwrap();
        let count = MAGIC.len() + 2;
        wire[count] = 2;
        wire.extend_from_within(count + 4..);
        assert!(ToolKernels::from_registry_bytes(&wire).is_err());

        vk.segments.remove(0);
        assert!(
            tools
                .registry_bytes(&PageKeys::from([(vk.digest(), vk)]))
                .is_err()
        );
    }
}
