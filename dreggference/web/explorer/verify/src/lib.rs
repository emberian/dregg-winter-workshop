//! One isolated, single-threaded Wasm instance per visitor check. No wallet imports.
use dsig_solana_wire::{
    keccak::{HostKeccak256, sbf_vk_digest},
    prover::{ProvedSlab, verify_solana_slab_host},
};
use std::cell::RefCell;

thread_local! {
    static INPUT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

// Layout: 80-byte receipt, frozen verification key payload, proof.
#[unsafe(no_mangle)]
pub extern "C" fn reserve(len: usize) -> *mut u8 {
    if !(81..=8_388_608).contains(&len) {
        return std::ptr::null_mut();
    }
    INPUT.with_borrow_mut(|bytes| {
        bytes.resize(len, 0);
        bytes.as_mut_ptr()
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn verify() -> i32 {
    INPUT.with_borrow(|b| {
        if b.len() < 81 || &b[..8] != b"PQVERF02" || b[72..76] != [1, 0, 1, 0] {
            return -1;
        }
        let len = u32::from_le_bytes(b[76..80].try_into().unwrap()) as usize;
        if len < 44 || len >= b.len() - 80 {
            return -2;
        }
        let (vk, proof) = b[80..].split_at(b.len() - 80 - len);
        // Match OP_FREEZE_VK. The transfer key is too large for a
        // single Solana hash syscall. Smaller keys still hash directly.
        let vk_digest = sbf_vk_digest(&HostKeccak256, vk);
        if vk_digest != b[8..40] {
            return -3;
        }
        let slab = ProvedSlab {
            proof_bytes: proof.to_vec(),
            vk_digest,
            statements_root: b[40..72].try_into().unwrap(),
            batch_count: 1,
            security_tier: 1,
        };
        match verify_solana_slab_host(vk, &slab) {
            Ok(()) => 0,
            Err(code) => code.max(1) as i32,
        }
    })
}

mod market;

/// funded_inference::claim::write_claim followed by the raw SLBC of the banked D12 PayWord key.
/// Do not synthesize a Solana receipt.
#[unsafe(no_mangle)]
pub extern "C" fn verify_market_claim(claim_bytes: usize) -> i32 {
    INPUT.with_borrow(|b| match b.split_at_checked(claim_bytes) {
        Some((claim, slbc)) => market::verify(claim, slbc).err().unwrap_or(0),
        None => -1,
    })
}

// The SDK's offer codec and verifier are independent of its ledger client.
#[allow(dead_code, unused_imports)]
#[path = "../../../../crates/dreggference-sdk/src/provider_market.rs"]
mod provider_market;
mod quotes;
