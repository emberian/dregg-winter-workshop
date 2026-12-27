//! The semantic zkVM (`sem_vm`), Lean-emitted `WPRG` word bundles, `.zolean` proof-carrying
//! certificates (`zklean_semvm.sembook`, `zkhol_semvm.sembook`), and the Bushel / layerless
//! settlement spine on `dsig-slab` (`ZKU1`).

#![deny(warnings)]

use dsig_field::rng::XofRng;

#[cfg(feature = "full")]
pub mod agent_continuation;
#[cfg(feature = "full")]
pub mod agile_verifier;
#[cfg(feature = "full")]
pub mod anchor_powercall;
pub mod bundle;
#[cfg(feature = "cap-fold")]
pub mod bushel_cap_fold;
#[cfg(feature = "full")]
pub mod bushel_host;
#[cfg(feature = "cap-fold")]
pub mod cap_fold;
#[cfg(feature = "full")]
pub mod captp_vat;
#[cfg(feature = "full")]
pub mod catena_umem;
#[cfg(feature = "full")]
pub mod cell;
#[cfg(feature = "full")]
pub mod chain_cell;
#[cfg(feature = "full")]
pub mod checked;
#[cfg(feature = "full")]
pub mod co_receipt;
#[cfg(feature = "full")]
pub mod commons_mind;
pub mod dag_pcd;
#[cfg(feature = "full")]
pub mod dark_batch;
#[cfg(feature = "full")]
pub mod defeasible_intent;
#[cfg(feature = "full")]
pub mod eqsat_cfg;
pub mod fixed_point_recursion;
mod fixed_point_wire;
#[cfg(feature = "full")]
pub mod floor_checker;
pub mod floor_hol;
#[cfg(test)]
mod fp_bank;
#[cfg(test)]
mod fp_ragged;
pub mod gigacircuit_ram;
pub mod infer_cycle;
#[cfg(feature = "full")]
pub mod lair;
#[cfg(feature = "full")]
pub mod layerless_bridge;
#[cfg(feature = "full")]
pub mod layerless_spine;
#[cfg(feature = "full")]
pub mod mldsa_book;
pub mod mmr;
pub mod pancake_weld;
#[cfg(feature = "full")]
pub mod pool5_cell_port;
#[cfg(feature = "full")]
pub mod pool5_joinsplit_poi;
#[cfg(feature = "full")]
pub mod prefix_umem;
#[cfg(feature = "full")]
pub mod prefix_umem_circuit;
pub mod proof_compiler;
#[cfg(feature = "full")]
pub mod named_goal;
#[cfg(feature = "full")]
pub mod ratchet_floor;
pub mod reflective_tactics;
pub mod residual_membrane;
pub mod rv64im_gpt;
#[cfg(feature = "full")]
pub mod sbpf_zk_exec;
pub mod sem_vm;
#[cfg(feature = "full")]
pub mod settlement_wire;
pub mod simd_jit;
#[cfg(feature = "full")]
pub mod soonvar;
/// One receipt per Solana slot and its receiver (prototype).
#[cfg(feature = "full")]
pub mod solana_slot;
#[cfg(feature = "full")]
pub mod solana_squared;
/// The sorted-gap nullifier tree, stateless delta-ring accumulator, and Varghese hierarchical
/// clock wheels live in `dsig-sheetpan`, whose block proofs weld them to the receipt chain;
/// every `panzk_zkvm::{sorted_gap_nft, stateless_gap, clock_wheel}` path resolves through here.
pub use dsig_sheetpan::clock_wheel;
pub use dsig_sheetpan::sorted_gap_nft;
pub use dsig_sheetpan::stateless_gap;
#[cfg(feature = "full")]
pub mod spine_forks;
#[cfg(feature = "full")]
pub mod spine_sheetpan;
#[cfg(feature = "full")]
pub mod spined;
#[cfg(feature = "full")]
pub mod standard_vc;
#[cfg(feature = "cap-fold")]
pub mod tab;
pub mod transparent_child;
#[cfg(feature = "full")]
pub mod transparent320;
#[cfg(feature = "cap-fold")]
pub mod uniform_blind_vc;
pub mod verifier_machine;
#[cfg(feature = "full")]
pub mod vk_refine;
#[cfg(feature = "full")]
pub mod vk_registry;
pub mod wire;
#[cfg(feature = "full")]
pub mod witnessed_call;
pub mod witnessed_response;
pub mod witnessed_text;
pub mod word_ivc;
pub mod zkhol;
pub mod zklean;
#[cfg(feature = "full")]
pub mod zkml_oracle;
#[cfg(feature = "full")]
pub mod zktls_oracle;
pub mod zolean;
pub mod zolean_export;
#[cfg(feature = "full")]
pub mod zolean_statement;

pub use dsig_field::drglink::{DOM_DRGLINK_A, DOM_DRGLINK_B, drglink_bus_commit48, ts12_words as ts12};

/// Salted 256-bit `DRGLINK/BUS/v1` 2-call `TurboShake12` commitment matching Lean
/// `PanZk.ZkLean.SemVmBook.busPortCommit256` bit-for-bit.
#[inline]
pub fn bus_port_commit_256(schema: u64, payload: [u64; 4], salt: [u64; 4]) -> [u64; 4] {
    let sh = ts12([
        DOM_DRGLINK_A,
        DOM_DRGLINK_B,
        schema,
        salt[0],
        salt[1],
        salt[2],
        salt[3],
        4,
    ]);
    ts12([
        sh[0],
        sh[1],
        sh[2],
        sh[3],
        payload[0],
        payload[1],
        payload[2],
        payload[3],
    ])
}

/// Injective domain-separated lift of an in-circuit 256-bit `DRGLINK/BUS/v1` `settled_root`
/// ([`bus_port_commit_256`]) into a canonical `48 B` [`dsig_binfield::BinDigest`] (`commit48`)
/// without exposing the private `bus_salt`.
#[inline]
pub fn bus_commit256_to_digest48(
    schema: u64,
    bus_commit256: [u64; 4],
) -> dsig_binfield::BinDigest {
    let hi = ts12([
        DOM_DRGLINK_B ^ 1,
        schema,
        bus_commit256[0],
        bus_commit256[1],
        bus_commit256[2],
        bus_commit256[3],
        0,
        0,
    ]);
    zolean::words_to_digest48([
        bus_commit256[0],
        bus_commit256[1],
        bus_commit256[2],
        bus_commit256[3],
        hi[0],
        hi[1],
    ])
}

#[inline]
fn ct_is_zero_32(buf: &[u8; 32]) -> bool {
    let mut acc = 0u8;
    for &b in buf {
        acc |= b;
    }
    acc == 0
}

/// Mix one fresh 32-byte OS CSPRNG block (`os_fill`) with `caller_entropy` and a strictly monotonic
/// per-process sequence number under `domain`. Fails closed if the CSPRNG is unavailable or returns
/// an all-zero block: `caller_entropy` is never a substitute for OS entropy, whatever its value.
fn derive_fresh_zk_seed_with(
    domain: &[u8],
    caller_entropy: [u8; 32],
    os_fill: impl FnOnce(&mut [u8; 32]) -> std::io::Result<()>,
) -> std::io::Result<[u8; 32]> {
    static SEED_SEQ: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(1);
    let mut os = [0u8; 32];
    os_fill(&mut os).map_err(|e| {
        std::io::Error::new(e.kind(), format!("OS CSPRNG unavailable (refusing to prove without fresh entropy): {e}"))
    })?;
    if ct_is_zero_32(&os) {
        return Err(std::io::Error::other("OS CSPRNG returned an all-zero 32-byte block"));
    }
    let seq = SEED_SEQ.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
    let mut seed = [0u8; 32];
    XofRng::bound(os, domain, &[&caller_entropy, &seq.to_le_bytes()], &[]).fill(&mut seed);
    Ok(seed)
}

/// Derive a fresh 32-byte hiding prover seed by mixing 32 bytes from the operating system's
/// CSPRNG with `caller_entropy` and a strictly monotonic per-call nonce under domain-separation
/// label `domain`.
///
/// Native targets read `/dev/urandom` (`XofRng::from_os`). `wasm32-unknown-unknown` draws through
/// `getrandom`, so the final module must provide a real backend: `getrandom`'s `js` feature (Web
/// Crypto via `wasm-bindgen`) or a `getrandom::register_custom_getrandom!` handler that calls the
/// host's `crypto.getRandomValues`. If no backend succeeds this returns `Err` and the caller must
/// refuse to prove; `caller_entropy` (zero or not) never replaces the OS draw.
pub fn fresh_zk_seed(domain: &[u8], caller_entropy: [u8; 32]) -> Result<[u8; 32], std::io::Error> {
    #[cfg(not(all(target_family = "wasm", target_os = "unknown")))]
    {
        derive_fresh_zk_seed_with(domain, caller_entropy, |os| {
            XofRng::from_os()?.fill(os);
            Ok(())
        })
    }
    #[cfg(all(target_family = "wasm", target_os = "unknown"))]
    {
        derive_fresh_zk_seed_with(domain, caller_entropy, |os| {
            getrandom::getrandom(os).map_err(|e| {
                std::io::Error::new(std::io::ErrorKind::Unsupported, format!("wasm getrandom failed: {e}"))
            })
        })
    }
}

#[cfg(test)]
mod fresh_seed_tests {
    use super::*;

    /// The `wasm32-unknown-unknown` path with no working `getrandom` backend: every call fails
    /// closed, including with nonzero, fresh-looking caller entropy (REVIEW_07 C3).
    #[test]
    fn unavailable_csprng_fails_closed_even_with_nonzero_caller_entropy() {
        let no_os = |_: &mut [u8; 32]| -> std::io::Result<()> {
            Err(std::io::Error::new(std::io::ErrorKind::Unsupported, "no wasm getrandom backend"))
        };
        for caller in [[0u8; 32], [0x42; 32], [0xFF; 32]] {
            let err = derive_fresh_zk_seed_with(b"dom", caller, no_os).unwrap_err();
            assert_eq!(err.kind(), std::io::ErrorKind::Unsupported);
        }
        let all_zero_os = |os: &mut [u8; 32]| -> std::io::Result<()> {
            *os = [0u8; 32];
            Ok(())
        };
        assert!(
            derive_fresh_zk_seed_with(b"dom", [0x42; 32], all_zero_os).is_err(),
            "an all-zero CSPRNG block must fail closed"
        );
    }

    #[test]
    fn consecutive_seeds_never_repeat() {
        // Real OS entropy, identical caller entropy: two consecutive seeds differ.
        let a = fresh_zk_seed(b"dom", [0x42; 32]).unwrap();
        let b = fresh_zk_seed(b"dom", [0x42; 32]).unwrap();
        assert_ne!(a, b);
        // Even a CSPRNG that repeats its block cannot make two calls share a seed (monotonic nonce).
        let stuck_os = |os: &mut [u8; 32]| -> std::io::Result<()> {
            *os = [0x5A; 32];
            Ok(())
        };
        let s1 = derive_fresh_zk_seed_with(b"dom", [0x42; 32], stuck_os).unwrap();
        let s2 = derive_fresh_zk_seed_with(b"dom", [0x42; 32], stuck_os).unwrap();
        assert_ne!(s1, s2);
    }
}
