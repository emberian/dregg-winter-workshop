//! `panzk-passkey` for the browser: register a credential commitment, derive unlinkable
//! channel-salted commitments, prove a live WebAuthn assertion in zero knowledge, verify the
//! proof, manage `WebAuthn prf`-sealed rollback-latched session snapshots (`DRGSNAP1`), and
//! pack/verify unlinkable channel-scoped `DRGDEL02` delegation bundles, all in WebAssembly.
//!
//! The ABI is plain linear memory so the page needs no glue generator and no JavaScript
//! cryptography. The host calls [`pz_alloc`], copies one packed request in, calls an entry point,
//! reads the answer through [`pz_result_ptr`] and [`pz_result_len`], and frees (zeroizing) the
//! request via [`pz_free`].
//!
//! A request is a run of fields, each a 4-byte little-endian length followed by that many bytes.
//! Every entry point (and its Rust twin [`register`], [`prove`], [`verify`],
//! [`pack_delegation_bundle`], [`verify_delegation_bundle`]) returns `0` on success (the answer is
//! its output bytes), `1` when [`verify_webauthn_proof`] rejects the proof or an authentication,
//! rollback-latch, or monotonic channel policy check fails, and a negative number on a malformed
//! request or a statement that does not fit (the answer is a UTF-8 message). The host supplies all
//! randomness (`rng_seed`, `seed`, nonces) from `crypto.getRandomValues`; the module draws none of
//! its own.
//!
//! * [`register_credential_commitment`]: `qx`, `qy`, `blind` give `cose_key (77) || commitment (32)`
//!   where `commitment = SHA-256(cose_key || blind)`.
//! * [`derive_channel_commitment`]: `qx (32)`, `qy (32)`, `salt (32)`, `pk_chan (32)`,
//!   `epoch (8, LE)`, `channel_id (32)`, `spend_cap (8, LE)`, `expiry_epoch (8, LE)` give
//!   `commitment_blind (32) || key_commitment (32)` for an unlinkable per-channel `DRGDEL02` tap.
//! * [`prove_webauthn_assertion`]: `tier (1: 0 Everyday80, 1 Standard128)`, `rp_id`, `origin`,
//!   `challenge`, `pubkey_xy (64)`, `auth_data (37)`, `client_data_json (up to 512)`, `der_sig`,
//!   `rng_seed (32)`, `blind (32)`, `policy (1: bit 0 requires user verification)`,
//!   `stored_sign_count (4, LE)` give the proof bytes.
//! * [`verify_webauthn_proof`]: `tier`, `rp_id`, `origin`, `challenge`, `key_commitment (32)`,
//!   `policy`, `stored_sign_count`, `cdj_len (4, LE)`, `proof`.
//!
//! # Session keys from one passkey tap
//!
//! The same module holds the strict monotonic `DRGTAB01` (`dregg-tab`) PayWord tick emitter, the
//! rollback-latched `DRGSNAP1` snapshot vault and the `DRGDEL02` bundle packer of [`chan`], reached
//! through [`chan_new`], [`chan_challenge`], [`delegation_challenge_for`], [`session_open`],
//! [`session_restore`], [`session_restore_anchored`], [`tab_init`], [`tab_emit_tick`],
//! [`tab_emit_loop`], [`tab_verify_voucher`], [`kv_prefix_tag`], [`snapshot_seal`],
//! [`snapshot_open`], [`snapshot_latch_anchor`], [`vault_seal`], [`vault_open`], [`chan_clear`],
//! [`delegation_bundle_pack`] and [`delegation_bundle_verify`]. Every PayWord tick entrypoint
//! enforces the strict monotonic `(tab_id, tick)` policy; no stateless bypass exists.
#![deny(warnings)]

pub mod chan;
pub mod pool5;

// Compile the SDK's exact wire codec without its host RPC dependencies.
#[cfg(feature = "evm-proof")]
#[path = "../../../../dreggference/crates/dreggference-sdk/src/uniform_memo.rs"]
pub mod uniform_memo;

// Host supplies randomness (`rng_seed`, `seed`, nonces) from `crypto.getRandomValues`; fail
// closed with `UNSUPPORTED` whenever no host-seeded proof call is active on freestanding WASM.
#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
mod wasm_entropy {
    use core::cell::RefCell;
    use dsig_realcrypto::sha256::sha256;
    use zeroize::Zeroize;

    thread_local! {
        static ACTIVE_SEED: RefCell<Option<([u8; 32], u64)>> = const { RefCell::new(None) };
    }

    struct ResetGuard;
    impl Drop for ResetGuard {
        fn drop(&mut self) {
            ACTIVE_SEED.with(|cell| {
                if let Some((mut s, _)) = cell.borrow_mut().take() {
                    s.zeroize();
                }
            });
        }
    }

    pub fn with_seed<T>(host_seed: &[u8; 32], counter: u64, f: impl FnOnce() -> T) -> T {
        let mut msg = [0u8; 24 + 32 + 8];
        msg[..24].copy_from_slice(b"DRGZK/WASM-GETRANDOM/v1|");
        msg[24..56].copy_from_slice(host_seed);
        msg[56..64].copy_from_slice(&counter.to_le_bytes());
        let derived = sha256(&msg);
        msg.zeroize();
        ACTIVE_SEED.with(|cell| {
            *cell.borrow_mut() = Some((derived, 0));
        });
        let _guard = ResetGuard;
        f()
    }

    pub fn fill(dest: &mut [u8]) -> Result<(), getrandom::Error> {
        ACTIVE_SEED.with(|cell| {
            let mut borrow = cell.borrow_mut();
            let Some((seed, block)) = borrow.as_mut() else {
                return Err(getrandom::Error::UNSUPPORTED);
            };
            for chunk in dest.chunks_mut(32) {
                let mut msg = [0u8; 20 + 32 + 8];
                msg[..20].copy_from_slice(b"DRGZK/WASM-BLOCK/v1|");
                msg[20..52].copy_from_slice(seed);
                msg[52..60].copy_from_slice(&block.to_le_bytes());
                *block = block.wrapping_add(1);
                let out = sha256(&msg);
                msg.zeroize();
                chunk.copy_from_slice(&out[..chunk.len()]);
            }
            Ok(())
        })
    }
}
#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
fn wasm_scoped_host_entropy(dest: &mut [u8]) -> Result<(), getrandom::Error> {
    wasm_entropy::fill(dest)
}
#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
getrandom::register_custom_getrandom!(wasm_scoped_host_entropy);

fn with_scoped_host_entropy<T>(host_seed: &[u8; 32], counter: u64, f: impl FnOnce() -> T) -> T {
    #[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
    {
        wasm_entropy::with_seed(host_seed, counter, f)
    }
    #[cfg(not(all(target_arch = "wasm32", target_os = "unknown")))]
    {
        let _ = (host_seed, counter);
        f()
    }
}

use std::collections::BTreeMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

use dsig_realcrypto::sha256::sha256;
use panzk_passkey::delegation::{
    ChannelDelegationScope, DEFAULT_STATEMENT_BASE, DelegationBundle, PoolDelegationBundle,
    TAB_VOUCHER_BINDING_LEN, TabVoucherBinding, channel_key_commitment,
};
use panzk_passkey::statement::{Assertion, COSE_CONSTANTS, COSE_KEY_LEN, COSE_X, COSE_Y, Statement};
use panzk_passkey::zk_passkey::{PasskeyProfile, ZkPasskeySystem, ZkSpinePasskeyProof};

use crate::chan::{
    BeltLatchState, CHECKPOINT_ENCODED_LEN, KV_ENTRY_ENCODED_LEN, KvPrefixEntry,
    SNAPSHOT_LATCH_ANCHOR_LEN, SnapshotLatchAnchor, SteeringVector,
};

/// Where the program's memory starts in every statement this module builds.
const BASE: u64 = DEFAULT_STATEMENT_BASE;

static RESULT: Mutex<Vec<u8>> = Mutex::new(Vec::new());

fn set_result(bytes: Vec<u8>) {
    *RESULT.lock().expect("result buffer") = bytes;
}

fn fail(code: i32, message: impl Into<String>) -> i32 {
    set_result(message.into().into_bytes());
    code
}

fn pack_fields(fields: &[&[u8]]) -> Vec<u8> {
    let total: usize = fields.iter().map(|f| 4 + f.len()).sum();
    let mut out = Vec::with_capacity(total);
    for f in fields {
        out.extend_from_slice(&(f.len() as u32).to_le_bytes());
        out.extend_from_slice(f);
    }
    out
}

/// Allocate `len` bytes of linear memory for the host to fill.
#[unsafe(no_mangle)]
pub extern "C" fn pz_alloc(len: usize) -> *mut u8 {
    let mut v = Vec::<u8>::with_capacity(len.max(1));
    let p = v.as_mut_ptr();
    std::mem::forget(v);
    p
}

/// Zeroize the `len` initialized request bytes and free a buffer from [`pz_alloc`].
///
/// # Safety
/// `ptr` must come from `pz_alloc(len)` with the same `len`, with `0..len` initialized, and not
/// have been freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn pz_free(ptr: *mut u8, len: usize) {
    for i in 0..len {
        // SAFETY: `0..len` is within the allocation from `pz_alloc(len)`.
        unsafe { ptr.add(i).write_volatile(0) };
    }
    // SAFETY: the caller returns exactly what `pz_alloc(len)` handed out (capacity `len.max(1)`).
    drop(unsafe { Vec::from_raw_parts(ptr, 0, len.max(1)) });
}

#[unsafe(no_mangle)]
pub extern "C" fn pz_result_ptr() -> *const u8 {
    RESULT.lock().expect("result buffer").as_ptr()
}

#[unsafe(no_mangle)]
pub extern "C" fn pz_result_len() -> usize {
    RESULT.lock().expect("result buffer").len()
}

/// The `cdj_len` bound of the deployed statement shape.
#[unsafe(no_mangle)]
pub extern "C" fn pz_max_client_data_json() -> usize {
    panzk_passkey::glue_gen::MAX_CDJ_LEN
}

struct Fields<'a>(&'a [u8]);

impl<'a> Fields<'a> {
    fn next(&mut self) -> Result<&'a [u8], String> {
        let (len, rest) = self.0.split_first_chunk::<4>().ok_or("request truncated in a length")?;
        let len = u32::from_le_bytes(*len) as usize;
        if rest.len() < len {
            return Err("request truncated in a field".into());
        }
        let (field, rest) = rest.split_at(len);
        self.0 = rest;
        Ok(field)
    }

    fn array<const N: usize>(&mut self, what: &str) -> Result<[u8; N], String> {
        self.next()?.try_into().map_err(|_| format!("{what} must be {N} bytes"))
    }

    fn finish(self) -> Result<(), String> {
        if self.0.is_empty() { Ok(()) } else { Err("trailing bytes after the request".into()) }
    }
}

/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
unsafe fn request<'a>(ptr: *const u8, len: usize) -> &'a [u8] {
    // SAFETY: the caller guarantees the range.
    unsafe { std::slice::from_raw_parts(ptr, len) }
}

fn tier(b: &[u8]) -> Result<PasskeyProfile, String> {
    match b {
        [t] => PasskeyProfile::from_tag(*t).ok_or_else(|| format!("unknown tier {t}")),
        _ => Err("tier must be one byte".into()),
    }
}

fn policy(b: &[u8]) -> Result<bool, String> {
    match b {
        [p] => Ok(p & 1 == 1),
        _ => Err("policy must be one byte".into()),
    }
}

fn le16(b: &[u8], what: &str) -> Result<u16, String> {
    Ok(u16::from_le_bytes(b.try_into().map_err(|_| format!("{what} must be 2 bytes"))?))
}

fn le32(b: &[u8], what: &str) -> Result<u32, String> {
    Ok(u32::from_le_bytes(b.try_into().map_err(|_| format!("{what} must be 4 bytes"))?))
}

fn sle32(b: &[u8], what: &str) -> Result<i32, String> {
    Ok(i32::from_le_bytes(b.try_into().map_err(|_| format!("{what} must be 4 bytes"))?))
}

fn le64(b: &[u8], what: &str) -> Result<u64, String> {
    Ok(u64::from_le_bytes(b.try_into().map_err(|_| format!("{what} must be 8 bytes"))?))
}

fn cose_key(qx: &[u8; 32], qy: &[u8; 32]) -> Vec<u8> {
    let mut cose = vec![0u8; COSE_KEY_LEN];
    for &(off, byte) in COSE_CONSTANTS.iter() {
        cose[off] = byte;
    }
    cose[COSE_X..COSE_X + 32].copy_from_slice(qx);
    cose[COSE_Y..COSE_Y + 32].copy_from_slice(qy);
    cose
}

fn commitment(cose: &[u8], blind: &[u8; 32]) -> [u8; 32] {
    let mut committed = cose.to_vec();
    committed.extend_from_slice(blind);
    sha256(&committed)
}

/// Strict canonical ASN.1 DER `ECDSA-Sig-Value` (`SEQUENCE { INTEGER r, INTEGER s }`, X.690
/// §8.1.3 & §8.3.2) decoded into two positive 32-byte big-endian integers.
pub fn der_signature(der: &[u8]) -> Result<([u8; 32], [u8; 32]), String> {
    fn len(b: &[u8]) -> Option<(usize, &[u8])> {
        let (&first, rest) = b.split_first()?;
        if first < 0x80 {
            return Some((first as usize, rest));
        }
        let n = (first & 0x7F) as usize;
        if n == 0 || n > 2 || rest.len() < n || rest[0] == 0 {
            return None;
        }
        let val = rest[..n].iter().fold(0usize, |a, &x| (a << 8) | x as usize);
        if val < 0x80 {
            return None;
        }
        Some((val, &rest[n..]))
    }
    fn int(b: &[u8]) -> Option<([u8; 32], &[u8])> {
        let (&tag, b) = b.split_first()?;
        let (n, b) = len(b)?;
        if tag != 0x02 || n == 0 || b.len() < n {
            return None;
        }
        let (mut v, rest) = b.split_at(n);
        if v[0] & 0x80 != 0 {
            return None;
        }
        if v.len() > 1 && v[0] == 0 {
            if v[1] & 0x80 == 0 {
                return None;
            }
            v = &v[1..];
        }
        if v.len() > 32 || !v.iter().any(|&x| x != 0) {
            return None;
        }
        let mut out = [0u8; 32];
        out[32 - v.len()..].copy_from_slice(v);
        Some((out, rest))
    }
    let bad = || "the signature is not a canonical DER ECDSA-Sig-Value".to_string();
    let (&tag, rest) = der.split_first().ok_or_else(bad)?;
    let (n, rest) = len(rest).ok_or_else(bad)?;
    if tag != 0x30 || rest.len() != n {
        return Err(bad());
    }
    let (r, rest) = int(rest).ok_or_else(bad)?;
    let (s, rest) = int(rest).ok_or_else(bad)?;
    if !rest.is_empty() {
        return Err(bad());
    }
    Ok((r, s))
}

fn run(f: impl FnOnce() -> Result<(i32, Vec<u8>), String>) -> i32 {
    // A panic aborts the module (a trap); its message is left in the result buffer for the host.
    std::panic::set_hook(Box::new(|info| set_result(format!("panic: {info}").into_bytes())));
    match f() {
        Ok((code, bytes)) => {
            set_result(bytes);
            code
        }
        Err(message) => fail(-1, message),
    }
}

/// `qx`, `qy`, `blind` give the credential's COSE_Key and `SHA-256(cose_key || blind)`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn register_credential_commitment(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| register(req).map(|out| (0, out)))
}

/// The body of [`register_credential_commitment`].
pub fn register(req: &[u8]) -> Result<Vec<u8>, String> {
    let mut f = Fields(req);
    let (qx, qy, blind) = (f.array::<32>("qx")?, f.array::<32>("qy")?, f.array::<32>("blind")?);
    f.finish()?;
    let cose = cose_key(&qx, &qy);
    let mut out = commitment(&cose, &blind).to_vec();
    out.splice(0..0, cose);
    Ok(out)
}

/// Derive an unlinkable per-channel `(commitment_blind (32) || key_commitment (32))` for
/// `DRGDEL02`:
/// `qx (32)`, `qy (32)`, `salt (32)`, `pk_chan (32)`, `epoch (8, LE)`, `channel_id (32)`,
/// `spend_cap (8, LE)`, `expiry_epoch (8, LE)`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn derive_channel_commitment(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| derive_channel_commitment_req(req).map(|out| (0, out)))
}

/// Rust twin of [`derive_channel_commitment`].
pub fn derive_channel_commitment_req(req: &[u8]) -> Result<Vec<u8>, String> {
    let mut f = Fields(req);
    let qx = f.array::<32>("qx")?;
    let qy = f.array::<32>("qy")?;
    let salt = f.array::<32>("salt")?;
    let pk_chan = f.array::<32>("pk_chan")?;
    let epoch = le64(f.next()?, "epoch")?;
    let channel_id = f.array::<32>("channel_id")?;
    let spend_cap = le64(f.next()?, "spend_cap")?;
    let expiry_epoch = le64(f.next()?, "expiry_epoch")?;
    f.finish()?;
    let scope = ChannelDelegationScope { channel_id, spend_cap, expiry_epoch };
    scope.check_live(epoch).map_err(|e| format!("{e:?}"))?;
    let (blind, commit) = channel_key_commitment(&qx, &qy, &salt, &pk_chan, epoch, &scope);
    let mut out = Vec::with_capacity(64);
    out.extend_from_slice(&blind);
    out.extend_from_slice(&commit);
    Ok(out)
}

fn statement(
    rp_id: &[u8],
    origin: &[u8],
    challenge: &[u8],
    key_commitment: [u8; 32],
    stored_sign_count: u32,
    require_uv: bool,
    cdj_len: usize,
) -> Result<Statement, String> {
    let rp = std::str::from_utf8(rp_id).map_err(|_| "invalid RP ID encoding")?;
    let rp = panzk_passkey::prf_custody::canonical_assertion_rp(rp).map_err(|e| format!("{e:?}"))?;
    Ok(Statement {
        base: BASE,
        rp_id: rp.into_bytes(),
        challenge: challenge.to_vec(),
        origin: String::from_utf8(origin.to_vec()).map_err(|_| "the origin is not UTF-8".to_string())?,
        stored_sign_count,
        require_uv,
        key_commitment,
        cdj_len,
    })
}

/// Prove that the credential behind a commitment signed this RP's challenge.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn prove_webauthn_assertion(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| prove(req).map(|out| (0, out)))
}

/// Proofs this module instance has started.
static PROVE_COUNTER: AtomicU64 = AtomicU64::new(0);

const PROVER_SEED_DOMAIN: &[u8] = b"DRGZK/PROVER-SEED/v1";

/// The seed the prover's masks are drawn from: a hash of the whole request (statement, witness
/// and the host's `rng_seed`) and of how many proofs this instance has started. The host's
/// `rng_seed` alone used to decide every mask, so a host that repeated it across two assertions
/// published the difference of the two witnesses. Now equal masks need an equal request.
fn prover_seed(req: &[u8], counter: u64) -> [u8; 32] {
    let mut msg = Vec::with_capacity(PROVER_SEED_DOMAIN.len() + 8 + req.len());
    msg.extend_from_slice(PROVER_SEED_DOMAIN);
    msg.extend_from_slice(&counter.to_le_bytes());
    msg.extend_from_slice(req);
    let seed = sha256(&msg);
    msg.fill(0);
    seed
}

/// The body of [`prove_webauthn_assertion`].
pub fn prove(req: &[u8]) -> Result<Vec<u8>, String> {
    let mut f = Fields(req);
    let profile = tier(f.next()?)?;
    let (rp_id, origin, challenge) = (f.next()?, f.next()?, f.next()?);
    let xy = f.array::<64>("pubkey_xy")?;
    let auth_data = f.next()?.to_vec();
    let cdj = f.next()?.to_vec();
    let (sig_r, sig_s) = der_signature(f.next()?)?;
    let seed = f.array::<32>("rng_seed")?;
    let blind = f.array::<32>("blind")?;
    let require_uv = policy(f.next()?)?;
    let stored = le32(f.next()?, "stored_sign_count")?;
    f.finish()?;
    if seed == [0u8; 32] {
        return Err("rng_seed is all zero: fill it from crypto.getRandomValues".into());
    }
    let counter = PROVE_COUNTER.fetch_add(1, Ordering::Relaxed);
    let raw_host_seed = seed;
    let seed = prover_seed(req, counter);
    let cose = cose_key(xy[..32].try_into().unwrap(), xy[32..].try_into().unwrap());
    let stmt = statement(rp_id, origin, challenge, commitment(&cose, &blind), stored, require_uv, cdj.len())?;
    let assertion = Assertion { auth_data, client_data_json: cdj, cose_key: cose, blind, sig_r, sig_s };
    let sys = ZkPasskeySystem::new(&stmt).map_err(|e| format!("{e:?}"))?;
    let proof = with_scoped_host_entropy(&raw_host_seed, counter, || {
        sys.prove_spine_with_profile(&stmt, &assertion, profile, seed)
    })
    .map_err(|e| format!("{e:?}"))?;
    Ok(proof.to_bytes())
}

/// `0` when the proof shows the credential behind `key_commitment` signed the challenge, `1` when
/// it does not, a negative number for a malformed request.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verify_webauthn_proof(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| match verify(req)? {
        Ok(()) => Ok((0, Vec::new())),
        Err(reason) => Ok((1, reason.into_bytes())),
    })
}

/// The body of [`verify_webauthn_proof`]: `Ok(Err(reason))` when the proof is rejected.
pub fn verify(req: &[u8]) -> Result<Result<(), String>, String> {
    let mut f = Fields(req);
    let profile = tier(f.next()?)?;
    let (rp_id, origin, challenge) = (f.next()?, f.next()?, f.next()?);
    let key_commitment = f.array::<32>("key_commitment")?;
    let require_uv = policy(f.next()?)?;
    let stored = le32(f.next()?, "stored_sign_count")?;
    let cdj_len = le32(f.next()?, "cdj_len")? as usize;
    let proof = f.next()?;
    f.finish()?;
    let stmt = statement(rp_id, origin, challenge, key_commitment, stored, require_uv, cdj_len)?;
    let sys = ZkPasskeySystem::new(&stmt).map_err(|e| format!("{e:?}"))?;
    let Ok(proof) = ZkSpinePasskeyProof::from_bytes(proof) else {
        return Ok(Err("the proof does not decode".to_string()));
    };
    Ok(sys.verify_spine_with_profile(&stmt, profile, &proof).map_err(|e| format!("{e:?}")))
}

// ---------------------------------------------------------------------------------------------
// Channel session, rollback-latched PRF snapshot vault, and DRGDEL02 DelegationBundle entry points
// ---------------------------------------------------------------------------------------------

static SESSION: Mutex<Option<chan::Session>> = Mutex::new(None);
/// Module-level monotonic `DRGSNAP1` high-water latch keyed by `pk_chan` so clearing and
/// restoring a session inside the same WASM instance can never forget a committed anchor or roll
/// back to an earlier epoch.
static SNAPSHOT_LATCHES: Mutex<BTreeMap<[u8; 32], SnapshotLatchAnchor>> =
    Mutex::new(BTreeMap::new());
/// Module-level monotonic `DRGSNAP2` `QSAGBLT1` belt latch cache keyed by `chan_nym` so
/// `chan_clear` never wipes monotonic belt state inside the same WASM instance.
static BELT_LATCHES: Mutex<BTreeMap<[u8; 32], BeltLatchState>> = Mutex::new(BTreeMap::new());

fn record_module_latch(pk_chan: [u8; 32], anchor: SnapshotLatchAnchor) {
    let mut map = SNAPSHOT_LATCHES.lock().expect("snapshot latches");
    if map.get(&pk_chan).is_none_or(|cur| anchor.water_mark() > cur.water_mark()) {
        map.insert(pk_chan, anchor);
    }
}

fn lookup_module_latch(pk_chan: [u8; 32]) -> Option<SnapshotLatchAnchor> {
    SNAPSHOT_LATCHES.lock().expect("snapshot latches").get(&pk_chan).copied()
}

fn record_module_belt(chan_nym: [u8; 32], state: BeltLatchState) {
    let mut map = BELT_LATCHES.lock().expect("belt latches");
    let replace = match map.get(&chan_nym) {
        None => true,
        Some(cur) => {
            state.next_epoch > cur.next_epoch
                || (state.next_epoch == cur.next_epoch && cur.has_in_flight && !state.has_in_flight)
                || (*cur == BeltLatchState::new_empty() && state != BeltLatchState::new_empty())
        }
    };
    if replace {
        map.insert(chan_nym, state);
    }
}

fn sync_session_belt(s: &mut chan::Session, channel_pda: &[u8; 32]) -> Option<[u8; 32]> {
    let nym = s.chan_nym(channel_pda)?;
    if let Some(&mod_state) = BELT_LATCHES.lock().expect("belt latches").get(&nym) {
        s.sync_belt_floor(nym, mod_state);
    }
    Some(nym)
}

fn session<T>(f: impl FnOnce(&mut chan::Session) -> Result<(i32, Vec<u8>), String>) -> Result<(i32, Vec<u8>), String>
where
    T: Sized,
{
    let mut guard = SESSION.lock().expect("session");
    let s = guard.as_mut().ok_or("no open session: call chan_new or session_restore first")?;
    f(s)
}

/// `epoch (8, LE)`, `seed (32)`: start an epoch with a fresh channel key; answers `pk_chan (32)`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn chan_new(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let epoch = le64(f.next()?, "epoch")?;
        let seed = f.array::<32>("seed")?;
        f.finish()?;
        let s = chan::Session::new(epoch, seed)?;
        let pk = s.public().to_vec();
        *SESSION.lock().expect("session") = Some(s);
        Ok((0, pk))
    })
}

/// `pk_chan (32)`, `epoch (8, LE)`, `channel_id (32)`, `spend_cap (8, LE)`,
/// `expiry_epoch (8, LE)`: the channel-scoped `DRGDEL02` delegation challenge without a session.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn delegation_challenge_for(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let pk = f.array::<32>("pk_chan")?;
        let epoch = le64(f.next()?, "epoch")?;
        let channel_id = f.array::<32>("channel_id")?;
        let spend_cap = le64(f.next()?, "spend_cap")?;
        let expiry_epoch = le64(f.next()?, "expiry_epoch")?;
        f.finish()?;
        let scope = ChannelDelegationScope { channel_id, spend_cap, expiry_epoch };
        scope.check_live(epoch).map_err(|e| format!("{e:?}"))?;
        Ok((0, chan::delegation_challenge(&pk, epoch, &scope).to_vec()))
    })
}

/// `channel_id (32)`, `spend_cap (8, LE)`, `expiry_epoch (8, LE)`: the channel-scoped `DRGDEL02`
/// WebAuthn challenge delegating the current `pk_chan`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn chan_challenge(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let channel_id = f.array::<32>("channel_id")?;
        let spend_cap = le64(f.next()?, "spend_cap")?;
        let expiry_epoch = le64(f.next()?, "expiry_epoch")?;
        f.finish()?;
        let scope = ChannelDelegationScope { channel_id, spend_cap, expiry_epoch };
        session::<()>(|s| {
            scope.check_live(s.epoch).map_err(|e| format!("{e:?}"))?;
            Ok((0, s.challenge(&scope).to_vec()))
        })
    })
}

/// `prf (32)`, `nonce (12)`: derive the vault, latch & KV-index keys and answer the wrapped
/// channel key (`nonce || ciphertext || tag`, `60` bytes).
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn session_open(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let prf = f.array::<32>("prf")?;
        let nonce = f.array::<12>("nonce")?;
        f.finish()?;
        session::<()>(|s| Ok((0, s.open(&prf, nonce))))
    })
}

/// `prf (32)`, `epoch (8, LE)`, `pk_chan (32)`, `wrapped`: reopen a wrapped channel key strictly
/// against an already-committed in-memory module `DRGSNAP1` high-water latch for `pk_chan`.
/// Fails closed (`1`) if the module holds no committed latch (e.g. after a fresh WASM
/// instantiation / page reload); cross-reload callers MUST pass their persisted `64`-byte
/// [`SnapshotLatchAnchor`] to [`session_restore_anchored`].
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn session_restore(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let prf = f.array::<32>("prf")?;
        let epoch = le64(f.next()?, "epoch")?;
        let pk = f.array::<32>("pk_chan")?;
        let wrapped = f.next()?;
        f.finish()?;
        let Some(anchor) = lookup_module_latch(pk) else {
            return Ok((
                1,
                b"no in-memory DRGSNAP1 latch anchor for session after reload; call session_restore_anchored with persisted 64-byte SnapshotLatchAnchor"
                    .to_vec(),
            ));
        };
        Ok(match chan::Session::restore_at_least(&prf, epoch, &pk, wrapped, anchor) {
            Ok(s) => {
                *SESSION.lock().expect("session") = Some(s);
                (0, pk.to_vec())
            }
            Err(why) => (1, why.into_bytes()),
        })
    })
}

/// `prf (32)`, `epoch (8, LE)`, `pk_chan (32)`, `wrapped`, `min_anchor (64)`: reopen a wrapped
/// channel key pinned to an externally persisted `64`-byte [`SnapshotLatchAnchor`] (merged
/// monotonically with any module-level latch), refusing stale or equivocating snapshots even on
/// the very first [`snapshot_open`]. Requires a same-epoch `min_anchor` (`min_anchor.epoch == epoch`).
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn session_restore_anchored(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let prf = f.array::<32>("prf")?;
        let epoch = le64(f.next()?, "epoch")?;
        let pk = f.array::<32>("pk_chan")?;
        let wrapped = f.next()?;
        let anchor_bytes = f.array::<SNAPSHOT_LATCH_ANCHOR_LEN>("min_anchor")?;
        f.finish()?;
        let min_anchor = SnapshotLatchAnchor::decode(&anchor_bytes)
            .ok_or("malformed SnapshotLatchAnchor")?;
        if min_anchor.epoch != epoch {
            return Ok((
                1,
                format!(
                    "DRGSNAP1 anchor epoch {} does not match session epoch {}",
                    min_anchor.epoch, epoch
                )
                .into_bytes(),
            ));
        }
        let mut restored = match chan::Session::restore_at_least(&prf, epoch, &pk, wrapped, min_anchor) {
            Ok(s) => s,
            Err(why) => return Ok((1, why.into_bytes())),
        };
        if let Some(mod_anchor) = lookup_module_latch(pk) {
            if let Err(why) = restored.enforce_latch_anchor(mod_anchor) {
                return Ok((1, why.into_bytes()));
            }
        }
        if let Some(effective) = restored.latch_anchor() {
            record_module_latch(pk, effective);
        }
        *SESSION.lock().expect("session") = Some(restored);
        Ok((0, pk.to_vec()))
    })
}

/// Initialize a `DRGTAB01` (`dregg-tab`) PayWord tab inside the active session and return its
/// deterministic `32`-byte `pay_root = H^{max_ticks}(pay_seed)`.
/// Fields: `tab_id (32)`, `allowance_id (32)`, `chain_id (32)`, `max_ticks (4, LE)`,
/// `unit_price (8, LE)`. Answers `0` with `pay_root (32)` or `1` with a UTF-8 rejection reason.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tab_init(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let tab_id = f.array::<32>("tab_id")?;
        let allowance_id = f.array::<32>("allowance_id")?;
        let chain_id = f.array::<32>("chain_id")?;
        let max_ticks = le32(f.next()?, "max_ticks")?;
        let unit_price = le64(f.next()?, "unit_price")?;
        f.finish()?;
        session::<()>(|s| match s.init_tab(tab_id, allowance_id, chain_id, max_ticks, unit_price) {
            Ok(pay_root) => Ok((0, pay_root.to_vec())),
            Err(why) => Ok((1, why.into_bytes())),
        })
    })
}

/// Monotonic checkpoint-tracked `DRGTAB01` (`DTIK0001`) PayWord tick emitter.
/// Fields: `tab_id (32)`, `tick (4, LE)`: answers `0` with the canonical `108`-byte `DTIK0001`
/// [`chan::TabTickFrame`] wire bytes and advances the session checkpoint, or `1` with a UTF-8
/// rejection reason when `tab_id` is zero/uninitialized, `tick` is `0` or `> max_ticks`, the
/// recovery latch is armed, or `tick` regresses against the checkpoint held for `tab_id`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tab_emit_tick(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let tab_id = f.array::<32>("tab_id")?;
        let tick = le32(f.next()?, "tick")?;
        f.finish()?;
        session::<()>(|s| match s.emit_tab_tick(&tab_id, tick) {
            Ok(frame) => Ok((0, frame.to_wire_bytes().to_vec())),
            Err(why) => Ok((1, why.into_bytes())),
        })
    })
}

/// Monotonic batch `DRGTAB01` (`DTIK0001`) tick emitter (`tab_id (32)`, `count (4, LE)`): emits
/// `count` consecutive ticks (`1..=count`) strictly through [`chan::Session::emit_tab_tick`] and
/// answers the last `108`-byte `DTIK0001` frame, or `1` when `count == 0`, the recovery latch is
/// armed, or `tab_id` has already emitted `tick >= 1`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tab_emit_loop(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let tab_id = f.array::<32>("tab_id")?;
        let count = le32(f.next()?, "count")?;
        f.finish()?;
        session::<()>(|s| {
            if count == 0 {
                return Ok((1, b"DRGTAB01 emit loop count must be >= 1".to_vec()));
            }
            let mut last = [0u8; chan::TAB_TICK_WIRE_BYTES];
            for tick in 1..=count {
                match s.emit_tab_tick(&tab_id, tick) {
                    Ok(frame) => last = frame.to_wire_bytes(),
                    Err(why) => return Ok((1, why.into_bytes())),
                }
            }
            Ok((0, last.to_vec()))
        })
    })
}

/// `chain_id (32)`, `pay_root (32)`, `max_ticks (4, LE)`, `wire (108 B DTIK0001 or DVCH0001)`:
/// answers `0` when the `dregg-tab` PayWord preimage satisfies `H^{tick}(preimage) == pay_root`,
/// else `1` with a UTF-8 rejection reason.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tab_verify_voucher(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let chain_id = f.array::<32>("chain_id")?;
        let pay_root = f.array::<32>("pay_root")?;
        let max_ticks = le32(f.next()?, "max_ticks")?;
        let wire = f.next()?;
        f.finish()?;
        Ok(match chan::verify_tab_voucher(&chain_id, &pay_root, max_ticks, wire) {
            Ok(_) => (0, Vec::new()),
            Err(why) => (1, why.into_bytes()),
        })
    })
}

/// `prefix_bytes`: answers the blinded `32`-byte `HMAC-SHA256(kv_index_key, "DRGCHN/KV-PREFIX/v1" || prefix)`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn kv_prefix_tag(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let pfx = f.next()?;
        f.finish()?;
        session::<()>(|s| {
            s.kv_prefix_tag(pfx)
                .map(|tag| (0, tag.to_vec()))
                .ok_or_else(|| "vault is locked: call session_open or session_restore first".into())
        })
    })
}

/// Seal a structured versioned `DRGSNAP1` snapshot and ratchet the high-water latch anchor.
/// `nonce (12)`, `has_steering (1: 0 none, 1 present)`, `layer_idx (2, LE)`, `scale_milli (4, LE,
/// signed)`, `label`, `coords_q7 (2 × n bytes, LE i16)`, `kv_packed (76 × n bytes: prefix_hmac (32)
/// || model_id (8, LE) || token_count (4, LE) || kv_commitment (32))`, `note`: answers the
/// `nonce || ciphertext || tag` blob, or `1` when the recovery latch refuses sealing.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn snapshot_seal(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let nonce = f.array::<12>("nonce")?;
        let has_steering = match f.next()? {
            [0] => false,
            [1] => true,
            _ => return Err("has_steering must be 0 or 1".into()),
        };
        let layer_idx = le16(f.next()?, "layer_idx")?;
        let scale_milli = sle32(f.next()?, "scale_milli")?;
        let label = String::from_utf8(f.next()?.to_vec()).map_err(|_| "steering label is not UTF-8".to_string())?;
        let raw_coords = f.next()?;
        if !raw_coords.len().is_multiple_of(2) {
            return Err("coords_q7 byte length must be even".into());
        }
        let coords_q7: Vec<i16> = raw_coords
            .chunks_exact(2)
            .map(|c| i16::from_le_bytes([c[0], c[1]]))
            .collect();
        let raw_kv = f.next()?;
        if !raw_kv.len().is_multiple_of(KV_ENTRY_ENCODED_LEN) {
            return Err(format!("kv_packed must be a multiple of {KV_ENTRY_ENCODED_LEN} bytes"));
        }
        let mut kv_entries = Vec::with_capacity(raw_kv.len() / KV_ENTRY_ENCODED_LEN);
        for chunk in raw_kv.chunks_exact(KV_ENTRY_ENCODED_LEN) {
            kv_entries.push(KvPrefixEntry::decode(chunk).ok_or("malformed KvPrefixEntry")?);
        }
        let note = String::from_utf8(f.next()?.to_vec()).map_err(|_| "note is not UTF-8".to_string())?;
        f.finish()?;
        let steering = has_steering.then_some(SteeringVector { layer_idx, scale_milli, label, coords_q7 });
        session::<()>(|s| match s.snapshot_seal(nonce, steering, kv_entries, note) {
            Ok(blob) => {
                if let Some(anchor) = s.latch_anchor() {
                    record_module_latch(s.public(), anchor);
                }
                Ok((0, blob))
            }
            Err(why) => Ok((1, why.into_bytes())),
        })
    })
}

/// No fields: answer the active session's `64`-byte [`SnapshotLatchAnchor`] (or empty bytes if no
/// snapshot has been sealed/opened/anchored yet) so the host can persist it outside blob storage.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn snapshot_latch_anchor(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        Fields(req).finish()?;
        session::<()>(|s| {
            Ok((0, s.latch_anchor().map(|a| a.encode().to_vec()).unwrap_or_default()))
        })
    })
}

/// Open, authenticate, and restore a `DRGSNAP1` snapshot blob into the active session.
/// `blob`: answers `0` with packed fields `epoch (8, LE)`, `revision (8, LE)`,
/// `checkpoint (176 or empty, active channel)`, `has_steering (1)`, `layer_idx (2, LE)`,
/// `scale_milli (4, LE, signed)`, `label`, `coords_q7 (2 × n, LE i16)`, `kv_packed (76 × n)`,
/// `note`, `checkpoints_packed (176 × m, all channels)`, or `1` with a UTF-8 reason when
/// authentication, any checkpoint signature under `pk_chan`, the epoch, or the monotonic
/// high-water rollback latch fails.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn snapshot_open(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let blob = f.next()?;
        f.finish()?;
        session::<()>(|s| match s.snapshot_open(blob) {
            Ok(snap) => {
                if let Some(anchor) = s.latch_anchor() {
                    record_module_latch(s.public(), anchor);
                }
                let epoch_b = snap.epoch.to_le_bytes();
                let rev_b = snap.revision.to_le_bytes();
                let cp_b = snap.checkpoint().map(|c| c.encode().to_vec()).unwrap_or_default();
                let mut all_cp_b = Vec::with_capacity(snap.checkpoints.len() * CHECKPOINT_ENCODED_LEN);
                for cp in snap.checkpoints.values() {
                    all_cp_b.extend_from_slice(&cp.encode());
                }
                let (has_st, layer_b, scale_b, label_b, coords_b) = match snap.steering {
                    None => ([0u8], 0u16.to_le_bytes(), 0i32.to_le_bytes(), Vec::new(), Vec::new()),
                    Some(st) => {
                        let mut cb = Vec::with_capacity(st.coords_q7.len() * 2);
                        for c in st.coords_q7 {
                            cb.extend_from_slice(&c.to_le_bytes());
                        }
                        ([1u8], st.layer_idx.to_le_bytes(), st.scale_milli.to_le_bytes(), st.label.into_bytes(), cb)
                    }
                };
                let mut kv_b = Vec::with_capacity(snap.kv_entries.len() * KV_ENTRY_ENCODED_LEN);
                for entry in snap.kv_entries {
                    kv_b.extend_from_slice(&entry.encode());
                }
                let out = pack_fields(&[
                    &epoch_b,
                    &rev_b,
                    &cp_b,
                    &has_st,
                    &layer_b,
                    &scale_b,
                    &label_b,
                    &coords_b,
                    &kv_b,
                    snap.note.as_bytes(),
                    &all_cp_b,
                ]);
                Ok((0, out))
            }
            Err(why) => Ok((1, why.into_bytes())),
        })
    })
}

/// `nonce (12)`, `aad`, `plaintext`: answers `nonce || ciphertext || tag` under the generic
/// vault key. The answered nonce is synthetic (derived from the supplied one, the AAD and the
/// plaintext). An `aad` beginning with the `DRGSNAP1` snapshot AAD domain is refused.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vault_seal(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let nonce = f.array::<12>("nonce")?;
        let aad = f.next()?;
        let pt = f.next()?;
        f.finish()?;
        session::<()>(|s| s.vault_seal(nonce, aad, pt).map(|b| (0, b)))
    })
}

/// `aad`, `blob`: answers the plaintext, or `1` when the blob does not authenticate.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vault_open(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let aad = f.next()?;
        let blob = f.next()?;
        f.finish()?;
        session::<()>(|s| {
            Ok(match s.vault_open(aad, blob) {
                Some(pt) => (0, pt),
                None => (1, b"the vault blob does not authenticate".to_vec()),
            })
        })
    })
}

/// No fields: drop and zeroize the session and its keys (retaining module-level monotonic snapshot
/// high-water latches so subsequent `session_restore` calls remain rollback-resistant).
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn chan_clear(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        Fields(req).finish()?;
        *SESSION.lock().expect("session") = None;
        *PRF_CUSTODY.lock().expect("prf_custody") = None;
        *POOL5_VAULT.lock().expect("pool5_vault") = None;
        Ok((0, Vec::new()))
    })
}

/// Pack a canonical unlinkable tab-scoped `DRGDEL02` [`DelegationBundle`] ready for
/// `dreggference-node`.
/// `tier (1)`, `rp_id`, `origin`, `key_commitment (32)`, `policy (1)`, `stored_sign_count (4, LE)`,
/// `cdj_len (4, LE)`, `pk_chan (32)`, `epoch (8, LE)`, `channel_id (32)`, `spend_cap (8, LE)`,
/// `expiry_epoch (8, LE)`, `proof`, `tab_voucher_binding (184 B DVCH0001 binding or empty)`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn delegation_bundle_pack(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| pack_delegation_bundle(req).map(|out| (0, out)))
}

/// Rust twin of [`delegation_bundle_pack`].
pub fn pack_delegation_bundle(req: &[u8]) -> Result<Vec<u8>, String> {
    let mut f = Fields(req);
    let profile = tier(f.next()?)?;
    let rp_id = f.next()?.to_vec();
    let origin = String::from_utf8(f.next()?.to_vec()).map_err(|_| "origin is not UTF-8".to_string())?;
    let key_commitment = f.array::<32>("key_commitment")?;
    let require_uv = policy(f.next()?)?;
    let stored_sign_count = le32(f.next()?, "stored_sign_count")?;
    let cdj_len = le32(f.next()?, "cdj_len")? as usize;
    let pk_chan = f.array::<32>("pk_chan")?;
    let epoch = le64(f.next()?, "epoch")?;
    let channel_id = f.array::<32>("channel_id")?;
    let spend_cap = le64(f.next()?, "spend_cap")?;
    let expiry_epoch = le64(f.next()?, "expiry_epoch")?;
    let proof_bytes = f.next()?;
    let voucher_bytes = f.next()?;
    f.finish()?;
    let scope = ChannelDelegationScope { channel_id, spend_cap, expiry_epoch };
    scope.check_live(epoch).map_err(|e| format!("{e:?}"))?;
    let proof = ZkSpinePasskeyProof::from_bytes(proof_bytes).map_err(|e| format!("{e:?}"))?;
    if proof.profile != profile {
        return Err("bundle tier does not match ZkSpinePasskeyProof profile".into());
    }
    let voucher = if voucher_bytes.is_empty() {
        None
    } else {
        if voucher_bytes.len() != TAB_VOUCHER_BINDING_LEN {
            return Err("tab voucher binding must be 184 bytes".into());
        }
        let binding = TabVoucherBinding::decode(voucher_bytes)
            .ok_or_else(|| "invalid 184 B DVCH0001 DRGTAB01 voucher binding".to_string())?;
        scope.admits_tab_voucher(epoch, &binding).map_err(|e| format!("{e:?}"))?;
        binding.verify_payword().map_err(|e| format!("{e:?}"))?;
        Some(binding)
    };
    let bundle = DelegationBundle {
        profile,
        base: BASE,
        rp_id,
        origin,
        key_commitment,
        require_uv,
        stored_sign_count,
        cdj_len,
        pk_chan,
        epoch,
        scope,
        proof,
        voucher,
    };
    Ok(bundle.to_bytes())
}

/// Verify a serialized `DRGDEL02` [`DelegationBundle`] (recomputing the
/// `DRGCHN/PASSKEY-DELEGATE/v2` challenge from `(pk_chan, epoch, scope)`, checking the ZK passkey
/// proof, and checking any attached `184 B` `DVCH0001` `DRGTAB01` [`TabVoucherBinding`] against
/// `scope` and `dregg-tab`).
/// `bundle`: answers `0` with packed fields `tier (1)`, `rp_id`, `origin`, `key_commitment (32)`,
/// `pk_chan (32)`, `epoch (8, LE)`, `channel_id (32)`, `spend_cap (8, LE)`,
/// `expiry_epoch (8, LE)`, `challenge (32)`, `voucher (184 B or empty)`, or `1` with a UTF-8
/// rejection reason.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn delegation_bundle_verify(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| match verify_delegation_bundle(req)? {
        Ok(summary) => Ok((0, summary)),
        Err(reason) => Ok((1, reason.into_bytes())),
    })
}

/// The two statement inputs a delegation's prover chooses and its verifier must pin, as the
/// broker does: a delegation is a root custody action, so the tap must have verified the user,
/// and no verifier here holds a signature counter, so the only meaningful stored count is zero.
/// The summaries carry neither field; an accepted bundle always has these values.
fn delegation_statement_policy(require_uv: bool, stored_sign_count: u32) -> Result<(), &'static str> {
    if !require_uv {
        return Err("bundle does not require user verification");
    }
    if stored_sign_count != 0 {
        return Err("bundle stored_sign_count is not the canonical 0");
    }
    Ok(())
}

/// Rust twin of [`delegation_bundle_verify`]: `Ok(Err(reason))` when verification fails.
pub fn verify_delegation_bundle(req: &[u8]) -> Result<Result<Vec<u8>, String>, String> {
    let mut f = Fields(req);
    let raw_bundle = f.next()?;
    f.finish()?;
    let bundle = match DelegationBundle::from_bytes(raw_bundle) {
        Ok(b) => b,
        Err(e) => return Ok(Err(format!("{e:?}"))),
    };
    if bundle.base != BASE {
        return Ok(Err("bundle base does not match pinned statement base".into()));
    }
    if bundle.cdj_len == 0 || bundle.cdj_len > panzk_passkey::glue_gen::MAX_CDJ_LEN {
        return Ok(Err("bundle cdj_len out of supported bounds".into()));
    }
    if let Err(reason) = delegation_statement_policy(bundle.require_uv, bundle.stored_sign_count) {
        return Ok(Err(reason.into()));
    }
    match bundle.verify() {
        Ok(voucher_opt) => {
            let ptag = [bundle.profile.tag()];
            let epoch_b = bundle.epoch.to_le_bytes();
            let spend_b = bundle.scope.spend_cap.to_le_bytes();
            let exp_b = bundle.scope.expiry_epoch.to_le_bytes();
            let chal = chan::delegation_challenge(&bundle.pk_chan, bundle.epoch, &bundle.scope);
            let vp_b = voucher_opt.map(|vb| vb.encode().to_vec()).unwrap_or_default();
            Ok(Ok(pack_fields(&[
                &ptag,
                &bundle.rp_id,
                bundle.origin.as_bytes(),
                &bundle.key_commitment,
                &bundle.pk_chan,
                &epoch_b,
                &bundle.scope.channel_id,
                &spend_b,
                &exp_b,
                &chal,
                &vp_b,
            ])))
        }
        Err(e) => Ok(Err(format!("{e:?}"))),
    }
}

/// `channel_pda (32)`: derive the active session's unlinkable `chan_nym = BLAKE3(nk || channel_pda)`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn pool_chan_nym_for(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let channel_pda = f.array::<32>("channel_pda")?;
        f.finish()?;
        session::<()>(|s| {
            s.chan_nym(&channel_pda)
                .map(|nym| (0, nym.to_vec()))
                .ok_or_else(|| "vault is locked: call session_open or session_restore first".into())
        })
    })
}

/// `channel_pda (32)`: export the active session's authenticated `DRGBLT2` sealed `QSAGBLT1`
/// [`dregg_belt::BeltLatchState`] bytes (`117 B` idle or `193 B` latched) for
/// IndexedDB WAL persistence.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn belt_export_state(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let channel_pda = f.array::<32>("channel_pda")?;
        f.finish()?;
        session::<()>(|s| {
            let _ = sync_session_belt(s, &channel_pda);
            Ok((0, s.belt_state_bytes(&channel_pda)?))
        })
    })
}

/// `channel_pda (32)`, `sealed_belt_bytes`: restore an authenticated `DRGBLT2` sealed `QSAGBLT1`
/// record into the active session (refusing raw unkeyed `QSAGBLT1`, wrong `chan_nym`, tampered
/// MAC/ciphertext, rollbacks, or unauthorized latch transitions).
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn belt_restore_state(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let channel_pda = f.array::<32>("channel_pda")?;
        let raw = f.next()?;
        f.finish()?;
        session::<()>(|s| {
            let nym = sync_session_belt(s, &channel_pda);
            match s.restore_belt_state(&channel_pda, raw) {
                Ok(st) => {
                    if let Some(n) = nym {
                        record_module_belt(n, st);
                    }
                    Ok((0, st.next_epoch.to_le_bytes().to_vec()))
                }
                Err(why) => Ok((1, why.into_bytes())),
            }
        })
    })
}

/// Pin trusted distinct-vendor TEE quorum enclaves on the active session once at init.
/// Fields: `trusted_enclaves (N * 2,593 B)`. Answers `0` (empty) or `1` with UTF-8 reason.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn snap2_pin_enclaves(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let enclaves = decode_quorum_enclaves(f.next()?)?;
        f.finish()?;
        session::<()>(|s| match s.pin_quorum_enclaves(enclaves) {
            Ok(()) => Ok((0, Vec::new())),
            Err(why) => Ok((1, why.into_bytes())),
        })
    })
}

/// Mint a fresh vault-tracked single-use floor challenge nonce for `channel_pda`.
/// Fields: `channel_pda (32)`, `host_entropy (32)`. Answers `0` with `challenge_nonce (32)` or `1`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn snap2_mint_floor_challenge(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let channel_pda = f.array::<32>("channel_pda")?;
        let host_entropy = f.array::<32>("host_entropy")?;
        f.finish()?;
        session::<()>(|s| match s.mint_floor_challenge(&channel_pda, host_entropy) {
            Ok(nonce) => Ok((0, nonce.to_vec())),
            Err(why) => Ok((1, why.into_bytes())),
        })
    })
}

/// Mint a fresh vault-tracked single-use commit challenge nonce for the armed `(channel_pda, epoch, msg_digest)`.
/// Fields: `channel_pda (32)`, `epoch (8 LE)`, `msg_digest (32)`, `host_entropy (32)`.
/// Answers `0` with `challenge_nonce (32)` or `1`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn snap2_mint_commit_challenge(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let channel_pda = f.array::<32>("channel_pda")?;
        let epoch = le64(f.next()?, "epoch")?;
        let msg_digest = f.array::<32>("msg_digest")?;
        let host_entropy = f.array::<32>("host_entropy")?;
        f.finish()?;
        session::<()>(|s| {
            let _ = sync_session_belt(s, &channel_pda);
            match s.mint_commit_challenge(&channel_pda, epoch, &msg_digest, host_entropy) {
                Ok(nonce) => Ok((0, nonce.to_vec())),
                Err(why) => Ok((1, why.into_bytes())),
            }
        })
    })
}

/// Advance a local armed in-flight latch that has been superseded by another device (`floor_quorum >= epoch`).
/// Fields: `channel_pda (32)`, `floor_quotes (M * 4,764 B)`.
/// Answers `0` with authenticated `DRGBLT2` idle bytes (`117 B`) or `1`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn snap2_sync_superseded_belt(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let channel_pda = f.array::<32>("channel_pda")?;
        let floor_quotes = decode_quorum_attestations(f.next()?)?;
        f.finish()?;
        session::<()>(|s| {
            let nym = sync_session_belt(s, &channel_pda);
            match s.sync_superseded_belt(&channel_pda, &floor_quotes) {
                Ok(idle) => {
                    if let Some(n) = nym {
                        record_module_belt(n, s.belt_state_by_nym(&n));
                    }
                    Ok((0, idle))
                }
                Err(why) => Ok((1, why.into_bytes())),
            }
        })
    })
}

fn decode_quorum_enclaves(raw: &[u8]) -> Result<Vec<chan::QuorumEnclaveKey>, String> {
    if raw.len() % chan::QUORUM_ENCLAVE_KEY_LEN != 0 {
        return Err(format!(
            "trusted_enclaves length {} is not a multiple of {}",
            raw.len(),
            chan::QUORUM_ENCLAVE_KEY_LEN
        ));
    }
    raw.chunks_exact(chan::QUORUM_ENCLAVE_KEY_LEN)
        .map(|chunk| {
            chan::QuorumEnclaveKey::decode(chunk)
                .ok_or_else(|| "invalid QuorumEnclaveKey encoding".to_string())
        })
        .collect()
}

fn decode_quorum_attestations(raw: &[u8]) -> Result<Vec<chan::QuorumFloorAttestation>, String> {
    if raw.len() % chan::QUORUM_ATTESTATION_LEN != 0 {
        return Err(format!(
            "attestations length {} is not a multiple of {}",
            raw.len(),
            chan::QUORUM_ATTESTATION_LEN
        ));
    }
    raw.chunks_exact(chan::QUORUM_ATTESTATION_LEN)
        .map(|chunk| {
            chan::QuorumFloorAttestation::decode(chunk)
                .ok_or_else(|| "invalid QuorumFloorAttestation encoding".to_string())
        })
        .collect()
}

/// Verify a `DRGSNAP2/FLOOR/v1` 2-of-3 distinct-vendor TEE quorum floor response bound to
/// `(chan_nym, challenge_nonce)`.
/// Fields: `chan_nym (32)`, `challenge_nonce (32)`, `trusted_enclaves (N * 2,593 B)`,
/// `attestations (M * 4,764 B)`. Answers `0` with `max_epoch (8, LE)` or `1` with UTF-8 reason.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn snap2_verify_quorum_floor(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| match verify_snap2_quorum_floor(req)? {
        Ok(max_epoch) => Ok((0, max_epoch.to_le_bytes().to_vec())),
        Err(reason) => Ok((1, reason.into_bytes())),
    })
}

/// Rust twin of [`snap2_verify_quorum_floor`]: `Ok(Err(reason))` when verification fails.
pub fn verify_snap2_quorum_floor(req: &[u8]) -> Result<Result<u64, String>, String> {
    let mut f = Fields(req);
    let chan_nym = f.array::<32>("chan_nym")?;
    let challenge_nonce = f.array::<32>("challenge_nonce")?;
    let enclaves = decode_quorum_enclaves(f.next()?)?;
    let attestations = decode_quorum_attestations(f.next()?)?;
    f.finish()?;
    Ok(chan::verify_quorum_floor(
        &chan_nym,
        &challenge_nonce,
        &enclaves,
        &attestations,
    ))
}

/// Phase 1 of `BeltLatch`-sealed `DRGSNAP2` on the active WASM session (using pinned enclaves and
/// vault-minted single-use floor challenge nonce).
/// Fields: `channel_pda (32)`, `epoch (8 LE)`, `seq (8 LE)`, `cum_fee (8 LE)`, `mmr_root (32)`,
/// `steering_hash (32)`, `kv_hash (32)`, `prev_tag (32)`, `floor_quotes (M * 4,764 B)`,
/// `floor_chain_settled_seq (8 LE)`, `fresh_retry_salt (32)`.
/// Answers `0` with packed fields `chan_nym (32)`, `epoch (8 LE)`, `msg_digest (32)`,
/// `retry_salt (32)`, `aead_nonce (12)`, `sealed_belt_latched (193)`, `floor_quorum (8 LE)`,
/// `was_idempotent_retry (1)`, or `1` with UTF-8 rejection reason.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn snap2_begin_attempt(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        session::<()>(|s| match begin_snap2_attempt_req(s, req)? {
            Ok((chan_nym, out)) => {
                record_module_belt(chan_nym, s.belt_state_by_nym(&chan_nym));
                Ok((0, out))
            }
            Err(why) => Ok((1, why.into_bytes())),
        })
    })
}

/// Rust twin of [`snap2_begin_attempt`].
pub fn begin_snap2_attempt_req(
    s: &mut chan::Session,
    req: &[u8],
) -> Result<Result<([u8; 32], Vec<u8>), String>, String> {
    let mut f = Fields(req);
    let channel_pda = f.array::<32>("channel_pda")?;
    let epoch = le64(f.next()?, "epoch")?;
    let seq = le64(f.next()?, "seq")?;
    let cum_fee = le64(f.next()?, "cum_fee")?;
    let mmr_root = f.array::<32>("mmr_root")?;
    let steering_hash = f.array::<32>("steering_hash")?;
    let kv_hash = f.array::<32>("kv_hash")?;
    let prev_tag = f.array::<32>("prev_tag")?;
    let floor_quotes = decode_quorum_attestations(f.next()?)?;
    let floor_chain_settled_seq = le64(f.next()?, "floor_chain_settled_seq")?;
    let fresh_retry_salt = f.array::<32>("fresh_retry_salt")?;
    f.finish()?;
    let _ = sync_session_belt(s, &channel_pda);
    Ok(s.begin_snap2_attempt(
        &channel_pda,
        epoch,
        seq,
        cum_fee,
        &mmr_root,
        &steering_hash,
        &kv_hash,
        &prev_tag,
        &floor_quotes,
        floor_chain_settled_seq,
        fresh_retry_salt,
    )
    .map(|att| {
        let ep_b = att.epoch.to_le_bytes();
        let fl_b = att.floor_quorum.to_le_bytes();
        let retry_b = [u8::from(att.was_idempotent_retry)];
        (
            att.chan_nym,
            pack_fields(&[
                &att.chan_nym,
                &ep_b,
                &att.msg_digest,
                &att.retry_salt,
                &att.aead_nonce,
                &att.belt_latched,
                &fl_b,
                &retry_b,
            ]),
        )
    }))
}

/// Phase 2 of `BeltLatch`-sealed `DRGSNAP2` on the active WASM session (using pinned enclaves and
/// vault-minted single-use commit challenge nonce).
/// Fields: `channel_pda (32)`, `epoch (8 LE)`, `msg_digest (32)`, `commit_quotes (M * 4,764 B)`.
/// Answers `0` with authenticated `DRGBLT2` idle bytes (`117 B`) or `1` with UTF-8 rejection reason.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn snap2_commit_attempt(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        session::<()>(|s| match commit_snap2_attempt_req(s, req)? {
            Ok((chan_nym, idle)) => {
                record_module_belt(chan_nym, s.belt_state_by_nym(&chan_nym));
                Ok((0, idle))
            }
            Err(why) => Ok((1, why.into_bytes())),
        })
    })
}

/// Rust twin of [`snap2_commit_attempt`].
pub fn commit_snap2_attempt_req(
    s: &mut chan::Session,
    req: &[u8],
) -> Result<Result<([u8; 32], Vec<u8>), String>, String> {
    let mut f = Fields(req);
    let channel_pda = f.array::<32>("channel_pda")?;
    let epoch = le64(f.next()?, "epoch")?;
    let msg_digest = f.array::<32>("msg_digest")?;
    let commit_quotes = decode_quorum_attestations(f.next()?)?;
    f.finish()?;
    let nym = sync_session_belt(s, &channel_pda);
    Ok(s.commit_snap2_attempt(&channel_pda, epoch, &msg_digest, &commit_quotes)
        .map(|idle| (nym.unwrap_or([0u8; 32]), idle)))
}

/// Verify a serialized anonymous Merkle-pool `DRGDEL02` v3 [`PoolDelegationBundle`] against
/// pinned `(expected_depth, expected_pool_id)`.
/// Fields: `expected_depth (1)`, `expected_pool_id (32)`, `bundle`.
/// Answers `0` with packed fields `tier (1)`, `rp_id`, `origin`, `depth (1)`, `pool_id (32)`,
/// `pool_root (32)`, `channel_pda (32)`, `ticket_nonce (32)`, `chan_nym (32)`, `nullifier (32)`,
/// `pk_chan (32)`, `epoch (8, LE)`, `spend_cap (8, LE)`, `expiry_epoch (8, LE)`, `voucher (184 or empty)`,
/// or `1` with a UTF-8 rejection reason.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn pool_delegation_bundle_verify(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| match verify_pool_delegation_bundle(req)? {
        Ok(summary) => Ok((0, summary)),
        Err(reason) => Ok((1, reason.into_bytes())),
    })
}

/// Rust twin of [`pool_delegation_bundle_verify`]: `Ok(Err(reason))` when verification fails.
pub fn verify_pool_delegation_bundle(req: &[u8]) -> Result<Result<Vec<u8>, String>, String> {
    let mut f = Fields(req);
    let [depth_byte] = f.array::<1>("expected_depth")?;
    let expected_depth = usize::from(depth_byte);
    let expected_pool_id = f.array::<32>("expected_pool_id")?;
    let raw_bundle = f.next()?;
    f.finish()?;
    let bundle = match PoolDelegationBundle::from_bytes(raw_bundle) {
        Ok(b) => b,
        Err(e) => return Ok(Err(format!("{e:?}"))),
    };
    if bundle.base != BASE {
        return Ok(Err("pool bundle base does not match pinned statement base".into()));
    }
    if bundle.cdj_len == 0 || bundle.cdj_len > panzk_passkey::glue_gen::MAX_CDJ_LEN {
        return Ok(Err("pool bundle cdj_len out of supported bounds".into()));
    }
    if let Err(reason) = delegation_statement_policy(bundle.require_uv, bundle.stored_sign_count) {
        return Ok(Err(reason.into()));
    }
    match bundle.verify(expected_depth, &expected_pool_id) {
        Ok(voucher_opt) => {
            let ptag = [bundle.profile.tag()];
            let depth_b = [bundle.pool.depth as u8];
            let epoch_b = bundle.epoch.to_le_bytes();
            let spend_b = bundle.scope.spend_cap.to_le_bytes();
            let exp_b = bundle.scope.expiry_epoch.to_le_bytes();
            let vp_b = voucher_opt.map(|vb| vb.encode().to_vec()).unwrap_or_default();
            Ok(Ok(pack_fields(&[
                &ptag,
                &bundle.rp_id,
                bundle.origin.as_bytes(),
                &depth_b,
                &bundle.pool.pool_id,
                &bundle.pool.pool_root,
                &bundle.pool.channel_pda,
                &bundle.pool.ticket_nonce,
                &bundle.pool.chan_nym,
                &bundle.pool.nullifier,
                &bundle.pk_chan,
                &epoch_b,
                &spend_b,
                &exp_b,
                &vp_b,
                &bundle.pool.pq_key_id,
            ])))
        }
        Err(e) => Ok(Err(format!("{e:?}"))),
    }
}

// =================================================================================================
// Dual FaceID-to-Chain Post-Quantum `WebAuthn prf` Custody (`FaceIdPrfCustody`) WASM ABI
// =================================================================================================

static PRF_CUSTODY: Mutex<Option<chan::FaceIdPrfCustody>> = Mutex::new(None);

fn with_prf_custody(
    f: impl FnOnce(&chan::FaceIdPrfCustody) -> Result<(i32, Vec<u8>), String>,
) -> Result<(i32, Vec<u8>), String> {
    let guard = PRF_CUSTODY.lock().expect("prf_custody");
    let c = guard
        .as_ref()
        .ok_or_else(|| "PRF custody is locked: call prf_custody_open first".to_string())?;
    f(c)
}

/// Derive consecutive `WebAuthn prf` `evalByCredential` salts (`first = epoch`, `second = epoch + 1`).
/// Fields: `rp_id`, `epoch (8 LE)`. Answers `0` with `first (32) || second (32)`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn prf_rotation_salts(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let rp_id = f.next()?;
        let epoch = le64(f.next()?, "epoch")?;
        f.finish()?;
        let rp = std::str::from_utf8(rp_id).map_err(|_| "invalid RP ID encoding".to_string())?;
        let rp = panzk_passkey::prf_custody::canonical_rp_id(rp).map_err(|e| format!("{e:?}"))?;
        let salts = chan::PrfRotationSalts::for_epoch(rp.as_bytes(), epoch).map_err(|e| format!("{e:?}"))?;
        let mut out = Vec::with_capacity(64);
        out.extend_from_slice(&salts.first);
        out.extend_from_slice(&salts.second);
        Ok((0, out))
    })
}

/// Unlock the 100% post-quantum `TurboSHAKE256` + FIPS 203 `ML-KEM-1024` custody hierarchy in WASM
/// linear memory from one 32-byte `WebAuthn prf` (`CTAP2 hmac-secret`) output (zero IndexedDB
/// mnemonics).
/// Fields: `prf_secret (32)`. Answers `0` with packed `pk_prf (32)`, `dir_id (32)`, `ek_1024 (1,568)`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn prf_custody_open(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let prf_secret = f.array::<32>("prf_secret")?;
        f.finish()?;
        match open_prf_custody_bytes(prf_secret) {
            Ok((custody, packed)) => {
                *PRF_CUSTODY.lock().expect("prf_custody") = Some(custody);
                Ok((0, packed))
            }
            Err(why) => Ok((1, why.into_bytes())),
        }
    })
}

/// Rust twin of [`prf_custody_open`].
pub fn open_prf_custody_bytes(
    prf_secret: [u8; 32],
) -> Result<(chan::FaceIdPrfCustody, Vec<u8>), String> {
    let custody = chan::FaceIdPrfCustody::from_prf_secret(prf_secret)
        .map_err(|e| format!("{e:?}"))?;
    let pk_prf = custody.pk_prf();
    let dir_id = custody.dir_id();
    let ek = custody.mlkem1024_encapsulation_key();
    let packed = pack_fields(&[&pk_prf, &dir_id, ek]);
    Ok((custody, packed))
}

/// Compute the two-branch `DRGPOOL5` `owner_root = TurboSHAKE256("DRGOWN/v1" || pk_prf || guardian_policy_root)`.
/// Fields: `guardian_policy_root (32)`. Answers `0` with `owner_root (32)`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn prf_custody_owner_root(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let guard_root = f.array::<32>("guardian_policy_root")?;
        f.finish()?;
        with_prf_custody(|c| Ok((0, c.owner_root(&guard_root).to_vec())))
    })
}

/// Derive an isolated `32 B` selective audit viewing key for one note commitment `note_cm`.
/// Fields: `note_cm (32)`. Answers `0` with `note_view_key (32)`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn prf_custody_note_view_key(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let note_cm = f.array::<32>("note_cm")?;
        f.finish()?;
        with_prf_custody(|c| Ok((0, c.derive_note_viewing_key(&note_cm).to_vec())))
    })
}

/// Encrypt and MAC-authenticate (`DRGHINT2`, `88 B`) a `32 B` self-recovery action hint bound to
/// `note_cm` (`M2`).
/// Fields: `note_cm (32)`, `nonce (16)`, `payload (32)`. Answers `0` with `88 B` or `1` with error.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn prf_custody_action_hint_seal(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let note_cm = f.array::<32>("note_cm")?;
        let nonce = f.array::<{ chan::ACTION_HINT_NONCE_BYTES }>("nonce")?;
        let payload = f.array::<32>("payload")?;
        f.finish()?;
        with_prf_custody(|c| match c.seal_action_hint_with_nonce(&note_cm, &payload, &nonce) {
            Ok(sealed) => Ok((0, sealed.to_vec())),
            Err(e) => Ok((1, format!("{e:?}").into_bytes())),
        })
    })
}

/// Authenticate and decrypt a `DRGHINT2` (`88 B`) self-recovery action hint bound to `note_cm` (`M2`).
/// Fields: `note_cm (32)`, `sealed_hint (88)`. Answers `0` with `32 B` or `1` with rejection reason.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn prf_custody_action_hint_open(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let note_cm = f.array::<32>("note_cm")?;
        let sealed = f.array::<{ chan::ACTION_HINT_SEALED_LEN }>("sealed_hint")?;
        f.finish()?;
        with_prf_custody(|c| match c.open_action_hint(&note_cm, &sealed) {
            Ok(pt) => Ok((0, pt.to_vec())),
            Err(e) => Ok((1, format!("{e:?}").into_bytes())),
        })
    })
}

/// Decapsulate and authenticate a `DRGDISC2` padded FIPS 203 `ML-KEM-1024` note-discovery envelope.
/// Fields: `envelope_bytes`. Answers `0` with plaintext or `1` with UTF-8 rejection reason.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn prf_custody_discover_open(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let raw = f.next()?;
        f.finish()?;
        with_prf_custody(|c| {
            let env = match chan::NoteDiscoveryEnvelope::decode(raw) {
                Ok(e) => e,
                Err(e) => return Ok((1, format!("{e:?}").into_bytes())),
            };
            match c.open_note_discovery(&env) {
                Ok(pt) => Ok((0, pt.to_vec())),
                Err(e) => Ok((1, format!("{e:?}").into_bytes())),
            }
        })
    })
}

/// Drop and zeroize the active `FaceIdPrfCustody` in WASM linear memory.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn prf_custody_clear(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        Fields(req).finish()?;
        *PRF_CUSTODY.lock().expect("prf_custody") = None;
        *POOL5_VAULT.lock().expect("pool5_vault") = None;
        Ok((0, Vec::new()))
    })
}

// =================================================================================================
// `DRGPOOL5` + `ShieldedCoReceipt` WASM Linear-Memory ABI (`WasmPool5Vault`, `DRGDISC2`, Prover)
// =================================================================================================

static POOL5_VAULT: Mutex<Option<pool5::WasmPool5Vault>> = Mutex::new(None);

fn with_pool5_vault(
    f: impl FnOnce(&pool5::WasmPool5Vault) -> Result<(i32, Vec<u8>), String>,
) -> Result<(i32, Vec<u8>), String> {
    let guard = POOL5_VAULT.lock().expect("pool5_vault");
    let v = guard
        .as_ref()
        .ok_or_else(|| "DRGPOOL5 vault is locked: call pool5_vault_open first".to_string())?;
    f(v)
}

fn solana_tier_from_field(b: &[u8]) -> Result<dsig_solana_wire::pcs::SolanaSecurityTier, String> {
    match b {
        [t] => dsig_solana_wire::pcs::SolanaSecurityTier::from_tag(*t)
            .ok_or_else(|| format!("unknown SolanaSecurityTier tag {t} (expected 1=E80 or 2=S128)")),
        _ => Err("solana tier must be one byte".into()),
    }
}

fn pool5_mode_from_field(b: &[u8]) -> Result<pool5::Pool5DepthMode, String> {
    match b {
        [d] => pool5::Pool5DepthMode::from_depth(usize::from(*d))
            .ok_or_else(|| format!("unsupported DRGPOOL5 depth {d} (expected 2 or 12)")),
        _ => Err("depth must be one byte".into()),
    }
}

fn note_from_preimage_field(b: &[u8], what: &str) -> Result<dreggference_wire::pool5::DrgPool5Note, String> {
    let pre: &[u8; dreggference_wire::pool5::POOL5_NOTE_PREIMAGE_LEN] = b
        .try_into()
        .map_err(|_| format!("{what} must be 135 bytes"))?;
    dreggference_wire::pool5::DrgPool5Note::from_preimage(pre)
        .ok_or_else(|| format!("{what} has invalid DRGPN5 header"))
}

/// Unlock the zeroizing `WasmPool5Vault` in WASM linear memory from one 32-byte `WebAuthn prf`
/// secret and a 32-byte `guardian_policy_root` (`[0; 32]` if none). Never exports `sk_spend`.
/// Fields: `prf_secret (32)`, `guardian_policy_root (32)`.
/// Answers `0` with packed `pk_prf (32)`, `guardian_policy_root (32)`, `owner_root (32)`,
/// `receive_precommit (32)`, `dir_id (32)`, `ek_1024 (1,568)`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn pool5_vault_open(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let prf_secret = f.array::<32>("prf_secret")?;
        let guard_root = f.array::<32>("guardian_policy_root")?;
        f.finish()?;
        match pool5::WasmPool5Vault::open_with_policy_root(prf_secret, guard_root) {
            Ok(vault) => {
                let d = vault.descriptor();
                let out = pack_fields(&[
                    &d.pk_prf,
                    &d.guardian_policy_root,
                    &d.owner_root,
                    &d.receive_precommit,
                    &d.dir_id,
                    &d.ek_1024,
                ]);
                *POOL5_VAULT.lock().expect("pool5_vault") = Some(vault);
                Ok((0, out))
            }
            Err(why) => Ok((1, why.into_bytes())),
        }
    })
}

/// Drop and zeroize the active `WasmPool5Vault`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn pool5_vault_clear(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        Fields(req).finish()?;
        *POOL5_VAULT.lock().expect("pool5_vault") = None;
        Ok((0, Vec::new()))
    })
}

/// Return the pinned `32 B` `dsig-solana-sbf` `vk_digest` of the banked spend key.
/// Fields: `depth (1: 2 or 12)`. Answers `0` with `vk_digest (32)`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn pool5_vk_digest(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let mode = pool5_mode_from_field(f.next()?)?;
        f.finish()?;
        Ok((0, pool5::pool5_spend_vk_digest(mode).to_vec()))
    })
}

/// Encrypt a `135 B` `DrgPool5Note` + `leaf_idx` + optional `app_metadata` into a `DRGDISC1`
/// FIPS 203 `ML-KEM-1024` note-discovery envelope.
/// Fields: `recipient_ek_1024 (1,568)`, `recipient_dir_id (32)`, `note_preimage (135)`,
/// `leaf_idx (8 LE)`, `app_metadata`, `encaps_seed (32)`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn pool5_seal_discovery_memo(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let ek: [u8; 1568] = f.array::<1568>("recipient_ek_1024")?;
        let dir_id = f.array::<32>("recipient_dir_id")?;
        let note = note_from_preimage_field(f.next()?, "note_preimage")?;
        let leaf_idx = le64(f.next()?, "leaf_idx")?;
        let app_metadata = f.next()?;
        let encaps_seed = f.array::<32>("encaps_seed")?;
        f.finish()?;
        match pool5::seal_pool5_discovery_memo(&ek, &dir_id, &note, leaf_idx, app_metadata, &encaps_seed) {
            Ok(env) => Ok((0, env)),
            Err(why) => Ok((1, why.into_bytes())),
        }
    })
}

/// Batch-scan `DRGDISC1` `ML-KEM-1024` note-discovery envelopes against the unlocked `WasmPool5Vault`.
/// Fields: `pool_scope (32)`, `packed_envelopes (length-prefixed sequence of DRGDISC1 envelopes)`.
/// Answers `0` with a length-prefixed sequence of discovered records, each itself packed fields:
/// `memo_index (4 LE)`, `note_preimage (135)`, `leaf_idx (8 LE)`, `commitment (32)`,
/// `nullifier (32)`, `app_metadata`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn pool5_scan_discovery_memos(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let pool_scope = f.array::<32>("pool_scope")?;
        let packed_envs = f.next()?;
        f.finish()?;
        let mut ef = Fields(packed_envs);
        let mut env_slices: Vec<&[u8]> = Vec::new();
        while !ef.0.is_empty() {
            env_slices.push(ef.next()?);
        }
        with_pool5_vault(|v| {
            let found = v.scan_pool5_discovery_memos(&pool_scope, &env_slices);
            let mut records: Vec<Vec<u8>> = Vec::with_capacity(found.len());
            for item in found {
                let idx_b = (item.memo_index as u32).to_le_bytes();
                let pre_b = item.note.preimage();
                let leaf_b = item.leaf_idx.to_le_bytes();
                records.push(pack_fields(&[
                    &idx_b,
                    &pre_b,
                    &leaf_b,
                    &item.commitment,
                    &item.nullifier,
                    &item.app_metadata,
                ]));
            }
            let refs: Vec<&[u8]> = records.iter().map(Vec::as_slice).collect();
            Ok((0, pack_fields(&refs)))
        })
    })
}

/// Synthesize a `2-in / 3-out` `DRGPOOL5` `pool5SpendCircuit` witness (`d = 2` or `d = 12`) inside
/// WASM linear memory using the unlocked `WasmPool5Vault`'s `sk_spend`, generate the
/// `dsig-solana-wire` HVZK proof (`Everyday80` or `Standard128`), and self-verify locally before
/// returning.
///
/// Fields: `depth (1)`, `tier (1)`, `pool_root (32)`, `pool_scope (32)`, `tx_asset_id (32)`,
/// `in0_preimage (135)`, `in0_is_dummy (1)`, `in0_leaf_idx (8 LE)`, `in0_path (depth * 97)`,
/// `in1_preimage (135)`, `in1_is_dummy (1)`, `in1_leaf_idx (8 LE)`, `in1_path (depth * 97)`,
/// `out0_preimage (135)`, `out1_preimage (135)`, `out2_preimage (135)`, `pub_out (8 LE)`,
/// `binding (32)`, `entropy (32)`.
///
/// Answers `0` with packed `vk_digest (32)`, `statements_root (32)`, `nf0 (32)`, `nf1 (32)`,
/// `cm_out0 (32)`, `cm_out1 (32)`, `cm_out2 (32)`, `pub_asset (32)`, `proof_bytes`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn pool5_prove_spend(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let mode = pool5_mode_from_field(f.next()?)?;
        let tier = solana_tier_from_field(f.next()?)?;
        let pool_root = f.array::<32>("pool_root")?;
        let pool_scope = f.array::<32>("pool_scope")?;
        let tx_asset_id = f.array::<32>("tx_asset_id")?;
        let in0_note = note_from_preimage_field(f.next()?, "in0_preimage")?;
        let in0_dummy = match f.next()? {
            [0] => false,
            [1] => true,
            _ => return Err("in0_is_dummy must be 0 or 1".into()),
        };
        let in0_leaf = le64(f.next()?, "in0_leaf_idx")?;
        let in0_path = pool5::decode_quad_path(f.next()?, mode.depth())?;
        let in1_note = note_from_preimage_field(f.next()?, "in1_preimage")?;
        let in1_dummy = match f.next()? {
            [0] => false,
            [1] => true,
            _ => return Err("in1_is_dummy must be 0 or 1".into()),
        };
        let in1_leaf = le64(f.next()?, "in1_leaf_idx")?;
        let in1_path = pool5::decode_quad_path(f.next()?, mode.depth())?;
        let out0 = note_from_preimage_field(f.next()?, "out0_preimage")?;
        let out1 = note_from_preimage_field(f.next()?, "out1_preimage")?;
        let out2 = note_from_preimage_field(f.next()?, "out2_preimage")?;
        let pub_out = le64(f.next()?, "pub_out")?;
        let binding = f.array::<32>("binding")?;
        let entropy = f.array::<32>("entropy")?;
        f.finish()?;

        let spend_req = pool5::Pool5SpendRequest {
            mode,
            tier,
            pool_root,
            pool_scope,
            tx_asset_id,
            inputs: [
                pool5::Pool5VaultInput {
                    note: in0_note,
                    is_dummy: in0_dummy,
                    leaf_idx: in0_leaf,
                    path: in0_path,
                },
                pool5::Pool5VaultInput {
                    note: in1_note,
                    is_dummy: in1_dummy,
                    leaf_idx: in1_leaf,
                    path: in1_path,
                },
            ],
            outputs: [out0, out1, out2],
            pub_out,
            binding,
        };
        with_pool5_vault(|v| match v.prove_spend(&spend_req, &entropy) {
            Ok(bundle) => Ok((
                0,
                pack_fields(&[
                    &bundle.vk_digest,
                    &bundle.statements_root,
                    &bundle.statement.nf0,
                    &bundle.statement.nf1,
                    &bundle.statement.cm_out[0],
                    &bundle.statement.cm_out[1],
                    &bundle.statement.cm_out[2],
                    &bundle.statement.pub_asset,
                    &bundle.proof_bytes,
                ]),
            )),
            Err(why) => Ok((1, why.into_bytes())),
        })
    })
}

/// Locally verify a `DRGPOOL5` `dsig-solana-wire` HVZK proof against `statement` and the pinned
/// banked spend VK, refusing any `tier < min_tier` downgrade.
///
/// Fields: `depth (1)`, `tier (1)`, `min_tier (1)`, `pool_root (32)`, `pool_scope (32)`,
/// `nf0 (32)`, `nf1 (32)`, `cm_out0 (32)`, `cm_out1 (32)`, `cm_out2 (32)`, `pub_asset (32)`,
/// `pub_out (8 LE)`, `binding (32)`, `proof_bytes`.
/// Answers `0` (empty) on accept, `1` with UTF-8 reason on reject.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn pool5_verify_spend(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let mode = pool5_mode_from_field(f.next()?)?;
        let tier = solana_tier_from_field(f.next()?)?;
        let min_tier = solana_tier_from_field(f.next()?)?;
        let stmt = dreggference_wire::pool5::Pool5SpendPublic {
            pool_root: f.array::<32>("pool_root")?,
            pool_scope: f.array::<32>("pool_scope")?,
            nf0: f.array::<32>("nf0")?,
            nf1: f.array::<32>("nf1")?,
            cm_out: [
                f.array::<32>("cm_out0")?,
                f.array::<32>("cm_out1")?,
                f.array::<32>("cm_out2")?,
            ],
            pub_asset: f.array::<32>("pub_asset")?,
            pub_out: le64(f.next()?, "pub_out")?,
            binding: f.array::<32>("binding")?,
        };
        let proof_bytes = f.next()?;
        f.finish()?;
        match pool5::verify_pool5_proof(mode, &stmt, tier, min_tier, proof_bytes) {
            Ok(_) => Ok((0, Vec::new())),
            Err(why) => Ok((1, why.into_bytes())),
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One host `rng_seed` reused for two different requests, or for the same request twice in
    /// one instance, never yields the same prover seed.
    #[test]
    fn the_prover_seed_depends_on_the_whole_request_and_the_proof_counter() {
        let rng_seed = [3u8; 32];
        let request = |signature: &[u8]| -> Vec<u8> {
            let mut req = b"statement".to_vec();
            req.extend_from_slice(signature);
            req.extend_from_slice(&rng_seed);
            req
        };
        let first = prover_seed(&request(b"assertion one"), 0);
        assert_eq!(first, prover_seed(&request(b"assertion one"), 0));
        assert_ne!(first, prover_seed(&request(b"assertion two"), 0));
        assert_ne!(first, prover_seed(&request(b"assertion one"), 1));
        assert_ne!(first, rng_seed);
    }

    #[test]
    fn a_delegation_statement_must_require_uv_and_a_zero_stored_count() {
        assert_eq!(delegation_statement_policy(true, 0), Ok(()));
        assert!(delegation_statement_policy(false, 0).is_err());
        assert!(delegation_statement_policy(true, 1).is_err());
    }

    #[test]
    fn wasm_session_and_prf_custody_roundtrip_end_to_end() {
        let prf = [0x6Au8; 32];
        let mut sess = chan::Session::new(3, [0x17u8; 32]).unwrap();
        let _wrapped = sess.open(&prf, [0x22u8; 12]);
        let custody = sess.prf_custody().expect("session_open unlocks FaceIdPrfCustody");

        let (direct, packed) = open_prf_custody_bytes(prf).unwrap();
        assert_eq!(custody.pk_prf(), direct.pk_prf());
        assert_eq!(custody.dir_id(), direct.dir_id());
        assert_eq!(
            custody.mlkem1024_encapsulation_key(),
            direct.mlkem1024_encapsulation_key()
        );
        // Unpack packed fields: pk_prf (32), dir_id (32), ek_1024 (1,568).
        let mut f = Fields(&packed);
        assert_eq!(f.array::<32>("pk_prf").unwrap(), direct.pk_prf());
        assert_eq!(f.array::<32>("dir_id").unwrap(), direct.dir_id());
        assert_eq!(f.next().unwrap(), direct.mlkem1024_encapsulation_key());
        f.finish().unwrap();

        // Streaming DTIK0001 tab rooted purely in sk_payword works inside Session.
        let tab_id = [0x44u8; 32];
        let allow_id = [0x55u8; 32];
        let chain_id = [0x66u8; 32];
        let pay_root = sess.init_prf_tab(tab_id, allow_id, chain_id, 8, 100).unwrap();
        let frame = sess.emit_tab_tick(&tab_id, 1).unwrap();
        assert_eq!(chan::payword_iterate(&tab_id, &chain_id, frame.preimage, 1), pay_root);

        // ML-KEM-1024 note discovery roundtrip via direct custody.
        let env = chan::seal_note_discovery_with_host_entropy(
            direct.mlkem1024_encapsulation_key(),
            &direct.dir_id(),
            b"DRGPN5:note_discovery_ok",
            &[0x88u8; 32],
        )
        .unwrap();
        assert_eq!(
            direct.open_note_discovery(&env).unwrap().as_slice(),
            b"DRGPN5:note_discovery_ok"
        );
    }
}
