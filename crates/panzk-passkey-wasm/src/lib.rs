//! `panzk-passkey` for the browser: register a credential commitment, prove a live WebAuthn
//! assertion in zero knowledge, and verify the proof, all in WebAssembly.
//!
//! The ABI is plain linear memory so the page needs no glue generator and no JavaScript
//! cryptography. The host calls [`pz_alloc`], copies one packed request in, calls an entry point,
//! reads the answer through [`pz_result_ptr`] and [`pz_result_len`], and frees the request.
//!
//! A request is a run of fields, each a 4-byte little-endian length followed by that many bytes.
//! Every entry point (and its Rust twin [`register`], [`prove`], [`verify`]) returns `0` on success (the answer is its output bytes), `1` when
//! [`verify_webauthn_proof`] rejects the proof, and a negative number on a malformed request or a
//! statement that does not fit (the answer is a UTF-8 message). The 32-byte `rng_seed` is the only
//! randomness: the host fills it from `crypto.getRandomValues`.
//!
//! * [`register_credential_commitment`]: `qx`, `qy`, `blind` give `cose_key (77) || commitment (32)`
//!   where `commitment = SHA-256(cose_key || blind)`.
//! * [`prove_webauthn_assertion`]: `tier (1: 0 Everyday80, 1 Standard128)`, `rp_id`, `origin`,
//!   `challenge`, `pubkey_xy (64)`, `auth_data (37)`, `client_data_json (up to 512)`, `der_sig`,
//!   `rng_seed (32)`, `blind (32)`, `policy (1: bit 0 requires user verification)`,
//!   `stored_sign_count (4, LE)` give the proof bytes.
//! * [`verify_webauthn_proof`]: `tier`, `rp_id`, `origin`, `challenge`, `key_commitment (32)`,
//!   `policy`, `stored_sign_count`, `cdj_len (4, LE)`, `proof`.
//!
//! # Session keys from one passkey tap
//!
//! The same module holds the channel signer and memory vault of [`chan`], reached through
//! [`chan_new`], [`chan_challenge`], [`delegation_challenge_for`], [`session_open`], [`session_restore`], [`chan_sign_state`],
//! [`chan_sign_loop`], [`chan_verify`], [`vault_seal`], [`vault_open`] and [`chan_clear`]. Secrets
//! stay in linear memory; each call returns `0` with its answer in the result buffer, `1` when
//! authentication fails, and a negative number on a malformed request.
#![deny(warnings)]

pub mod chan;

use std::sync::Mutex;

use dsig_realcrypto::sha256::sha256;
use panzk_passkey::statement::{Assertion, COSE_CONSTANTS, COSE_KEY_LEN, COSE_X, COSE_Y, Statement};
use panzk_passkey::zk_passkey::{PasskeyProfile, ZkPasskeySystem, ZkSpinePasskeyProof};

/// Where the program's memory starts in every statement this module builds.
const BASE: u64 = 1 << 20;

static RESULT: Mutex<Vec<u8>> = Mutex::new(Vec::new());

fn set_result(bytes: Vec<u8>) {
    *RESULT.lock().expect("result buffer") = bytes;
}

fn fail(code: i32, message: impl Into<String>) -> i32 {
    set_result(message.into().into_bytes());
    code
}

/// Allocate `len` bytes of linear memory for the host to fill.
#[unsafe(no_mangle)]
pub extern "C" fn pz_alloc(len: usize) -> *mut u8 {
    let mut v = Vec::<u8>::with_capacity(len.max(1));
    let p = v.as_mut_ptr();
    std::mem::forget(v);
    p
}

/// Free a buffer from [`pz_alloc`].
///
/// # Safety
/// `ptr` must come from `pz_alloc(len)` with the same `len`, and not have been freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn pz_free(ptr: *mut u8, len: usize) {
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

fn le32(b: &[u8], what: &str) -> Result<u32, String> {
    Ok(u32::from_le_bytes(b.try_into().map_err(|_| format!("{what} must be 4 bytes"))?))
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

/// An ASN.1 DER `ECDSA-Sig-Value` (`SEQUENCE { INTEGER r, INTEGER s }`) as two 32-byte numbers.
fn der_signature(der: &[u8]) -> Result<([u8; 32], [u8; 32]), String> {
    fn len(b: &[u8]) -> Option<(usize, &[u8])> {
        let (&first, rest) = b.split_first()?;
        if first < 0x80 {
            return Some((first as usize, rest));
        }
        let n = (first & 0x7F) as usize;
        if n == 0 || n > 2 || rest.len() < n {
            return None;
        }
        Some((rest[..n].iter().fold(0usize, |a, &x| (a << 8) | x as usize), &rest[n..]))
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
        while v.len() > 1 && v[0] == 0 {
            v = &v[1..];
        }
        if v.len() > 32 {
            return None;
        }
        let mut out = [0u8; 32];
        out[32 - v.len()..].copy_from_slice(v);
        Some((out, rest))
    }
    let bad = || "the signature is not a DER ECDSA-Sig-Value".to_string();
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

fn statement(
    rp_id: &[u8],
    origin: &[u8],
    challenge: &[u8],
    key_commitment: [u8; 32],
    stored_sign_count: u32,
    require_uv: bool,
    cdj_len: usize,
) -> Result<Statement, String> {
    Ok(Statement {
        base: BASE,
        rp_id: rp_id.to_vec(),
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

/// The body of [`prove_webauthn_assertion`].
pub fn prove(req: &[u8]) -> Result<Vec<u8>, String> {
    {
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
        let cose = cose_key(xy[..32].try_into().unwrap(), xy[32..].try_into().unwrap());
        let stmt = statement(rp_id, origin, challenge, commitment(&cose, &blind), stored, require_uv, cdj.len())?;
        let assertion = Assertion { auth_data, client_data_json: cdj, cose_key: cose, blind, sig_r, sig_s };
        let sys = ZkPasskeySystem::new(&stmt).map_err(|e| format!("{e:?}"))?;
        let proof = sys.prove_spine_with_profile(&stmt, &assertion, profile, seed).map_err(|e| format!("{e:?}"))?;
        Ok(proof.to_bytes())
    }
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
    {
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
}

// ---------------------------------------------------------------------------------------------
// Channel session and vault entry points
// ---------------------------------------------------------------------------------------------

static SESSION: Mutex<Option<chan::Session>> = Mutex::new(None);

fn session<T>(f: impl FnOnce(&mut chan::Session) -> Result<(i32, Vec<u8>), String>) -> Result<(i32, Vec<u8>), String>
where
    T: Sized,
{
    let mut guard = SESSION.lock().expect("session");
    let s = guard.as_mut().ok_or("no open session: call chan_new first")?;
    f(s)
}

fn le64(b: &[u8], what: &str) -> Result<u64, String> {
    Ok(u64::from_le_bytes(b.try_into().map_err(|_| format!("{what} must be 8 bytes"))?))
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
        let s = chan::Session::new(epoch, seed);
        let pk = s.public().to_vec();
        *SESSION.lock().expect("session") = Some(s);
        Ok((0, pk))
    })
}

/// `pk_chan (32)`, `epoch (8, LE)`: the delegation challenge for any key, without a session.
/// A returning user's page computes it before the tap from the stored public key.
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
        f.finish()?;
        Ok((0, chan::delegation_challenge(&pk, epoch).to_vec()))
    })
}

/// No fields: the WebAuthn challenge delegating the current `pk_chan`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn chan_challenge(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        Fields(req).finish()?;
        session::<()>(|s| Ok((0, s.challenge().to_vec())))
    })
}

/// `prf (32)`, `nonce (12)`: derive the vault key and answer the wrapped channel key
/// (`nonce || ciphertext || tag`, `60` bytes).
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

/// `prf (32)`, `epoch (8, LE)`, `pk_chan (32)`, `wrapped`: reopen a wrapped channel key; answers
/// `pk_chan`, or `1` when it does not authenticate.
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
        Ok(match chan::Session::restore(&prf, epoch, &pk, wrapped) {
            Some(s) => {
                *SESSION.lock().expect("session") = Some(s);
                (0, pk.to_vec())
            }
            None => (1, b"the wrapped channel key does not authenticate".to_vec()),
        })
    })
}

/// `channel (32)`, `seq (8)`, `cum_fee (8)`, `mmr_root (32)`, `receipt_leaf (32)`: answers the
/// `127`-byte state message followed by the `64`-byte Ed25519 signature.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn chan_sign_state(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let channel = f.array::<32>("channel")?;
        let seq = le64(f.next()?, "seq")?;
        let cum_fee = le64(f.next()?, "cum_fee")?;
        let root = f.array::<32>("mmr_root")?;
        let leaf = f.array::<32>("receipt_leaf")?;
        f.finish()?;
        session::<()>(|s| {
            let (msg, sig) = s.sign_state(&channel, seq, cum_fee, &root, &leaf);
            let mut out = msg.to_vec();
            out.extend_from_slice(&sig);
            Ok((0, out))
        })
    })
}

/// `channel (32)`, `count (4, LE)`: sign `count` consecutive states (`seq = 1..=count`,
/// `cum_fee = seq`) and answer the last signature. For timing the signer without call overhead.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn chan_sign_loop(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let channel = f.array::<32>("channel")?;
        let count = le32(f.next()?, "count")?;
        f.finish()?;
        session::<()>(|s| {
            let mut last = [0u8; 64];
            for seq in 1..=u64::from(count) {
                last = s.sign_state(&channel, seq, seq, &[0; 32], &[0; 32]).1;
            }
            Ok((0, last.to_vec()))
        })
    })
}

/// `pk (32)`, `message`, `signature (64)`: `0` when the signature verifies, else `1`.
///
/// # Safety
/// `ptr..ptr + len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn chan_verify(ptr: *const u8, len: usize) -> i32 {
    // SAFETY: forwarded from this function's contract.
    let req = unsafe { request(ptr, len) };
    run(|| {
        let mut f = Fields(req);
        let pk = f.array::<32>("pk")?;
        let msg = f.next()?;
        let sig = f.array::<64>("signature")?;
        f.finish()?;
        Ok(if chan::verify_state(&pk, msg, &sig) { (0, Vec::new()) } else { (1, b"bad signature".to_vec()) })
    })
}

/// `nonce (12)`, `aad`, `plaintext`: answers `nonce || ciphertext || tag`.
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
        session::<()>(|s| s.vault_seal(nonce, aad, pt).map(|b| (0, b)).ok_or_else(|| "vault is locked: call session_open".into()))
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

/// No fields: drop the session and its keys.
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
        Ok((0, Vec::new()))
    })
}
