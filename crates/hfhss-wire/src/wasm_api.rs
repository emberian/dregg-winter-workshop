// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Compact `wasm32-unknown-unknown` C-ABI surface exported by `hfhss-wire` for both
//! `hfhss/docs/verifier.js` and `dreggference/docs/crypto.js` (zero JS BigInt crypto ports).

#![allow(clippy::missing_safety_doc, clippy::too_many_arguments)]

use alloc::alloc::{alloc, dealloc, Layout};
use alloc::vec::Vec;
use core::cell::RefCell;
use core::slice;

use sha2::{Digest as Sha2Digest, Sha256, Sha512};

use crate::col_dispute::{ptq1_0_encode, ptq1_0_trit, ptq1_block_leaf_hash, PTQ1_BLOCK_BYTES, TILE};
use crate::ed25519_strict::{
    ed25519_is_on_curve, ed25519_keypair_from_seed, ed25519_pk_to_montgomery, ed25519_sign,
    verify_ed25519_strict, x25519_mul, x25519_public_key,
};
use crate::erasure::{ErasureReceipt, ErasureReject, ErasureScope};
use crate::fp61::Prime;
use crate::keccak::{
    keccak_p12, keccak_perm_count, node_hash, reset_keccak_perm_count, turboshake256, Digest,
    TurboShake256,
};
use crate::pouw::settlement::{operand_digest_seq, settle_q5_lift_detailed, Q5SettleError};
use crate::pouw::{
    block_admissible_detailed, decode_ptq1_block_mod_p, decode_ptq1_slice_int8,
    noised_subtile_mod_p_with_attempts, rank_mod_p, single_ticket, strip_leaf_hash, DigestMode,
    Header, WinningTileProof,
};
use crate::zc::{
    ct_leaf_digest, derive_fixed_seed, exact_int_gemm_seq, expand_lwe_a_seq, expand_rlwe_a,
    q5_product_seq, settle_mask_seq, signed_digits, upload_row_digest_seq, NegacyclicNtt, ZcError,
    ZcHintNttCore, ZcLayerParams, ZcPad, ZcParams, ZcPending, ZcQuery, ZcReject, ZcResponse,
    ZcSessionCore,
};

// wasm32-unknown-unknown is single-threaded; wrap mutable module state safely for core.
struct WasmCell<T>(RefCell<T>);
unsafe impl<T> Sync for WasmCell<T> {}

static RESULT_BUF: WasmCell<Vec<u8>> = WasmCell(RefCell::new(Vec::new()));
static ZC_HINTS: WasmCell<Vec<Option<ZcHintNttCore>>> = WasmCell(RefCell::new(Vec::new()));
static ZC_SESSIONS: WasmCell<Vec<Option<ZcSessionCore>>> = WasmCell(RefCell::new(Vec::new()));

fn set_result(bytes: Vec<u8>) -> usize {
    let len = bytes.len();
    *RESULT_BUF.0.borrow_mut() = bytes;
    len
}

// -------------------------------------------------------------------------------------------------
// Memory & diagnostics
// -------------------------------------------------------------------------------------------------

#[no_mangle]
pub unsafe extern "C" fn wasm_alloc(len: usize) -> *mut u8 {
    let size = len.max(1);
    let layout = Layout::from_size_align_unchecked(size, 8);
    alloc(layout)
}

#[no_mangle]
pub unsafe extern "C" fn wasm_dealloc(ptr: *mut u8, len: usize) {
    if ptr.is_null() {
        return;
    }
    let size = len.max(1);
    let layout = Layout::from_size_align_unchecked(size, 8);
    dealloc(ptr, layout);
}

#[no_mangle]
pub extern "C" fn wasm_result_ptr() -> *const u8 {
    RESULT_BUF.0.borrow().as_ptr()
}

#[no_mangle]
pub extern "C" fn wasm_result_len() -> usize {
    RESULT_BUF.0.borrow().len()
}

#[no_mangle]
pub extern "C" fn wasm_keccak_perms() -> u64 {
    keccak_perm_count()
}

#[no_mangle]
pub extern "C" fn wasm_reset_keccak_perms() {
    reset_keccak_perm_count();
}

// -------------------------------------------------------------------------------------------------
// Keccak / TurboSHAKE256 / SHA-256 / SHA-512 / Merkle
// -------------------------------------------------------------------------------------------------

#[no_mangle]
pub unsafe extern "C" fn wasm_keccak_p12(st_ptr: *mut u64) {
    let st = &mut *(st_ptr as *mut [u64; 25]);
    keccak_p12(st);
}

#[no_mangle]
pub unsafe extern "C" fn wasm_turboshake256(
    domain: u8,
    data_ptr: *const u8,
    data_len: usize,
    out_ptr: *mut u8,
    out_len: usize,
) {
    let data = if data_len == 0 {
        &[]
    } else {
        slice::from_raw_parts(data_ptr, data_len)
    };
    let out = if out_len == 0 {
        &mut []
    } else {
        slice::from_raw_parts_mut(out_ptr, out_len)
    };
    turboshake256(data, domain, out);
}

#[no_mangle]
pub unsafe extern "C" fn wasm_sha256(data_ptr: *const u8, data_len: usize, out32: *mut u8) {
    let data = if data_len == 0 {
        &[]
    } else {
        slice::from_raw_parts(data_ptr, data_len)
    };
    let d: [u8; 32] = Sha256::digest(data).into();
    slice::from_raw_parts_mut(out32, 32).copy_from_slice(&d);
}

#[no_mangle]
pub unsafe extern "C" fn wasm_sha512(data_ptr: *const u8, data_len: usize, out64: *mut u8) {
    let data = if data_len == 0 {
        &[]
    } else {
        slice::from_raw_parts(data_ptr, data_len)
    };
    let d: [u8; 64] = Sha512::digest(data).into();
    slice::from_raw_parts_mut(out64, 64).copy_from_slice(&d);
}

#[no_mangle]
pub unsafe extern "C" fn wasm_merkle_root(
    leaf32: *const u8,
    mut idx: u64,
    path_ptr: *const u8,
    path_len: usize,
    out32: *mut u8,
) -> u64 {
    let mut acc: Digest = slice::from_raw_parts(leaf32, 32).try_into().unwrap();
    let path = if path_len == 0 {
        &[]
    } else {
        slice::from_raw_parts(path_ptr, path_len)
    };
    for sib in path.chunks_exact(32) {
        let s: &Digest = sib.try_into().unwrap();
        acc = if idx & 1 == 0 {
            node_hash(&acc, s)
        } else {
            node_hash(s, &acc)
        };
        idx >>= 1;
    }
    slice::from_raw_parts_mut(out32, 32).copy_from_slice(&acc);
    idx
}

#[no_mangle]
pub unsafe extern "C" fn wasm_reconstruct_tamper_bc(
    label_ptr: *const u8,
    label_len: usize,
    count: usize,
    out_i64: *mut i64,
) {
    let label = slice::from_raw_parts(label_ptr, label_len);
    let mut h = TurboShake256::new(crate::keccak::ds::SEED);
    h.absorb(label);
    let mut rd = h.reader();
    let out = slice::from_raw_parts_mut(out_i64, count);
    out.fill(0);
    let mut modulus = 1i64;
    for &p in &crate::fp61::PRIMES5 {
        let f = Prime::new(p);
        let inv = f.inv((modulus % p as i64) as u32) as i64;
        let p64 = p as i64;
        for v in out.iter_mut() {
            let r = rd.next_mod(p) as i64;
            let delta = (r + p64 - (*v % p64)) % p64;
            *v += modulus * ((delta * inv) % p64);
        }
        modulus *= p64;
    }
    let h5 = crate::fp61::H5 as i64;
    for v in out.iter_mut() {
        if *v > h5 {
            *v -= modulus;
        }
    }
}

#[no_mangle]
pub unsafe extern "C" fn wasm_field_stream_draws(
    domain: u8,
    msg_ptr: *const u8,
    msg_len: usize,
    mod_p: u32,
    n_mods: usize,
    mods_out: *mut u32,
    below_q: u64,
    n_below: usize,
    below_out: *mut u64,
) {
    let msg = if msg_len == 0 {
        &[]
    } else {
        slice::from_raw_parts(msg_ptr, msg_len)
    };
    let mut h = TurboShake256::new(domain);
    h.absorb(msg);
    let mut rd = h.reader();
    if n_mods > 0 {
        let out = slice::from_raw_parts_mut(mods_out, n_mods);
        for v in out {
            *v = rd.next_mod(mod_p);
        }
    }
    if n_below > 0 {
        let out = slice::from_raw_parts_mut(below_out, n_below);
        for v in out {
            *v = rd.next_below(below_q);
        }
    }
}

// -------------------------------------------------------------------------------------------------
// Ed25519 / X25519 / ErasureReceipt
// -------------------------------------------------------------------------------------------------

#[no_mangle]
pub unsafe extern "C" fn wasm_ed25519_is_on_curve(pk32: *const u8) -> u32 {
    let b: &[u8; 32] = slice::from_raw_parts(pk32, 32).try_into().unwrap();
    u32::from(ed25519_is_on_curve(b))
}

#[no_mangle]
pub unsafe extern "C" fn wasm_ed25519_keypair_from_seed(
    seed32: *const u8,
    pk32_out: *mut u8,
    x25519_sk32_out: *mut u8,
) {
    let seed: &[u8; 32] = slice::from_raw_parts(seed32, 32).try_into().unwrap();
    let (pk, sk) = ed25519_keypair_from_seed(seed);
    slice::from_raw_parts_mut(pk32_out, 32).copy_from_slice(&pk);
    slice::from_raw_parts_mut(x25519_sk32_out, 32).copy_from_slice(&sk);
}

#[no_mangle]
pub unsafe extern "C" fn wasm_ed25519_sign(
    seed32: *const u8,
    msg_ptr: *const u8,
    msg_len: usize,
    sig64_out: *mut u8,
) {
    let seed: &[u8; 32] = slice::from_raw_parts(seed32, 32).try_into().unwrap();
    let msg = if msg_len == 0 {
        &[]
    } else {
        slice::from_raw_parts(msg_ptr, msg_len)
    };
    let sig = ed25519_sign(seed, msg);
    slice::from_raw_parts_mut(sig64_out, 64).copy_from_slice(&sig);
}

#[no_mangle]
pub unsafe extern "C" fn wasm_ed25519_verify_strict(
    pk32: *const u8,
    msg_ptr: *const u8,
    msg_len: usize,
    sig64: *const u8,
) -> u32 {
    let pk: &[u8; 32] = slice::from_raw_parts(pk32, 32).try_into().unwrap();
    let msg = if msg_len == 0 {
        &[]
    } else {
        slice::from_raw_parts(msg_ptr, msg_len)
    };
    let sig: &[u8; 64] = slice::from_raw_parts(sig64, 64).try_into().unwrap();
    u32::from(verify_ed25519_strict(pk, msg, sig).is_ok())
}

#[no_mangle]
pub unsafe extern "C" fn wasm_ed25519_pk_to_montgomery(pk32: *const u8, u32_out: *mut u8) -> u32 {
    let pk: &[u8; 32] = slice::from_raw_parts(pk32, 32).try_into().unwrap();
    match ed25519_pk_to_montgomery(pk) {
        Some(u) => {
            slice::from_raw_parts_mut(u32_out, 32).copy_from_slice(&u);
            1
        }
        None => 0,
    }
}

#[no_mangle]
pub unsafe extern "C" fn wasm_x25519_public_key(sk32: *const u8, pk32_out: *mut u8) {
    let sk: &[u8; 32] = slice::from_raw_parts(sk32, 32).try_into().unwrap();
    let pk = x25519_public_key(sk);
    slice::from_raw_parts_mut(pk32_out, 32).copy_from_slice(&pk);
}

#[no_mangle]
pub unsafe extern "C" fn wasm_x25519_mul(
    sk32: *const u8,
    u32_in: *const u8,
    shared32_out: *mut u8,
) -> u32 {
    let sk: &[u8; 32] = slice::from_raw_parts(sk32, 32).try_into().unwrap();
    let u: &[u8; 32] = slice::from_raw_parts(u32_in, 32).try_into().unwrap();
    match x25519_mul(sk, u) {
        Some(sh) => {
            slice::from_raw_parts_mut(shared32_out, 32).copy_from_slice(&sh);
            1
        }
        None => 0,
    }
}

#[no_mangle]
pub unsafe extern "C" fn wasm_verify_erasure_receipt(
    receipt_ptr: *const u8,
    receipt_len: usize,
    program32: *const u8,
    job_id: u64,
    cust96: *const u8,
    prev96: *const u8,
    settlement_bind: u8,
) -> u32 {
    let raw = slice::from_raw_parts(receipt_ptr, receipt_len);
    let program: [u8; 32] = slice::from_raw_parts(program32, 32).try_into().unwrap();
    let cust_raw = slice::from_raw_parts(cust96, 96);
    let prev_raw = slice::from_raw_parts(prev96, 96);
    let cust: [[u8; 32]; 3] = [
        cust_raw[0..32].try_into().unwrap(),
        cust_raw[32..64].try_into().unwrap(),
        cust_raw[64..96].try_into().unwrap(),
    ];
    let prev: [[u8; 32]; 3] = [
        prev_raw[0..32].try_into().unwrap(),
        prev_raw[32..64].try_into().unwrap(),
        prev_raw[64..96].try_into().unwrap(),
    ];
    let scope = ErasureScope { program, job_id };
    let res = ErasureReceipt::from_bytes(raw).and_then(|r| {
        if settlement_bind != 0 {
            r.verify_settlement(&scope, &cust, &prev)
        } else {
            r.verify(&scope, &cust, &prev)
        }
    });
    match res {
        Ok(()) => 0,
        Err(ErasureReject::MalformedEncoding) => 1,
        Err(ErasureReject::TranscriptBinding) => 2,
        Err(ErasureReject::ValueRelation) => 3,
        Err(ErasureReject::MacRelation) => 4,
        Err(ErasureReject::StateMacCheck) => 5,
        Err(ErasureReject::PrevCommitMismatch) => 6,
        Err(ErasureReject::CustodianMismatch) => 7,
        Err(ErasureReject::InvalidSignature) => 8,
    }
}

// -------------------------------------------------------------------------------------------------
// PTQ1_0 / Dark-PoUW / CBOR / v2 Dual-Prime Settlement
// -------------------------------------------------------------------------------------------------

#[no_mangle]
pub unsafe extern "C" fn wasm_ptq1_trit(blk28: *const u8, e: u32) -> i32 {
    let blk = slice::from_raw_parts(blk28, PTQ1_BLOCK_BYTES);
    ptq1_0_trit(blk, e as usize) as i32
}

#[no_mangle]
pub unsafe extern "C" fn wasm_ptq1_encode_block(
    trits128: *const i8,
    d_f16: u16,
    out28: *mut u8,
) {
    let trits: &[i8; 128] = slice::from_raw_parts(trits128, 128).try_into().unwrap();
    let blk = ptq1_0_encode(trits, d_f16);
    slice::from_raw_parts_mut(out28, PTQ1_BLOCK_BYTES).copy_from_slice(&blk);
}

#[no_mangle]
pub unsafe extern "C" fn wasm_ptq1_block_leaf_hash(
    bl: u32,
    bj: u32,
    blocks_ptr: *const u8,
    q_ptr: *const i8,
    out32: *mut u8,
) {
    let blocks = slice::from_raw_parts(blocks_ptr, TILE * PTQ1_BLOCK_BYTES);
    let q = slice::from_raw_parts(q_ptr, TILE);
    let d = ptq1_block_leaf_hash(bl as usize, bj as usize, blocks, q);
    slice::from_raw_parts_mut(out32, 32).copy_from_slice(&d);
}

#[no_mangle]
pub unsafe extern "C" fn wasm_decode_ptq1_block_mod_p(
    blocks_ptr: *const u8,
    q_ptr: *const i8,
    p: u32,
    out_ptr: *mut u8,
) {
    let blocks = slice::from_raw_parts(blocks_ptr, TILE * PTQ1_BLOCK_BYTES);
    let q = slice::from_raw_parts(q_ptr, TILE);
    let f = Prime::new(p);
    let dec = decode_ptq1_block_mod_p(blocks, q, &f);
    slice::from_raw_parts_mut(out_ptr, TILE * TILE).copy_from_slice(&dec);
}

#[no_mangle]
pub unsafe extern "C" fn wasm_decode_ptq1_slice_int8(
    blocks_ptr: *const u8,
    blocks_len: usize,
    q_ptr: *const i8,
    q_len: usize,
    k: usize,
    n: usize,
    out_ptr: *mut i8,
) -> u32 {
    let blocks = slice::from_raw_parts(blocks_ptr, blocks_len);
    let q = slice::from_raw_parts(q_ptr, q_len);
    match decode_ptq1_slice_int8(blocks, q, k, n) {
        Some(dec) => {
            slice::from_raw_parts_mut(out_ptr, k * n).copy_from_slice(&dec);
            1
        }
        None => 0,
    }
}

#[no_mangle]
pub unsafe extern "C" fn wasm_rank_mod_p(m_ptr: *const u8, r: usize, p: u32) -> usize {
    let m = slice::from_raw_parts(m_ptr, r * r);
    rank_mod_p(m, r, &Prime::new(p))
}

#[no_mangle]
pub unsafe extern "C" fn wasm_block_admissible_detailed(
    block_ptr: *const u8,
    block_len: usize,
    r: usize,
    p: u32,
    out_u32_7: *mut u32,
) -> u32 {
    let block = slice::from_raw_parts(block_ptr, block_len);
    let d = block_admissible_detailed(block, r, &Prime::new(p));
    let out = slice::from_raw_parts_mut(out_u32_7, 7);
    out[0] = d.status as u32;
    out[1] = d.full;
    out[2] = d.min_off;
    out[3] = d.worst_a as u32;
    out[4] = d.worst_b as u32;
    out[5] = d.kron;
    out[6] = d.half;
    u32::from(d.status == 0)
}

#[no_mangle]
pub unsafe extern "C" fn wasm_strip_leaf_hash(
    which: u8,
    t: u32,
    b0: u32,
    b1: u32,
    sub: u32,
    data_ptr: *const u8,
    data_len: usize,
    out32: *mut u8,
) {
    let data = slice::from_raw_parts(data_ptr, data_len);
    let d = strip_leaf_hash(which, t as usize, b0 as usize, b1 as usize, sub as usize, data);
    slice::from_raw_parts_mut(out32, 32).copy_from_slice(&d);
}

#[no_mangle]
pub unsafe extern "C" fn wasm_single_ticket(
    sigma32: *const u8,
    eta: u64,
    root32: *const u8,
    t: u32,
    i: u32,
    l: u32,
    j: u32,
    su: u32,
    sv: u32,
    m_sub256: *const u8,
    dm: u8,
) -> u64 {
    let h = Header {
        sigma: slice::from_raw_parts(sigma32, 32).try_into().unwrap(),
        eta,
        root: slice::from_raw_parts(root32, 32).try_into().unwrap(),
    };
    let sub: &[u8; 256] = slice::from_raw_parts(m_sub256, 256).try_into().unwrap();
    let mode = DigestMode::from_u8(dm).unwrap_or(DigestMode::TurboShake256);
    single_ticket(
        &h,
        t as usize,
        i as usize,
        l as usize,
        j as usize,
        su as usize,
        sv as usize,
        sub,
        mode,
    )
}

#[no_mangle]
pub unsafe extern "C" fn wasm_noised_subtile(
    sigma32: *const u8,
    eta: u64,
    root32: *const u8,
    t: u32,
    i: u32,
    l: u32,
    j: u32,
    su: u32,
    sv: u32,
    r: usize,
    p: u32,
    a_strip: *const u8,
    b_strip: *const u8,
    out256: *mut u8,
    attempts2_out: *mut u32,
) {
    let h = Header {
        sigma: slice::from_raw_parts(sigma32, 32).try_into().unwrap(),
        eta,
        root: slice::from_raw_parts(root32, 32).try_into().unwrap(),
    };
    let a = slice::from_raw_parts(a_strip, 16 * r);
    let b = slice::from_raw_parts(b_strip, r * 16);
    let (got, att) = noised_subtile_mod_p_with_attempts(
        &h,
        t as usize,
        i as usize,
        l as usize,
        j as usize,
        su as usize,
        sv as usize,
        r,
        &Prime::new(p),
        a,
        b,
    );
    slice::from_raw_parts_mut(out256, 256).copy_from_slice(&got);
    if !attempts2_out.is_null() {
        let ao = slice::from_raw_parts_mut(attempts2_out, 2);
        ao[0] = att[0];
        ao[1] = att[1];
    }
}

#[no_mangle]
pub unsafe extern "C" fn wasm_operand_digest_i64(
    tag: u8,
    vals_ptr: *const i64,
    rows: usize,
    cols: usize,
    width: usize,
    out32: *mut u8,
) {
    let vals = slice::from_raw_parts(vals_ptr, rows * cols);
    let d = operand_digest_seq(tag, vals, rows, cols, width, |v| v as u64);
    slice::from_raw_parts_mut(out32, 32).copy_from_slice(&d);
}

#[no_mangle]
pub unsafe extern "C" fn wasm_operand_digest_i8(
    tag: u8,
    vals_ptr: *const i8,
    rows: usize,
    cols: usize,
    out32: *mut u8,
) {
    let vals = slice::from_raw_parts(vals_ptr, rows * cols);
    let d = operand_digest_seq(tag, vals, rows, cols, 1, |v| v as u8 as u64);
    slice::from_raw_parts_mut(out32, 32).copy_from_slice(&d);
}

/// Settles `B_c * W = Y5 + Q5 * Z` via v2 dual-prime `p61^5 x M61^3` Freivalds.
/// Writes `meta_out[0..6] = [ok, err_code, col_l1, z_max, bad_p61_len, bad_m61_len]`,
/// and writes `bad_rows_p61` (`u32 LE`) followed by `bad_rows_m61` (`u32 LE`) to `RESULT_BUF`.
/// Also writes `a_digest (32 B) || w_digest (32 B)` to `digests64_out` if non-null.
#[no_mangle]
pub unsafe extern "C" fn wasm_settle_q5_lift(
    bc_ptr: *const i64,
    bc_len: usize,
    w_ptr: *const i8,
    w_len: usize,
    y5_ptr: *const i64,
    y5_len: usize,
    z_ptr: *const i32,
    z_len: usize,
    t_tok: usize,
    k: usize,
    n: usize,
    ctx32: *const u8,
    meta_out: *mut u64,
    digests64_out: *mut u8,
) -> u32 {
    let bc = if bc_len == 0 { &[] } else { slice::from_raw_parts(bc_ptr, bc_len) };
    let w = if w_len == 0 { &[] } else { slice::from_raw_parts(w_ptr, w_len) };
    let y5 = if y5_len == 0 { &[] } else { slice::from_raw_parts(y5_ptr, y5_len) };
    let z = if z_len == 0 { &[] } else { slice::from_raw_parts(z_ptr, z_len) };
    let ctx: Digest = slice::from_raw_parts(ctx32, 32).try_into().unwrap();
    let meta = slice::from_raw_parts_mut(meta_out, 6);
    meta.fill(0);
    match settle_q5_lift_detailed(bc, w, y5, z, t_tok, k, n, &ctx) {
        Ok(rep) => {
            meta[0] = u64::from(rep.ok);
            meta[1] = 0;
            meta[2] = rep.col_l1;
            meta[3] = rep.z_max;
            meta[4] = rep.bad_rows_p61.len() as u64;
            meta[5] = rep.bad_rows_m61.len() as u64;
            if !digests64_out.is_null() {
                let d = slice::from_raw_parts_mut(digests64_out, 64);
                d[..32].copy_from_slice(&rep.a_digest);
                d[32..].copy_from_slice(&rep.w_digest);
            }
            let mut buf = Vec::with_capacity(4 * (rep.bad_rows_p61.len() + rep.bad_rows_m61.len()));
            for r in rep.bad_rows_p61 {
                buf.extend_from_slice(&(r as u32).to_le_bytes());
            }
            for r in rep.bad_rows_m61 {
                buf.extend_from_slice(&(r as u32).to_le_bytes());
            }
            set_result(buf);
            u32::from(rep.ok)
        }
        Err(e) => {
            meta[0] = 0;
            meta[1] = match e {
                Q5SettleError::InvalidDims => 1,
                Q5SettleError::ShapeMismatch => 2,
                Q5SettleError::WeightOutOfRange => 3,
                Q5SettleError::BcOutOfRange => 4,
                Q5SettleError::Y5OutOfRange => 5,
                Q5SettleError::ZOutOfRange { z_max } => {
                    meta[3] = z_max;
                    6
                }
                Q5SettleError::BoundOverflow => 7,
            };
            set_result(Vec::new());
            0
        }
    }
}

/// Decode a strict deterministic CBOR v2 `WinningTileProof`.
/// On success returns `1` and packs into `RESULT_BUF`:
/// `t(u16) || i(u16) || l(u16) || j(u16) || su(u8) || sv(u8) || m_sub(256) || a_len(u32) || b_len(u32) || pa_len(u32) || pb_len(u32) || a_strip || b_strip || a_path || b_path`.
#[no_mangle]
pub unsafe extern "C" fn wasm_decode_proof_cbor(cbor_ptr: *const u8, cbor_len: usize) -> u32 {
    let raw = if cbor_len == 0 {
        &[]
    } else {
        slice::from_raw_parts(cbor_ptr, cbor_len)
    };
    let Ok(pf) = WinningTileProof::from_deterministic_cbor(raw) else {
        set_result(Vec::new());
        return 0;
    };
    let pa_bytes = pf.a_path.len() * 32;
    let pb_bytes = pf.b_path.len() * 32;
    let mut out = Vec::with_capacity(282 + pf.a_strip.len() + pf.b_strip.len() + pa_bytes + pb_bytes);
    out.extend_from_slice(&pf.t.to_le_bytes());
    out.extend_from_slice(&pf.i.to_le_bytes());
    out.extend_from_slice(&pf.l.to_le_bytes());
    out.extend_from_slice(&pf.j.to_le_bytes());
    out.push(pf.su);
    out.push(pf.sv);
    out.extend_from_slice(&pf.m_sub);
    out.extend_from_slice(&(pf.a_strip.len() as u32).to_le_bytes());
    out.extend_from_slice(&(pf.b_strip.len() as u32).to_le_bytes());
    out.extend_from_slice(&(pa_bytes as u32).to_le_bytes());
    out.extend_from_slice(&(pb_bytes as u32).to_le_bytes());
    out.extend_from_slice(&pf.a_strip);
    out.extend_from_slice(&pf.b_strip);
    for d in &pf.a_path {
        out.extend_from_slice(d);
    }
    for d in &pf.b_path {
        out.extend_from_slice(d);
    }
    set_result(out);
    1
}

#[no_mangle]
pub unsafe extern "C" fn wasm_encode_proof_cbor(
    t: u16,
    i: u16,
    l: u16,
    j: u16,
    su: u8,
    sv: u8,
    m_sub: *const u8,
    a_strip: *const u8,
    a_len: usize,
    b_strip: *const u8,
    b_len: usize,
    a_path: *const u8,
    a_path_len: usize,
    b_path: *const u8,
    b_path_len: usize,
) -> usize {
    let pf = WinningTileProof {
        t,
        i,
        l,
        j,
        su,
        sv,
        m_sub: slice::from_raw_parts(m_sub, 256).try_into().unwrap(),
        a_strip: slice::from_raw_parts(a_strip, a_len).to_vec(),
        b_strip: slice::from_raw_parts(b_strip, b_len).to_vec(),
        a_path: slice::from_raw_parts(a_path, a_path_len)
            .chunks_exact(32)
            .map(|c| c.try_into().unwrap())
            .collect(),
        b_path: slice::from_raw_parts(b_path, b_path_len)
            .chunks_exact(32)
            .map(|c| c.try_into().unwrap())
            .collect(),
    };
    set_result(pf.to_deterministic_cbor())
}

// -------------------------------------------------------------------------------------------------
// Zero-Custodian Constant-Term RLWE (Tab 5 in dreggference/docs)
// -------------------------------------------------------------------------------------------------

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_ntt_forward(n: usize, a_ptr: *mut u64) {
    let ntt = NegacyclicNtt::new(n);
    ntt.forward(slice::from_raw_parts_mut(a_ptr, n));
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_ntt_inverse(n: usize, a_ptr: *mut u64) {
    let ntt = NegacyclicNtt::new(n);
    ntt.inverse(slice::from_raw_parts_mut(a_ptr, n));
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_signed_digits(v: i64, out5: *mut i8) {
    let d = signed_digits(v);
    slice::from_raw_parts_mut(out5, 5).copy_from_slice(&d);
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_expand_lwe_a(
    seed32: *const u8,
    layer: u64,
    d: usize,
    k: usize,
    out_u64: *mut u64,
) {
    let seed: Digest = slice::from_raw_parts(seed32, 32).try_into().unwrap();
    let a = expand_lwe_a_seq(&seed, layer, d, k);
    slice::from_raw_parts_mut(out_u64, d * k).copy_from_slice(&a);
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_expand_rlwe_a(
    seed32: *const u8,
    d: usize,
    ring_n: usize,
    prod: u8,
    m: usize,
    r: usize,
    out_u64: *mut u64,
) {
    let seed: Digest = slice::from_raw_parts(seed32, 32).try_into().unwrap();
    let p = ZcParams::from_raw(d, ring_n, prod != 0);
    expand_rlwe_a(&seed, &p, m, r, slice::from_raw_parts_mut(out_u64, ring_n));
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_ct_leaf_digest(
    m: usize,
    r: usize,
    poly_ptr: *const u64,
    n: usize,
    out32: *mut u8,
) {
    let poly = slice::from_raw_parts(poly_ptr, n);
    let d = ct_leaf_digest(m, r, poly);
    slice::from_raw_parts_mut(out32, 32).copy_from_slice(&d);
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_upload_row_digest(
    d: usize,
    ring_n: usize,
    prod: u8,
    m: usize,
    row_ptr: *const u64,
    out32: *mut u8,
) {
    let p = ZcParams::from_raw(d, ring_n, prod != 0);
    let row = slice::from_raw_parts(row_ptr, p.ct_per_row() * ring_n);
    let dig = upload_row_digest_seq(&p, m, row);
    slice::from_raw_parts_mut(out32, 32).copy_from_slice(&dig);
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_exact_int_gemm(
    a_ptr: *const i64,
    w_ptr: *const i8,
    rows: usize,
    k: usize,
    n: usize,
    out_i64: *mut i64,
) {
    let a = slice::from_raw_parts(a_ptr, rows * k);
    let w = slice::from_raw_parts(w_ptr, k * n);
    let prod = exact_int_gemm_seq(a, w, rows, k, n);
    let out = slice::from_raw_parts_mut(out_i64, rows * n);
    for (dst, v) in out.iter_mut().zip(prod) {
        *dst = v as i64;
    }
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_q5_product(
    left_ptr: *const i64,
    rows: usize,
    w_ptr: *const i8,
    k: usize,
    n: usize,
    y5_out: *mut i64,
    z_out: *mut i32,
) {
    let left = slice::from_raw_parts(left_ptr, rows * k);
    let w = slice::from_raw_parts(w_ptr, k * n);
    let (y5, z) = q5_product_seq(left, rows, w, k, n);
    slice::from_raw_parts_mut(y5_out, rows * n).copy_from_slice(&y5);
    slice::from_raw_parts_mut(z_out, rows * n).copy_from_slice(&z);
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_hint_setup(
    d: usize,
    ring_n: usize,
    prod: u8,
    seed32: *const u8,
    layer: u64,
    w_ptr: *const i8,
    k: usize,
    n_cols: usize,
    digest_out: *mut u8,
    w_digest_out: *mut u8,
) -> u32 {
    let seed: Digest = slice::from_raw_parts(seed32, 32).try_into().unwrap();
    let w = slice::from_raw_parts(w_ptr, k * n_cols);
    let params = ZcParams::from_raw(d, ring_n, prod != 0);
    let Some(hint) = ZcHintNttCore::setup(&params, &seed, layer, w, k, n_cols) else {
        return 0;
    };
    slice::from_raw_parts_mut(digest_out, 32).copy_from_slice(&hint.digest);
    slice::from_raw_parts_mut(w_digest_out, 32).copy_from_slice(&hint.w_digest);
    let mut table = ZC_HINTS.0.borrow_mut();
    table.push(Some(hint));
    table.len() as u32
}

#[no_mangle]
pub extern "C" fn wasm_zc_hint_free(hint_id: u32) {
    let mut table = ZC_HINTS.0.borrow_mut();
    if let Some(slot) = table.get_mut(hint_id.wrapping_sub(1) as usize) {
        *slot = None;
    }
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_hint_eval_row(
    hint_id: u32,
    ct_row_ptr: *const u64,
    ct_len: usize,
    out_ptr: *mut u64,
) -> u32 {
    let table = ZC_HINTS.0.borrow();
    let Some(Some(hint)) = table.get(hint_id.wrapping_sub(1) as usize) else {
        return 0;
    };
    let ct_row = slice::from_raw_parts(ct_row_ptr, ct_len);
    let res = hint.eval_row(ct_row);
    slice::from_raw_parts_mut(out_ptr, res.len()).copy_from_slice(&res);
    1
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_hint_public_mask_row(
    hint_id: u32,
    m: usize,
    out_ptr: *mut u64,
) -> u32 {
    let table = ZC_HINTS.0.borrow();
    let Some(Some(hint)) = table.get(hint_id.wrapping_sub(1) as usize) else {
        return 0;
    };
    let res = hint.public_mask_row(m);
    slice::from_raw_parts_mut(out_ptr, res.len()).copy_from_slice(&res);
    1
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_hint_respond(
    hint_id: u32,
    w_ptr: *const i8,
    layer: u64,
    rows: usize,
    k: usize,
    b_ptr: *const u64,
    upload_ptr: *const u64,
    y5_out: *mut i64,
    z_out: *mut i32,
    b_star_out: *mut u64,
    a_prime_out: *mut u64,
) -> u32 {
    let table = ZC_HINTS.0.borrow();
    let Some(Some(hint)) = table.get(hint_id.wrapping_sub(1) as usize) else {
        return 0;
    };
    let w = slice::from_raw_parts(w_ptr, hint.k * hint.n_cols);
    let b = slice::from_raw_parts(b_ptr, rows * k).to_vec();
    let row_len = hint.params.ct_per_row() * hint.params.ring_n;
    let upload = slice::from_raw_parts(upload_ptr, rows * row_len);
    let query = ZcQuery { layer, rows, k, b };
    let Some(resp) = hint.respond(w, &query, upload) else {
        return 0;
    };
    let blocks_n = hint.params.blocks(hint.n_cols) * hint.params.ring_n;
    slice::from_raw_parts_mut(y5_out, resp.y5.len()).copy_from_slice(&resp.y5);
    slice::from_raw_parts_mut(z_out, resp.z.len()).copy_from_slice(&resp.z);
    slice::from_raw_parts_mut(b_star_out, resp.b_star.len()).copy_from_slice(&resp.b_star);
    if !a_prime_out.is_null() {
        let ap_slice = slice::from_raw_parts_mut(a_prime_out, rows * blocks_n);
        for m in 0..rows {
            let row = hint.public_mask_row(m);
            ap_slice[m * blocks_n..(m + 1) * blocks_n].copy_from_slice(&row);
        }
    }
    1
}

fn derive_lp(hint: &ZcHintNttCore, w: &[i8], max_rows: usize) -> Option<ZcLayerParams> {
    ZcLayerParams::derive_from_weight(
        hint.params,
        hint.seed,
        hint.layer,
        hint.k,
        hint.n_cols,
        w,
        hint.w_digest,
        hint.digest,
        max_rows,
    )
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_derive_layer_params(
    hint_id: u32,
    w_ptr: *const i8,
    max_rows: usize,
    out_u64_6: *mut u64,
    digest_out: *mut u8,
) -> u32 {
    let table = ZC_HINTS.0.borrow();
    let Some(Some(hint)) = table.get(hint_id.wrapping_sub(1) as usize) else {
        return 0;
    };
    let w = slice::from_raw_parts(w_ptr, hint.k * hint.n_cols);
    let Some(lp) = derive_lp(hint, w, max_rows) else {
        return 0;
    };
    let out = slice::from_raw_parts_mut(out_u64_6, 6);
    out[0] = lp.delta_bits as u64;
    out[1] = lp.msg_abs_max as u64;
    out[2] = lp.col_l1_max;
    out[3] = lp.col_l2sq_max;
    out[4] = lp.x_abs_max() as u64;
    out[5] = lp.delta();
    slice::from_raw_parts_mut(digest_out, 32).copy_from_slice(&lp.digest());
    1
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_layer_query_context(
    hint_id: u32,
    w_ptr: *const i8,
    max_rows: usize,
    rows: usize,
    out32: *mut u8,
) -> u32 {
    let table = ZC_HINTS.0.borrow();
    let Some(Some(hint)) = table.get(hint_id.wrapping_sub(1) as usize) else {
        return 0;
    };
    let w = slice::from_raw_parts(w_ptr, hint.k * hint.n_cols);
    let Some(lp) = derive_lp(hint, w, max_rows) else {
        return 0;
    };
    slice::from_raw_parts_mut(out32, 32).copy_from_slice(&lp.query_context(rows));
    1
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_session_new(
    d: usize,
    ring_n: usize,
    prod: u8,
    seed32: *const u8,
    rows: usize,
    entropy_ptr: *const u8,
    entropy_len: usize,
) -> u32 {
    let seed: Digest = slice::from_raw_parts(seed32, 32).try_into().unwrap();
    let base = slice::from_raw_parts(entropy_ptr, entropy_len);
    let key = derive_fixed_seed(base, b"dark-pouw/zc/session");
    let params = ZcParams::from_raw(d, ring_n, prod != 0);
    let sess = ZcSessionCore::new_from_key(&params, &seed, rows, key);
    let mut table = ZC_SESSIONS.0.borrow_mut();
    table.push(Some(sess));
    table.len() as u32
}

#[no_mangle]
pub extern "C" fn wasm_zc_session_free(sess_id: u32) {
    let mut table = ZC_SESSIONS.0.borrow_mut();
    if let Some(slot) = table.get_mut(sess_id.wrapping_sub(1) as usize) {
        *slot = None;
    }
}

#[no_mangle]
pub extern "C" fn wasm_zc_session_sk_decryptions(sess_id: u32) -> u64 {
    let table = ZC_SESSIONS.0.borrow();
    table
        .get(sess_id.wrapping_sub(1) as usize)
        .and_then(|s| s.as_ref())
        .map_or(0, |s| s.sk_decryptions())
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_session_upload_row(
    sess_id: u32,
    m: usize,
    row_out: *mut u64,
    digest_out: *mut u8,
) -> u32 {
    let mut table = ZC_SESSIONS.0.borrow_mut();
    let Some(Some(sess)) = table.get_mut(sess_id.wrapping_sub(1) as usize) else {
        return 0;
    };
    let row = sess.upload_row(m);
    let dig = upload_row_digest_seq(&sess.params, m, &row);
    slice::from_raw_parts_mut(row_out, row.len()).copy_from_slice(&row);
    slice::from_raw_parts_mut(digest_out, 32).copy_from_slice(&dig);
    1
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_session_upload_poly(
    sess_id: u32,
    m: usize,
    r: usize,
    poly_out: *mut u64,
) -> u32 {
    let table = ZC_SESSIONS.0.borrow();
    let Some(Some(sess)) = table.get(sess_id.wrapping_sub(1) as usize) else {
        return 0;
    };
    sess.upload_poly(m, r, slice::from_raw_parts_mut(poly_out, sess.params.ring_n));
    1
}

fn zc_err_code(e: ZcError) -> u32 {
    match e {
        ZcError::Params => 1,
        ZcError::Shape => 2,
        ZcError::MessageRange => 3,
        ZcError::LayerReused => 4,
        ZcError::SampleCap => 5,
    }
}

fn zc_reject_code(e: ZcReject) -> u32 {
    match e {
        ZcReject::Params => 1,
        ZcReject::Product => 2,
        ZcReject::Mask => 3,
        ZcReject::Binding => 4,
        ZcReject::SketchRetired => 5,
    }
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_session_precompute_pad(
    sess_id: u32,
    hint_id: u32,
    w_ptr: *const i8,
    max_rows: usize,
    pad_out: *mut u64,
) -> u32 {
    let hints = ZC_HINTS.0.borrow();
    let Some(Some(hint)) = hints.get(hint_id.wrapping_sub(1) as usize) else {
        return 1;
    };
    let w = slice::from_raw_parts(w_ptr, hint.k * hint.n_cols);
    let Some(lp) = derive_lp(hint, w, max_rows) else {
        return 1;
    };
    let mut sessions = ZC_SESSIONS.0.borrow_mut();
    let Some(Some(sess)) = sessions.get_mut(sess_id.wrapping_sub(1) as usize) else {
        return 1;
    };
    match sess.precompute_pad(&lp) {
        Ok(pad) => {
            slice::from_raw_parts_mut(pad_out, pad.b_mask.len()).copy_from_slice(&pad.b_mask);
            0
        }
        Err(e) => zc_err_code(e),
    }
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_session_apply_pad(
    sess_id: u32,
    hint_id: u32,
    w_ptr: *const i8,
    max_rows: usize,
    pad_ptr: *const u64,
    x_ptr: *const i8,
    b_out: *mut u64,
    bc_out: *mut i64,
) -> u32 {
    let hints = ZC_HINTS.0.borrow();
    let Some(Some(hint)) = hints.get(hint_id.wrapping_sub(1) as usize) else {
        return 1;
    };
    let w = slice::from_raw_parts(w_ptr, hint.k * hint.n_cols);
    let Some(lp) = derive_lp(hint, w, max_rows) else {
        return 1;
    };
    let sessions = ZC_SESSIONS.0.borrow();
    let Some(Some(sess)) = sessions.get(sess_id.wrapping_sub(1) as usize) else {
        return 1;
    };
    let len = sess.rows * lp.k;
    let pad = ZcPad {
        layer_digest: lp.digest(),
        layer: lp.layer,
        rows: sess.rows,
        k: lp.k,
        b_mask: slice::from_raw_parts(pad_ptr, len).to_vec(),
    };
    let x = slice::from_raw_parts(x_ptr, len);
    match sess.encrypt_with_pad(&lp, pad, x) {
        Ok((q, pend)) => {
            slice::from_raw_parts_mut(b_out, len).copy_from_slice(&q.b);
            slice::from_raw_parts_mut(bc_out, len).copy_from_slice(&pend.b_c);
            0
        }
        Err(e) => zc_err_code(e),
    }
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_session_verify_and_decrypt(
    sess_id: u32,
    hint_id: u32,
    w_ptr: *const i8,
    max_rows: usize,
    bc_ptr: *const i64,
    y5_ptr: *const i64,
    z_ptr: *const i32,
    a_prime_ptr: *const u64,
    b_star_ptr: *const u64,
    out_i64: *mut i64,
) -> u32 {
    let hints = ZC_HINTS.0.borrow();
    let Some(Some(hint)) = hints.get(hint_id.wrapping_sub(1) as usize) else {
        return 1;
    };
    let w = slice::from_raw_parts(w_ptr, hint.k * hint.n_cols);
    let Some(lp) = derive_lp(hint, w, max_rows) else {
        return 1;
    };
    let sessions = ZC_SESSIONS.0.borrow();
    let Some(Some(sess)) = sessions.get(sess_id.wrapping_sub(1) as usize) else {
        return 1;
    };
    let rows = sess.rows;
    let pending = ZcPending {
        layer_digest: lp.digest(),
        rows,
        b_c: slice::from_raw_parts(bc_ptr, rows * lp.k).to_vec(),
    };
    let blocks_n = hint.params.blocks(hint.n_cols) * hint.params.ring_n;
    let a_prime = slice::from_raw_parts(a_prime_ptr, rows * blocks_n);
    let resp = ZcResponse {
        y5: slice::from_raw_parts(y5_ptr, rows * lp.n_cols).to_vec(),
        z: slice::from_raw_parts(z_ptr, rows * lp.n_cols).to_vec(),
        b_star: slice::from_raw_parts(b_star_ptr, rows * blocks_n).to_vec(),
    };
    match sess.verify_and_decrypt(&pending, &lp, w, hint, a_prime, &resp) {
        Ok(dec) => {
            slice::from_raw_parts_mut(out_i64, dec.len()).copy_from_slice(&dec);
            0
        }
        Err(e) => zc_reject_code(e),
    }
}

#[no_mangle]
pub unsafe extern "C" fn wasm_zc_settle_mask(
    hint_id: u32,
    rows: usize,
    b_digests_ptr: *const u8,
    upload_ptr: *const u64,
    a_prime_ptr: *const u64,
    b_star_ptr: *const u64,
    ctx32: *const u8,
) -> u32 {
    let hints = ZC_HINTS.0.borrow();
    let Some(Some(hint)) = hints.get(hint_id.wrapping_sub(1) as usize) else {
        return 0;
    };
    let n = hint.params.ring_n;
    let ct_per_row = hint.params.ct_per_row();
    let blocks_n = hint.params.blocks(hint.n_cols) * n;
    let digests: Vec<Digest> = slice::from_raw_parts(b_digests_ptr, rows * 32)
        .chunks_exact(32)
        .map(|c| c.try_into().unwrap())
        .collect();
    let upload = slice::from_raw_parts(upload_ptr, rows * ct_per_row * n);
    let a_prime = slice::from_raw_parts(a_prime_ptr, rows * blocks_n);
    let b_star = slice::from_raw_parts(b_star_ptr, rows * blocks_n);
    let ctx: Digest = slice::from_raw_parts(ctx32, 32).try_into().unwrap();
    let ok = settle_mask_seq(
        hint,
        rows,
        &digests,
        &|m, r, out| {
            let off = (m * ct_per_row + r) * n;
            out.copy_from_slice(&upload[off..off + n]);
        },
        a_prime,
        b_star,
        &ctx,
    )
    .is_some();
    u32::from(ok)
}
