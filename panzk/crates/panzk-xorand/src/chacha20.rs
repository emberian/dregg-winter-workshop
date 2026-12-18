//! IETF RFC 8439 `ChaCha20` stream cipher, `Poly1305` `mod (2^130 - 5)` authenticator, and
//! composed `ChaCha20-Poly1305` AEAD on `dsig-slab` (transparent and hiding via
//! [`XorAndCo`](crate::XorAndCo) implementing [`dsig_slab::hidden::Coprocessor`]).
//!
//! ### Exact Binary-Field Circuit Decomposition
//! 1. **[`chacha20_xor_block`] (`11,264` rows, `12,160` wires -> `2^14` segment in both plain and hiding modes)**:
//!    * Inputs (`896` bits): `key` (`256`) || `counter` (`32`) || `nonce` (`96`) || `plaintext` (`512`).
//!    * 20 rounds (80 quarter-rounds × 4 `add32` + 16 feed-forward `add32` = `336 * 32 = 10,752` rows;
//!      all XORs and `16, 12, 8, 7` left rotations cost `0` rows!), XORed with `plaintext` and
//!      pinned to `512` output wires (`ciphertext`, or raw keystream when `plaintext = 0`).
//! 2. **[`poly1305_step`] (`28,788` rows, `29,303` wires -> `2^15` segment in both plain and hiding modes)**:
//!    * Inputs (`515` bits): `acc_in` (`130`) || `r_raw` (`128`) || `s` (`128`) || `block` (`129`).
//!    * Clamps the 22 RFC 8439 §2.5 zero bits of `r_raw` for free (`0` rows, leaving `106` active bits),
//!      computes `sum = acc_in + block` (`131` rows), `prod = sum * r_clamped` (`106 * 263 = 27,878`
//!      rows with max linear-form fan-in `<= 5`), reduces `prod mod (2^130 - 5)` exactly via two
//!      `2^130 ≡ 5` folds plus constant-time `u = t_2 + 5` carry mux (`651` rows, canonical in
//!      `[0, 2^130 - 5)`), and computes `tag_out = (acc_out[0..128] + s) mod 2^128` (`128` rows).
//! 3. **Composed RFC 8439 §2.8 `ChaCha20-Poly1305` AEAD ([`prove_chacha20_poly1305`], [`prove_chacha20_poly1305_zk`])**:
//!    * Links ChaCha20 block `0`'s keystream `(r, s)` to every Poly1305 step segment via [`Wiring`]
//!      copy constraints (`equal_run`), links the shared 256-bit `key` across all ChaCha20 blocks,
//!      chains `acc_out -> acc_in` across Poly1305 steps, and binds public `(nonce, aad, ciphertext, tag)`
//!      while keeping `(key, plaintext, otk)` secret (and hidden under `run_hidden` + `ZKU1`).

use std::sync::OnceLock;

use dsig_binfield::{BinTarget, BinTranscript, BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::hidden::{Coprocessor, HiddenProof};
use dsig_slab::wiring::{Wiring, WiringProof};
use dsig_slab::zk::{ZkSlabError, ZkSlabProver, ZkSlabVerifier, ZkUniformOpening};
use dsig_slab::{Layout, SlabOpening, SlabProver, SlabVerifier};

use crate::zk::{MAX_GP_RETRIES, XorAndHiddenProof};
use crate::{Circuit, CircuitBuilder, Lin, XorAndCo, XorAndProof, const_word32, rotl_word32, xor_word32};

/// `"expand 32-byte k"` in little-endian `u32` words (RFC 8439 §2.3).
pub const CHACHA20_CONSTANTS: [u32; 4] = [0x6170_7865, 0x3320_646E, 0x7962_2D32, 0x6B20_6574];

/// Input wire count of [`chacha20_xor_block`]: `key` (256) + `counter` (32) + `nonce` (96) + `plaintext` (512) = `896`.
pub const CHACHA20_INPUT_BITS: usize = 28 * 32;
/// Output wire count of [`chacha20_xor_block`]: `64` bytes (`512` bits).
pub const CHACHA20_OUTPUT_BITS: usize = 16 * 32;

/// Input wire count of [`poly1305_step`]: `acc_in` (130) + `r_raw` (128) + `s` (128) + `block` (129) = `515`.
pub const POLY1305_INPUT_BITS: usize = 130 + 128 + 128 + 129;
/// Output wire count of [`poly1305_step`]: `acc_out` (130) + `tag_out` (128) = `258`.
pub const POLY1305_OUTPUT_BITS: usize = 130 + 128;

// ---------------------------------------------------------------------------
// Reference RFC 8439 ChaCha20, Poly1305 & AEAD
// ---------------------------------------------------------------------------

#[inline]
fn qr_ref(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
    s[a] = s[a].wrapping_add(s[b]);
    s[d] = (s[d] ^ s[a]).rotate_left(16);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_left(12);
    s[a] = s[a].wrapping_add(s[b]);
    s[d] = (s[d] ^ s[a]).rotate_left(8);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_left(7);
}

/// RFC 8439 §2.3 ChaCha20 block function (`[u8; 64]` keystream).
pub fn chacha20_block_bytes(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u8; 64] {
    let kw: [u32; 8] = core::array::from_fn(|i| u32::from_le_bytes(key[4 * i..4 * i + 4].try_into().unwrap()));
    let nw: [u32; 3] = core::array::from_fn(|i| u32::from_le_bytes(nonce[4 * i..4 * i + 4].try_into().unwrap()));
    let init: [u32; 16] = [
        CHACHA20_CONSTANTS[0],
        CHACHA20_CONSTANTS[1],
        CHACHA20_CONSTANTS[2],
        CHACHA20_CONSTANTS[3],
        kw[0],
        kw[1],
        kw[2],
        kw[3],
        kw[4],
        kw[5],
        kw[6],
        kw[7],
        counter,
        nw[0],
        nw[1],
        nw[2],
    ];
    let mut s = init;
    for _ in 0..10 {
        qr_ref(&mut s, 0, 4, 8, 12);
        qr_ref(&mut s, 1, 5, 9, 13);
        qr_ref(&mut s, 2, 6, 10, 14);
        qr_ref(&mut s, 3, 7, 11, 15);

        qr_ref(&mut s, 0, 5, 10, 15);
        qr_ref(&mut s, 1, 6, 11, 12);
        qr_ref(&mut s, 2, 7, 8, 13);
        qr_ref(&mut s, 3, 4, 9, 14);
    }
    let mut out = [0u8; 64];
    for i in 0..16 {
        let w = s[i].wrapping_add(init[i]);
        out[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
    }
    out
}

/// RFC 8439 §2.4 ChaCha20 encryption / decryption starting at `initial_counter`.
pub fn chacha20_xor(key: &[u8; 32], initial_counter: u32, nonce: &[u8; 12], data: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(data.len());
    for (idx, chunk) in data.chunks(64).enumerate() {
        let ks = chacha20_block_bytes(key, initial_counter.wrapping_add(idx as u32), nonce);
        out.extend(chunk.iter().zip(&ks).map(|(&p, &k)| p ^ k));
    }
    out
}

/// Whether bit `j` (`0 <= j < 128`) of `r_raw` survives RFC 8439 §2.5 Poly1305 clamping:
/// `r & 0x0ffffffc_0ffffffc_0ffffffc_0fffffff`.
pub const fn is_poly1305_r_bit_kept(j: usize) -> bool {
    let byte = j / 8;
    let bit = j % 8;
    if matches!(byte, 3 | 7 | 11 | 15) && bit >= 4 {
        return false;
    }
    if matches!(byte, 4 | 8 | 12) && bit < 2 {
        return false;
    }
    true
}

/// Clamp a 16-byte Poly1305 `r` key per RFC 8439 §2.5 and return it as a `u128`.
pub fn clamp_poly1305_r(r_raw: &[u8; 16]) -> u128 {
    u128::from_le_bytes(*r_raw) & 0x0fff_fffc_0fff_fffc_0fff_fffc_0fff_ffff
}

/// Exact `((acc + block) * r_clamped) mod (2^130 - 5)` over `[u64; 3]` 130-bit integers.
/// `acc` is `[lo64, mid64, hi2]`; `block` is `(lo128, top_bit)`.
pub fn poly1305_step_ref(acc: [u64; 3], r_clamped: u128, block_lo: u128, block_bit128: bool) -> [u64; 3] {
    // 256-bit arithmetic via four 64-bit limbs `[a0, a1, a2, a3]`.
    let add_u64 = |x: u64, y: u64, cin: u64| -> (u64, u64) {
        let s = (x as u128) + (y as u128) + (cin as u128);
        (s as u64, (s >> 64) as u64)
    };
    let b0 = block_lo as u64;
    let b1 = (block_lo >> 64) as u64;
    let b2 = block_bit128 as u64;
    let (h0, c0) = add_u64(acc[0], b0, 0);
    let (h1, c1) = add_u64(acc[1], b1, c0);
    let h2 = acc[2] + b2 + c1; // h < 2^131, so h2 < 8

    let r0 = r_clamped as u64;
    let r1 = (r_clamped >> 64) as u64;
    // Multiply `[h0, h1, h2]` by `[r0, r1]` into `[p0, p1, p2, p3]` (< 2^255).
    let m00 = (h0 as u128) * (r0 as u128);
    let m01 = (h0 as u128) * (r1 as u128);
    let m10 = (h1 as u128) * (r0 as u128);
    let m11 = (h1 as u128) * (r1 as u128);
    let m20 = (h2 as u128) * (r0 as u128);
    let m21 = (h2 as u128) * (r1 as u128);

    let p0 = m00 as u64;
    let t1 = (m00 >> 64) + (m01 as u64 as u128) + (m10 as u64 as u128);
    let p1 = t1 as u64;
    let t2 = (t1 >> 64) + (m01 >> 64) + (m10 >> 64) + (m11 as u64 as u128) + (m20 as u64 as u128);
    let p2 = t2 as u64;
    let t3 = (t2 >> 64) + (m11 >> 64) + (m20 >> 64) + (m21 as u64 as u128);
    let p3 = t3 as u64;
    debug_assert_eq!(t3 >> 64, 0);

    // Split at bit 130: `lo0 = [p0, p1, p2 & 3]`, `hi0 = (p2 >> 2) | (p3 << 62)` (< 2^125).
    let lo0_2 = p2 & 3;
    let hi0: u128 = ((p2 >> 2) as u128) | ((p3 as u128) << 62);
    let five_hi0: u128 = hi0 * 5; // < 5 * 2^125 < 2^128
    let (s0, c0) = add_u64(p0, five_hi0 as u64, 0);
    let (s1, c1) = add_u64(p1, (five_hi0 >> 64) as u64, c0);
    let s2 = lo0_2 + c1; // < 8

    // Second fold at bit 130: `b130 = s2 >> 2` (0 or 1), `lo1 = [s0, s1, s2 & 3]`.
    let b130 = s2 >> 2;
    let lo1_2 = s2 & 3;
    let (t0, c0) = add_u64(s0, b130 * 5, 0);
    let (t1w, c1) = add_u64(s1, 0, c0);
    let t2w = lo1_2 + c1;

    // Final canonical subtract if `t >= 2^130 - 5 <=> (t + 5) >= 2^130`.
    let (u0, c0) = add_u64(t0, 5, 0);
    let (u1, c1) = add_u64(t1w, 0, c0);
    let u2 = t2w + c1;
    if (u2 >> 2) != 0 {
        [u0, u1, u2 & 3]
    } else {
        [t0, t1w, t2w & 3]
    }
}

/// Reference RFC 8439 §2.5 Poly1305 one-time MAC (`otk = r_raw || s`).
pub fn poly1305_mac(otk: &[u8; 32], msg: &[u8]) -> [u8; 16] {
    let r = clamp_poly1305_r(otk[..16].try_into().unwrap());
    let s = u128::from_le_bytes(otk[16..32].try_into().unwrap());
    let mut acc = [0u64; 3];
    for chunk in msg.chunks(16) {
        let (lo, hi) = if chunk.len() == 16 {
            (u128::from_le_bytes(chunk.try_into().unwrap()), true)
        } else {
            let mut buf = [0u8; 16];
            buf[..chunk.len()].copy_from_slice(chunk);
            buf[chunk.len()] = 1;
            (u128::from_le_bytes(buf), false)
        };
        acc = poly1305_step_ref(acc, r, lo, hi);
    }
    let acc_lo128 = (acc[0] as u128) | ((acc[1] as u128) << 64);
    acc_lo128.wrapping_add(s).to_le_bytes()
}

/// Construct the RFC 8439 §2.8.1 AEAD Poly1305 input (`pad16(aad) || pad16(ciphertext) || len(aad) || len(ciphertext)`),
/// always a non-empty multiple of 16 bytes, together with the byte offset at which `ciphertext` starts.
pub fn aead_poly1305_data(aad: &[u8], ciphertext: &[u8]) -> (Vec<u8>, usize) {
    let mut out = Vec::new();
    out.extend_from_slice(aad);
    out.resize(out.len().next_multiple_of(16), 0);
    let ct_offset = out.len();
    out.extend_from_slice(ciphertext);
    out.resize(out.len().next_multiple_of(16), 0);
    out.extend_from_slice(&(aad.len() as u64).to_le_bytes());
    out.extend_from_slice(&(ciphertext.len() as u64).to_le_bytes());
    (out, ct_offset)
}

/// Reference RFC 8439 §2.8 ChaCha20-Poly1305 AEAD encryption returning `(ciphertext, tag)`.
pub fn chacha20_poly1305_encrypt(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    plaintext: &[u8],
) -> (Vec<u8>, [u8; 16]) {
    let otk: [u8; 32] = chacha20_block_bytes(key, 0, nonce)[..32].try_into().unwrap();
    let ciphertext = chacha20_xor(key, 1, nonce, plaintext);
    let (mac_data, _) = aead_poly1305_data(aad, &ciphertext);
    let tag = poly1305_mac(&otk, &mac_data);
    (ciphertext, tag)
}

// ---------------------------------------------------------------------------
// XOR-AND Circuits: `chacha20_xor_block` & `poly1305_step`
// ---------------------------------------------------------------------------

fn qr_circuit(b: &mut CircuitBuilder, s: &mut [[Lin; 32]; 16], ai: usize, bi: usize, ci: usize, di: usize) {
    s[ai] = b.add32(&s[ai], &s[bi]);
    s[di] = rotl_word32(&xor_word32(&s[di], &s[ai]), 16);
    s[ci] = b.add32(&s[ci], &s[di]);
    s[bi] = rotl_word32(&xor_word32(&s[bi], &s[ci]), 12);
    s[ai] = b.add32(&s[ai], &s[bi]);
    s[di] = rotl_word32(&xor_word32(&s[di], &s[ai]), 8);
    s[ci] = b.add32(&s[ci], &s[di]);
    s[bi] = rotl_word32(&xor_word32(&s[bi], &s[ci]), 7);
}

fn build_chacha20_xor_block() -> Circuit {
    let mut b = CircuitBuilder::new(CHACHA20_INPUT_BITS);
    let key: [[Lin; 32]; 8] = core::array::from_fn(|i| b.input_word32(i));
    let counter = b.input_word32(8);
    let nonce: [[Lin; 32]; 3] = core::array::from_fn(|i| b.input_word32(9 + i));
    let pt: [[Lin; 32]; 16] = core::array::from_fn(|i| b.input_word32(12 + i));

    let init: [[Lin; 32]; 16] = [
        const_word32(CHACHA20_CONSTANTS[0]),
        const_word32(CHACHA20_CONSTANTS[1]),
        const_word32(CHACHA20_CONSTANTS[2]),
        const_word32(CHACHA20_CONSTANTS[3]),
        key[0].clone(),
        key[1].clone(),
        key[2].clone(),
        key[3].clone(),
        key[4].clone(),
        key[5].clone(),
        key[6].clone(),
        key[7].clone(),
        counter,
        nonce[0].clone(),
        nonce[1].clone(),
        nonce[2].clone(),
    ];
    let mut s = init.clone();
    for _ in 0..10 {
        qr_circuit(&mut b, &mut s, 0, 4, 8, 12);
        qr_circuit(&mut b, &mut s, 1, 5, 9, 13);
        qr_circuit(&mut b, &mut s, 2, 6, 10, 14);
        qr_circuit(&mut b, &mut s, 3, 7, 11, 15);

        qr_circuit(&mut b, &mut s, 0, 5, 10, 15);
        qr_circuit(&mut b, &mut s, 1, 6, 11, 12);
        qr_circuit(&mut b, &mut s, 2, 7, 8, 13);
        qr_circuit(&mut b, &mut s, 3, 4, 9, 14);
    }

    let mut outputs = Vec::with_capacity(CHACHA20_OUTPUT_BITS);
    for i in 0..16 {
        let ks_word = b.add32(&s[i], &init[i]);
        let ct_word = xor_word32(&ks_word, &pt[i]);
        for bit in ct_word {
            outputs.push(b.pin_form(bit));
        }
    }
    b.finish(outputs)
}

/// Cached ChaCha20 block + XOR [`Circuit`] (`896` inputs, `11,264` rows, `512` pinned outputs).
pub fn chacha20_xor_block() -> &'static Circuit {
    static C: OnceLock<Circuit> = OnceLock::new();
    C.get_or_init(build_chacha20_xor_block)
}

/// Input wire index of key bit `j` (`j < 256`) in [`chacha20_xor_block`].
pub fn chacha20_key_wire(j: usize) -> usize {
    assert!(j < 256);
    j
}

/// Input wire index of counter bit `j` (`j < 32`) in [`chacha20_xor_block`].
pub fn chacha20_counter_wire(j: usize) -> usize {
    assert!(j < 32);
    256 + j
}

/// Input wire index of nonce bit `j` (`j < 96`) in [`chacha20_xor_block`].
pub fn chacha20_nonce_wire(j: usize) -> usize {
    assert!(j < 96);
    288 + j
}

/// Input wire index of plaintext bit `j` (`j < 512`) in [`chacha20_xor_block`].
pub fn chacha20_plaintext_wire(j: usize) -> usize {
    assert!(j < 512);
    384 + j
}

/// Pack `(key, counter, nonce, plaintext_block)` into the `896` input bits of [`chacha20_xor_block`].
pub fn chacha20_inputs(key: &[u8; 32], counter: u32, nonce: &[u8; 12], plaintext: &[u8; 64]) -> Vec<bool> {
    let mut bits = Vec::with_capacity(CHACHA20_INPUT_BITS);
    let push_bytes = |bits: &mut Vec<bool>, bytes: &[u8]| {
        for &byte in bytes {
            for k in 0..8 {
                bits.push(((byte >> k) & 1) == 1);
            }
        }
    };
    push_bytes(&mut bits, key);
    push_bytes(&mut bits, &counter.to_le_bytes());
    push_bytes(&mut bits, nonce);
    push_bytes(&mut bits, plaintext);
    bits
}

/// Convert the `512` output bits of [`chacha20_xor_block`] into a 64-byte block.
pub fn chacha20_output_bytes(bits: &[bool]) -> [u8; 64] {
    assert_eq!(bits.len(), CHACHA20_OUTPUT_BITS);
    core::array::from_fn(|byte_idx| {
        (0..8).fold(0u8, |acc, k| acc | ((bits[8 * byte_idx + k] as u8) << k))
    })
}

fn build_poly1305_step() -> Circuit {
    let mut b = CircuitBuilder::new(POLY1305_INPUT_BITS);
    let acc_in = b.input_bits(0, 130);
    let r_raw = b.input_bits(130, 128);
    let s_in = b.input_bits(258, 128);
    let blk_in = b.input_bits(386, 129);

    // 1. `sum = acc_in + blk_in` (131 bits: `acc_in < 2^130`, `blk_in < 2^130`).
    let mut acc_ext = acc_in;
    acc_ext.push(Lin::zero());
    let mut blk_ext = blk_in;
    blk_ext.push(Lin::zero());
    blk_ext.push(Lin::zero());
    let sum = b.add_bits(&acc_ext, &blk_ext); // 131 bits

    // 2. `prod = sum * clamp(r_raw)` (< 2^255, 255 bits) via windowed 132-bit shift-and-add over
    //    the 106 active bits of `r` (`j < 124` and `is_poly1305_r_bit_kept(j)`).
    let mut prod = vec![Lin::zero(); 255];
    for (j, rj) in r_raw.iter().enumerate().take(124) {
        if !is_poly1305_r_bit_kept(j) {
            continue;
        }
        let mut masked = Vec::with_capacity(132);
        for s_bit in &sum {
            masked.push(b.emit(s_bit.clone(), rj.clone(), Lin::zero()));
        }
        masked.push(Lin::zero());
        let slice = prod[j..j + 132].to_vec();
        let added = b.add_bits(&slice, &masked);
        prod[j..j + 132].clone_from_slice(&added);
    }

    // 3. Exact reduction `mod (2^130 - 5)`:
    //    `prod = lo0 (130b) + 2^130 * hi0 (125b)`, `five_hi0 = hi0 + (hi0 << 2)` (128b).
    let lo0 = prod[..130].to_vec();
    let hi0 = &prod[130..255]; // 125 bits
    let mut hi0_128 = hi0.to_vec();
    hi0_128.resize(128, Lin::zero());
    let mut hi0_shl2 = vec![Lin::zero(), Lin::zero()];
    hi0_shl2.extend_from_slice(hi0);
    hi0_shl2.push(Lin::zero()); // 128 bits
    let five_hi0 = b.add_bits(&hi0_128, &hi0_shl2); // 128 bits

    //    `t1 = lo0 + five_hi0` (131 bits).
    let mut lo0_131 = lo0;
    lo0_131.push(Lin::zero());
    let mut five_hi0_131 = five_hi0;
    five_hi0_131.resize(131, Lin::zero());
    let t1 = b.add_bits(&lo0_131, &five_hi0_131); // 131 bits

    //    `t2 = t1[0..130] + 5 * t1[130]` (131 bits, `0 <= t2 <= 2^130 + 4`).
    let mut lo1_131 = t1[..130].to_vec();
    lo1_131.push(Lin::zero());
    let b130 = t1[130].clone();
    let mut five_b130 = vec![Lin::zero(); 131];
    five_b130[0] = b130.clone();
    five_b130[2] = b130;
    let t2 = b.add_bits(&lo1_131, &five_b130); // 131 bits

    //    `u = t2 + 5` (131 bits): `u[130] == 1 <=> t2 >= 2^130 - 5`.
    let mut five_const = vec![Lin::zero(); 131];
    five_const[0] = Lin::one();
    five_const[2] = Lin::one();
    let u = b.add_bits(&t2, &five_const);
    let ge_p = u[130].clone();

    //    `acc_out[i] = t2[i] ^ (ge_p & (t2[i] ^ u[i]))` (130 pinned output wires!).
    let mut acc_out = Vec::with_capacity(130);
    for i in 0..130 {
        let diff = t2[i].xor(&u[i]);
        acc_out.push(b.emit(ge_p.clone(), diff, t2[i].clone()));
    }

    // 4. `tag_out = (acc_out[0..128] + s_in) mod 2^128` (128 pinned output wires!).
    let tag_out = b.add_bits(&acc_out[..128], &s_in);

    let mut outputs = Vec::with_capacity(POLY1305_OUTPUT_BITS);
    outputs.extend(acc_out);
    outputs.extend(tag_out);
    b.finish(outputs)
}

/// Cached Poly1305 block-step + tag [`Circuit`] (`515` inputs, `28,788` rows, `258` pinned outputs).
pub fn poly1305_step() -> &'static Circuit {
    static C: OnceLock<Circuit> = OnceLock::new();
    C.get_or_init(build_poly1305_step)
}

/// Wire offsets inside [`poly1305_step`].
pub const POLY1305_ACC_IN_WIRE: usize = 0;
pub const POLY1305_R_WIRE: usize = 130;
pub const POLY1305_S_WIRE: usize = 258;
pub const POLY1305_BLOCK_WIRE: usize = 386;

/// Pack `(acc_in, r_raw, s, block_lo, block_bit128)` into the `515` input bits of [`poly1305_step`].
pub fn poly1305_step_inputs(
    acc_in: [u64; 3],
    r_raw: &[u8; 16],
    s: &[u8; 16],
    block_lo: &[u8; 16],
    block_bit128: bool,
) -> Vec<bool> {
    let mut bits = Vec::with_capacity(POLY1305_INPUT_BITS);
    for i in 0..130 {
        let w = acc_in[i / 64];
        bits.push(((w >> (i % 64)) & 1) == 1);
    }
    let push_bytes = |bits: &mut Vec<bool>, bytes: &[u8]| {
        for &byte in bytes {
            for k in 0..8 {
                bits.push(((byte >> k) & 1) == 1);
            }
        }
    };
    push_bytes(&mut bits, r_raw);
    push_bytes(&mut bits, s);
    push_bytes(&mut bits, block_lo);
    bits.push(block_bit128);
    bits
}

/// Unpack `(acc_out, tag_out)` from the `258` output bits of [`poly1305_step`].
pub fn poly1305_step_outputs(bits: &[bool]) -> ([u64; 3], [u8; 16]) {
    assert_eq!(bits.len(), POLY1305_OUTPUT_BITS);
    let mut acc = [0u64; 3];
    for i in 0..130 {
        if bits[i] {
            acc[i / 64] |= 1u64 << (i % 64);
        }
    }
    let tag: [u8; 16] = core::array::from_fn(|byte_idx| {
        (0..8).fold(0u8, |b, k| b | ((bits[130 + 8 * byte_idx + k] as u8) << k))
    });
    (acc, tag)
}

// ---------------------------------------------------------------------------
// Composed ChaCha20-Poly1305 AEAD Spine Provers & Verifiers (Plain + Hiding ZK)
// ---------------------------------------------------------------------------

const AEAD_SPINE_DOMAIN: &[u8] = b"panzk-xorand/chacha20-poly1305-spine";
const AEAD_ZK_DOMAIN: &[u8] = b"panzk-xorand/chacha20-poly1305-zk-spine";
/// The label under which the hiding AEAD prover binds its generator to what it proves.
const AEAD_ZK_RNG: &[u8] = b"panzk-xorand/chacha20-poly1305-zk-spine/prover-rng/v1";

/// Canonical collision-free Round-0 Fiat-Shamir serialization of a public RFC 8439
/// ChaCha20-Poly1305 AEAD statement:
/// `nonce (12B) || (aad.len() as u64).to_le_bytes() || aad || (ciphertext.len() as u64).to_le_bytes() || ciphertext || tag (16B)`.
pub fn aead_statement_bytes(
    nonce: &[u8; 12],
    aad: &[u8],
    ciphertext: &[u8],
    tag: &[u8; 16],
) -> Vec<u8> {
    let mut out = Vec::with_capacity(44 + aad.len() + ciphertext.len());
    out.extend_from_slice(nonce);
    out.extend_from_slice(&(aad.len() as u64).to_le_bytes());
    out.extend_from_slice(aad);
    out.extend_from_slice(&(ciphertext.len() as u64).to_le_bytes());
    out.extend_from_slice(ciphertext);
    out.extend_from_slice(tag);
    out
}

/// Plain binary-spine proof of an entire RFC 8439 ChaCha20-Poly1305 AEAD encryption + MAC.
#[derive(Clone, Debug)]
pub struct ChaCha20Poly1305Proof {
    pub chacha_proofs: Vec<XorAndProof>,
    pub poly_proofs: Vec<XorAndProof>,
    pub wiring_proof: WiringProof,
    pub opening: SlabOpening,
}

impl ChaCha20Poly1305Proof {
    pub fn byte_len(&self) -> usize {
        let ch: usize = self.chacha_proofs.iter().map(XorAndProof::byte_len).sum();
        let po: usize = self.poly_proofs.iter().map(XorAndProof::byte_len).sum();
        ch + po + self.wiring_proof.byte_len() + self.opening.byte_len()
    }
}

/// Zero-knowledge binary-spine proof of an entire RFC 8439 ChaCha20-Poly1305 AEAD encryption + MAC
/// (`run_hidden` + `ZKU1`, hiding the 256-bit key, the one-time Poly1305 key `(r, s)`,
/// and the plaintext with zero `b = 1` blinding rows).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChaCha20Poly1305ZkProof {
    pub chacha_proofs: Vec<XorAndHiddenProof>,
    pub poly_proofs: Vec<XorAndHiddenProof>,
    pub wiring_proof: HiddenProof<WiringProof>,
    pub opening: ZkUniformOpening,
}

impl ChaCha20Poly1305ZkProof {
    pub fn byte_len(&self) -> usize {
        let ch: usize = self.chacha_proofs.iter().map(XorAndHiddenProof::byte_len).sum();
        let po: usize = self.poly_proofs.iter().map(XorAndHiddenProof::byte_len).sum();
        ch + po
            + self.wiring_proof.inner().byte_len()
            + self.wiring_proof.added_bytes()
            + self.opening.byte_len()
    }
}

fn aead_segment_names(n_enc: usize, n_poly: usize) -> (Vec<String>, Vec<String>) {
    let chacha_names: Vec<String> = (0..1 + n_enc).map(|i| format!("chacha_{i}")).collect();
    let poly_names: Vec<String> = (0..n_poly).map(|i| format!("poly_{i}")).collect();
    (chacha_names, poly_names)
}

#[allow(clippy::too_many_arguments)]
fn build_aead_wiring(
    chacha_pos: impl Fn(usize, usize) -> usize,
    poly_pos: impl Fn(usize, usize) -> usize,
    chacha_circ: &Circuit,
    poly_circ: &Circuit,
    nonce: &[u8; 12],
    aad: &[u8],
    ciphertext: &[u8],
    tag: &[u8; 16],
    n_enc: usize,
) -> Wiring {
    let mut w = Wiring::default();

    // 1. All ChaCha20 blocks share the secret 256-bit key, and have public `(counter = b, nonce)`,
    //    plus `plaintext = 0` on block `0` (so block `0` outputs the raw OTK `r || s`).
    for b in 0..=n_enc {
        if b > 0 {
            w.equal_run(chacha_pos(0, chacha20_key_wire(0)), chacha_pos(b, chacha20_key_wire(0)), 256);
        }
        w.fix_word(chacha_pos(b, chacha20_counter_wire(0)), b as u64, 32);
        for (byte_idx, &nb) in nonce.iter().enumerate() {
            w.fix_word(chacha_pos(b, chacha20_nonce_wire(8 * byte_idx)), nb as u64, 8);
        }
    }
    for j in 0..512 {
        w.fix(chacha_pos(0, chacha20_plaintext_wire(j)), false);
    }

    // 2. Bind public ciphertext bytes on encryption blocks `1..=n_enc` (only within `ciphertext.len()`;
    //    trailing bytes past `ciphertext.len()` on a partial final block are unconstrained padding).
    for (i, &cb) in ciphertext.iter().enumerate() {
        let blk = 1 + i / 64;
        let in_blk = i % 64;
        for bit in 0..8 {
            let out_w = chacha_circ.output_wire(8 * in_blk + bit).expect("pinned chacha output");
            w.fix(chacha_pos(blk, out_w), ((cb >> bit) & 1) == 1);
        }
    }

    // 3. Poly1305 chain over `mac_data = pad16(aad) || pad16(ciphertext) || len(aad) || len(ciphertext)`.
    let (mac_data, ct_offset) = aead_poly1305_data(aad, ciphertext);
    let n_poly = mac_data.len() / 16;
    for step in 0..n_poly {
        // Wire `(r_raw, s)` (256 bits) directly from ChaCha20 block `0` outputs `0..256`!
        for j in 0..128 {
            let r_out = chacha_circ.output_wire(j).expect("otk r bit");
            let s_out = chacha_circ.output_wire(128 + j).expect("otk s bit");
            w.equal(chacha_pos(0, r_out), poly_pos(step, POLY1305_R_WIRE + j));
            w.equal(chacha_pos(0, s_out), poly_pos(step, POLY1305_S_WIRE + j));
        }
        // Chain `acc_in`: `0` on `step == 0`, `prev.acc_out` on `step > 0`.
        if step == 0 {
            for j in 0..130 {
                w.fix(poly_pos(0, POLY1305_ACC_IN_WIRE + j), false);
            }
        } else {
            for j in 0..130 {
                let prev_acc = poly_circ.output_wire(j).expect("pinned acc_out");
                w.equal(poly_pos(step - 1, prev_acc), poly_pos(step, POLY1305_ACC_IN_WIRE + j));
            }
        }
        // Bind the 16-byte block + high bit `1` (every `mac_data` chunk is a full 16-byte block).
        for byte_in_step in 0..16 {
            let global_byte = 16 * step + byte_in_step;
            let val = mac_data[global_byte];
            w.fix_word(poly_pos(step, POLY1305_BLOCK_WIRE + 8 * byte_in_step), val as u64, 8);
            // Also link ciphertext positions directly to the ChaCha20 encryption output wires!
            if global_byte >= ct_offset && global_byte < ct_offset + ciphertext.len() {
                let ct_idx = global_byte - ct_offset;
                let enc_blk = 1 + ct_idx / 64;
                let enc_off = ct_idx % 64;
                for bit in 0..8 {
                    let out_w = chacha_circ.output_wire(8 * enc_off + bit).expect("ct wire");
                    w.equal(chacha_pos(enc_blk, out_w), poly_pos(step, POLY1305_BLOCK_WIRE + 8 * byte_in_step + bit));
                }
            }
        }
        w.fix(poly_pos(step, POLY1305_BLOCK_WIRE + 128), true);
    }

    // 4. Bind the final step's `tag_out` (`outputs[130..258]`) to the public 16-byte tag!
    let last = n_poly - 1;
    for j in 0..128 {
        let tag_w = poly_circ.output_wire(130 + j).expect("pinned tag_out");
        let bit = ((tag[j / 8] >> (j % 8)) & 1) == 1;
        w.fix(poly_pos(last, tag_w), bit);
    }
    w
}

type AeadWitnessWires = (Vec<u8>, [u8; 16], Vec<Vec<bool>>, Vec<Vec<bool>>);

fn eval_aead_witness_wires(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    plaintext: &[u8],
) -> AeadWitnessWires {
    let chacha_circ = chacha20_xor_block();
    let poly_circ = poly1305_step();
    let n_enc = plaintext.len().div_ceil(64);
    let mut chacha_wires = Vec::with_capacity(1 + n_enc);

    // Block 0: OTK generation (`counter = 0`, `plaintext = 0`).
    let w0 = chacha_circ.eval(&chacha20_inputs(key, 0, nonce, &[0u8; 64]));
    let otk_block = chacha20_output_bytes(&chacha_circ.output_bits(&w0));
    let r_raw: [u8; 16] = otk_block[..16].try_into().unwrap();
    let s_key: [u8; 16] = otk_block[16..32].try_into().unwrap();
    chacha_wires.push(w0);

    // Blocks `1..=n_enc`: encrypt `plaintext`.
    let mut ciphertext = Vec::with_capacity(plaintext.len());
    for (idx, chunk) in plaintext.chunks(64).enumerate() {
        let mut pt_blk = [0u8; 64];
        pt_blk[..chunk.len()].copy_from_slice(chunk);
        let wb = chacha_circ.eval(&chacha20_inputs(key, 1 + idx as u32, nonce, &pt_blk));
        let ct_blk = chacha20_output_bytes(&chacha_circ.output_bits(&wb));
        ciphertext.extend_from_slice(&ct_blk[..chunk.len()]);
        chacha_wires.push(wb);
    }

    // Poly1305 steps over `aead_poly1305_data(aad, &ciphertext)`.
    let (mac_data, _) = aead_poly1305_data(aad, &ciphertext);
    let n_poly = mac_data.len() / 16;
    let mut poly_wires = Vec::with_capacity(n_poly);
    let mut acc = [0u64; 3];
    let mut tag = [0u8; 16];
    for blk16 in mac_data.as_chunks::<16>().0 {
        let wp = poly_circ.eval(&poly1305_step_inputs(acc, &r_raw, &s_key, blk16, true));
        let (next_acc, cur_tag) = poly1305_step_outputs(&poly_circ.output_bits(&wp));
        acc = next_acc;
        tag = cur_tag;
        poly_wires.push(wp);
    }
    (ciphertext, tag, chacha_wires, poly_wires)
}

/// Prove an entire RFC 8439 ChaCha20-Poly1305 AEAD encryption + Poly1305 tag on the plain binary spine.
pub fn prove_chacha20_poly1305(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    plaintext: &[u8],
    target: BinTarget,
    dest: Destination,
    rng: &mut XofRng,
) -> Result<(Vec<u8>, [u8; 16], ChaCha20Poly1305Proof), String> {
    let chacha_circ = chacha20_xor_block();
    let poly_circ = poly1305_step();
    let (ciphertext, tag, chacha_wires, poly_wires) = eval_aead_witness_wires(key, nonce, aad, plaintext);
    let n_enc = plaintext.len().div_ceil(64);
    let n_poly = poly_wires.len();
    let (chacha_names, poly_names) = aead_segment_names(n_enc, n_poly);

    let mut seg_specs: Vec<(&str, usize)> = Vec::with_capacity(chacha_names.len() + poly_names.len());
    for n in &chacha_names {
        seg_specs.push((n.as_str(), chacha_circ.segment_vars()));
    }
    for n in &poly_names {
        seg_specs.push((n.as_str(), poly_circ.segment_vars()));
    }
    let layout = Layout::new(&seg_specs).map_err(|e| format!("{e:?}"))?;

    let chacha_cos: Vec<XorAndCo<'_>> = chacha_names
        .iter()
        .map(|n| XorAndCo::new(&layout, n, chacha_circ).map_err(|e| format!("{e:?}")))
        .collect::<Result<_, _>>()?;
    let poly_cos: Vec<XorAndCo<'_>> = poly_names
        .iter()
        .map(|n| XorAndCo::new(&layout, n, poly_circ).map_err(|e| format!("{e:?}")))
        .collect::<Result<_, _>>()?;

    let wiring = build_aead_wiring(
        |b, w| chacha_cos[b].position(&layout, w),
        |s, w| poly_cos[s].position(&layout, w),
        chacha_circ,
        poly_circ,
        nonce,
        aad,
        &ciphertext,
        &tag,
        n_enc,
    );

    let mut words = vec![0u64; layout.words()];
    for (co, ws) in chacha_cos.iter().zip(&chacha_wires) {
        co.fill(&layout, ws, &mut words);
    }
    for (co, ws) in poly_cos.iter().zip(&poly_wires) {
        co.fill(&layout, ws, &mut words);
    }

    let stmt = aead_statement_bytes(nonce, aad, &ciphertext, &tag);
    let mut t = BinTranscript::new(AEAD_SPINE_DOMAIN);
    let mut prover = SlabProver::commit(layout, words, target, dest, &stmt, &mut t)
        .map_err(|e| format!("{e:?}"))?;
    let mut chacha_proofs = Vec::with_capacity(chacha_cos.len());
    for co in &chacha_cos {
        chacha_proofs.push(prover.run(co, rng, &mut t).map_err(|e| format!("{e:?}"))?);
    }
    let mut poly_proofs = Vec::with_capacity(poly_cos.len());
    for co in &poly_cos {
        poly_proofs.push(prover.run(co, rng, &mut t).map_err(|e| format!("{e:?}"))?);
    }
    let wiring_proof = prover.run(&wiring, rng, &mut t).map_err(|e| format!("{e:?}"))?;
    let opening = prover.open(&mut t).map_err(|e| format!("{e:?}"))?;

    Ok((
        ciphertext,
        tag,
        ChaCha20Poly1305Proof {
            chacha_proofs,
            poly_proofs,
            wiring_proof,
            opening,
        },
    ))
}

/// Verify a plain [`ChaCha20Poly1305Proof`] against public `(nonce, aad, ciphertext, tag)`.
pub fn verify_chacha20_poly1305(
    nonce: &[u8; 12],
    aad: &[u8],
    ciphertext: &[u8],
    tag: &[u8; 16],
    proof: &ChaCha20Poly1305Proof,
    target: BinTarget,
    dest: Destination,
) -> Result<(), String> {
    let chacha_circ = chacha20_xor_block();
    let poly_circ = poly1305_step();
    let n_enc = ciphertext.len().div_ceil(64);
    let (mac_data, _) = aead_poly1305_data(aad, ciphertext);
    let n_poly = mac_data.len() / 16;
    if proof.chacha_proofs.len() != 1 + n_enc || proof.poly_proofs.len() != n_poly {
        return Err("AEAD proof segment count mismatch".into());
    }
    let (chacha_names, poly_names) = aead_segment_names(n_enc, n_poly);
    let mut seg_specs: Vec<(&str, usize)> = Vec::with_capacity(chacha_names.len() + poly_names.len());
    for n in &chacha_names {
        seg_specs.push((n.as_str(), chacha_circ.segment_vars()));
    }
    for n in &poly_names {
        seg_specs.push((n.as_str(), poly_circ.segment_vars()));
    }
    let layout = Layout::new(&seg_specs).map_err(|e| format!("{e:?}"))?;

    let chacha_cos: Vec<XorAndCo<'_>> = chacha_names
        .iter()
        .map(|n| XorAndCo::new(&layout, n, chacha_circ).map_err(|e| format!("{e:?}")))
        .collect::<Result<_, _>>()?;
    let poly_cos: Vec<XorAndCo<'_>> = poly_names
        .iter()
        .map(|n| XorAndCo::new(&layout, n, poly_circ).map_err(|e| format!("{e:?}")))
        .collect::<Result<_, _>>()?;

    let wiring = build_aead_wiring(
        |b, w| chacha_cos[b].position(&layout, w),
        |s, w| poly_cos[s].position(&layout, w),
        chacha_circ,
        poly_circ,
        nonce,
        aad,
        ciphertext,
        tag,
        n_enc,
    );

    let stmt = aead_statement_bytes(nonce, aad, ciphertext, tag);
    let mut t = BinTranscript::new(AEAD_SPINE_DOMAIN);
    let mut verifier = SlabVerifier::new(layout, &proof.opening.commitment, target, dest, &stmt, &mut t)
        .map_err(|e| format!("{e:?}"))?;
    for (co, pr) in chacha_cos.iter().zip(&proof.chacha_proofs) {
        verifier.run(co, pr, &mut t).map_err(|e| format!("{e:?}"))?;
    }
    for (co, pr) in poly_cos.iter().zip(&proof.poly_proofs) {
        verifier.run(co, pr, &mut t).map_err(|e| format!("{e:?}"))?;
    }
    verifier.run(&wiring, &proof.wiring_proof, &mut t).map_err(|e| format!("{e:?}"))?;
    verifier.finish(&proof.opening, &mut t).map_err(|e| format!("{e:?}"))
}

fn zk_aead_layout(chacha_names: &[String], poly_names: &[String]) -> Result<Layout, String> {
    let cvars = chacha20_xor_block().segment_vars();
    let pvars = poly1305_step().segment_vars();
    let mut seg_specs: Vec<(&str, usize)> = Vec::with_capacity(chacha_names.len() + poly_names.len());
    for n in chacha_names {
        seg_specs.push((n.as_str(), cvars));
    }
    for n in poly_names {
        seg_specs.push((n.as_str(), pvars));
    }
    Layout::new(&seg_specs).map_err(|e| format!("{e:?}"))
}

#[cfg(test)]
mod zk_rng_tests {
    use super::*;

    /// One seed: two keys draw unrelated commitment roots and proofs, while one seed with one key
    /// and plaintext reproduces the exact same proof.
    #[test]
    fn aead_zk_blinds_are_bound_to_the_secrets() {
        let (_, _, p1a) =
            prove_chacha20_poly1305_zk(&[1; 32], &[3; 12], b"aad", b"plaintext", &mut XofRng::from_seed([0xC2; 32]))
                .unwrap();
        let (_, _, p1b) =
            prove_chacha20_poly1305_zk(&[1; 32], &[3; 12], b"aad", b"plaintext", &mut XofRng::from_seed([0xC2; 32]))
                .unwrap();
        let (_, _, p2) =
            prove_chacha20_poly1305_zk(&[2; 32], &[3; 12], b"aad", b"plaintext", &mut XofRng::from_seed([0xC2; 32]))
                .unwrap();
        assert_eq!(p1a, p1b, "one seed, one key and plaintext: one proof");
        assert_ne!(p1a.opening.commitment_root(), p2.opening.commitment_root(), "roots shared across keys");
        assert_ne!(p1a.chacha_proofs, p2.chacha_proofs, "padded proofs shared across keys");
    }
}

/// Prove an entire RFC 8439 ChaCha20-Poly1305 AEAD encryption + Poly1305 tag in zero knowledge
/// (`XorAndCo` + `Wiring` via `run_hidden` under `ZKU1`, `Everyday80`),
/// keeping `(key, plaintext, otk)` hidden.
pub fn prove_chacha20_poly1305_zk(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    plaintext: &[u8],
    rng: &mut XofRng,
) -> Result<(Vec<u8>, [u8; 16], ChaCha20Poly1305ZkProof), String> {
    let chacha_circ = chacha20_xor_block();
    let poly_circ = poly1305_step();
    let (ciphertext, tag, chacha_wires, poly_wires) = eval_aead_witness_wires(key, nonce, aad, plaintext);
    let n_enc = plaintext.len().div_ceil(64);
    let n_poly = poly_wires.len();
    let (chacha_names, poly_names) = aead_segment_names(n_enc, n_poly);
    let layout = zk_aead_layout(&chacha_names, &poly_names)?;

    let chacha_cos: Vec<XorAndCo<'_>> = chacha_names
        .iter()
        .map(|n| XorAndCo::new(&layout, n, chacha_circ).map_err(|e| format!("{e:?}")))
        .collect::<Result<_, _>>()?;
    let poly_cos: Vec<XorAndCo<'_>> = poly_names
        .iter()
        .map(|n| XorAndCo::new(&layout, n, poly_circ).map_err(|e| format!("{e:?}")))
        .collect::<Result<_, _>>()?;

    let wiring = build_aead_wiring(
        |b, w| chacha_cos[b].position(&layout, w),
        |s, w| poly_cos[s].position(&layout, w),
        chacha_circ,
        poly_circ,
        nonce,
        aad,
        &ciphertext,
        &tag,
        n_enc,
    );
    let mut shapes = Vec::with_capacity(chacha_cos.len() + poly_cos.len() + 1);
    for co in &chacha_cos {
        shapes.push(co.hidden_shape(&layout).mask_shape());
    }
    for co in &poly_cos {
        shapes.push(co.hidden_shape(&layout).mask_shape());
    }
    shapes.push(wiring.hidden_shape(&layout).mask_shape());

    let stmt = aead_statement_bytes(nonce, aad, &ciphertext, &tag);
    rng.rebind(AEAD_ZK_RNG, &[&stmt, key, plaintext], &[]);
    let mut data = vec![0u64; layout.words()];
    for (co, ws) in chacha_cos.iter().zip(&chacha_wires) {
        co.fill(&layout, ws, &mut data);
    }
    for (co, ws) in poly_cos.iter().zip(&poly_wires) {
        co.fill(&layout, ws, &mut data);
    }

    for _ in 0..MAX_GP_RETRIES {
        let mut t = BinTranscript::new(AEAD_ZK_DOMAIN);
        let mut prover = ZkSlabProver::commit_uniform(
            layout.clone(),
            &data,
            &shapes,
            &stmt,
            BinZkProfile::Everyday80,
            &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain),
            rng,
            &mut t,
        )
        .map_err(|e| format!("{e:?}"))?;
        let mut chacha_proofs = Vec::with_capacity(chacha_cos.len());
        for co in &chacha_cos {
            chacha_proofs.push(prover.run_hidden(co, rng, &mut t).map_err(|e| format!("{e:?}"))?);
        }
        let mut poly_proofs = Vec::with_capacity(poly_cos.len());
        for co in &poly_cos {
            poly_proofs.push(prover.run_hidden(co, rng, &mut t).map_err(|e| format!("{e:?}"))?);
        }
        let wiring_proof = prover.run_hidden(&wiring, rng, &mut t).map_err(|e| format!("{e:?}"))?;
        match prover.open_uniform(&mut t) {
            Ok(opening) => {
                return Ok((
                    ciphertext,
                    tag,
                    ChaCha20Poly1305ZkProof { chacha_proofs, poly_proofs, wiring_proof, opening },
                ));
            }
            Err(ZkSlabError::GeneralPosition) => continue,
            Err(e) => return Err(format!("{e:?}")),
        }
    }
    Err("chacha20-poly1305 zk open: exceeded GeneralPosition retry limit".into())
}

/// Verify a zero-knowledge [`ChaCha20Poly1305ZkProof`] against public `(nonce, aad, ciphertext, tag)`.
pub fn verify_chacha20_poly1305_zk(
    nonce: &[u8; 12],
    aad: &[u8],
    ciphertext: &[u8],
    tag: &[u8; 16],
    proof: &ChaCha20Poly1305ZkProof,
) -> Result<(), String> {
    let chacha_circ = chacha20_xor_block();
    let poly_circ = poly1305_step();
    let n_enc = ciphertext.len().div_ceil(64);
    let (mac_data, _) = aead_poly1305_data(aad, ciphertext);
    let n_poly = mac_data.len() / 16;
    if proof.chacha_proofs.len() != 1 + n_enc || proof.poly_proofs.len() != n_poly {
        return Err("AEAD ZK proof segment count mismatch".into());
    }
    let (chacha_names, poly_names) = aead_segment_names(n_enc, n_poly);
    let layout = zk_aead_layout(&chacha_names, &poly_names)?;

    let chacha_cos: Vec<XorAndCo<'_>> = chacha_names
        .iter()
        .map(|n| XorAndCo::new(&layout, n, chacha_circ).map_err(|e| format!("{e:?}")))
        .collect::<Result<_, _>>()?;
    let poly_cos: Vec<XorAndCo<'_>> = poly_names
        .iter()
        .map(|n| XorAndCo::new(&layout, n, poly_circ).map_err(|e| format!("{e:?}")))
        .collect::<Result<_, _>>()?;

    let wiring = build_aead_wiring(
        |b, w| chacha_cos[b].position(&layout, w),
        |s, w| poly_cos[s].position(&layout, w),
        chacha_circ,
        poly_circ,
        nonce,
        aad,
        ciphertext,
        tag,
        n_enc,
    );
    let mut shapes = Vec::with_capacity(chacha_cos.len() + poly_cos.len() + 1);
    for co in &chacha_cos {
        shapes.push(co.hidden_shape(&layout).mask_shape());
    }
    for co in &poly_cos {
        shapes.push(co.hidden_shape(&layout).mask_shape());
    }
    shapes.push(wiring.hidden_shape(&layout).mask_shape());

    let stmt = aead_statement_bytes(nonce, aad, ciphertext, tag);
    let mut t = BinTranscript::new(AEAD_ZK_DOMAIN);
    let mut verifier = ZkSlabVerifier::new_uniform(
        layout,
        &shapes,
        &proof.opening,
        &stmt,
        BinZkProfile::Everyday80,
        &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain),
        &mut t,
    )
    .map_err(|e| format!("{e:?}"))?;
    for (co, pr) in chacha_cos.iter().zip(&proof.chacha_proofs) {
        verifier.run_hidden(co, pr, &mut t).map_err(|e| format!("{e:?}"))?;
    }
    for (co, pr) in poly_cos.iter().zip(&proof.poly_proofs) {
        verifier.run_hidden(co, pr, &mut t).map_err(|e| format!("{e:?}"))?;
    }
    verifier.run_hidden(&wiring, &proof.wiring_proof, &mut t).map_err(|e| format!("{e:?}"))?;
    verifier.finish_uniform(&proof.opening, &mut t).map_err(|e| format!("{e:?}"))
}
