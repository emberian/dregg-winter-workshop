// SPDX-License-Identifier: Apache-2.0 OR MIT
// Pure-JS, zero-dependency cryptographic & Solana transaction engine for dreggference:
// - SHA-256 & SHA-512 (works on HTTPS, localhost HTTP, and offline file://)
// - RFC 9861 TurboSHAKE256 (Keccak-p[1600, 12], rate 136 B, bit-exact with dreggference-wire)
// - RFC 8032 Ed25519 keygen, signing, on-curve check (for Solana PDAs), and birational X25519 map
// - Byte-exact dreggference-node DFCT (3-of-3 prompt) & DFRS (user response) AEAD envelopes
// - Fixed-bucket prompt/response padding policy (128 B / 256 B / 512 B inline Solana tx)
// - Native Solana legacy Transaction serializer + SubmitPrompt (op 6) & ChallengeErasure (op 13) builders
"use strict";

(function (root) {
  const U64_MASK = 0xffffffffffffffffn;
  const B58_ALPHA = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
  const B58_MAP = new Map(B58_ALPHA.split("").map((c, i) => [c, BigInt(i)]));

  // ---------------------------------------------------------------------------
  // Byte & Base58 Helpers
  // ---------------------------------------------------------------------------
  function hexToBytes(hex) {
    const clean = hex.trim().replace(/^0x/i, "");
    const out = new Uint8Array(clean.length / 2);
    for (let i = 0; i < out.length; i++) out[i] = parseInt(clean.slice(i * 2, i * 2 + 2), 16);
    return out;
  }

  function bytesToHex(bytes) {
    let s = "";
    for (let i = 0; i < bytes.length; i++) s += bytes[i].toString(16).padStart(2, "0");
    return s;
  }

  function asciiBytes(str) {
    const out = new Uint8Array(str.length);
    for (let i = 0; i < str.length; i++) out[i] = str.charCodeAt(i);
    return out;
  }

  function utf8Encode(str) {
    return new TextEncoder().encode(str);
  }

  function utf8Decode(bytes) {
    return new TextDecoder().decode(bytes);
  }

  function concatBytes(parts) {
    let total = 0;
    for (const p of parts) total += p.length;
    const out = new Uint8Array(total);
    let off = 0;
    for (const p of parts) {
      out.set(p, off);
      off += p.length;
    }
    return out;
  }

  function bytesEq(a, b) {
    if (a.length !== b.length) return false;
    let diff = 0;
    for (let i = 0; i < a.length; i++) diff |= a[i] ^ b[i];
    return diff === 0;
  }

  function compareBytesLex(a, b) {
    const len = Math.min(a.length, b.length);
    for (let i = 0; i < len; i++) {
      if (a[i] !== b[i]) return a[i] - b[i];
    }
    return a.length - b.length;
  }

  function u16LE(v) {
    return new Uint8Array([v & 0xff, (v >>> 8) & 0xff]);
  }

  function u32LE(v) {
    return new Uint8Array([v & 0xff, (v >>> 8) & 0xff, (v >>> 16) & 0xff, (v >>> 24) & 0xff]);
  }

  function u64LE(v) {
    let x = BigInt(v);
    const out = new Uint8Array(8);
    for (let i = 0; i < 8; i++) {
      out[i] = Number(x & 0xffn);
      x >>= 8n;
    }
    return out;
  }

  function readU16LE(b, off) {
    return b[off] | (b[off + 1] << 8);
  }

  function readU64LE(b, off) {
    let v = 0n;
    for (let i = 7; i >= 0; i--) v = (v << 8n) | BigInt(b[off + i]);
    return v;
  }

  function randomBytes(n) {
    const out = new Uint8Array(n);
    if (typeof crypto !== "undefined" && crypto.getRandomValues) {
      crypto.getRandomValues(out);
    } else {
      throw new Error("Secure browser randomness is unavailable");
    }
    return out;
  }

  function bytesToBase58(bytes) {
    let n = 0n;
    for (let i = 0; i < bytes.length; i++) n = (n << 8n) + BigInt(bytes[i]);
    let out = "";
    while (n > 0n) {
      out = B58_ALPHA[Number(n % 58n)] + out;
      n /= 58n;
    }
    for (let i = 0; i < bytes.length; i++) {
      if (bytes[i] === 0) out = "1" + out;
      else break;
    }
    return out || "1";
  }

  function base58ToBytes(str, expectedLen) {
    const s = str.trim();
    let n = 0n;
    for (let i = 0; i < s.length; i++) {
      const digit = B58_MAP.get(s[i]);
      if (digit === undefined) throw new Error(`Invalid base58 character '${s[i]}'`);
      n = n * 58n + digit;
    }
    const raw = [];
    while (n > 0n) {
      raw.push(Number(n & 0xffn));
      n >>= 8n;
    }
    raw.reverse();
    let zeros = 0;
    while (zeros < s.length && s[zeros] === "1") zeros++;
    const out = new Uint8Array(zeros + raw.length);
    out.set(raw, zeros);
    if (expectedLen !== undefined && out.length !== expectedLen) {
      if (out.length < expectedLen) {
        const padded = new Uint8Array(expectedLen);
        padded.set(out, expectedLen - out.length);
        return padded;
      }
      throw new Error(`Expected ${expectedLen} bytes from base58, got ${out.length}`);
    }
    return out;
  }

  function bytesToBase64(bytes) {
    let bin = "";
    for (let i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
    return btoa(bin);
  }

  // ---------------------------------------------------------------------------
  // SHA-256 (FIPS 180-4)
  // ---------------------------------------------------------------------------
  const SHA256_K = new Uint32Array([
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
  ]);

  function sha256(msg) {
    const bitLen = BigInt(msg.length) * 8n;
    const padLen = ((msg.length + 9 + 63) >> 6) << 6;
    const buf = new Uint8Array(padLen);
    buf.set(msg);
    buf[msg.length] = 0x80;
    for (let i = 0; i < 8; i++) buf[padLen - 1 - i] = Number((bitLen >> BigInt(i * 8)) & 0xffn);
    let h0 = 0x6a09e667, h1 = 0xbb67ae85, h2 = 0x3c6ef372, h3 = 0xa54ff53a;
    let h4 = 0x510e527f, h5 = 0x9b05688c, h6 = 0x1f83d9ab, h7 = 0x5be0cd19;
    const w = new Uint32Array(64);
    for (let off = 0; off < padLen; off += 64) {
      for (let i = 0; i < 16; i++) {
        w[i] = ((buf[off + i * 4] << 24) | (buf[off + i * 4 + 1] << 16) |
                (buf[off + i * 4 + 2] << 8) | buf[off + i * 4 + 3]) >>> 0;
      }
      for (let i = 16; i < 64; i++) {
        const s0 = ((w[i - 15] >>> 7) | (w[i - 15] << 25)) ^ ((w[i - 15] >>> 18) | (w[i - 15] << 14)) ^ (w[i - 15] >>> 3);
        const s1 = ((w[i - 2] >>> 17) | (w[i - 2] << 15)) ^ ((w[i - 2] >>> 19) | (w[i - 2] << 13)) ^ (w[i - 2] >>> 10);
        w[i] = (w[i - 16] + s0 + w[i - 7] + s1) >>> 0;
      }
      let a = h0, b = h1, c = h2, d = h3, e = h4, f = h5, g = h6, h = h7;
      for (let i = 0; i < 64; i++) {
        const S1 = ((e >>> 6) | (e << 26)) ^ ((e >>> 11) | (e << 21)) ^ ((e >>> 25) | (e << 7));
        const ch = (e & f) ^ (~e & g);
        const t1 = (h + S1 + ch + SHA256_K[i] + w[i]) >>> 0;
        const S0 = ((a >>> 2) | (a << 30)) ^ ((a >>> 13) | (a << 19)) ^ ((a >>> 22) | (a << 10));
        const maj = (a & b) ^ (a & c) ^ (b & c);
        const t2 = (S0 + maj) >>> 0;
        h = g; g = f; f = e; e = (d + t1) >>> 0;
        d = c; c = b; b = a; a = (t1 + t2) >>> 0;
      }
      h0 = (h0 + a) >>> 0; h1 = (h1 + b) >>> 0; h2 = (h2 + c) >>> 0; h3 = (h3 + d) >>> 0;
      h4 = (h4 + e) >>> 0; h5 = (h5 + f) >>> 0; h6 = (h6 + g) >>> 0; h7 = (h7 + h) >>> 0;
    }
    const out = new Uint8Array(32);
    const hs = [h0, h1, h2, h3, h4, h5, h6, h7];
    for (let i = 0; i < 8; i++) {
      out[i * 4] = (hs[i] >>> 24) & 0xff;
      out[i * 4 + 1] = (hs[i] >>> 16) & 0xff;
      out[i * 4 + 2] = (hs[i] >>> 8) & 0xff;
      out[i * 4 + 3] = hs[i] & 0xff;
    }
    return out;
  }

  // ---------------------------------------------------------------------------
  // SHA-512 (FIPS 180-4, BigInt for exact RFC 8032 Ed25519 even over file://)
  // ---------------------------------------------------------------------------
  const SHA512_K = [
    0x428a2f98d728ae22n, 0x7137449123ef65cdn, 0xb5c0fbcfec4d3b2fn, 0xe9b5dba58189dbbcn,
    0x3956c25bf348b538n, 0x59f111f1b605d019n, 0x923f82a4af194f9bn, 0xab1c5ed5da6d8118n,
    0xd807aa98a3030242n, 0x12835b0145706fben, 0x243185be4ee4b28cn, 0x550c7dc3d5ffb4e2n,
    0x72be5d74f27b896fn, 0x80deb1fe3b1696b1n, 0x9bdc06a725c71235n, 0xc19bf174cf692694n,
    0xe49b69c19ef14ad2n, 0xefbe4786384f25e3n, 0x0fc19dc68b8cd5b5n, 0x240ca1cc77ac9c65n,
    0x2de92c6f592b0275n, 0x4a7484aa6ea6e483n, 0x5cb0a9dcbd41fbd4n, 0x76f988da831153b5n,
    0x983e5152ee66dfabn, 0xa831c66d2db43210n, 0xb00327c898fb213fn, 0xbf597fc7beef0ee4n,
    0xc6e00bf33da88fc2n, 0xd5a79147930aa725n, 0x06ca6351e003826fn, 0x142929670a0e6e70n,
    0x27b70a8546d22ffcn, 0x2e1b21385c26c926n, 0x4d2c6dfc5ac42aedn, 0x53380d139d95b3dfn,
    0x650a73548baf63den, 0x766a0abb3c77b2a8n, 0x81c2c92e47edaee6n, 0x92722c851482353bn,
    0xa2bfe8a14cf10364n, 0xa81a664bbc423001n, 0xc24b8b70d0f89791n, 0xc76c51a30654be30n,
    0xd192e819d6ef5218n, 0xd69906245565a910n, 0xf40e35855771202an, 0x106aa07032bbd1b8n,
    0x19a4c116b8d2d0c8n, 0x1e376c085141ab53n, 0x2748774cdf8eeb99n, 0x34b0bcb5e19b48a8n,
    0x391c0cb3c5c95a63n, 0x4ed8aa4ae3418acbn, 0x5b9cca4f7763e373n, 0x682e6ff3d6b2b8a3n,
    0x748f82ee5defb2fcn, 0x78a5636f43172f60n, 0x84c87814a1f0ab72n, 0x8cc702081a6439ecn,
    0x90befffa23631e28n, 0xa4506cebde82bde9n, 0xbef9a3f7b2c67915n, 0xc67178f2e372532bn,
    0xca273eceea26619cn, 0xd186b8c721c0c207n, 0xeada7dd6cde0eb1en, 0xf57d4f7fee6ed178n,
    0x06f067aa72176fban, 0x0a637dc5a2c898a6n, 0x113f9804bef90daen, 0x1b710b35131c471bn,
    0x28db77f523047d84n, 0x32caab7b40c72493n, 0x3c9ebe0a15c9bebcn, 0x431d67c49c100d4cn,
    0x4cc5d4becb3e42b6n, 0x597f299cfc657e2an, 0x5fcb6fab3ad6faecn, 0x6c44198c4a475817n,
  ];
  const rotr64 = (x, n) => ((x >> n) | ((x << (64n - n)) & U64_MASK)) & U64_MASK;

  function sha512(msg) {
    const bitLen = BigInt(msg.length) * 8n;
    const padLen = ((msg.length + 17 + 127) >> 7) << 7;
    const buf = new Uint8Array(padLen);
    buf.set(msg);
    buf[msg.length] = 0x80;
    for (let i = 0; i < 16; i++) buf[padLen - 1 - i] = Number((bitLen >> BigInt(i * 8)) & 0xffn);
    const H = [
      0x6a09e667f3bcc908n, 0xbb67ae8584caa73bn, 0x3c6ef372fe94f82bn, 0xa54ff53a5f1d36f1n,
      0x510e527fade682d1n, 0x9b05688c2b3e6c1fn, 0x1f83d9abfb41bd6bn, 0x5be0cd19137e2179n,
    ];
    const w = new Array(80);
    for (let off = 0; off < padLen; off += 128) {
      for (let i = 0; i < 16; i++) {
        let v = 0n;
        for (let b = 0; b < 8; b++) v = (v << 8n) | BigInt(buf[off + i * 8 + b]);
        w[i] = v;
      }
      for (let i = 16; i < 80; i++) {
        const s0 = rotr64(w[i - 15], 1n) ^ rotr64(w[i - 15], 8n) ^ (w[i - 15] >> 7n);
        const s1 = rotr64(w[i - 2], 19n) ^ rotr64(w[i - 2], 61n) ^ (w[i - 2] >> 6n);
        w[i] = (w[i - 16] + s0 + w[i - 7] + s1) & U64_MASK;
      }
      let [a, b, c, d, e, f, g, h] = H;
      for (let i = 0; i < 80; i++) {
        const S1 = rotr64(e, 14n) ^ rotr64(e, 18n) ^ rotr64(e, 41n);
        const ch = (e & f) ^ ((~e & U64_MASK) & g);
        const t1 = (h + S1 + ch + SHA512_K[i] + w[i]) & U64_MASK;
        const S0 = rotr64(a, 28n) ^ rotr64(a, 34n) ^ rotr64(a, 39n);
        const maj = (a & b) ^ (a & c) ^ (b & c);
        const t2 = (S0 + maj) & U64_MASK;
        h = g; g = f; f = e; e = (d + t1) & U64_MASK;
        d = c; c = b; b = a; a = (t1 + t2) & U64_MASK;
      }
      H[0] = (H[0] + a) & U64_MASK; H[1] = (H[1] + b) & U64_MASK;
      H[2] = (H[2] + c) & U64_MASK; H[3] = (H[3] + d) & U64_MASK;
      H[4] = (H[4] + e) & U64_MASK; H[5] = (H[5] + f) & U64_MASK;
      H[6] = (H[6] + g) & U64_MASK; H[7] = (H[7] + h) & U64_MASK;
    }
    const out = new Uint8Array(64);
    for (let i = 0; i < 8; i++) {
      for (let b = 0; b < 8; b++) out[i * 8 + b] = Number((H[i] >> BigInt((7 - b) * 8)) & 0xffn);
    }
    return out;
  }

  // ---------------------------------------------------------------------------
  // RFC 9861 TurboSHAKE256 (Keccak-p[1600, 12], rate = 136 B)
  // Bit-exact with dreggference-wire/src/keccak.rs
  // ---------------------------------------------------------------------------
  const TS_RATE = 136;
  const RC12 = [
    0x000000008000808bn, 0x800000000000008bn, 0x8000000000008089n, 0x8000000000008003n,
    0x8000000000008002n, 0x8000000000000080n, 0x000000000000800an, 0x800000008000000an,
    0x8000000080008081n, 0x8000000000008080n, 0x0000000080000001n, 0x8000000080008008n,
  ];
  const rotl64 = (x, n) => (((x << n) & U64_MASK) | (x >> (64n - n))) & U64_MASK;

  function keccakP12(a) {
    for (let r = 0; r < 12; r++) {
      const c0 = a[0] ^ a[5] ^ a[10] ^ a[15] ^ a[20];
      const c1 = a[1] ^ a[6] ^ a[11] ^ a[16] ^ a[21];
      const c2 = a[2] ^ a[7] ^ a[12] ^ a[17] ^ a[22];
      const c3 = a[3] ^ a[8] ^ a[13] ^ a[18] ^ a[23];
      const c4 = a[4] ^ a[9] ^ a[14] ^ a[19] ^ a[24];
      const d0 = c4 ^ rotl64(c1, 1n);
      const d1 = c0 ^ rotl64(c2, 1n);
      const d2 = c1 ^ rotl64(c3, 1n);
      const d3 = c2 ^ rotl64(c4, 1n);
      const d4 = c3 ^ rotl64(c0, 1n);

      const b00 = a[0] ^ d0;
      const b01 = rotl64(a[6] ^ d1, 44n);
      const b02 = rotl64(a[12] ^ d2, 43n);
      const b03 = rotl64(a[18] ^ d3, 21n);
      const b04 = rotl64(a[24] ^ d4, 14n);
      const b05 = rotl64(a[3] ^ d3, 28n);
      const b06 = rotl64(a[9] ^ d4, 20n);
      const b07 = rotl64(a[10] ^ d0, 3n);
      const b08 = rotl64(a[16] ^ d1, 45n);
      const b09 = rotl64(a[22] ^ d2, 61n);
      const b10 = rotl64(a[1] ^ d1, 1n);
      const b11 = rotl64(a[7] ^ d2, 6n);
      const b12 = rotl64(a[13] ^ d3, 25n);
      const b13 = rotl64(a[19] ^ d4, 8n);
      const b14 = rotl64(a[20] ^ d0, 18n);
      const b15 = rotl64(a[4] ^ d4, 27n);
      const b16 = rotl64(a[5] ^ d0, 36n);
      const b17 = rotl64(a[11] ^ d1, 10n);
      const b18 = rotl64(a[17] ^ d2, 15n);
      const b19 = rotl64(a[23] ^ d3, 56n);
      const b20 = rotl64(a[2] ^ d2, 62n);
      const b21 = rotl64(a[8] ^ d3, 55n);
      const b22 = rotl64(a[14] ^ d4, 39n);
      const b23 = rotl64(a[15] ^ d0, 41n);
      const b24 = rotl64(a[21] ^ d1, 2n);

      a[0] = b00 ^ ((~b01 & U64_MASK) & b02) ^ RC12[r];
      a[1] = b01 ^ ((~b02 & U64_MASK) & b03);
      a[2] = b02 ^ ((~b03 & U64_MASK) & b04);
      a[3] = b03 ^ ((~b04 & U64_MASK) & b00);
      a[4] = b04 ^ ((~b00 & U64_MASK) & b01);

      a[5] = b05 ^ ((~b06 & U64_MASK) & b07);
      a[6] = b06 ^ ((~b07 & U64_MASK) & b08);
      a[7] = b07 ^ ((~b08 & U64_MASK) & b09);
      a[8] = b08 ^ ((~b09 & U64_MASK) & b05);
      a[9] = b09 ^ ((~b05 & U64_MASK) & b06);

      a[10] = b10 ^ ((~b11 & U64_MASK) & b12);
      a[11] = b11 ^ ((~b12 & U64_MASK) & b13);
      a[12] = b12 ^ ((~b13 & U64_MASK) & b14);
      a[13] = b13 ^ ((~b14 & U64_MASK) & b10);
      a[14] = b14 ^ ((~b10 & U64_MASK) & b11);

      a[15] = b15 ^ ((~b16 & U64_MASK) & b17);
      a[16] = b16 ^ ((~b17 & U64_MASK) & b18);
      a[17] = b17 ^ ((~b18 & U64_MASK) & b19);
      a[18] = b18 ^ ((~b19 & U64_MASK) & b15);
      a[19] = b19 ^ ((~b15 & U64_MASK) & b16);

      a[20] = b20 ^ ((~b21 & U64_MASK) & b22);
      a[21] = b21 ^ ((~b22 & U64_MASK) & b23);
      a[22] = b22 ^ ((~b23 & U64_MASK) & b24);
      a[23] = b23 ^ ((~b24 & U64_MASK) & b20);
      a[24] = b24 ^ ((~b20 & U64_MASK) & b21);
    }
  }

  function turboShake256(domain, parts, outLen) {
    const st = new Array(25).fill(0n);
    let pos = 0;
    const xorByte = (i, b) => {
      st[i >> 3] ^= BigInt(b) << BigInt((i & 7) * 8);
    };
    for (const part of parts) {
      for (let i = 0; i < part.length; i++) {
        xorByte(pos, part[i]);
        pos++;
        if (pos === TS_RATE) {
          keccakP12(st);
          pos = 0;
        }
      }
    }
    xorByte(pos, domain);
    xorByte(TS_RATE - 1, 0x80);
    keccakP12(st);
    const out = new Uint8Array(outLen);
    let written = 0;
    while (written < outLen) {
      const take = Math.min(TS_RATE, outLen - written);
      for (let i = 0; i < take; i++) {
        out[written + i] = Number((st[i >> 3] >> BigInt((i & 7) * 8)) & 0xffn);
      }
      written += take;
      if (written < outLen) keccakP12(st);
    }
    return out;
  }

  // ---------------------------------------------------------------------------
  // Curve25519 / RFC 8032 Ed25519 + Birational X25519 (BigInt over GF(2^255-19))
  // ---------------------------------------------------------------------------
  const FP = (1n << 255n) - 19n;
  const ED_L = (1n << 252n) + 27742317777372353535851937790883648493n;
  const ED_D = 37095705934669439343138083508754565189542113879843219016388785533085940283555n;
  const ED_SQRT_M1 = 19681161376707505956807079304988542015446066515923890162744021073123829784752n;
  const ED_BX = 15112221349535400772501151409588531511454012693041857206046113283949847762202n;
  const ED_BY = 46316835694926478169428394003475163141307993866256225615783033603165251855960n;

  const modP = (x) => {
    const r = x % FP;
    return r >= 0n ? r : r + FP;
  };

  function modPow(base, exp, m) {
    let r = 1n;
    let b = ((base % m) + m) % m;
    let e = exp;
    while (e > 0n) {
      if (e & 1n) r = (r * b) % m;
      b = (b * b) % m;
      e >>= 1n;
    }
    return r;
  }

  const invP = (x) => modPow(x, FP - 2n, FP);

  function leBytesToBigInt(bytes) {
    let v = 0n;
    for (let i = bytes.length - 1; i >= 0; i--) v = (v << 8n) | BigInt(bytes[i]);
    return v;
  }

  function bigIntToLeBytes(val, len) {
    let x = val;
    const out = new Uint8Array(len);
    for (let i = 0; i < len; i++) {
      out[i] = Number(x & 0xffn);
      x >>= 8n;
    }
    return out;
  }

  // Extended twisted Edwards coordinates [X, Y, Z, T]
  const ED_ZERO = [0n, 1n, 1n, 0n];
  const ED_BASE = [ED_BX, ED_BY, 1n, modP(ED_BX * ED_BY)];

  function edAdd(p, q) {
    const [X1, Y1, Z1, T1] = p;
    const [X2, Y2, Z2, T2] = q;
    const A = modP((Y1 - X1) * (Y2 - X2));
    const B = modP((Y1 + X1) * (Y2 + X2));
    const C = modP(2n * ED_D * T1 * T2);
    const D = modP(2n * Z1 * Z2);
    const E = modP(B - A);
    const F = modP(D - C);
    const G = modP(D + C);
    const H = modP(B + A);
    return [modP(E * F), modP(G * H), modP(F * G), modP(E * H)];
  }

  function edScalarMul(pt, scalar) {
    let res = ED_ZERO;
    let addend = pt;
    let k = scalar;
    while (k > 0n) {
      if (k & 1n) res = edAdd(res, addend);
      addend = edAdd(addend, addend);
      k >>= 1n;
    }
    return res;
  }

  function edEncode(pt) {
    const zi = invP(pt[2]);
    const x = modP(pt[0] * zi);
    const y = modP(pt[1] * zi);
    const out = bigIntToLeBytes(y, 32);
    if (x & 1n) out[31] |= 0x80;
    return out;
  }

  function decodePoint(bytes32) {
    if (bytes32.length !== 32) return null;
    const sign = (bytes32[31] >>> 7) & 1;
    const copy = new Uint8Array(bytes32);
    copy[31] &= 0x7f;
    const y = leBytesToBigInt(copy);
    if (y >= FP) return null;
    const y2 = modP(y * y);
    const u = modP(y2 - 1n);
    const v = modP(ED_D * y2 + 1n);
    const v3 = modP(v * v * v);
    const v7 = modP(v3 * v3 * v);
    let x = modP(u * v3 * modPow(modP(u * v7), (FP - 5n) / 8n, FP));
    const check = modP(v * x * x);
    if (check !== u) {
      if (check === modP(-u)) x = modP(x * ED_SQRT_M1);
      else return null;
    }
    if (x === 0n && sign === 1) return null;
    if (Number(x & 1n) !== sign) x = modP(-x);
    return [x, y, 1n, modP(x*y)];
  }

  function edIsOnCurve(bytes) { return decodePoint(bytes) !== null; }

  function ed25519Verify(pk, message, signature) {
    if (signature.length !== 64) return false;
    const rBytes = signature.slice(0, 32);
    const r = decodePoint(rBytes), a = decodePoint(pk);
    const scalar = leBytesToBigInt(signature.slice(32));
    const identity = edEncode(ED_ZERO);
    if (!r || !a || scalar >= ED_L || [r, a].some(p => bytesEq(edEncode(edScalarMul(p, 8n)), identity))) return false;
    const challenge = leBytesToBigInt(sha512(concatBytes([rBytes, pk, message]))) % ED_L;
    return bytesEq(edEncode(edScalarMul(ED_BASE, scalar)), edEncode(edAdd(r, edScalarMul(a, challenge))));
  }

  function ed25519KeypairFromSeed(seed32) {
    const h = sha512(seed32);
    const aBytes = new Uint8Array(h.slice(0, 32));
    aBytes[0] &= 248;
    aBytes[31] &= 127;
    aBytes[31] |= 64;
    const a = leBytesToBigInt(aBytes);
    const publicKey = edEncode(edScalarMul(ED_BASE, a));
    return { seed: new Uint8Array(seed32), publicKey, x25519Secret: new Uint8Array(h.slice(0, 32)) };
  }

  function ed25519Sign(seed32, message) {
    const h = sha512(seed32);
    const aBytes = new Uint8Array(h.slice(0, 32));
    aBytes[0] &= 248;
    aBytes[31] &= 127;
    aBytes[31] |= 64;
    const a = leBytesToBigInt(aBytes);
    const prefix = h.slice(32, 64);
    const pub = edEncode(edScalarMul(ED_BASE, a));

    const r = leBytesToBigInt(sha512(concatBytes([prefix, message]))) % ED_L;
    const R = edEncode(edScalarMul(ED_BASE, r));
    const k = leBytesToBigInt(sha512(concatBytes([R, pub, message]))) % ED_L;
    const S = (r + k * a) % ED_L;
    return concatBytes([R, bigIntToLeBytes(S, 32)]);
  }

  function ed25519PkToMontgomery(pk32) {
    if (!edIsOnCurve(pk32)) throw new Error("Invalid Ed25519 public key (not on curve)");
    const copy = new Uint8Array(pk32);
    copy[31] &= 0x7f;
    const y = leBytesToBigInt(copy);
    // u = (1 + y) / (1 - y) mod p  (exact birational map, matches curve25519-dalek)
    const denom = modP(1n - y);
    const u = denom === 0n ? 0n : modP((1n + y) * invP(denom));
    return bigIntToLeBytes(u, 32);
  }

  function x25519Mul(secret32, uBytes32) {
    const kBytes = new Uint8Array(secret32);
    kBytes[0] &= 248;
    kBytes[31] &= 127;
    kBytes[31] |= 64;
    const k = leBytesToBigInt(kBytes);

    const uCopy = new Uint8Array(uBytes32);
    uCopy[31] &= 0x7f;
    const x1 = leBytesToBigInt(uCopy) % FP;

    let x2 = 1n, z2 = 0n, x3 = x1, z3 = 1n, swap = 0n;
    const a24 = 121665n;
    for (let t = 254; t >= 0; t--) {
      const kt = (k >> BigInt(t)) & 1n;
      if ((swap ^ kt) === 1n) {
        [x2, x3] = [x3, x2];
        [z2, z3] = [z3, z2];
      }
      swap = kt;
      const A = modP(x2 + z2);
      const AA = modP(A * A);
      const B = modP(x2 - z2);
      const BB = modP(B * B);
      const E = modP(AA - BB);
      const C = modP(x3 + z3);
      const D = modP(x3 - z3);
      const DA = modP(D * A);
      const CB = modP(C * B);
      const x3Next = modP((DA + CB) * (DA + CB));
      const z3Next = modP(x1 * modP((DA - CB) * (DA - CB)));
      const x2Next = modP(AA * BB);
      const z2Next = modP(E * modP(AA + a24 * E));
      x2 = x2Next; z2 = z2Next; x3 = x3Next; z3 = z3Next;
    }
    if (swap === 1n) {
      [x2, x3] = [x3, x2];
      [z2, z3] = [z3, z2];
    }
    const out = bigIntToLeBytes(modP(x2 * invP(z2)), 32);
    if (out.every((b) => b === 0)) throw new Error("Low-order Curve25519 shared secret rejected");
    return out;
  }

  const X25519_BASEPOINT = new Uint8Array(32);
  X25519_BASEPOINT[0] = 9;

  function x25519PublicKey(secret32) {
    return x25519Mul(secret32, X25519_BASEPOINT);
  }

  // ---------------------------------------------------------------------------
  // Byte-Exact dreggference-node Prompt (DFCT) & Response (DFRS) AEAD Envelopes
  // Matches crates/dreggference-node/src/crypto.rs bit-for-bit!
  // ---------------------------------------------------------------------------
  const PROMPT_MAGIC = asciiBytes("DFCT");
  const RESPONSE_MAGIC = asciiBytes("DFRS");
  const ENVELOPE_VER = 1;
  const ENVELOPE_OVERHEAD = 53;

  function canonicalCommitteeOrder(committee3) {
    return committee3.map((pk) => new Uint8Array(pk)).sort(compareBytesLex);
  }

  function deriveCustodianMask(idx, custodianPk, modelId, ephemPk, shared, ptLen) {
    const raw = turboShake256(
      0x41,
      [
        asciiBytes("dreggference/prompt-share/v1"),
        new Uint8Array([idx]),
        custodianPk,
        u64LE(modelId),
        ephemPk,
        shared,
        u64LE(ptLen),
      ],
      32 + ptLen
    );
    return { macShare: raw.slice(0, 32), pad: raw.slice(32) };
  }

  function computePromptTag(macKey, modelId, ordered3, ephemPk, ciphertext) {
    return turboShake256(
      0x42,
      [
        asciiBytes("dreggference/prompt-aead/v1"),
        macKey,
        new Uint8Array([ENVELOPE_VER]),
        u64LE(modelId),
        ordered3[0],
        ordered3[1],
        ordered3[2],
        ephemPk,
        u64LE(ciphertext.length),
        ciphertext,
      ],
      16
    );
  }

  function encryptPromptForCommittee(committee3, modelId, plaintext, ephemSecret32) {
    const ordered = canonicalCommitteeOrder(committee3);
    const ephemPk = x25519PublicKey(ephemSecret32);
    const combinedPad = new Uint8Array(plaintext.length);
    const combinedMac = new Uint8Array(32);

    for (let idx = 0; idx < 3; idx++) {
      const peerMont = ed25519PkToMontgomery(ordered[idx]);
      const shared = x25519Mul(ephemSecret32, peerMont);
      const { pad, macShare } = deriveCustodianMask(idx, ordered[idx], modelId, ephemPk, shared, plaintext.length);
      for (let i = 0; i < plaintext.length; i++) combinedPad[i] ^= pad[i];
      for (let i = 0; i < 32; i++) combinedMac[i] ^= macShare[i];
    }

    const ciphertext = new Uint8Array(plaintext.length);
    for (let i = 0; i < plaintext.length; i++) ciphertext[i] = plaintext[i] ^ combinedPad[i];
    const tag = computePromptTag(combinedMac, modelId, ordered, ephemPk, ciphertext);
    const wire = concatBytes([PROMPT_MAGIC, new Uint8Array([ENVELOPE_VER]), ephemPk, tag, ciphertext]);
    return { ephemPk, tag, ciphertext, wire };
  }

  function decryptPromptWith3Custodians(custodianKps3, modelId, wire) {
    if (wire.length < ENVELOPE_OVERHEAD || !bytesEq(wire.slice(0, 4), PROMPT_MAGIC) || wire[4] !== ENVELOPE_VER) {
      throw new Error("Malformed DFCT prompt envelope");
    }
    const ephemPk = wire.slice(5, 37);
    const tag = wire.slice(37, 53);
    const ciphertext = wire.slice(53);
    const ordered = canonicalCommitteeOrder(custodianKps3.map((k) => k.publicKey));
    const combinedPad = new Uint8Array(ciphertext.length);
    const combinedMac = new Uint8Array(32);

    for (let idx = 0; idx < 3; idx++) {
      const kp = custodianKps3.find((k) => bytesEq(k.publicKey, ordered[idx]));
      if (!kp) throw new Error("Missing custodian keypair for committee member");
      const shared = x25519Mul(kp.x25519Secret, ephemPk);
      const { pad, macShare } = deriveCustodianMask(idx, ordered[idx], modelId, ephemPk, shared, ciphertext.length);
      for (let i = 0; i < ciphertext.length; i++) combinedPad[i] ^= pad[i];
      for (let i = 0; i < 32; i++) combinedMac[i] ^= macShare[i];
    }

    const expectedTag = computePromptTag(combinedMac, modelId, ordered, ephemPk, ciphertext);
    if (!bytesEq(expectedTag, tag)) throw new Error("DFCT authentication tag mismatch");
    const plaintext = new Uint8Array(ciphertext.length);
    for (let i = 0; i < ciphertext.length; i++) plaintext[i] = ciphertext[i] ^ combinedPad[i];
    return plaintext;
  }

  const RESPONSE_VERSION = 2;
  function deriveResponseStream(program, jobId, modelId, userPk, ephemPk, shared, len) {
    const raw = turboShake256(
      0x44,
      [
        asciiBytes("dreggference/response-kdf/v2"),
        program,
        u64LE(jobId),
        u64LE(modelId),
        userPk,
        ephemPk,
        shared,
        u64LE(len),
      ],
      32 + len
    );
    return { macKey: raw.slice(0, 32), pad: raw.slice(32) };
  }

  function computeResponseTag(program, macKey, jobId, modelId, userPk, ephemPk, ciphertext) {
    return turboShake256(
      0x45,
      [
        asciiBytes("dreggference/response-aead/v2"),
        program,
        macKey,
        new Uint8Array([RESPONSE_VERSION]),
        u64LE(jobId),
        u64LE(modelId),
        userPk,
        ephemPk,
        u64LE(ciphertext.length),
        ciphertext,
      ],
      16
    );
  }

  function encryptResponseForUser(program, userPk, jobId, modelId, plaintext, ephemSecret32) {
    const ephemPk = x25519PublicKey(ephemSecret32);
    const userMont = ed25519PkToMontgomery(userPk);
    const shared = x25519Mul(ephemSecret32, userMont);
    const { pad, macKey } = deriveResponseStream(program, jobId, modelId, userPk, ephemPk, shared, plaintext.length);
    const ciphertext = new Uint8Array(plaintext.length);
    for (let i = 0; i < plaintext.length; i++) ciphertext[i] = plaintext[i] ^ pad[i];
    const tag = computeResponseTag(program, macKey, jobId, modelId, userPk, ephemPk, ciphertext);
    const wire = concatBytes([RESPONSE_MAGIC, new Uint8Array([RESPONSE_VERSION]), ephemPk, tag, ciphertext]);
    return { ephemPk, tag, ciphertext, wire };
  }

  function decryptResponseAsUser(program, userKp, jobId, modelId, wire) {
    if (wire.length < ENVELOPE_OVERHEAD || !bytesEq(wire.slice(0, 4), RESPONSE_MAGIC) || wire[4] !== RESPONSE_VERSION) {
      throw new Error("Malformed DFRS response envelope");
    }
    const ephemPk = wire.slice(5, 37);
    const tag = wire.slice(37, 53);
    const ciphertext = wire.slice(53);
    const shared = x25519Mul(userKp.x25519Secret, ephemPk);
    const { pad, macKey } = deriveResponseStream(program, jobId, modelId, userKp.publicKey, ephemPk, shared, ciphertext.length);
    const expectedTag = computeResponseTag(program, macKey, jobId, modelId, userKp.publicKey, ephemPk, ciphertext);
    if (!bytesEq(expectedTag, tag)) throw new Error("DFRS authentication tag mismatch");
    const plaintext = new Uint8Array(ciphertext.length);
    for (let i = 0; i < ciphertext.length; i++) plaintext[i] = ciphertext[i] ^ pad[i];
    return plaintext;
  }

  // ---------------------------------------------------------------------------
  // Fixed-Bucket Padding Policy (mitigates prompt & output length side channels)
  // Layout inside DFCT/DFRS plaintext:
  //   "DP" (2 B) || ver=1 (1 B) || out_bucket (u16 LE) || jitter_ms (u16 LE)
  //   || msg_len (u16 LE) || utf8_msg (msg_len B) || random_pad (remaining B)
  // Total wire size = 53 B AEAD envelope + padded_inner_len === bucketBytes (128/256/512 B)
  // ---------------------------------------------------------------------------
  const PAD_HEADER_LEN = 9;

  function padToFixedBucket(text, bucketWireBytes, outputTokenBucket, timingJitterMs) {
    const msg = utf8Encode(text);
    const innerTarget = bucketWireBytes - ENVELOPE_OVERHEAD;
    const maxMsgLen = innerTarget - PAD_HEADER_LEN;
    if (msg.length > maxMsgLen) {
      throw new Error(`Prompt (${msg.length} B UTF-8) exceeds ${bucketWireBytes} B bucket capacity (${maxMsgLen} B max); pick a larger bucket.`);
    }
    const padLen = maxMsgLen - msg.length;
    const padBytes = randomBytes(padLen);
    const inner = concatBytes([
      asciiBytes("DP"),
      new Uint8Array([1]),
      u16LE(outputTokenBucket),
      u16LE(timingJitterMs),
      u16LE(msg.length),
      msg,
      padBytes,
    ]);
    return {
      inner,
      msgLen: msg.length,
      headerLen: PAD_HEADER_LEN,
      padLen,
      envelopeOverhead: ENVELOPE_OVERHEAD,
      totalWireBytes: inner.length + ENVELOPE_OVERHEAD,
    };
  }

  function unpadFromFixedBucket(innerBytes) {
    if (innerBytes.length >= PAD_HEADER_LEN && innerBytes[0] === 0x44 && innerBytes[1] === 0x50 && innerBytes[2] === 1) {
      const outputTokenBucket = readU16LE(innerBytes, 3);
      const timingJitterMs = readU16LE(innerBytes, 5);
      const msgLen = readU16LE(innerBytes, 7);
      if (PAD_HEADER_LEN + msgLen <= innerBytes.length) {
        return {
          framed: true,
          text: utf8Decode(innerBytes.slice(PAD_HEADER_LEN, PAD_HEADER_LEN + msgLen)),
          msgLen,
          padLen: innerBytes.length - PAD_HEADER_LEN - msgLen,
          outputTokenBucket,
          timingJitterMs,
        };
      }
    }
    return { framed: false, text: utf8Decode(innerBytes), msgLen: innerBytes.length, padLen: 0 };
  }

  // ---------------------------------------------------------------------------
  // Solana PDA Derivation & Legacy Transaction Builder (Zero External SDK!)
  // ---------------------------------------------------------------------------
  const PDA_MARKER = asciiBytes("ProgramDerivedAddress");
  const SYSTEM_PROGRAM_ID = new Uint8Array(32); // 11111111111111111111111111111111

  function findProgramAddress(seeds, programIdBytes) {
    for (let bump = 255; bump >= 0; bump--) {
      const candidate = sha256(concatBytes([...seeds, new Uint8Array([bump]), programIdBytes, PDA_MARKER]));
      if (!edIsOnCurve(candidate)) {
        return { address: candidate, base58: bytesToBase58(candidate), bump };
      }
    }
    throw new Error("Unable to derive valid PDA");
  }

  function encodeCompactU16(val) {
    const out = [];
    let rem = val;
    for (;;) {
      let elem = rem & 0x7f;
      rem >>= 7;
      if (rem === 0) {
        out.push(elem);
        return new Uint8Array(out);
      }
      out.push(elem | 0x80);
    }
  }

  function compileLegacyMessage(feePayerBytes, recentBlockhashB58, instructions) {
    const metaMap = new Map();
    const touch = (pkBytes, isSigner, isWritable) => {
      const key = bytesToHex(pkBytes);
      const cur = metaMap.get(key);
      if (cur) {
        cur.isSigner = cur.isSigner || isSigner;
        cur.isWritable = cur.isWritable || isWritable;
      } else {
        metaMap.set(key, { pk: new Uint8Array(pkBytes), key, isSigner, isWritable });
      }
    };
    touch(feePayerBytes, true, true);
    for (const ix of instructions) {
      for (const acc of ix.accounts) touch(acc.pubkey, acc.isSigner, acc.isWritable);
      touch(ix.programId, false, false);
    }

    const payerKey = bytesToHex(feePayerBytes);
    const list = Array.from(metaMap.values()).sort((a, b) => {
      if (a.key === payerKey) return -1;
      if (b.key === payerKey) return 1;
      if (a.isSigner !== b.isSigner) return a.isSigner ? -1 : 1;
      if (a.isWritable !== b.isWritable) return a.isWritable ? -1 : 1;
      return a.key < b.key ? -1 : a.key > b.key ? 1 : 0;
    });

    const idxOf = new Map(list.map((m, i) => [m.key, i]));
    let numReqSigs = 0, numRoSigned = 0, numRoUnsigned = 0;
    for (const m of list) {
      if (m.isSigner) {
        numReqSigs++;
        if (!m.isWritable) numRoSigned++;
      } else if (!m.isWritable) {
        numRoUnsigned++;
      }
    }

    const blockhashBytes = base58ToBytes(recentBlockhashB58, 32);
    const ixParts = [encodeCompactU16(instructions.length)];
    for (const ix of instructions) {
      ixParts.push(new Uint8Array([idxOf.get(bytesToHex(ix.programId))]));
      ixParts.push(encodeCompactU16(ix.accounts.length));
      ixParts.push(new Uint8Array(ix.accounts.map((a) => idxOf.get(bytesToHex(a.pubkey)))));
      ixParts.push(encodeCompactU16(ix.data.length));
      ixParts.push(ix.data);
    }

    const message = concatBytes([
      new Uint8Array([numReqSigs, numRoSigned, numRoUnsigned]),
      encodeCompactU16(list.length),
      ...list.map((m) => m.pk),
      blockhashBytes,
      ...ixParts,
    ]);
    return { message, numReqSigs, accountKeys: list.map((m) => m.pk) };
  }

  function buildUnsignedLegacyTx(feePayerBytes, recentBlockhashB58, instructions) {
    const compiled = compileLegacyMessage(feePayerBytes, recentBlockhashB58, instructions);
    const sigs = Array.from({ length: compiled.numReqSigs }, () => new Uint8Array(64));
    const serialize = () => concatBytes([encodeCompactU16(sigs.length), ...sigs, compiled.message]);
    return {
      ...compiled,
      signatures: sigs,
      serialize,
      signWithSeed(seed32) {
        sigs[0] = ed25519Sign(seed32, compiled.message);
        return serialize();
      },
    };
  }

  function buildSubmitPromptSolIx({ programIdBytes, userBytes, jobId, modelId, mode, escrowLamports, promptPayload }) {
    const configPda = findProgramAddress([asciiBytes("config")], programIdBytes).address;
    const registryPda = findProgramAddress([asciiBytes("registry")], programIdBytes).address;
    const modelPda = findProgramAddress([asciiBytes("model"), u64LE(modelId)], programIdBytes).address;
    const jobPda = findProgramAddress([asciiBytes("job"), u64LE(jobId)], programIdBytes).address;

    const data = concatBytes([
      new Uint8Array([6]), // ix::SUBMIT_PROMPT
      u64LE(modelId),
      new Uint8Array([mode]),
      u64LE(escrowLamports),
      new Uint8Array([9]), // SOL decimals
      new Uint8Array([0]), // inline payload (<= 600 B)
      u16LE(promptPayload.length),
      promptPayload,
    ]);
    return {
      jobPda,
      jobPdaBase58: bytesToBase58(jobPda),
      instruction: {
        programId: programIdBytes,
        accounts: [
          { pubkey: userBytes, isSigner: true, isWritable: true },
          { pubkey: configPda, isSigner: false, isWritable: true },
          { pubkey: registryPda, isSigner: false, isWritable: false },
          { pubkey: modelPda, isSigner: false, isWritable: false },
          { pubkey: jobPda, isSigner: false, isWritable: true },
          { pubkey: SYSTEM_PROGRAM_ID, isSigner: false, isWritable: false },
        ],
        data,
      },
    };
  }

  function buildChallengeErasureIx({ programIdBytes, challengerBytes, jobId, committee }) {
    const configPda = findProgramAddress([asciiBytes("config")], programIdBytes).address;
    const jobPda = findProgramAddress([asciiBytes("job"), u64LE(jobId)], programIdBytes).address;
    const data = concatBytes([
      new Uint8Array([13]), // ix::CHALLENGE_ERASURE
      u64LE(jobId),
    ]);
    return {
      instruction: {
        programId: programIdBytes,
        accounts: [
          { pubkey: challengerBytes, isSigner: true, isWritable: false },
          { pubkey: configPda, isSigner: false, isWritable: false },
          { pubkey: jobPda, isSigner: false, isWritable: true },
          ...committee.map(key => ({
            pubkey: findProgramAddress([asciiBytes("operator"), key], programIdBytes).address,
            isSigner: false, isWritable: true,
          })),
        ],
        data,
      },
    };
  }

  root.dreggCrypto = {
    hexToBytes, bytesToHex, asciiBytes, utf8Encode, utf8Decode, concatBytes, bytesEq,
    u16LE, u32LE, u64LE, readU16LE, readU64LE, randomBytes,
    bytesToBase58, base58ToBytes, bytesToBase64,
    sha256, sha512, turboShake256,
    edIsOnCurve, ed25519KeypairFromSeed, ed25519Sign, ed25519Verify, ed25519PkToMontgomery, x25519PublicKey, x25519Mul,
    canonicalCommitteeOrder, encryptPromptForCommittee, decryptPromptWith3Custodians,
    encryptResponseForUser, decryptResponseAsUser,
    padToFixedBucket, unpadFromFixedBucket,
    findProgramAddress, buildUnsignedLegacyTx, buildSubmitPromptSolIx, buildChallengeErasureIx,
    ENVELOPE_OVERHEAD, PAD_HEADER_LEN,
  };
})(typeof self !== "undefined" ? self : globalThis);
