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

  // Keccak-p[1600, 12] with a Number (32-bit lane-pair) core: same permutation as
  // the BigInt formulation, an order of magnitude faster in the settlement hot path.
  // Each 64-bit lane is a [lo, hi] uint32 pair; rho offsets never hit 0 or 32.
  const RHO_LANE = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
  const RC12_PAIRS = RC12.map((rc) => [Number(rc & 0xffffffffn), Number((rc >> 32n) & 0xffffffffn)]);

  function keccakP12(a) {
    const xl = new Array(25), xh = new Array(25);
    for (let i = 0; i < 25; i++) {
      xl[i] = Number(a[i] & 0xffffffffn);
      xh[i] = Number((a[i] >> 32n) & 0xffffffffn);
    }
    const bl = new Array(25), bh = new Array(25);
    const cl = new Array(5), ch = new Array(5);
    for (let round = 0; round < 12; round++) {
      // theta
      for (let x = 0; x < 5; x++) {
        cl[x] = xl[x] ^ xl[x + 5] ^ xl[x + 10] ^ xl[x + 15] ^ xl[x + 20];
        ch[x] = xh[x] ^ xh[x + 5] ^ xh[x + 10] ^ xh[x + 15] ^ xh[x + 20];
      }
      for (let x = 0; x < 5; x++) {
        const pm = (x + 4) % 5, nx = (x + 1) % 5;
        // d = c[pm] ^ rotl(c[nx], 1)
        const dl = (cl[pm] ^ ((cl[nx] << 1) | (ch[nx] >>> 31))) >>> 0;
        const dh = (ch[pm] ^ ((ch[nx] << 1) | (cl[nx] >>> 31))) >>> 0;
        for (let y = 0; y < 25; y += 5) {
          xl[x + y] = (xl[x + y] ^ dl) >>> 0;
          xh[x + y] = (xh[x + y] ^ dh) >>> 0;
        }
      }
      // rho + pi: b[y + 5*((2x+3y)%5)] = rotl(a[x+5y], r)
      for (let x = 0; x < 5; x++) {
        for (let y = 0; y < 5; y++) {
          const src = x + 5 * y;
          const r = RHO_LANE[src];
          const dst = y + 5 * ((2 * x + 3 * y) % 5);
          let lo = xl[src], hi = xh[src];
          if (r >= 32) {
            const t = lo; lo = hi; hi = t;
            const rr = r - 32;
            if (rr > 0) {
              const nlo = ((lo << rr) | (hi >>> (32 - rr))) >>> 0;
              hi = ((hi << rr) | (lo >>> (32 - rr))) >>> 0;
              lo = nlo;
            }
          } else if (r > 0) {
            const nlo = ((lo << r) | (hi >>> (32 - r))) >>> 0;
            hi = ((hi << r) | (lo >>> (32 - r))) >>> 0;
            lo = nlo;
          }
          bl[dst] = lo;
          bh[dst] = hi;
        }
      }
      // chi
      for (let y = 0; y < 25; y += 5) {
        for (let x = 0; x < 5; x++) {
          const i0 = y + x, i1 = y + ((x + 1) % 5), i2 = y + ((x + 2) % 5);
          xl[i0] = (bl[i0] ^ ((~bl[i1] >>> 0) & bl[i2])) >>> 0;
          xh[i0] = (bh[i0] ^ ((~bh[i1] >>> 0) & bh[i2])) >>> 0;
        }
      }
      // iota
      xl[0] = (xl[0] ^ RC12_PAIRS[round][0]) >>> 0;
      xh[0] = (xh[0] ^ RC12_PAIRS[round][1]) >>> 0;
    }
    for (let i = 0; i < 25; i++) {
      a[i] = BigInt(xl[i]) | (BigInt(xh[i]) << 32n);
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
  // Incremental TurboSHAKE256 hasher + rejection-sampled field streams.
  // Bit-exact port of hfhss crates/dark-pouw/src/xof.rs (Ts / FieldStream):
  // every absorb order, the domain byte at `pos`, the 0x80 pad at RATE-1 and the
  // squeeze order match, so browser-side derivations equal the Rust ones.
  // ---------------------------------------------------------------------------
  class TsHash {
    constructor(domain) {
      this.st = new Array(25).fill(0n);
      this.pos = 0;
      this.domain = domain;
    }
    absorb(bytes) {
      for (let i = 0; i < bytes.length; i++) {
        this.st[this.pos >> 3] ^= BigInt(bytes[i]) << BigInt((this.pos & 7) * 8);
        this.pos++;
        if (this.pos === TS_RATE) {
          keccakP12(this.st);
          this.pos = 0;
        }
      }
      return this;
    }
    absorbU32(x) { return this.absorb(u32LE(x)); }
    absorbU64(x) { return this.absorb(u64LE(x)); }
    finalize() {
      this.st[this.pos >> 3] ^= BigInt(this.domain) << BigInt((this.pos & 7) * 8);
      this.st[(TS_RATE - 1) >> 3] ^= 0x80n << BigInt(((TS_RATE - 1) & 7) * 8);
      keccakP12(this.st);
      this.pos = TS_RATE; // frozen
      return this.st;
    }
    digest() {
      const st = this.finalize();
      const out = new Uint8Array(32);
      for (let i = 0; i < 32; i++) out[i] = Number((st[i >> 3] >> BigInt((i & 7) * 8)) & 0xffn);
      return out;
    }
    reader() {
      const st = Array.from(this.finalize());
      return new FieldStream(st);
    }
  }

  class FieldStream {
    constructor(st) {
      this.st = st;
      this.buf = new Uint8Array(TS_RATE);
      for (let i = 0; i < TS_RATE; i++) this.buf[i] = Number((st[i >> 3] >> BigInt((i & 7) * 8)) & 0xffn);
      this.pos = 0;
    }
    nextByte() {
      if (this.pos === TS_RATE) {
        keccakP12(this.st);
        for (let i = 0; i < TS_RATE; i++) this.buf[i] = Number((this.st[i >> 3] >> BigInt((i & 7) * 8)) & 0xffn);
        this.pos = 0;
      }
      return this.buf[this.pos++];
    }
    nextMod(p) {
      for (;;) {
        const b = this.nextByte();
        if (b < p) return b;
      }
    }
    nextU64() {
      let v = 0n;
      for (let i = 0; i < 8; i++) v |= BigInt(this.nextByte()) << BigInt(i * 8);
      return v;
    }
    nextBelow(q) {
      // Rust: mask = q.checked_next_power_of_two() - 1 (bit-tight rejection, same stream draws).
      const bits = BigInt(q.toString(2).length);
      const mask = (q & (q - 1n)) === 0n ? q - 1n : (1n << bits) - 1n;
      for (;;) {
        const x = this.nextU64() & mask;
        if (x < q) return x;
      }
    }
  }

  // ---------------------------------------------------------------------------
  // Zero-Custodian Dark-PoUW (browser port of hfhss crates/dark-pouw/src/
  // zero_custodian_pouw.rs + the q5-lift / mask settlements of proof_freivalds.rs
  // and bonsai_ternary_pouw.rs). One client, one untrusted miner, no committee:
  // the mask ciphertexts are constant-term RLWE over R_q = Z_q[X]/(X^n+1), both
  // settlement checks run on public values BEFORE sk_RLWE is read (the
  // verify-before-decrypt order that answers ePrint 2026/3039 selective-failure
  // adversaries), and only then is X*W recovered exactly.
  // ---------------------------------------------------------------------------
  const ZC = {};
  ZC.Q5 = 251n * 241n * 239n * 233n * 229n; // 771,400,770,593 (~2^39.489)
  ZC.H5 = (ZC.Q5 - 1n) / 2n;
  ZC.RLWE_COFACTOR = 333n;
  ZC.Q_RLWE = 1n + 8192n * ZC.RLWE_COFACTOR * ZC.Q5; // 61-bit NTT prime, = 1 mod 8192 and mod Q5
  ZC.DELTA_RLWE = (ZC.Q_RLWE - 1n) / ZC.Q5; // = 8192*333 = 2,727,936; DELTA_RLWE*Q5 = Q_RLWE-1
  ZC.GADGET_T = 5; // signed base-2^8 digits of a centered Q5 residue
  ZC.RLWE_ERR_BITS = 13;
  ZC.SESSION_COLUMN_CAP = 1n << 24n;
  ZC.FAIL_LOG2_MAX = -64.0;
  ZC.P61 = (1n << 61n) - (1n << 54n) + 1n; // Goldilocks prime (hfhss field61)
  ZC.M61 = (1n << 61n) - 1n; // Mersenne prime, the dual white-box leg
  ZC.MASK_PROBES = 3;

  const mq = (a, b) => (a * b) % ZC.Q_RLWE;
  const addq = (a, b) => { const s = a + b; return s >= ZC.Q_RLWE ? s - ZC.Q_RLWE : s; };
  const subq = (a, b) => (a >= b ? a - b : a + ZC.Q_RLWE - b);
  const resQ = (v) => (v >= 0n ? v % ZC.Q_RLWE : ZC.Q_RLWE - ((-v) % ZC.Q_RLWE));
  const centerQ5 = (v) => (v > ZC.H5 ? v - ZC.Q5 : v); // v in [0, Q5)
  const modQ5 = (v) => ((v % ZC.Q5) + ZC.Q5) % ZC.Q5;
  const smallRes = (a, p) => ((a % p) + p) % p; // |a| < p
  const resP = (x, p) => ((x % p) + p) % p; // any |x| (BigInt)

  // Negacyclic NTT of Z_q[X]/(X^n+1) with the same root and slot order as Rust:
  // psi = the first g^(exp) of g = 2,3,... whose order is exactly 2n; slot i is
  // the value at psi^(2*bitrev(i)+1). Butterflies are the Rust ones, plain BigInt.
  class NegacyclicNtt {
    constructor(n) {
      if (n < 2 || (n & (n - 1)) !== 0) throw new Error("ring degree must be a power of two");
      const exp = (ZC.Q_RLWE - 1n) / BigInt(2 * n);
      const powQ = (b, e) => { let r = 1n; b %= ZC.Q_RLWE; while (e > 0n) { if (e & 1n) r = mq(r, b); b = mq(b, b); e >>= 1n; } return r; };
      let psi = null;
      for (let g = 2n; g < 1000n; g++) {
        const cand = powQ(g, exp);
        if (powQ(cand, BigInt(n)) === ZC.Q_RLWE - 1n) { psi = cand; break; }
      }
      if (psi === null) throw new Error("no 2n-th root found");
      const psiInv = powQ(psi, ZC.Q_RLWE - 2n);
      const bits = Math.log2(n);
      const bitrev = (i) => { let r = 0; for (let b = 0; b < bits; b++) r = (r << 1) | ((i >> b) & 1); return r; };
      const table = (root) => {
        const pows = new Array(n).fill(1n);
        for (let i = 1; i < n; i++) pows[i] = mq(pows[i - 1], root);
        const rev = new Array(n);
        for (let i = 0; i < n; i++) rev[i] = pows[bitrev(i)];
        return rev;
      };
      this.n = n;
      this.psiRev = table(psi);
      this.psiInvRev = table(psiInv);
      this.nInv = powQ(BigInt(n), ZC.Q_RLWE - 2n);
    }
    forward(a) {
      const n = this.n;
      let t = n, m = 1;
      while (m < n) {
        t >>= 1;
        for (let i = 0; i < m; i++) {
          const w = this.psiRev[m + i];
          const base = 2 * i * t;
          for (let k = 0; k < t; k++) {
            const v = mq(a[base + t + k], w);
            const x = a[base + k];
            a[base + k] = addq(x, v);
            a[base + t + k] = subq(x, v);
          }
        }
        m <<= 1;
      }
    }
    inverse(a) {
      const n = this.n;
      let t = 1, m = n;
      while (m > 1) {
        const h = m >> 1;
        for (let i = 0; i < h; i++) {
          const w = this.psiInvRev[h + i];
          const base = 2 * i * t;
          for (let k = 0; k < t; k++) {
            const u = a[base + k], v = a[base + t + k];
            a[base + k] = addq(u, v);
            a[base + t + k] = mq(subq(u, v), w);
          }
        }
        t <<= 1;
        m = h;
      }
      for (let i = 0; i < n; i++) a[i] = mq(a[i], this.nInv);
    }
  }

  // The five signed base-2^8 digits of |v| <= H5: v = sum_k digit[k]*2^(8k), each in [-128,127].
  function zcSignedDigits(v) {
    let rem = v;
    const out = new Array(ZC.GADGET_T).fill(0);
    for (let k = 0; k < ZC.GADGET_T; k++) {
      out[k] = Number(BigInt.asIntN(8, rem & 0xffn));
      rem = (rem - BigInt(out[k])) >> 8n;
    }
    return out;
  }

  function zcAbsorbParams(h, params) {
    h.absorbU64(BigInt(params.d)).absorbU64(BigInt(params.ringN)).absorbU64(BigInt(ZC.GADGET_T));
    h.absorbU64(ZC.Q_RLWE).absorbU64(ZC.Q5).absorbU32(ZC.RLWE_ERR_BITS).absorb(new Uint8Array([params.production ? 1 : 0]));
  }

  // Public A in Z_{Q5}^{d x k}, row-major (expand_lwe_a).
  function zcExpandLweA(seed, layer, d, k) {
    const a = new Array(d * k).fill(0n);
    for (let row = 0; row < d; row++) {
      const h = new TsHash(0x15);
      h.absorb(seed).absorb(asciiBytes("dark-pouw/zc/lwe-a/v1"));
      h.absorbU64(BigInt(layer)).absorbU64(BigInt(d)).absorbU64(BigInt(k)).absorbU64(BigInt(row));
      const st = h.reader();
      for (let j = 0; j < k; j++) a[row * k + j] = st.nextBelow(ZC.Q5);
    }
    return a;
  }

  // Public a^ component of ciphertext (m, r) directly in the NTT domain (expand_rlwe_a).
  function zcExpandRlweA(seed, params, m, r, out) {
    const h = new TsHash(0x15);
    h.absorb(seed).absorb(asciiBytes("dark-pouw/zc/rlwe-a/v1"));
    zcAbsorbParams(h, params);
    h.absorbU64(BigInt(m)).absorbU64(BigInt(r));
    const st = h.reader();
    for (let i = 0; i < params.ringN; i++) out[i] = st.nextBelow(ZC.Q_RLWE);
  }

  // Tree digests of settlement operands (proof_freivalds.rs): entries < 2^16 per
  // leaf, 512-entry pack writes 8 LE bytes at `width`-byte stride (spill overwritten).
  const OPERAND_LEAF_ENTRIES = 1 << 16;
  const OPERAND_PACK = 512;
  function operandWidth(absMax) {
    // Rust: bits = 64 - abs_max.leading_zeros() + 1 (= significant bits + 1).
    const bits = (absMax <= 0n ? 0 : absMax.toString(2).length) + 1;
    return Math.min(8, Math.max(1, Math.ceil(bits / 8)));
  }
  function leSigned(v, len) {
    let x = v >= 0n ? v : (1n << BigInt(len * 8)) + v;
    const out = new Uint8Array(len);
    for (let i = 0; i < len; i++) { out[i] = Number(x & 0xffn); x >>= 8n; }
    return out;
  }
  // Digests are pure functions of their (immutable-during-a-session) operands:
  // memoize per array identity so a repeated settlement does not re-hash unchanged weights.
  const DIGEST_MEMO = new WeakMap();
  // Number->BigInt conversion memo (the same weight arrays settle once per response).
  const WORDS_MEMO = new WeakMap();
  function bigIntWords(arr) {
    if (typeof arr[0] === "bigint") return arr;
    let cached = WORDS_MEMO.get(arr);
    if (!cached) { cached = arr.map(BigInt); WORDS_MEMO.set(arr, cached); }
    return cached;
  }
  function operandDigest(tag, words, rows, cols, width) {
    const memoKey = words;
    let memo = DIGEST_MEMO.get(memoKey);
    if (!memo) { memo = new Map(); DIGEST_MEMO.set(memoKey, memo); }
    const ck = tag + ":" + rows + ":" + cols + ":" + width;
    if (memo.has(ck)) return memo.get(ck);
    const leaves = [];
    const leafCount = Math.ceil(words.length / OPERAND_LEAF_ENTRIES);
    for (let li = 0; li < leafCount; li++) {
      const chunk = words.slice(li * OPERAND_LEAF_ENTRIES, Math.min((li + 1) * OPERAND_LEAF_ENTRIES, words.length));
      const h = new TsHash(0x14);
      h.absorb(asciiBytes("dark-pouw/operand-leaf/v1")).absorb(new Uint8Array([tag])).absorbU64(BigInt(li));
      const buf = new Uint8Array(chunk.length * width + 8);
      for (let i = 0; i < chunk.length; i++) buf.set(leSigned(chunk[i], 8), i * width);
      h.absorb(buf.subarray(0, chunk.length * width));
      leaves.push(h.digest());
    }
    const h = new TsHash(0x14);
    h.absorb(asciiBytes("dark-pouv/operand/v1")).absorb(new Uint8Array([tag, width])).absorbU64(BigInt(rows)).absorbU64(BigInt(cols));
    for (const dg of leaves) h.absorb(dg);
    const out = h.digest();
    memo.set(ck, out);
    return out;
  }
  function signedOperandDigest(a, rows, cols, absMax) {
    return operandDigest(0x41 /* 'A' */, bigIntWords(a), rows, cols, operandWidth(absMax));
  }
  function weightDigestI8(wNum, rows, cols) {
    return operandDigest(0x57 /* 'W' */, bigIntWords(wNum), rows, cols, 1);
  }

  // Exact integer A*W over Z for centered BigInt |a| <= H5 and int weights, then
  // the centered split prod = y + Q5*z (q5_product).
  function exactIntGemm(a, wNum, rows, k, n) {
    const w = bigIntWords(wNum);
    const out = new Array(rows * n).fill(0n);
    for (let i = 0; i < rows; i++) {
      for (let kk = 0; kk < k; kk++) {
        const av = a[i * k + kk];
        if (av === 0n) continue;
        const off = kk * n;
        for (let j = 0; j < n; j++) out[i * n + j] += av * w[off + j];
      }
    }
    return out;
  }
  function colL1MaxOf(w, k, n) {
    const l1 = new Array(n).fill(0n);
    for (let kk = 0; kk < k; kk++) for (let j = 0; j < n; j++) l1[j] += BigInt(Math.abs(w[kk * n + j]));
    return l1.reduce((m, v) => (v > m ? v : m), 0n);
  }
  function q5Product(leftC, rows, w, k, n) {
    const prod = exactIntGemm(leftC, w, rows, k, n);
    const y5 = new Array(prod.length).fill(0n);
    const z = new Array(prod.length).fill(0n);
    for (let i = 0; i < prod.length; i++) {
      y5[i] = centerQ5(modQ5(prod[i]));
      z[i] = (prod[i] - y5[i]) / ZC.Q5;
    }
    return { y5, z };
  }

  function absorbU64Matrix(h, vals) {
    const buf = new Uint8Array(512 * 8);
    for (let off = 0; off < vals.length; off += 512) {
      const chunk = Math.min(512, vals.length - off);
      for (let i = 0; i < chunk; i++) {
        let x = vals[off + i];
        const base = i * 8;
        for (let b = 0; b < 8; b++) { buf[base + b] = Number(x & 0xffn); x >>= 8n; }
      }
      h.absorb(buf.subarray(0, chunk * 8));
    }
  }

  // Public Q5-lift settlement of B_c*W = Y5 + Q5*Z over Z: hard range checks, then
  // dual white-box Freivalds over p61 (one B61Ext5 = 5 base probes) AND M61
  // (three GF(M61) probes), all Fiat-Shamir hashed from the statement and all of
  // (Y5, Z). Returns the settled statement on success (settle_q5_lift).
  function settleQ5Lift(bC, w, k, n, y5, z, rows, context) {
    if (bC.length !== rows * k || y5.length !== rows * n || z.length !== rows * n || w.length !== k * n) return null;
    if (w.some((v) => v === -128) || bC.some((v) => v > ZC.H5 || v < -ZC.H5) || y5.some((v) => v > ZC.H5 || v < -ZC.H5)) return null;
    const l1 = colL1MaxOf(w, k, n);
    const zMax = (ZC.H5 * (l1 + 1n)) / ZC.Q5 + 1n;
    if (z.some((v) => (v < 0n ? -v : v) > zMax)) return null;
    const totalBound = ZC.H5 * l1 + ZC.H5 + ZC.Q5 * zMax;
    if (totalBound * 2n >= ZC.P61 * ZC.M61) return null;
    const aDigest = signedOperandDigest(bC, rows, k, ZC.H5);
    const wDigest = weightDigestI8(w, k, n);
    const h = new TsHash(0x14);
    h.absorb(asciiBytes("dark-pouw/q5-lift-settlement/v2")).absorb(context).absorb(aDigest).absorb(wDigest);
    h.absorbU64(BigInt(rows)).absorbU64(BigInt(k)).absorbU64(BigInt(n)).absorbU64(ZC.Q5).absorbU64(zMax);
    {
      const buf = new Uint8Array(512 * 12);
      for (let off = 0; off < y5.length; off += 512) {
        const cnt = Math.min(512, y5.length - off);
        for (let i = 0; i < cnt; i++) {
          buf.set(leSigned(y5[off + i], 8), i * 12);
          buf.set(leSigned(z[off + i], 4), i * 12 + 8);
        }
        h.absorb(buf.subarray(0, cnt * 12));
      }
    }
    const rd = h.reader();
    const vP = [], vM = [];
    for (let j = 0; j < n; j++) vP.push([rd.nextBelow(ZC.P61), rd.nextBelow(ZC.P61), rd.nextBelow(ZC.P61), rd.nextBelow(ZC.P61), rd.nextBelow(ZC.P61)]);
    for (let j = 0; j < n; j++) vM.push([rd.nextBelow(ZC.M61), rd.nextBelow(ZC.M61), rd.nextBelow(ZC.M61)]);
    // W*v legs (Ext5 legs are coordinatewise: only add and scale_base are used).
    // Products accumulate unreduced (|sum| stays far below BigInt precision, the same
    // lazy-limb strategy as proof_freivalds.rs) and reduce once per output.
    const wvP = new Array(k), wvM = new Array(k);
    for (let kk = 0; kk < k; kk++) {
      const p = [0n, 0n, 0n, 0n, 0n], m = [0n, 0n, 0n, 0n];
      for (let j = 0; j < n; j++) {
        const wj = BigInt(w[kk * n + j]);
        if (wj === 0n) continue;
        const vp = vP[j], vm = vM[j];
        p[0] += wj * vp[0]; p[1] += wj * vp[1]; p[2] += wj * vp[2]; p[3] += wj * vp[3]; p[4] += wj * vp[4];
        m[0] += wj * vm[0]; m[1] += wj * vm[1]; m[2] += wj * vm[2];
      }
      for (let l = 0; l < 5; l++) p[l] = resP(p[l], ZC.P61);
      for (let l = 0; l < 3; l++) m[l] = resP(m[l], ZC.M61);
      wvP[kk] = p; wvM[kk] = m;
    }
    for (let t = 0; t < rows; t++) {
      const lhsP = [0n, 0n, 0n, 0n, 0n], rhsP = [0n, 0n, 0n, 0n, 0n];
      const lhsM = [0n, 0n, 0n], rhsM = [0n, 0n, 0n];
      for (let kk = 0; kk < k; kk++) {
        const b = bC[t * k + kk];
        if (b === 0n) continue;
        const wp = wvP[kk], wm = wvM[kk];
        lhsP[0] += b * wp[0]; lhsP[1] += b * wp[1]; lhsP[2] += b * wp[2]; lhsP[3] += b * wp[3]; lhsP[4] += b * wp[4];
        lhsM[0] += b * wm[0]; lhsM[1] += b * wm[1]; lhsM[2] += b * wm[2];
      }
      for (let j = 0; j < n; j++) {
        const x = y5[t * n + j] + ZC.Q5 * z[t * n + j];
        if (x === 0n) continue;
        const vp = vP[j], vm = vM[j];
        rhsP[0] += x * vp[0]; rhsP[1] += x * vp[1]; rhsP[2] += x * vp[2]; rhsP[3] += x * vp[3]; rhsP[4] += x * vp[4];
        rhsM[0] += x * vm[0]; rhsM[1] += x * vm[1]; rhsM[2] += x * vm[2];
      }
      // Centered left operand: reduce the signed accumulations to residues.
      for (let l = 0; l < 5; l++) { lhsP[l] = resP(lhsP[l], ZC.P61); rhsP[l] = resP(rhsP[l], ZC.P61); }
      for (let l = 0; l < 3; l++) { lhsM[l] = resP(lhsM[l], ZC.M61); rhsM[l] = resP(rhsM[l], ZC.M61); }
      if (lhsP.some((v, l) => v !== rhsP[l]) || lhsM.some((v, l) => v !== rhsM[l])) return null;
    }
    return { relation: "Q5Lift", m: rows, k, n, aAbsMax: ZC.H5, aDigest, wDigest, context, value: y5 };
  }

  // Digest of one uploaded ciphertext polynomial / one row (ct_leaf_digest, ct_row_digest).
  function zcCtLeafDigest(m, r, poly) {
    const h = new TsHash(0x14);
    h.absorb(asciiBytes("dark-pouw/zc/ct-leaf/v1")).absorbU64(BigInt(m)).absorbU64(BigInt(r));
    absorbU64Matrix(h, poly);
    return h.digest();
  }
  function zcUploadRowDigest(params, m, row) {
    const n = params.ringN;
    const leaves = [];
    for (let r = 0; r < params.ctPerRow; r++) leaves.push(zcCtLeafDigest(m, r, row.slice(r * n, (r + 1) * n)));
    const h = new TsHash(0x14);
    h.absorb(asciiBytes("dark-pouw/zc/ct-row/v1")).absorbU64(BigInt(m)).absorbU64(BigInt(leaves.length));
    for (const dg of leaves) h.absorb(dg);
    return h.digest();
  }

  // Hint (ZcHintNtt): the settled H = A*W mod Q5 as digit polynomials in the NTT
  // domain, laid out [block j][r = d*5 + k][slot i].
  function zcSetupContext(seed, layer, params, k, nCols) {
    const h = new TsHash(0x14);
    h.absorb(asciiBytes("dark-pouw/zc/setup/v1")).absorb(seed).absorbU64(BigInt(layer));
    zcAbsorbParams(h, params);
    h.absorbU64(BigInt(k)).absorbU64(BigInt(nCols));
    return h.digest();
  }

  function zcSetup(params, seed, layer, w, k, nCols) {
    const ntt = new NegacyclicNtt(params.ringN);
    const n = params.ringN, d = params.d;
    const aC = zcExpandLweA(seed, layer, d, k).map(centerQ5);
    const { y5: hC, z } = q5Product(aC, d, w, k, nCols); // H = A*W mod Q5 (centered) + lift
    const settled = settleQ5Lift(aC, w, k, nCols, hC, z, d, zcSetupContext(seed, layer, params, k, nCols));
    if (!settled) throw new Error("setup settlement failed");
    const blocks = Math.ceil(nCols / n);
    const rowLen = params.ctPerRow * n;
    const data = new Array(blocks * rowLen).fill(0n);
    for (let idx = 0; idx < blocks * d; idx++) {
      const j = Math.floor(idx / d), dd = idx % d;
      const cols = Math.min(nCols - j * n, n);
      const base = idx * ZC.GADGET_T * n;
      for (let u = 0; u < cols; u++) {
        const digits = zcSignedDigits(hC[dd * nCols + j * n + u]);
        for (let kk = 0; kk < ZC.GADGET_T; kk++) data[base + kk * n + u] = resQ(BigInt(digits[kk]));
      }
      for (let kk = 0; kk < ZC.GADGET_T; kk++) {
        const poly = data.slice(base + kk * n, base + (kk + 1) * n);
        ntt.forward(poly);
        for (let i = 0; i < n; i++) data[base + kk * n + i] = poly[i];
      }
    }
    const wDigest = weightDigestI8(w, k, nCols);
    const hd = new TsHash(0x14);
    hd.absorb(asciiBytes("dark-pouw/zc/hint/v1")).absorb(seed).absorbU64(BigInt(layer));
    zcAbsorbParams(hd, params);
    hd.absorbU64(BigInt(k)).absorbU64(BigInt(nCols)).absorb(wDigest).absorb(signedOperandDigest(hC, d, nCols, ZC.H5));
    return { params, seed, layer, k, nCols, data, blocks, ntt, digest: hd.digest(), wDigest, hintC: hC };
  }

  // Layer record (ZcLayerParams::derive): smallest Delta whose quarter holds both
  // the LWE noise tail (Bernstein) and the mask error bound.
  function lweNoiseTailLog2(l2sq, wmax, tau) {
    const v = 0.5 * Number(l2sq);
    return 1.0 - (tau * tau) / (2.0 * (v + wmax * tau / 3.0)) / Math.LN2;
  }
  function zcMaskErrorBound(params, entries) {
    const l2 = params.ctPerRow * params.ringN * (128 * 128);
    const bits = 1.0 - ZC.FAIL_LOG2_MAX + Math.log2(Math.max(1, entries));
    const tau = (1 << ZC.RLWE_ERR_BITS) * Math.sqrt(2.0 * l2 * Math.LN2 * bits);
    const rho = BigInt(Math.ceil(tau)) + BigInt(params.d) + 2n;
    return rho / ZC.DELTA_RLWE + 1n;
  }
  function zcDeriveLayerParams(hint, w, k, nCols, maxRows) {
    const n = nCols;
    const l1 = new Array(n).fill(0n), l2 = new Array(n).fill(0n);
    let wmax = 0;
    for (let kk = 0; kk < k; kk++) {
      for (let j = 0; j < n; j++) {
        const a = BigInt(Math.abs(w[kk * n + j]));
        l1[j] += a; l2[j] += a * a;
        if (a > wmax) wmax = Number(a);
      }
    }
    const colL1 = l1.reduce((m, v) => (v > m ? v : m), 0n);
    const colL2sq = l2.reduce((m, v) => (v > m ? v : m), 0n);
    const entries = maxRows * nCols;
    const eps = zcMaskErrorBound(hint.params, entries);
    for (let deltaBits = 4; deltaBits <= 36; deltaBits++) {
      const delta = 1n << BigInt(deltaBits);
      const tail = lweNoiseTailLog2(colL2sq, wmax, Number(delta / 4n - 1n)) + Math.log2(entries);
      if (tail <= ZC.FAIL_LOG2_MAX && eps <= delta / 4n) {
        const msgAbsMax = (ZC.H5 - delta / 2n) / delta - 1n;
        if (msgAbsMax < 1n) return null;
        const layerParams = {
          params: hint.params, seed: hint.seed, layer: hint.layer, k, nCols: n,
          deltaBits, msgAbsMax, colL1Max: colL1, colL2sqMax: colL2sq, maxRows,
          wDigest: hint.wDigest, hintDigest: hint.digest, delta,
        };
        let h = new TsHash(0x14);
        h.absorb(asciiBytes("dark-pouv/zc/layer/v1")).absorb(hint.seed).absorbU64(BigInt(hint.layer));
        zcAbsorbParams(h, hint.params);
        h.absorbU64(BigInt(k)).absorbU64(BigInt(n)).absorbU32(deltaBits).absorbU64(msgAbsMax);
        h.absorbU64(colL1).absorbU64(colL2sq).absorbU64(BigInt(maxRows));
        h.absorb(hint.wDigest).absorb(hint.digest);
        layerParams.digest = h.digest();
        layerParams.queryContext = (rows) => {
          let q = new TsHash(0x14);
          q.absorb(asciiBytes("dark-pouv/zc/query/v1")).absorb(layerParams.digest).absorbU64(BigInt(rows));
          return q.digest();
        };
        layerParams.xAbsMax = colL1 === 0n ? 127n : (msgAbsMax / colL1 > 127n ? 127n : msgAbsMax / colL1);
        return layerParams;
      }
    }
    return null;
  }

  // Public mask settlement (settle_mask): for every row m, both components of the
  // output ciphertext are the slotwise products of the public a^ (from the seed)
  // and of the uploaded b^ rows (bound by their digests) against the settled
  // hint. Three probes v in Z_q^blocks are Fiat-Shamir hashed from the statement
  // and all of (a', b*): a wrong slot of a wrong row survives one probe with
  // probability 1/q (~2^-61), three probes => q^-3 < 2^-182 per slot.
  function zcSettleMask(hint, rows, bHatDigests, bHatRowFn, aPrime, bStar, context, cache) {
    const p = hint.params;
    const n = p.ringN, blocks = hint.blocks, ctPerRow = p.ctPerRow;
    if (rows === 0 || bHatDigests.length !== rows || aPrime.length !== rows * blocks * n || bStar.length !== rows * blocks * n) return null;
    if (aPrime.some((x) => x >= ZC.Q_RLWE) || bStar.some((x) => x >= ZC.Q_RLWE)) return null;
    const h = new TsHash(0x14);
    h.absorb(asciiBytes("dark-pouw/zc/mask-settlement/v1")).absorb(context).absorb(hint.seed).absorb(hint.digest);
    zcAbsorbParams(h, p);
    h.absorbU64(BigInt(rows)).absorbU64(BigInt(blocks));
    for (const dg of bHatDigests) h.absorb(dg);
    absorbU64Matrix(h, aPrime);
    absorbU64Matrix(h, bStar);
    const rd = h.reader();
    const v = [];
    for (let i = 0; i < ZC.MASK_PROBES * blocks; i++) v.push(rd.nextBelow(ZC.Q_RLWE));
    const rowLen = ctPerRow * n;
    const cacheHit = cache && cache.probes === v;

    // The uploaded rows must hash to the stated digests — the upload is fixed for the
    // whole session (ZcSession::new precomputes its row digests), so verify once per cache.
    if (!cache || cache.digestOk !== true) {
      const probe = new Array(n).fill(0n);
      for (let m = 0; m < rows; m++) {
        const leaves = [];
        for (let r = 0; r < ctPerRow; r++) {
          bHatRowFn(m, r, probe);
          if (probe.some((x) => x >= ZC.Q_RLWE)) return null;
          leaves.push(zcCtLeafDigest(m, r, probe));
        }
        const hh = new TsHash(0x14);
        hh.absorb(asciiBytes("dark-pouw/zc/ct-row/v1")).absorbU64(BigInt(m)).absorbU64(BigInt(leaves.length));
        for (const dg of leaves) hh.absorb(dg);
        if (!bytesEq(hh.digest(), bHatDigests[m])) return null;
      }
      if (cache) cache.digestOk = true;
    }

    // hv[l][r][i] = sum_j H^[j][r][i] * v[l][j] and lhs[.][m][l][i] = sum_r ct[r][i]*hv[l][r][i]:
    // functions of (hint, probes, public a^, session upload) — none of the response.
    let hv, lhs;
    if (cacheHit) {
      hv = cache.hv;
      lhs = cache.lhs;
    } else {
      // Lazy limbs: accumulate raw products (< 2^127 for demo shapes) and reduce once.
      hv = new Array(ZC.MASK_PROBES * ctPerRow * n).fill(0n);
      for (let l = 0; l < ZC.MASK_PROBES; l++) {
        const dstBase = l * ctPerRow * n;
        for (let j = 0; j < blocks; j++) {
          const vj = v[l * blocks + j];
          const hBase = j * rowLen;
          for (let idx = 0; idx < rowLen; idx++) hv[dstBase + idx] += hint.data[hBase + idx] * vj;
        }
        for (let idx = 0; idx < rowLen; idx++) hv[dstBase + idx] %= ZC.Q_RLWE;
      }
      // The public a^ polynomials are seed-derived (response-independent): expand once per session.
      let aPolys = cache && cache.aPolys;
      if (!aPolys) {
        aPolys = new Array(rows * ctPerRow);
        for (let m = 0; m < rows; m++) {
          for (let r = 0; r < ctPerRow; r++) {
            const poly = new Array(n).fill(0n);
            zcExpandRlweA(hint.seed, p, m, r, poly);
            aPolys[m * ctPerRow + r] = poly;
          }
        }
        if (cache) cache.aPolys = aPolys;
      }
      lhs = new Array(2 * rows * ZC.MASK_PROBES * n).fill(0n);
      const poly = new Array(n).fill(0n);
      for (let m = 0; m < rows; m++) {
        for (let comp = 0; comp < 2; comp++) {
          for (let r = 0; r < ctPerRow; r++) {
            if (comp === 0) {
              const ap = aPolys[m * ctPerRow + r];
              for (let i = 0; i < n; i++) poly[i] = ap[i];
            } else {
              bHatRowFn(m, r, poly);
            }
            for (let l = 0; l < ZC.MASK_PROBES; l++) {
              const base = ((m * 2 + comp) * ZC.MASK_PROBES + l) * n;
              const hvBase = l * ctPerRow * n + r * n;
              for (let i = 0; i < n; i++) lhs[base + i] += poly[i] * hv[hvBase + i];
            }
          }
        }
      }
      for (let i = 0; i < lhs.length; i++) lhs[i] %= ZC.Q_RLWE;
      if (cache) { cache.probes = v; cache.hv = hv; cache.lhs = lhs; }
    }

    // rhs and equality: sum_j out[m][j][i] * v[l][j] == lhs, for a' AND b*.
    for (let m = 0; m < rows; m++) {
      for (let comp = 0; comp < 2; comp++) {
        const out = comp === 0 ? aPrime : bStar;
        for (let l = 0; l < ZC.MASK_PROBES; l++) {
          const base = ((m * 2 + comp) * ZC.MASK_PROBES + l) * n;
          const vl = v.slice(l * blocks, l * blocks + blocks);
          for (let i = 0; i < n; i++) {
            let rhs = 0n;
            for (let j = 0; j < blocks; j++) rhs += out[(m * blocks + j) * n + i] * vl[j];
            if (rhs % ZC.Q_RLWE !== lhs[base + i]) return null;
          }
        }
      }
    }
    return { aPrime, bStar, params: p, seed: hint.seed, hintDigest: hint.digest, rows, bHatDigests, context };
  }

  // One client session: secret S (rows x d ternary), an independent RLWE key, and
  // the row digests of its upload. verify_and_decrypt runs BOTH settlements on
  // public values before decrypt() reads sk — tracked by skDecryptions.
  function zcNewSession(params, seed, rows, entropyBase32) {
    const ntt = new NegacyclicNtt(params.ringN);
    let kh = new TsHash(0x17);
    kh.absorbU64(BigInt(entropyBase32.length)).absorb(entropyBase32).absorb(asciiBytes("dark-pouw/zc/session"));
    const key = kh.digest();
    const stream = (label) => {
      let h = new TsHash(0x15);
      h.absorb(key).absorb(asciiBytes(label));
      return h.reader();
    };
    let st = stream("dark-pouw/zc/s/v1");
    const s = new Array(rows * params.d).fill(0);
    for (let i = 0; i < s.length; i++) s[i] = st.nextMod(3) - 1;
    st = stream("dark-pouw/zc/rlwe-sk/v1");
    const skHat = new Array(params.ringN).fill(0n);
    for (let i = 0; i < params.ringN; i++) skHat[i] = resQ(BigInt(st.nextMod(3) - 1));
    ntt.forward(skHat);
    const session = {
      params, seed, rows, key, s, skHat, ntt,
      usedLayers: new Set(), columnsUsed: 0n,
      skDecryptions: 0,
      uploadRow(m) {
        const n = params.ringN;
        const row = new Array(params.ctPerRow * n).fill(0n);
        for (let r = 0; r < params.ctPerRow; r++) {
          const poly = row.slice(r * n, (r + 1) * n);
          session.uploadPoly(m, r, poly);
          row.splice(r * n, n, ...poly);
        }
        return row;
      },
      uploadPoly(m, r, out) {
        const n = params.ringN;
        const dIdx = Math.floor(r / ZC.GADGET_T), k = r % ZC.GADGET_T;
        let h = new TsHash(0x12);
        h.absorb(key).absorb(asciiBytes("dark-pouw/zc/rlwe-e/v1")).absorbU64(BigInt(m)).absorbU64(BigInt(r));
        const stE = h.reader();
        const half = 1n << BigInt(ZC.RLWE_ERR_BITS);
        const e = new Array(n).fill(0n);
        for (let i = 0; i < n; i++) {
          const bits = BigInt(stE.nextByte()) | (BigInt(stE.nextByte()) << 8n);
          e[i] = resQ((bits & 0x3fffn) - half + (bits >> 15n));
        }
        ntt.forward(e);
        zcExpandRlweA(seed, params, m, r, out);
        const msg = mq(mq(ZC.DELTA_RLWE, 1n << BigInt(8 * k)), resQ(BigInt(s[m * params.d + dIdx])));
        for (let i = 0; i < n; i++) out[i] = addq(addq(mq(out[i], skHat[i]), e[i]), msg);
      },
      // X-INDEPENDENT pre-generation (delay-tolerant pipeline): the whole additive pad
      // (-S*A + E mod Q5 per row) and the RLWE upload CT_S never touch the activation X.
      // precomputePad() runs while the client waits on arbitrary WAN/Tor/mixnet delays;
      // applyPad() then finishes the online query as pure integer adds (<0.1 ms).
      precomputePad(lp) {
        const paramsEq = lp.params.d === params.d && lp.params.ringN === params.ringN
          && lp.params.production === params.production;
        if (!paramsEq || !bytesEq(lp.seed, seed)) return { err: "Params" };
        if (rows > lp.maxRows) return { err: "Shape" };
        if (session.usedLayers.has(lp.layer)) return { err: "LayerReused" };
        if (session.columnsUsed + BigInt(lp.k) > ZC.SESSION_COLUMN_CAP) return { err: "SampleCap" };
        session.usedLayers.add(lp.layer);
        session.columnsUsed += BigInt(lp.k);
        const d = params.d, k = lp.k;
        const a = zcExpandLweA(seed, lp.layer, d, k);
        const b0 = new Array(rows * k).fill(0n);
        for (let m = 0; m < rows; m++) {
          const acc = new Array(k).fill(0n);
          for (let dd = 0; dd < d; dd++) {
            const sv = s[m * d + dd];
            if (sv === 0) continue;
            for (let j = 0; j < k; j++) acc[j] -= BigInt(sv) * a[dd * k + j];
          }
          let h = new TsHash(0x12);
          h.absorb(key).absorb(asciiBytes("dark-pouw/zc/lwe-e/v1")).absorbU64(BigInt(lp.layer)).absorbU64(BigInt(m));
          const stN = h.reader();
          for (let j = 0; j < k; j++) {
            const r4 = stN.nextMod(4);
            const e = r4 === 0 ? 1n : r4 === 1 ? -1n : 0n;
            b0[m * k + j] = modQ5(acc[j] + e);
          }
        }
        return { layer: lp.layer, k, b0 };
      },
      // Online critical path: B = pad + Delta * X mod Q5 — one integer add per entry.
      applyPad(pad, lp, x) {
        if (!pad || pad.layer !== lp.layer || pad.k !== lp.k) return { err: "Params" };
        const k = lp.k;
        if (x.length !== rows * k) return { err: "Shape" };
        const window = lp.msgAbsMax;
        for (let m = 0; m < rows; m++) {
          let sup = 0n, l2sq = 0n;
          for (let j = 0; j < k; j++) {
            const v = BigInt(x[m * k + j]);
            const a = v < 0n ? -v : v;
            if (a > sup) sup = a;
            l2sq += v * v;
          }
          if (sup * lp.colL1Max > window && l2sq * lp.colL2sqMax > window * window) return { err: "MessageRange" };
        }
        const b = new Array(rows * k);
        for (let i = 0; i < b.length; i++) b[i] = modQ5(pad.b0[i] + lp.delta * BigInt(x[i]));
        return { query: { layer: lp.layer, rows, k, b }, pending: { layerDigest: lp.digest, rows, bC: b.map(centerQ5) } };
      },
      // Query: B = -S*A + E + Delta*X mod Q5 (ZcSession::encrypt) = precomputePad + applyPad.
      encrypt(lp, x) {
        const pad = session.precomputePad(lp);
        if (pad.err) return pad;
        return session.applyPad(pad, lp, x);
      },
      // White-box verify BEFORE decrypt (ZcSession::verify_and_decrypt).
      verifyAndDecrypt(pending, lp, hint, w, aPrime, resp, cache) {
        if (!bytesEq(hint.digest, lp.hintDigest) || !bytesEq(hint.wDigest, lp.wDigest)
          || !bytesEq(pending.layerDigest, lp.digest) || pending.rows !== rows) return { reject: "Params" };
        const ctx = lp.queryContext(rows);
        const y = settleQ5Lift(pending.bC, w, lp.k, lp.nCols, resp.y5, resp.z, rows, ctx);
        if (!y) return { reject: "Product", stage: "settle_q5_lift (dual p61 x M61 Freivalds)" };
        const mask = zcSettleMask(hint, rows, session.uploadDigests, (m, r, out) => {
          const row = session.upload[m];
          const n2 = params.ringN;
          for (let i = 0; i < n2; i++) out[i] = row[r * n2 + i];
        }, aPrime, resp.bStar, ctx, cache);
        if (!mask) return { reject: "Mask", stage: "settle_mask (3 x Z_q probes)" };
        return session.decrypt(pending, lp, y, mask);
      },
      // Decrypt a settled answer: X*W exactly. Every binding is compared before the RLWE key is read.
      decrypt(pending, lp, y, mask) {
        const n = params.ringN, nCols = lp.nCols;
        const blocks = Math.ceil(nCols / n);
        const ctx = lp.queryContext(rows);
        const ys = y;
        const paramsEq = lp.params.d === params.d && lp.params.ringN === params.ringN
          && lp.params.production === params.production && lp.params.ctPerRow === params.ctPerRow;
        const productBound = ys.relation === "Q5Lift"
          && ys.m === rows && ys.k === lp.k && ys.n === nCols && ys.aAbsMax === ZC.H5
          && bytesEq(ys.wDigest, lp.wDigest)
          && bytesEq(ys.context, ctx)
          && bytesEq(pending.layerDigest, lp.digest)
          && bytesEq(ys.aDigest, signedOperandDigest(pending.bC, rows, lp.k, ZC.H5));
        const maskBound = paramsEq
          && bytesEq(mask.seed, seed)
          && bytesEq(mask.hintDigest, lp.hintDigest)
          && mask.rows === rows
          && mask.bHatDigests.every((dg, i) => bytesEq(dg, session.uploadDigests[i]))
          && bytesEq(mask.context, ctx);
        if (!productBound || !maskBound || !paramsEq || !bytesEq(lp.seed, seed)) return { reject: "Binding" };
        session.skDecryptions++;
        const y5 = ys.value;
        const out = new Array(rows * nCols).fill(0n);
        const delta = lp.delta, halfQ = ZC.Q_RLWE / 2n;
        const phase = new Array(n).fill(0n);
        for (let idx = 0; idx < rows * blocks; idx++) {
          const m = Math.floor(idx / blocks), j = idx % blocks;
          for (let i = 0; i < n; i++) {
            phase[i] = subq(mask.bStar[idx * n + i], mq(mask.aPrime[idx * n + i], skHat[i]));
          }
          ntt.inverse(phase);
          const cols = Math.min(nCols - j * n, n);
          for (let u = 0; u < cols; u++) {
            const ph = phase[u];
            const neg = ph > halfQ;
            const mag = neg ? ZC.Q_RLWE - ph : ph;
            const vv = ((mag + ZC.DELTA_RLWE / 2n) / ZC.DELTA_RLWE) % ZC.Q5;
            const sh = neg && vv !== 0n ? ZC.Q5 - vv : vv;
            const col = j * n + u;
            const noisy = centerQ5(modQ5(y5[m * nCols + col] + sh));
            const num = noisy + delta / 2n;
            out[m * nCols + col] = (num - ((num % delta) + delta) % delta) / delta;
          }
        }
        return { value: out };
      },
    };
    session.upload = [];
    session.uploadDigests = [];
    for (let m = 0; m < rows; m++) {
      const row = session.uploadRow(m);
      session.upload.push(row);
      session.uploadDigests.push(zcUploadRowDigest(params, m, row));
    }
    return session;
  }

  // The miner's whole mask evaluation for one uploaded row (ZcHintNtt::eval_row):
  // out[j][i] = sum_r ct[r][i] * H^[j][r][i] slotwise over Z_q.
  function zcEvalRow(hint, ctRow) {
    const n = hint.params.ringN;
    const rowLen = hint.params.ctPerRow * n;
    if (ctRow.length !== rowLen) throw new Error("ciphertext row length mismatch");
    const out = new Array(hint.blocks * n).fill(0n);
    for (let j = 0; j < hint.blocks; j++) {
      const hBase = j * rowLen;
      for (let r = 0; r < hint.params.ctPerRow; r++) {
        for (let i = 0; i < n; i++) {
          out[j * n + i] = addq(out[j * n + i], mq(ctRow[r * n + i], hint.data[hBase + r * n + i]));
        }
      }
    }
    return out;
  }

  // The miner's answer (ZcServerLayer::respond): Y = B*W mod Q5 with its lift,
  // plus b* = eval(upload) for every row, plus the public a' = eval(a^).
  function zcRespond(hint, w, lp, query, upload) {
    const { y5, z } = q5Product(query.b.map(centerQ5), query.rows, w, lp.k, lp.nCols);
    const ringN = lp.params.ringN;
    const rowLen = lp.params.ctPerRow * ringN;
    const bStar = [], aPrime = [];
    for (let m = 0; m < query.rows; m++) {
      bStar.push(...zcEvalRow(hint, upload.slice(m * rowLen, (m + 1) * rowLen)));
      const aRow = new Array(rowLen).fill(0n);
      for (let r = 0; r < lp.params.ctPerRow; r++) {
        const poly = new Array(ringN).fill(0n);
        zcExpandRlweA(lp.seed, lp.params, m, r, poly);
        for (let i = 0; i < ringN; i++) aRow[r * ringN + i] = poly[i];
      }
      aPrime.push(...zcEvalRow(hint, aRow));
    }
    return { y5, z, bStar, aPrime };
  }

  // ZcParams (zero_custodian_pouw.rs): dims + derived wire-size formulas.
  // Production profiles are standard128() = {d: 2560, ringN: 4096} and
  // everyday80() = {d: 1536, ringN: 2048}; smaller shapes are insecure demos.
  ZC.params = (d, ringN, production) => {
    const p = {
      d, ringN, production: !!production,
      ctPerRow: d * ZC.GADGET_T,
      blocks: (nCols) => Math.ceil(nCols / ringN),
      uploadBytesPerRow: Math.ceil((d * ZC.GADGET_T * ringN * 61) / 8),
      maskBytesPerRow: (nCols) => Math.ceil((Math.ceil(nCols / ringN) * ringN * 61) / 8),
    };
    return p;
  };
  ZC.TsHash = TsHash;
  ZC._keccakP12 = keccakP12; // exposed for parity tests
  ZC._ctLeafDigest = zcCtLeafDigest;
  ZC.FieldStream = FieldStream;
  ZC.NegacyclicNtt = NegacyclicNtt;
  ZC.signedDigits = zcSignedDigits;
  ZC.expandLweA = zcExpandLweA;
  ZC.expandRlweA = zcExpandRlweA;
  ZC.signedOperandDigest = signedOperandDigest;
  ZC.weightDigestI8 = weightDigestI8;
  ZC.exactIntGemm = exactIntGemm;
  ZC.q5Product = q5Product;
  ZC.settleQ5Lift = settleQ5Lift;
  ZC.setup = zcSetup;
  ZC.deriveLayerParams = zcDeriveLayerParams;
  ZC.settleMask = zcSettleMask;
  ZC.newSession = zcNewSession;
  ZC.evalRow = zcEvalRow;
  ZC.respond = zcRespond;
  ZC.uploadRowDigest = zcUploadRowDigest;
  ZC.centerQ5 = centerQ5;
  ZC.absorbU64Matrix = absorbU64Matrix;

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
    zc: ZC,
  };
})(typeof self !== "undefined" ? self : globalThis);
