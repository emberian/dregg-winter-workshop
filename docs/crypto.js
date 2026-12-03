// SPDX-License-Identifier: Apache-2.0 OR MIT
// WASM-backed cryptographic & Solana transaction engine for dreggference:
// All cryptographic math (SHA-256, SHA-512, RFC 9861 TurboSHAKE256, RFC 8032 strict Ed25519,
// RFC 7748 X25519, 1,072 B v4 ErasureReceipt, and Zero-Custodian constant-term RLWE + NTT +
// dual p61 x M61 Freivalds settlement) runs in compiled Rust `hfhss_wire.wasm`
// (`crates/hfhss-wire-wasm`, wasm32-unknown-unknown) — zero pure-JS BigInt crypto ports.
"use strict";

(function (root) {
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

  function base64ToBytes(b64) {
    if (typeof Buffer !== "undefined") return new Uint8Array(Buffer.from(b64, "base64"));
    const bin = atob(b64);
    const out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }

  // ---------------------------------------------------------------------------
  // Compiled Rust `hfhss_wire.wasm` Runtime Loader (HTTP, file://, & Node.js)
  // ---------------------------------------------------------------------------
  let W = null;

  function loadFileWasmScript() {
    if (root.__HFHSS_WASM_B64) return Promise.resolve(base64ToBytes(root.__HFHSS_WASM_B64));
    if (typeof document === "undefined") {
      return Promise.reject(new Error("Offline file:// WASM container missing"));
    }
    return new Promise((resolve, reject) => {
      const s = document.createElement("script");
      s.src = "hfhss_wire.wasm.js";
      s.onload = () => {
        if (!root.__HFHSS_WASM_B64) reject(new Error("hfhss_wire.wasm.js did not populate __HFHSS_WASM_B64"));
        else resolve(base64ToBytes(root.__HFHSS_WASM_B64));
      };
      s.onerror = () => reject(new Error("Failed to load offline hfhss_wire.wasm.js"));
      document.head.appendChild(s);
    });
  }

  async function loadWasmBytes() {
    if (typeof process !== "undefined" && process.versions && process.versions.node && typeof window === "undefined") {
      const fs = require("node:fs");
      const path = require("node:path");
      return new Uint8Array(fs.readFileSync(path.join(__dirname, "hfhss_wire.wasm")));
    }
    if (typeof location !== "undefined" && location.protocol === "file:") {
      return loadFileWasmScript();
    }
    const resp = await fetch("hfhss_wire.wasm");
    if (!resp.ok) throw new Error(`Failed to fetch hfhss_wire.wasm (${resp.status})`);
    return new Uint8Array(await resp.arrayBuffer());
  }

  const ready = loadWasmBytes()
    .then((bytes) => WebAssembly.instantiate(bytes, {}))
    .then((res) => {
      W = res.instance.exports;
      return true;
    });

  function wasm() {
    if (!W) throw new Error("hfhss_wire.wasm is still loading — await window.dreggCrypto.ready");
    return W;
  }

  function withBufs(specs, fn) {
    const e = wasm();
    const ptrs = [];
    try {
      for (const spec of specs) {
        if (typeof spec === "number") {
          const ptr = e.wasm_alloc(Math.max(1, spec));
          ptrs.push({ ptr, len: Math.max(1, spec) });
        } else if (spec instanceof Uint8Array || spec instanceof Int8Array) {
          const len = Math.max(1, spec.byteLength);
          const ptr = e.wasm_alloc(len);
          if (spec.byteLength > 0) new Uint8Array(e.memory.buffer, ptr, spec.byteLength).set(new Uint8Array(spec.buffer, spec.byteOffset, spec.byteLength));
          ptrs.push({ ptr, len });
        } else if (ArrayBuffer.isView(spec)) {
          const len = Math.max(1, spec.byteLength);
          const ptr = e.wasm_alloc(len);
          if (spec.byteLength > 0) new Uint8Array(e.memory.buffer, ptr, spec.byteLength).set(new Uint8Array(spec.buffer, spec.byteOffset, spec.byteLength));
          ptrs.push({ ptr, len });
        } else {
          throw new Error("Unsupported WASM buffer spec");
        }
      }
      return fn(e, ptrs.map((p) => p.ptr));
    } finally {
      for (const p of ptrs) e.wasm_dealloc(p.ptr, p.len);
    }
  }

  const copyU8 = (e, ptr, len) => new Uint8Array(e.memory.buffer, ptr, len).slice();

  function toBigUint64Array(arr) {
    if (arr instanceof BigUint64Array) return arr;
    const out = new BigUint64Array(arr.length);
    for (let i = 0; i < arr.length; i++) out[i] = BigInt(arr[i]);
    return out;
  }

  function toBigInt64Array(arr) {
    if (arr instanceof BigInt64Array) return arr;
    const out = new BigInt64Array(arr.length);
    for (let i = 0; i < arr.length; i++) out[i] = BigInt(arr[i]);
    return out;
  }

  function toInt8Array(arr) {
    if (arr instanceof Int8Array) return arr;
    const out = new Int8Array(arr.length);
    for (let i = 0; i < arr.length; i++) out[i] = Number(arr[i]);
    return out;
  }

  function toInt32Array(arr) {
    if (arr instanceof Int32Array) return arr;
    const out = new Int32Array(arr.length);
    for (let i = 0; i < arr.length; i++) out[i] = Number(arr[i]);
    return out;
  }

  const u64ViewToBigIntArr = (e, ptr, count) => Array.from(new BigUint64Array(e.memory.buffer, ptr, count));
  const i64ViewToBigIntArr = (e, ptr, count) => Array.from(new BigInt64Array(e.memory.buffer, ptr, count));
  const i32ViewToBigIntArr = (e, ptr, count) => Array.from(new Int32Array(e.memory.buffer, ptr, count), (v) => BigInt(v));

  // ---------------------------------------------------------------------------
  // Core Hash, Ed25519, X25519, & ErasureReceipt Primitives (100% Rust WASM)
  // ---------------------------------------------------------------------------
  function sha256(msg) {
    const bytes = msg instanceof Uint8Array ? msg : new Uint8Array(msg);
    return withBufs([bytes, 32], (e, [pIn, pOut]) => {
      e.wasm_sha256(pIn, bytes.length, pOut);
      return copyU8(e, pOut, 32);
    });
  }

  function sha512(msg) {
    const bytes = msg instanceof Uint8Array ? msg : new Uint8Array(msg);
    return withBufs([bytes, 64], (e, [pIn, pOut]) => {
      e.wasm_sha512(pIn, bytes.length, pOut);
      return copyU8(e, pOut, 64);
    });
  }

  function turboShake256(domain, parts, outLen) {
    const data = Array.isArray(parts) ? concatBytes(parts) : (parts instanceof Uint8Array ? parts : new Uint8Array(parts));
    return withBufs([data, outLen], (e, [pIn, pOut]) => {
      e.wasm_turboshake256(domain & 0xff, pIn, data.length, pOut, outLen);
      return copyU8(e, pOut, outLen);
    });
  }

  function edIsOnCurve(bytes) {
    if (bytes.length !== 32) return false;
    return withBufs([new Uint8Array(bytes)], (e, [pPk]) => e.wasm_ed25519_is_on_curve(pPk) !== 0);
  }

  function ed25519KeypairFromSeed(seed32) {
    const seed = new Uint8Array(seed32);
    if (seed.length !== 32) throw new Error("Ed25519 seed must be 32 bytes");
    return withBufs([seed, 32, 32], (e, [pSeed, pPk, pSk]) => {
      e.wasm_ed25519_keypair_from_seed(pSeed, pPk, pSk);
      return { seed, publicKey: copyU8(e, pPk, 32), x25519Secret: copyU8(e, pSk, 32) };
    });
  }

  function ed25519Sign(seed32, message) {
    const seed = new Uint8Array(seed32);
    const msg = message instanceof Uint8Array ? message : new Uint8Array(message);
    return withBufs([seed, msg, 64], (e, [pSeed, pMsg, pSig]) => {
      e.wasm_ed25519_sign(pSeed, pMsg, msg.length, pSig);
      return copyU8(e, pSig, 64);
    });
  }

  function ed25519Verify(pk, message, signature) {
    if (pk.length !== 32 || signature.length !== 64) return false;
    const msg = message instanceof Uint8Array ? message : new Uint8Array(message);
    return withBufs([new Uint8Array(pk), msg, new Uint8Array(signature)], (e, [pPk, pMsg, pSig]) => {
      return e.wasm_ed25519_verify_strict(pPk, pMsg, msg.length, pSig) !== 0;
    });
  }

  function ed25519PkToMontgomery(pkBytes32) {
    if (pkBytes32.length !== 32) throw new Error("Ed25519 public key must be 32 bytes");
    return withBufs([new Uint8Array(pkBytes32), 32], (e, [pPk, pOut]) => {
      if (e.wasm_ed25519_pk_to_montgomery(pPk, pOut) === 0) {
        throw new Error("Invalid Ed25519 public key for birational Montgomery map");
      }
      return copyU8(e, pOut, 32);
    });
  }

  function x25519PublicKey(secret32) {
    if (secret32.length !== 32) throw new Error("X25519 secret must be 32 bytes");
    return withBufs([new Uint8Array(secret32), 32], (e, [pSk, pOut]) => {
      e.wasm_x25519_public_key(pSk, pOut);
      return copyU8(e, pOut, 32);
    });
  }

  function x25519Mul(secret32, uBytes32) {
    if (secret32.length !== 32 || uBytes32.length !== 32) throw new Error("X25519 inputs must be 32 bytes");
    return withBufs([new Uint8Array(secret32), new Uint8Array(uBytes32), 32], (e, [pSk, pU, pOut]) => {
      if (e.wasm_x25519_mul(pSk, pU, pOut) === 0) {
        throw new Error("Low-order Curve25519 shared secret rejected");
      }
      return copyU8(e, pOut, 32);
    });
  }

  const ERASURE_REJECT_NAMES = [
    null, "MalformedEncoding", "TranscriptBinding", "ValueRelation",
    "MacRelation", "StateMacCheck", "PrevCommitMismatch", "CustodianMismatch", "InvalidSignature",
  ];

  function verifyErasureReceipt(receiptBytes, program32, jobId, committee3, prevCommits3, settlementBind = true) {
    const cust96 = concatBytes(committee3);
    const prev96 = concatBytes(prevCommits3);
    return withBufs([new Uint8Array(receiptBytes), new Uint8Array(program32), cust96, prev96], (e, [pR, pP, pC, pPrev]) => {
      const code = e.wasm_verify_erasure_receipt(pR, receiptBytes.length, pP, BigInt(jobId), pC, pPrev, settlementBind ? 1 : 0);
      return { ok: code === 0, reject: ERASURE_REJECT_NAMES[code] || "Unknown" };
    });
  }

  // ---------------------------------------------------------------------------
  // Byte-Exact dreggference-node Prompt (DFCT) & Response (DFRS) AEAD Envelopes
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
  // Fixed-Bucket Padding Policy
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
  // Zero-Custodian Constant-Term RLWE Engine (100% Compiled Rust `hfhss_wire.wasm`)
  // ---------------------------------------------------------------------------
  const ZC = {};
  ZC.Q5 = 251n * 241n * 239n * 233n * 229n; // 771,400,770,593
  ZC.H5 = (ZC.Q5 - 1n) / 2n;
  ZC.RLWE_COFACTOR = 333n;
  ZC.Q_RLWE = 1n + 8192n * ZC.RLWE_COFACTOR * ZC.Q5;
  ZC.DELTA_RLWE = (ZC.Q_RLWE - 1n) / ZC.Q5;
  ZC.GADGET_T = 5;
  ZC.RLWE_ERR_BITS = 13;
  ZC.SESSION_COLUMN_CAP = 1n << 24n;
  ZC.FAIL_LOG2_MAX = -64.0;
  ZC.P61 = (1n << 61n) - (1n << 54n) + 1n;
  ZC.M61 = (1n << 61n) - 1n;
  ZC.MASK_PROBES = 3;

  const ZC_ERR_NAMES = [null, "Params", "Shape", "MessageRange", "LayerReused", "SampleCap"];
  const ZC_REJECT_NAMES = [null, "Params", "Product", "Mask", "Binding", "SketchRetired"];
  const ZC_REJECT_STAGES = {
    Params: "parameter / digest binding",
    Product: "settle_q5_lift (dual p61 x M61 Freivalds)",
    Mask: "settle_mask (3 x Z_q probes)",
    Binding: "statement / upload binding",
    SketchRetired: "retired sketch",
  };

  ZC.centerQ5 = (v) => {
    const x = BigInt(v);
    return x > ZC.H5 ? x - ZC.Q5 : x;
  };

  ZC.params = (d, ringN, production) => ({
    d,
    ringN,
    production: !!production,
    ctPerRow: d * ZC.GADGET_T,
    blocks: (nCols) => Math.ceil(nCols / ringN),
    uploadBytesPerRow: Math.ceil((d * ZC.GADGET_T * ringN * 61) / 8),
    maskBytesPerRow: (nCols) => Math.ceil((Math.ceil(nCols / ringN) * ringN * 61) / 8),
  });

  class TsHash {
    constructor(domain) {
      this.domain = domain;
      this.parts = [];
    }
    absorb(bytes) {
      this.parts.push(bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes));
      return this;
    }
    absorbU32(x) { return this.absorb(u32LE(x)); }
    absorbU64(x) { return this.absorb(u64LE(x)); }
    digest() { return turboShake256(this.domain, this.parts, 32); }
  }
  ZC.TsHash = TsHash;

  ZC._keccakP12 = (st25) => {
    const buf = toBigUint64Array(st25);
    withBufs([buf], (e, [pSt]) => {
      e.wasm_keccak_p12(pSt);
      const out = new BigUint64Array(e.memory.buffer, pSt, 25);
      for (let i = 0; i < 25; i++) st25[i] = out[i];
    });
  };

  class NegacyclicNtt {
    constructor(n) { this.n = n; }
    forward(arr) {
      const buf = toBigUint64Array(arr);
      withBufs([buf], (e, [pA]) => {
        e.wasm_zc_ntt_forward(this.n, pA);
        const out = new BigUint64Array(e.memory.buffer, pA, this.n);
        for (let i = 0; i < this.n; i++) arr[i] = out[i];
      });
    }
    inverse(arr) {
      const buf = toBigUint64Array(arr);
      withBufs([buf], (e, [pA]) => {
        e.wasm_zc_ntt_inverse(this.n, pA);
        const out = new BigUint64Array(e.memory.buffer, pA, this.n);
        for (let i = 0; i < this.n; i++) arr[i] = out[i];
      });
    }
  }
  ZC.NegacyclicNtt = NegacyclicNtt;

  ZC.signedDigits = (v) => withBufs([5], (e, [pOut]) => {
    e.wasm_zc_signed_digits(BigInt(v), pOut);
    return Array.from(new Int8Array(e.memory.buffer, pOut, 5));
  });

  ZC.expandLweA = (seed, layer, d, k) => withBufs([new Uint8Array(seed), d * k * 8], (e, [pSeed, pOut]) => {
    e.wasm_zc_expand_lwe_a(pSeed, BigInt(layer), d, k, pOut);
    return u64ViewToBigIntArr(e, pOut, d * k);
  });

  ZC.expandRlweA = (seed, params, m, r, out) => withBufs([new Uint8Array(seed), params.ringN * 8], (e, [pSeed, pOut]) => {
    e.wasm_zc_expand_rlwe_a(pSeed, params.d, params.ringN, params.production ? 1 : 0, m, r, pOut);
    const view = new BigUint64Array(e.memory.buffer, pOut, params.ringN);
    for (let i = 0; i < params.ringN; i++) out[i] = view[i];
  });

  ZC._ctLeafDigest = (m, r, poly) => {
    const buf = toBigUint64Array(poly);
    return withBufs([buf, 32], (e, [pPoly, pOut]) => {
      e.wasm_zc_ct_leaf_digest(m, r, pPoly, buf.length, pOut);
      return copyU8(e, pOut, 32);
    });
  };

  ZC.uploadRowDigest = (params, m, row) => {
    const buf = toBigUint64Array(row);
    return withBufs([buf, 32], (e, [pRow, pOut]) => {
      e.wasm_zc_upload_row_digest(params.d, params.ringN, params.production ? 1 : 0, m, pRow, pOut);
      return copyU8(e, pOut, 32);
    });
  };

  ZC.signedOperandDigest = (vals, rows, cols, absMax) => {
    const width = absMax <= 0x7fn ? 1 : absMax <= 0x7fffn ? 2 : absMax <= 0x7fffffffn ? 4 : 5;
    const buf = toBigInt64Array(vals);
    return withBufs([buf, 32], (e, [pVals, pOut]) => {
      e.wasm_operand_digest_i64(0x41, pVals, rows, cols, width, pOut);
      return copyU8(e, pOut, 32);
    });
  };

  ZC.weightDigestI8 = (w, k, nCols) => {
    const buf = toInt8Array(w);
    return withBufs([buf, 32], (e, [pW, pOut]) => {
      e.wasm_operand_digest_i8(0x57, pW, k, nCols, pOut);
      return copyU8(e, pOut, 32);
    });
  };

  ZC.exactIntGemm = (a, w, rows, k, nCols) => {
    const aBuf = toBigInt64Array(a);
    const wBuf = toInt8Array(w);
    return withBufs([aBuf, wBuf, rows * nCols * 8], (e, [pA, pW, pOut]) => {
      e.wasm_zc_exact_int_gemm(pA, pW, rows, k, nCols, pOut);
      return i64ViewToBigIntArr(e, pOut, rows * nCols);
    });
  };

  ZC.q5Product = (left, rows, w, k, nCols) => {
    const lBuf = toBigInt64Array(left);
    const wBuf = toInt8Array(w);
    return withBufs([lBuf, wBuf, rows * nCols * 8, rows * nCols * 4], (e, [pL, pW, pY, pZ]) => {
      e.wasm_zc_q5_product(pL, rows, pW, k, nCols, pY, pZ);
      return { y5: i64ViewToBigIntArr(e, pY, rows * nCols), z: i32ViewToBigIntArr(e, pZ, rows * nCols) };
    });
  };

  ZC.settleQ5Lift = (bc, w, k, nCols, y5, z, rows, ctx) => {
    const bcBuf = toBigInt64Array(bc);
    const wBuf = toInt8Array(w);
    const y5Buf = toBigInt64Array(y5);
    const zBuf = toInt32Array(z);
    return withBufs([bcBuf, wBuf, y5Buf, zBuf, new Uint8Array(ctx), 48, 64], (e, [pBc, pW, pY, pZ, pCtx, pMeta, pDig]) => {
      const ok = e.wasm_settle_q5_lift(pBc, bcBuf.length, pW, wBuf.length, pY, y5Buf.length, pZ, zBuf.length, rows, k, nCols, pCtx, pMeta, pDig);
      if (ok === 0) return null;
      const dig = copyU8(e, pDig, 64);
      return {
        relation: "Q5Lift",
        m: rows,
        k,
        n: nCols,
        aAbsMax: ZC.H5,
        aDigest: dig.slice(0, 32),
        wDigest: dig.slice(32, 64),
        context: new Uint8Array(ctx),
        value: y5,
      };
    });
  };

  ZC.setup = (params, seed, layer, w, k, nCols) => {
    const seedBytes = new Uint8Array(seed);
    const wBuf = toInt8Array(w);
    return withBufs([seedBytes, wBuf, 32, 32], (e, [pSeed, pW, pDig, pWDig]) => {
      const id = e.wasm_zc_hint_setup(params.d, params.ringN, params.production ? 1 : 0, pSeed, BigInt(layer), pW, k, nCols, pDig, pWDig);
      if (id === 0) throw new Error("ZcHintNtt::setup failed");
      return {
        _id: id,
        params,
        seed: seedBytes,
        layer,
        k,
        nCols,
        blocks: params.blocks(nCols),
        digest: copyU8(e, pDig, 32),
        wDigest: copyU8(e, pWDig, 32),
        ntt: new NegacyclicNtt(params.ringN),
      };
    });
  };

  ZC.deriveLayerParams = (hint, w, k, nCols, maxRows) => {
    const wBuf = toInt8Array(w);
    return withBufs([wBuf, 48, 32], (e, [pW, pMeta, pDig]) => {
      if (e.wasm_zc_derive_layer_params(hint._id, pW, maxRows, pMeta, pDig) === 0) return null;
      const meta = new BigUint64Array(e.memory.buffer, pMeta, 6);
      const digest = copyU8(e, pDig, 32);
      return {
        _hintId: hint._id,
        _wBuf: wBuf,
        params: hint.params,
        seed: hint.seed,
        layer: hint.layer,
        k,
        nCols,
        maxRows,
        wDigest: hint.wDigest,
        hintDigest: hint.digest,
        deltaBits: Number(meta[0]),
        msgAbsMax: meta[1],
        colL1Max: meta[2],
        colL2sqMax: meta[3],
        xAbsMax: meta[4],
        delta: meta[5],
        digest,
        queryContext(rows) {
          return withBufs([wBuf, 32], (e2, [pW2, pCtx]) => {
            if (e2.wasm_zc_layer_query_context(hint._id, pW2, maxRows, rows, pCtx) === 0) {
              throw new Error("queryContext failed");
            }
            return copyU8(e2, pCtx, 32);
          });
        },
      };
    });
  };

  ZC.evalRow = (hint, ctRow) => {
    const ctBuf = toBigUint64Array(ctRow);
    const outLen = hint.blocks * hint.params.ringN;
    return withBufs([ctBuf, outLen * 8], (e, [pCt, pOut]) => {
      if (e.wasm_zc_hint_eval_row(hint._id, pCt, ctBuf.length, pOut) === 0) throw new Error("evalRow failed");
      return u64ViewToBigIntArr(e, pOut, outLen);
    });
  };

  ZC.respond = (hint, w, lp, query, upload) => {
    const wBuf = toInt8Array(w);
    const bBuf = toBigUint64Array(query.b);
    const upBuf = toBigUint64Array(upload);
    const outN = query.rows * lp.nCols;
    const maskN = query.rows * hint.blocks * hint.params.ringN;
    return withBufs([wBuf, bBuf, upBuf, outN * 8, outN * 4, maskN * 8, maskN * 8], (e, [pW, pB, pUp, pY, pZ, pBs, pAp]) => {
      if (e.wasm_zc_hint_respond(hint._id, pW, BigInt(query.layer), query.rows, query.k, pB, pUp, pY, pZ, pBs, pAp) === 0) {
        throw new Error("ZcHintNtt::respond failed");
      }
      return {
        y5: i64ViewToBigIntArr(e, pY, outN),
        z: i32ViewToBigIntArr(e, pZ, outN),
        bStar: u64ViewToBigIntArr(e, pBs, maskN),
        aPrime: u64ViewToBigIntArr(e, pAp, maskN),
      };
    });
  };

  ZC.settleMask = (hint, rows, bHatDigests, bHatRowFn, aPrime, bStar, context) => {
    const n = hint.params.ringN;
    const ctPerRow = hint.params.ctPerRow;
    const upload = new BigUint64Array(rows * ctPerRow * n);
    const poly = new Array(n);
    for (let m = 0; m < rows; m++) {
      for (let r = 0; r < ctPerRow; r++) {
        bHatRowFn(m, r, poly);
        const off = (m * ctPerRow + r) * n;
        for (let i = 0; i < n; i++) upload[off + i] = BigInt(poly[i]);
      }
    }
    const digBytes = concatBytes(bHatDigests);
    const apBuf = toBigUint64Array(aPrime);
    const bsBuf = toBigUint64Array(bStar);
    return withBufs([digBytes, upload, apBuf, bsBuf, new Uint8Array(context)], (e, [pD, pUp, pAp, pBs, pCtx]) => {
      const ok = e.wasm_zc_settle_mask(hint._id, rows, pD, pUp, pAp, pBs, pCtx);
      return ok !== 0 ? { aPrime, bStar, params: hint.params, seed: hint.seed, hintDigest: hint.digest, rows, bHatDigests, context } : null;
    });
  };

  ZC.newSession = (params, seed, rows, entropyBase32) => {
    const seedBytes = new Uint8Array(seed);
    const ent = new Uint8Array(entropyBase32);
    const id = withBufs([seedBytes, ent], (e, [pSeed, pEnt]) =>
      e.wasm_zc_session_new(params.d, params.ringN, params.production ? 1 : 0, pSeed, rows, pEnt, ent.length)
    );
    const rowLen = params.ctPerRow * params.ringN;
    const upload = [];
    const uploadDigests = [];
    for (let m = 0; m < rows; m++) {
      withBufs([rowLen * 8, 32], (e, [pRow, pDig]) => {
        e.wasm_zc_session_upload_row(id, m, pRow, pDig);
        upload.push(u64ViewToBigIntArr(e, pRow, rowLen));
        uploadDigests.push(copyU8(e, pDig, 32));
      });
    }
    const session = {
      _id: id,
      params,
      seed: seedBytes,
      rows,
      upload,
      uploadDigests,
      get skDecryptions() {
        return Number(wasm().wasm_zc_session_sk_decryptions(id));
      },
      precomputePad(lp) {
        const len = rows * lp.k;
        return withBufs([lp._wBuf, len * 8], (e, [pW, pPad]) => {
          const rc = e.wasm_zc_session_precompute_pad(id, lp._hintId, pW, lp.maxRows, pPad);
          if (rc !== 0) return { err: ZC_ERR_NAMES[rc] || "Params" };
          return { layer: lp.layer, k: lp.k, b0: new BigUint64Array(e.memory.buffer, pPad, len).slice() };
        });
      },
      applyPad(pad, lp, x) {
        if (!pad || pad.layer !== lp.layer || pad.k !== lp.k) return { err: "Params" };
        const len = rows * lp.k;
        if (x.length !== len) return { err: "Shape" };
        const padBuf = toBigUint64Array(pad.b0);
        const xBuf = toInt8Array(x);
        return withBufs([lp._wBuf, padBuf, xBuf, len * 8, len * 8], (e, [pW, pPad, pX, pB, pBc]) => {
          const rc = e.wasm_zc_session_apply_pad(id, lp._hintId, pW, lp.maxRows, pPad, pX, pB, pBc);
          if (rc !== 0) return { err: ZC_ERR_NAMES[rc] || "Params" };
          return {
            query: { layer: lp.layer, rows, k: lp.k, b: u64ViewToBigIntArr(e, pB, len) },
            pending: { layerDigest: lp.digest, rows, bC: i64ViewToBigIntArr(e, pBc, len) },
          };
        });
      },
      encrypt(lp, x) {
        const pad = session.precomputePad(lp);
        if (pad.err) return pad;
        return session.applyPad(pad, lp, x);
      },
      verifyAndDecrypt(pending, lp, hint, w, aPrime, resp) {
        if (!bytesEq(hint.digest, lp.hintDigest) || !bytesEq(hint.wDigest, lp.wDigest)
          || !bytesEq(pending.layerDigest, lp.digest) || pending.rows !== rows) {
          return { reject: "Params", stage: ZC_REJECT_STAGES.Params };
        }
        const wBuf = toInt8Array(w);
        const bcBuf = toBigInt64Array(pending.bC);
        const y5Buf = toBigInt64Array(resp.y5);
        const zBuf = toInt32Array(resp.z);
        const apBuf = toBigUint64Array(aPrime);
        const bsBuf = toBigUint64Array(resp.bStar);
        const outN = rows * lp.nCols;
        return withBufs([wBuf, bcBuf, y5Buf, zBuf, apBuf, bsBuf, outN * 8], (e, [pW, pBc, pY, pZ, pAp, pBs, pOut]) => {
          const rc = e.wasm_zc_session_verify_and_decrypt(id, hint._id, pW, lp.maxRows, pBc, pY, pZ, pAp, pBs, pOut);
          if (rc !== 0) {
            const reject = ZC_REJECT_NAMES[rc] || "Params";
            return { reject, stage: ZC_REJECT_STAGES[reject] || reject };
          }
          return { value: i64ViewToBigIntArr(e, pOut, outN) };
        });
      },
    };
    return session;
  };

  // ---------------------------------------------------------------------------
  // Solana PDA Derivation & Legacy Transaction Builder
  // ---------------------------------------------------------------------------
  const PDA_MARKER = asciiBytes("ProgramDerivedAddress");
  const SYSTEM_PROGRAM_ID = new Uint8Array(32);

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
      new Uint8Array([6]),
      u64LE(modelId),
      new Uint8Array([mode]),
      u64LE(escrowLamports),
      new Uint8Array([9]),
      new Uint8Array([0]),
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
    const data = concatBytes([new Uint8Array([13]), u64LE(jobId)]);
    return {
      instruction: {
        programId: programIdBytes,
        accounts: [
          { pubkey: challengerBytes, isSigner: true, isWritable: false },
          { pubkey: configPda, isSigner: false, isWritable: false },
          { pubkey: jobPda, isSigner: false, isWritable: true },
          ...committee.map((key) => ({
            pubkey: findProgramAddress([asciiBytes("operator"), key], programIdBytes).address,
            isSigner: false, isWritable: true,
          })),
        ],
        data,
      },
    };
  }

  root.dreggCrypto = {
    ready,
    hexToBytes, bytesToHex, asciiBytes, utf8Encode, utf8Decode, concatBytes, bytesEq,
    u16LE, u32LE, u64LE, readU16LE, readU64LE, randomBytes,
    bytesToBase58, base58ToBytes, bytesToBase64,
    sha256, sha512, turboShake256,
    edIsOnCurve, ed25519KeypairFromSeed, ed25519Sign, ed25519Verify, ed25519PkToMontgomery, x25519PublicKey, x25519Mul,
    verifyErasureReceipt,
    canonicalCommitteeOrder, encryptPromptForCommittee, decryptPromptWith3Custodians,
    encryptResponseForUser, decryptResponseAsUser,
    padToFixedBucket, unpadFromFixedBucket,
    findProgramAddress, buildUnsignedLegacyTx, buildSubmitPromptSolIx, buildChallengeErasureIx,
    ENVELOPE_OVERHEAD, PAD_HEADER_LEN,
    zc: ZC,
  };
})(typeof self !== "undefined" ? self : globalThis);
