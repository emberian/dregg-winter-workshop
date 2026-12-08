// SPDX-License-Identifier: Apache-2.0 OR MIT
// WASM-backed cryptographic & Solana transaction engine for dreggference:
// Protocol signatures, Diffie-Hellman, erasure receipts, hashes, and Zero-Custodian RLWE + NTT +
// dual p61 x M61 Freivalds pre-decrypt Settled verification run in compiled Rust `hfhss_wire.wasm`
// (RFC 8032 strict Ed448, RFC 7748 X448, N-custodian DRGERAS1, SHA-256, RFC 9861 TurboSHAKE256).
// The DRGTAB01 PayWord hash is Keccak-256, implemented here in plain JS and checked against
// known answers by tests/pages.cjs.
// Solana L1 account PDA checks and legacy transaction signing stay isolated at the L1 boundary.
"use strict";

(function (root) {
  const B58_ALPHA = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
  const B58_MAP = new Map(B58_ALPHA.split("").map((c, i) => [c, BigInt(i)]));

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

  function readU32LE(b, off) {
    return (b[off] | (b[off + 1] << 8) | (b[off + 2] << 16) | (b[off + 3] << 24)) >>> 0;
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
    if (typeof Buffer !== "undefined") return Buffer.from(bytes).toString("base64");
    let bin = "";
    for (let i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
    return btoa(bin);
  }

  function base64UrlToBytes(b64url) {
    const b64 = b64url.replace(/-/g, "+").replace(/_/g, "/") + "===".slice((b64url.length + 3) % 4);
    return base64ToBytes(b64);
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
        } else if (ArrayBuffer.isView(spec)) {
          const len = Math.max(1, spec.byteLength);
          const ptr = e.wasm_alloc(len);
          if (spec.byteLength > 0) {
            new Uint8Array(e.memory.buffer, ptr, spec.byteLength).set(
              new Uint8Array(spec.buffer, spec.byteOffset, spec.byteLength)
            );
          }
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
  // Core Hash, Ed448, X448 & N-Custodian Erasure Primitives (100% Rust WASM)
  // ---------------------------------------------------------------------------
  const ED448_SEED_LEN = 57;
  const ED448_PK_LEN = 57;
  const ED448_SIG_LEN = 114;
  const X448_LEN = 56;
  const ERASURE_REJECT_NAMES = [
    null,
    "MalformedEncoding",
    "TranscriptBinding",
    "ValueRelation",
    "MacRelation",
    "StateMacCheck",
    "PrevCommitMismatch",
    "CustodianMismatch",
    "InvalidSignature",
  ];

  function sha256(msg) {
    const bytes = msg instanceof Uint8Array ? msg : new Uint8Array(msg);
    return withBufs([bytes, 32], (e, [pIn, pOut]) => {
      e.wasm_sha256(pIn, bytes.length, pOut);
      return copyU8(e, pOut, 32);
    });
  }

  function sha256v(parts) {
    return sha256(concatBytes(parts));
  }

  function turboShake256(domain, parts, outLen) {
    const data = Array.isArray(parts) ? concatBytes(parts) : (parts instanceof Uint8Array ? parts : new Uint8Array(parts));
    return withBufs([data, outLen], (e, [pIn, pOut]) => {
      e.wasm_turboshake256(domain & 0xff, pIn, data.length, pOut, outLen);
      return copyU8(e, pOut, outLen);
    });
  }

  function ed448IsValidPk(pk57) {
    if (!pk57 || pk57.length !== ED448_PK_LEN) return false;
    return withBufs([new Uint8Array(pk57)], (e, [pPk]) => e.wasm_ed448_is_valid_pk(pPk) !== 0);
  }

  function ed448KeypairFromSeed(seed57) {
    const seed = new Uint8Array(seed57);
    if (seed.length !== ED448_SEED_LEN) throw new Error("Ed448 seed must be 57 bytes");
    return withBufs([seed, ED448_PK_LEN], (e, [pSeed, pPk]) => {
      e.wasm_ed448_pubkey_from_seed(pSeed, pPk);
      return { seed, publicKey: copyU8(e, pPk, ED448_PK_LEN) };
    });
  }

  function ed448Sign(seed57, message) {
    const seed = new Uint8Array(seed57);
    if (seed.length !== ED448_SEED_LEN) throw new Error("Ed448 seed must be 57 bytes");
    const msg = message instanceof Uint8Array ? message : new Uint8Array(message);
    return withBufs([seed, msg, ED448_SIG_LEN], (e, [pSeed, pMsg, pSig]) => {
      e.wasm_ed448_sign(pSeed, pMsg, msg.length, pSig);
      return copyU8(e, pSig, ED448_SIG_LEN);
    });
  }

  function ed448Verify(pk57, message, sig114) {
    if (!pk57 || !sig114 || pk57.length !== ED448_PK_LEN || sig114.length !== ED448_SIG_LEN) return false;
    const msg = message instanceof Uint8Array ? message : new Uint8Array(message);
    return withBufs([new Uint8Array(pk57), msg, new Uint8Array(sig114)], (e, [pPk, pMsg, pSig]) => {
      return e.wasm_ed448_verify_strict(pPk, pMsg, msg.length, pSig) !== 0;
    });
  }

  function x448PublicKey(sk56) {
    const sk = new Uint8Array(sk56);
    if (sk.length !== X448_LEN) throw new Error("X448 secret key must be 56 bytes");
    return withBufs([sk, X448_LEN], (e, [pSk, pPk]) => {
      e.wasm_x448_public_key(pSk, pPk);
      return copyU8(e, pPk, X448_LEN);
    });
  }

  function x448DiffieHellman(sk56, u56) {
    const sk = new Uint8Array(sk56);
    const u = new Uint8Array(u56);
    if (sk.length !== X448_LEN || u.length !== X448_LEN) throw new Error("X448 inputs must be 56 bytes");
    return withBufs([sk, u, X448_LEN], (e, [pSk, pU, pOut]) => {
      const ok = e.wasm_x448_mul(pSk, pU, pOut);
      return ok !== 0 ? copyU8(e, pOut, X448_LEN) : null;
    });
  }

  function flattenFixedVec(items, itemLen, count, label) {
    if (items instanceof Uint8Array) {
      if (items.length !== count * itemLen) {
        throw new Error(`${label} must be ${count * itemLen} bytes`);
      }
      return items;
    }
    if (!Array.isArray(items) || items.length !== count) {
      throw new Error(`${label} must have ${count} entries of ${itemLen} bytes`);
    }
    for (const it of items) {
      if (!it || it.length !== itemLen) {
        throw new Error(`${label} entry must be ${itemLen} bytes`);
      }
    }
    return concatBytes(items.map((it) => (it instanceof Uint8Array ? it : new Uint8Array(it))));
  }

  function verifyErasureReceipt({
    receipt,
    programId,
    jobId,
    nCustodians,
    custodianPks,
    prevCommits,
    settlementBind = true,
  }) {
    const rec = receipt instanceof Uint8Array ? receipt : new Uint8Array(receipt);
    const prog = programId instanceof Uint8Array ? programId : new Uint8Array(programId);
    if (prog.length !== 32) throw new Error("programId must be 32 bytes");
    const custFlat = flattenFixedVec(custodianPks, ED448_PK_LEN, nCustodians, "custodianPks");
    const prevFlat = flattenFixedVec(prevCommits, 32, nCustodians, "prevCommits");
    return withBufs([rec, prog, custFlat, prevFlat], (e, [pRec, pProg, pCust, pPrev]) => {
      const rc = e.wasm_verify_erasure_receipt(
        pRec,
        rec.length,
        pProg,
        BigInt(jobId),
        nCustodians,
        pCust,
        pPrev,
        settlementBind ? 1 : 0
      );
      return {
        ok: rc === 0,
        code: rc,
        error: ERASURE_REJECT_NAMES[rc] || "MalformedEncoding",
      };
    });
  }

  // ---------------------------------------------------------------------------
  // Keccak-256 (Keccak-f[1600], 24 rounds, rate 136, pad 0x01 .. 0x80) in plain JS.
  // This is the function Solana exposes as `sol_keccak256`; it is not SHA3-256 (pad 0x06).
  // ---------------------------------------------------------------------------
  const KECCAK_RC = [
    0x0000000000000001n, 0x0000000000008082n, 0x800000000000808an, 0x8000000080008000n,
    0x000000000000808bn, 0x0000000080000001n, 0x8000000080008081n, 0x8000000000008009n,
    0x000000000000008an, 0x0000000000000088n, 0x0000000080008009n, 0x000000008000000an,
    0x000000008000808bn, 0x800000000000008bn, 0x8000000000008089n, 0x8000000000008003n,
    0x8000000000008002n, 0x8000000000000080n, 0x000000000000800an, 0x800000008000000an,
    0x8000000080008081n, 0x8000000000008080n, 0x0000000080000001n, 0x8000000080008008n,
  ];
  // Rotation offset of state word x + 5y.
  const KECCAK_ROT = [
    0n, 1n, 62n, 28n, 27n,
    36n, 44n, 6n, 55n, 20n,
    3n, 10n, 43n, 25n, 39n,
    41n, 45n, 15n, 21n, 8n,
    18n, 2n, 61n, 56n, 14n,
  ];
  const KECCAK_RATE = 136;
  const MASK64 = (1n << 64n) - 1n;

  function rotl64(v, r) {
    return r === 0n ? v : ((v << r) | (v >> (64n - r))) & MASK64;
  }

  function keccakF1600(s) {
    const c = new Array(5);
    const b = new Array(25);
    for (let round = 0; round < 24; round++) {
      for (let x = 0; x < 5; x++) c[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20];
      for (let x = 0; x < 5; x++) {
        const d = c[(x + 4) % 5] ^ rotl64(c[(x + 1) % 5], 1n);
        for (let y = 0; y < 25; y += 5) s[x + y] ^= d;
      }
      for (let x = 0; x < 5; x++) {
        for (let y = 0; y < 5; y++) {
          b[y + 5 * ((2 * x + 3 * y) % 5)] = rotl64(s[x + 5 * y], KECCAK_ROT[x + 5 * y]);
        }
      }
      for (let y = 0; y < 25; y += 5) {
        for (let x = 0; x < 5; x++) {
          s[x + y] = b[x + y] ^ (~b[((x + 1) % 5) + y] & MASK64 & b[((x + 2) % 5) + y]);
        }
      }
      s[0] ^= KECCAK_RC[round];
    }
  }

  function keccak256(msg) {
    const data = msg instanceof Uint8Array ? msg : new Uint8Array(msg);
    const blocks = Math.floor(data.length / KECCAK_RATE) + 1;
    const padded = new Uint8Array(blocks * KECCAK_RATE);
    padded.set(data, 0);
    padded[data.length] ^= 0x01;
    padded[padded.length - 1] ^= 0x80;
    const s = new Array(25).fill(0n);
    for (let off = 0; off < padded.length; off += KECCAK_RATE) {
      for (let i = 0; i < KECCAK_RATE / 8; i++) {
        let w = 0n;
        for (let j = 7; j >= 0; j--) w = (w << 8n) | BigInt(padded[off + 8 * i + j]);
        s[i] ^= w;
      }
      keccakF1600(s);
    }
    const out = new Uint8Array(32);
    for (let i = 0; i < 4; i++) {
      let w = s[i];
      for (let j = 0; j < 8; j++) {
        out[8 * i + j] = Number(w & 0xffn);
        w >>= 8n;
      }
    }
    return out;
  }

  // ---------------------------------------------------------------------------
  // DRGTAB01 PayWord chain, DTIK0001 tick frames, and the streaming tick verifier
  // (byte-exact with `dregg-tab` and `dreggference_wire::tab_escrow`).
  // ---------------------------------------------------------------------------
  const TAB_PAYWORD_TAG = asciiBytes("DTABPW01");
  const TAB_TICK_WIRE_MAGIC = asciiBytes("DTIK0001");
  const TAB_TICK_WIRE_BYTES = 108;
  const TAB_CHAIN_ID_DOMAIN = asciiBytes("DRGTAB/CHAIN/v1");
  const MAX_CLAIM_STEP_TICKS = 4096;
  const MAX_ALLOWANCE_TICKS = 1 << 20;
  const PAYWORD_STEP_CU = 137;

  function need32(bytes, name) {
    if (!(bytes instanceof Uint8Array) || bytes.length !== 32) throw new Error(`${name} must be 32 bytes`);
    return bytes;
  }

  // H(x) = Keccak256("DTABPW01" || tab_id || chain_id || x), one 104 B block.
  function paywordStep(tabId, chainId, value) {
    return keccak256(concatBytes([TAB_PAYWORD_TAG, need32(tabId, "tab_id"), need32(chainId, "chain_id"), need32(value, "value")]));
  }

  function paywordIterate(tabId, chainId, start, steps) {
    let cur = need32(start, "start");
    for (let i = 0; i < steps; i++) cur = paywordStep(tabId, chainId, cur);
    return cur;
  }

  // chain_id = SHA256("DRGTAB/CHAIN/v1" || tab_id || allowance_id || payer_pq_root || worker || worker_ed448_id)
  function tabChainId(tabId, allowanceId, payerPqRoot, worker, workerEd448Id) {
    return sha256v([
      TAB_CHAIN_ID_DOMAIN,
      need32(tabId, "tab_id"),
      need32(allowanceId, "allowance_id"),
      need32(payerPqRoot, "payer_pq_root"),
      need32(worker, "worker"),
      need32(workerEd448Id, "worker_ed448_id"),
    ]);
  }

  // "DTIK0001" || tab_id || allowance_id || tick_le4 || preimage (108 B)
  function tabTickFrame(tabId, allowanceId, tick, preimage) {
    return concatBytes([
      TAB_TICK_WIRE_MAGIC,
      need32(tabId, "tab_id"),
      need32(allowanceId, "allowance_id"),
      u32LE(tick),
      need32(preimage, "preimage"),
    ]);
  }

  function parseTabTickFrame(wire) {
    if (!(wire instanceof Uint8Array) || wire.length !== TAB_TICK_WIRE_BYTES || !bytesEq(wire.subarray(0, 8), TAB_TICK_WIRE_MAGIC)) {
      return null;
    }
    return {
      tabId: wire.slice(8, 40),
      allowanceId: wire.slice(40, 72),
      tick: readU32LE(wire, 72),
      preimage: wire.slice(76, 108),
    };
  }

  // Mirrors `TabTickVerifier::verify_tick`: the checks run in the same order and the step cap is
  // enforced before any hashing.
  function tabTickVerifier({ tabId, allowanceId, chainId, payRoot, maxTicks, unitPrice, maxStepTicks = MAX_CLAIM_STEP_TICKS }) {
    if (maxTicks <= 0 || maxTicks > MAX_ALLOWANCE_TICKS || BigInt(unitPrice) <= 0n || maxStepTicks <= 0) {
      throw new Error("InvalidConfig");
    }
    const state = { highestTick: 0, highestPreimage: need32(payRoot, "pay_root") };
    return {
      get highestTick() { return state.highestTick; },
      get highestPreimage() { return state.highestPreimage; },
      accruedPayout() { return BigInt(state.highestTick) * BigInt(unitPrice); },
      verifyWireTick(wire) {
        const frame = parseTabTickFrame(wire);
        if (!frame) return { err: "MalformedWire" };
        if (!bytesEq(frame.tabId, tabId)) return { err: "TabIdMismatch" };
        if (!bytesEq(frame.allowanceId, allowanceId)) return { err: "AllowanceIdMismatch" };
        if (frame.tick === 0 || frame.tick > maxTicks) return { err: "TickExceedsMax" };
        if (frame.tick <= state.highestTick) return { err: "StaleOrReplayTick" };
        const delta = frame.tick - state.highestTick;
        if (delta > maxStepTicks) return { err: "TickStepTooLarge" };
        if (!bytesEq(paywordIterate(tabId, chainId, frame.preimage, delta), state.highestPreimage)) {
          return { err: "InvalidPaywordPreimage" };
        }
        state.highestTick = frame.tick;
        state.highestPreimage = frame.preimage;
        return { delta };
      },
    };
  }

  // Mirrors `pq_tab_claim_checkpoints`: the ascending claim ticks that land `voucherTick` from
  // `settledTick`, each at most `MAX_CLAIM_STEP_TICKS` steps past the one before it.
  function tabClaimCheckpointTicks(settledTick, voucherTick) {
    if (voucherTick <= settledTick) return [];
    const ticks = [];
    let t = voucherTick;
    for (;;) {
      ticks.push(t);
      if (t - settledTick <= MAX_CLAIM_STEP_TICKS) break;
      t -= MAX_CLAIM_STEP_TICKS;
    }
    return ticks.reverse();
  }

  // ---------------------------------------------------------------------------
  // Zero-Custodian RLWE + Pre-Decrypt Settled Engine (100% Compiled Rust WASM)
  // ---------------------------------------------------------------------------
  const ZC = {};
  ZC.Q5 = 251n * 241n * 239n * 233n * 229n;
  ZC.H5 = (ZC.Q5 - 1n) / 2n;
  ZC.RLWE_COFACTOR = 333n;
  ZC.Q_RLWE = 1n + 8192n * ZC.RLWE_COFACTOR * ZC.Q5;
  ZC.DELTA_RLWE = (ZC.Q_RLWE - 1n) / ZC.Q5;
  ZC.GADGET_T = 5;
  ZC.P61 = (1n << 61n) - (1n << 54n) + 1n;
  ZC.M61 = (1n << 61n) - 1n;

  const ZC_ERR_NAMES = [null, "Params", "Shape", "MessageRange", "LayerReused", "SampleCap"];
  const ZC_REJECT_NAMES = [null, "Params", "Product", "Mask", "Binding", "SketchRetired"];
  const ZC_REJECT_STAGES = {
    Params: "parameter / digest binding",
    Product: "settle_q5_lift (dual p61 x M61 Freivalds)",
    Mask: "settle_mask (3 x Z_q probes)",
    Binding: "statement / upload binding",
    SketchRetired: "retired sketch",
  };

  ZC.params = (d, ringN, production) => ({
    d,
    ringN,
    production: !!production,
    ctPerRow: d * ZC.GADGET_T,
    blocks: (nCols) => Math.ceil(nCols / ringN),
    uploadBytesPerRow: Math.ceil((d * ZC.GADGET_T * ringN * 61) / 8),
  });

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
  }
  ZC.NegacyclicNtt = NegacyclicNtt;

  ZC.exactIntGemm = (a, w, rows, k, nCols) => {
    const aBuf = toBigInt64Array(a);
    const wBuf = toInt8Array(w);
    return withBufs([aBuf, wBuf, rows * nCols * 8], (e, [pA, pW, pOut]) => {
      e.wasm_zc_exact_int_gemm(pA, pW, rows, k, nCols, pOut);
      return i64ViewToBigIntArr(e, pOut, rows * nCols);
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
        xAbsMax: meta[4],
        delta: meta[5],
        digest: copyU8(e, pDig, 32),
      };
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

  ZC.newSession = (params, seed, rows, entropyBase32) => {
    const seedBytes = new Uint8Array(seed);
    const ent = new Uint8Array(entropyBase32);
    const id = withBufs([seedBytes, ent], (e, [pSeed, pEnt]) =>
      e.wasm_zc_session_new(params.d, params.ringN, params.production ? 1 : 0, pSeed, rows, pEnt, ent.length)
    );
    const rowLen = params.ctPerRow * params.ringN;
    const upload = [];
    for (let m = 0; m < rows; m++) {
      withBufs([rowLen * 8, 32], (e, [pRow, pDig]) => {
        e.wasm_zc_session_upload_row(id, m, pRow, pDig);
        upload.push(u64ViewToBigIntArr(e, pRow, rowLen));
      });
    }
    return {
      _id: id,
      params,
      seed: seedBytes,
      rows,
      upload,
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
        const len = rows * lp.k;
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
      verifyAndDecrypt(pending, lp, hint, w, aPrime, resp) {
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
  };

  // ---------------------------------------------------------------------------
  // Solana L1 Address Boundary (PDA Off-Curve Check & WebCrypto L1 Tx Signing)
  // ---------------------------------------------------------------------------
  const PDA_MARKER = asciiBytes("ProgramDerivedAddress");
  const SYSTEM_PROGRAM_ID = new Uint8Array(32);
  const SOL_L1_P = (1n << 255n) - 19n;
  const solModPow = (base, exp) => {
    let r = 1n;
    let x = ((base % SOL_L1_P) + SOL_L1_P) % SOL_L1_P;
    let k = exp;
    while (k > 0n) {
      if (k & 1n) r = (r * x) % SOL_L1_P;
      x = (x * x) % SOL_L1_P;
      k >>= 1n;
    }
    return r;
  };
  const SOL_L1_D = (SOL_L1_P - ((121665n * solModPow(121666n, SOL_L1_P - 2n)) % SOL_L1_P)) % SOL_L1_P;
  const SOL_L1_SQRT_M1 = solModPow(2n, (SOL_L1_P - 1n) >> 2n);
  const SOL_L1_PKCS8_PREFIX = Uint8Array.from([
    0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06,
    0x03, 0x2b, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20,
  ]);

  function solanaL1IsOnCurve(bytes32) {
    if (!bytes32 || bytes32.length !== 32) return false;
    let y = 0n;
    for (let i = 0; i < 32; i++) y |= BigInt(bytes32[i]) << BigInt(8 * i);
    const sign = Number((y >> 255n) & 1n);
    y &= (1n << 255n) - 1n;
    if (y >= SOL_L1_P) return false;
    const y2 = (y * y) % SOL_L1_P;
    const u = (y2 + SOL_L1_P - 1n) % SOL_L1_P;
    const v = (((SOL_L1_D * y2) % SOL_L1_P) + 1n) % SOL_L1_P;
    const x2 = (u * solModPow(v, SOL_L1_P - 2n)) % SOL_L1_P;
    if (x2 === 0n) return sign === 0;
    let x = solModPow(x2, (SOL_L1_P + 3n) >> 3n);
    if ((x * x) % SOL_L1_P !== x2) x = (x * SOL_L1_SQRT_M1) % SOL_L1_P;
    return (x * x) % SOL_L1_P === x2;
  }

  async function solanaL1KeypairFromSeed(seed32) {
    const seed = new Uint8Array(seed32);
    if (seed.length !== 32) throw new Error("Solana L1 burner seed must be 32 bytes");
    const pkcs8 = new Uint8Array(48);
    pkcs8.set(SOL_L1_PKCS8_PREFIX, 0);
    pkcs8.set(seed, 16);
    const privateKey = await crypto.subtle.importKey("pkcs8", pkcs8, "Ed25519", true, ["sign"]);
    const jwk = await crypto.subtle.exportKey("jwk", privateKey);
    const publicKey = base64UrlToBytes(jwk.x);
    return { seed, publicKey, privateKey };
  }

  async function solanaL1Sign(seed32, message) {
    const { privateKey } = await solanaL1KeypairFromSeed(seed32);
    const msg = message instanceof Uint8Array ? message : new Uint8Array(message);
    return new Uint8Array(await crypto.subtle.sign("Ed25519", privateKey, msg));
  }

  async function solanaL1Verify(pk32, message, sig64) {
    if (!pk32 || !sig64 || pk32.length !== 32 || sig64.length !== 64) return false;
    try {
      const key = await crypto.subtle.importKey("raw", new Uint8Array(pk32), "Ed25519", false, ["verify"]);
      const msg = message instanceof Uint8Array ? message : new Uint8Array(message);
      return await crypto.subtle.verify("Ed25519", key, new Uint8Array(sig64), msg);
    } catch (_) {
      return false;
    }
  }

  function findProgramAddress(seeds, programIdBytes) {
    for (let bump = 255; bump >= 0; bump--) {
      const candidate = sha256(concatBytes([...seeds, new Uint8Array([bump]), programIdBytes, PDA_MARKER]));
      if (!solanaL1IsOnCurve(candidate)) {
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
      async signWithSeed(seed32) {
        sigs[0] = await solanaL1Sign(seed32, compiled.message);
        return serialize();
      },
    };
  }

  // OPEN_PQ_TAB (opcode 26), SOL layout:
  // [payer (signer, w), tab (w), config, model, worker_bond, worker_node_id, system].
  // Body: nonce || allowance_id || pay_root || max_ticks_le4 || unit_price_le8 || expiry_slot_le8 ||
  //       claim_grace_slots_le8 || payer_pq_root || worker_ed448_id || model_id_le8 || payment_decimals (197 B).
  function buildOpenPqTabSolIx({
    programIdBytes, payerBytes, workerBytes, nonce, allowanceId, payRoot, maxTicks, unitPrice,
    expirySlot, claimGraceSlots, payerPqRoot, workerEd448Id, modelId,
  }) {
    const configPda = findProgramAddress([asciiBytes("config")], programIdBytes).address;
    const modelPda = findProgramAddress([asciiBytes("model"), u64LE(modelId)], programIdBytes).address;
    const bondPda = findProgramAddress([asciiBytes("operator"), workerBytes], programIdBytes).address;
    const nodeIdPda = findProgramAddress([asciiBytes("nodeid"), workerBytes], programIdBytes).address;
    const tab = findProgramAddress([asciiBytes("pqtab"), payerBytes, need32(nonce, "nonce")], programIdBytes);
    const body = concatBytes([
      nonce,
      need32(allowanceId, "allowance_id"),
      need32(payRoot, "pay_root"),
      u32LE(maxTicks),
      u64LE(unitPrice),
      u64LE(expirySlot),
      u64LE(claimGraceSlots),
      need32(payerPqRoot, "payer_pq_root"),
      need32(workerEd448Id, "worker_ed448_id"),
      u64LE(modelId),
      new Uint8Array([9]),
    ]);
    if (body.length !== 197) throw new Error("OpenPqTabArgs must be 197 bytes");
    return {
      tabPda: tab.address,
      tabPdaBase58: tab.base58,
      body,
      instruction: {
        programId: programIdBytes,
        accounts: [
          { pubkey: payerBytes, isSigner: true, isWritable: true },
          { pubkey: tab.address, isSigner: false, isWritable: true },
          { pubkey: configPda, isSigner: false, isWritable: false },
          { pubkey: modelPda, isSigner: false, isWritable: false },
          { pubkey: bondPda, isSigner: false, isWritable: false },
          { pubkey: nodeIdPda, isSigner: false, isWritable: false },
          { pubkey: SYSTEM_PROGRAM_ID, isSigner: false, isWritable: false },
        ],
        data: concatBytes([new Uint8Array([26]), body]),
      },
    };
  }

  root.dreggCrypto = {
    ready,
    hexToBytes, bytesToHex, asciiBytes, utf8Encode, utf8Decode, concatBytes, bytesEq,
    u16LE, u32LE, u64LE, readU16LE, readU32LE, readU64LE, randomBytes,
    bytesToBase58, base58ToBytes, bytesToBase64, base64ToBytes,
    sha256, sha256v, turboShake256,
    ED448_SEED_LEN, ED448_PK_LEN, ED448_SIG_LEN, X448_LEN,
    ed448IsValidPk, ed448KeypairFromSeed, ed448Sign, ed448Verify,
    x448PublicKey, x448DiffieHellman, verifyErasureReceipt,
    solanaL1IsOnCurve, solanaL1KeypairFromSeed, solanaL1Sign, solanaL1Verify,
    keccak256, paywordStep, paywordIterate, tabChainId, tabTickFrame, parseTabTickFrame,
    tabTickVerifier, tabClaimCheckpointTicks,
    TAB_TICK_WIRE_BYTES, MAX_CLAIM_STEP_TICKS, PAYWORD_STEP_CU,
    findProgramAddress, buildUnsignedLegacyTx, buildOpenPqTabSolIx,
    zc: ZC,
  };
})(typeof self !== "undefined" ? self : globalThis);
