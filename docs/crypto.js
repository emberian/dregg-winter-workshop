// SPDX-License-Identifier: Apache-2.0 OR MIT
// WASM-backed cryptographic & Solana transaction engine for dreggference:
// All cryptographic math (SHA-256, SHA-512, RFC 9861 TurboSHAKE256, RFC 8032 strict Ed25519,
// and Zero-Custodian RLWE + NTT + dual p61 x M61 Freivalds pre-decrypt Settled verification)
// runs in compiled Rust `hfhss_wire.wasm` (wasm32-unknown-unknown) — zero pure-JS BigInt crypto.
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
  // Core Hash & Ed25519 Primitives (100% Compiled Rust WASM)
  // ---------------------------------------------------------------------------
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

  // ---------------------------------------------------------------------------
  // DRGCHN01 Channel Nonce, 127 B State Message (byte-exact with keygate TAG=4), & MMR
  // ---------------------------------------------------------------------------
  const STATE_DOMAIN = asciiBytes("DRGCHN/STATE/v1");
  const NONCE_DOMAIN = asciiBytes("DRGCHN/NONCE/v1");
  const MMR_NODE_DOMAIN = asciiBytes("DRGCHN/MMR/NODE/v1");
  const MMR_BAG_DOMAIN = asciiBytes("DRGCHN/MMR/BAG/v1");

  function channelNonce(openSlot, ownerBytes32) {
    const slotBytes = u64LE(openSlot);
    const digest = sha256v([NONCE_DOMAIN, slotBytes, ownerBytes32]);
    const out = new Uint8Array(32);
    out.set(slotBytes, 0);
    out.set(digest.subarray(0, 24), 8);
    return out;
  }

  function channelStateMessage(channelBytes32, seq, cumFee, settledMmrRoot32, receiptLeaf32) {
    return concatBytes([
      STATE_DOMAIN,
      channelBytes32,
      u64LE(seq),
      u64LE(cumFee),
      settledMmrRoot32,
      receiptLeaf32,
    ]);
  }

  function mmrBuildAndProve(leaves, targetIndex) {
    const count = leaves.length;
    if (count === 0 || targetIndex < 0 || targetIndex >= count) {
      throw new Error("Invalid MMR leaf index");
    }
    const levels = [leaves.slice()];
    while (levels[levels.length - 1].length > 1) {
      const prev = levels[levels.length - 1];
      const next = [];
      for (let i = 0; i + 1 < prev.length; i += 2) {
        next.push(sha256v([MMR_NODE_DOMAIN, prev[i], prev[i + 1]]));
      }
      levels.push(next);
    }
    const peaks = [];
    for (let h = levels.length - 1; h >= 0; h--) {
      if ((count >>> h) & 1) {
        peaks.push({ height: h, hash: levels[h][levels[h].length - 1] });
      }
    }
    let root = peaks[peaks.length - 1].hash;
    for (let i = peaks.length - 2; i >= 0; i--) {
      root = sha256v([MMR_BAG_DOMAIN, peaks[i].hash, root]);
    }
    // Locate which peak owns targetIndex
    let start = 0;
    let peakIdx = -1;
    let peakHeight = 0;
    for (let i = 0; i < peaks.length; i++) {
      const span = 1 << peaks[i].height;
      if (targetIndex < start + span) {
        peakIdx = i;
        peakHeight = peaks[i].height;
        break;
      }
      start += span;
    }
    const siblings = [];
    let pos = targetIndex;
    for (let h = 0; h < peakHeight; h++) {
      siblings.push(levels[h][pos ^ 1]);
      pos >>>= 1;
    }
    const rightPeaks = peaks.slice(peakIdx + 1).map((p) => p.hash);
    const leftPeaks = peaks.slice(0, peakIdx).map((p) => p.hash).reverse();
    return {
      root,
      leaf: leaves[targetIndex],
      count,
      index: targetIndex,
      peakHeight,
      siblings,
      rightPeaks,
      leftPeaks,
      pathHashes: siblings.length + rightPeaks.length + leftPeaks.length,
    };
  }

  function mmrVerifyProof(proof, leafOverride) {
    let cur = leafOverride || proof.leaf;
    let pos = proof.index;
    for (const sib of proof.siblings) {
      cur = (pos & 1) === 0
        ? sha256v([MMR_NODE_DOMAIN, cur, sib])
        : sha256v([MMR_NODE_DOMAIN, sib, cur]);
      pos >>>= 1;
    }
    if (proof.rightPeaks.length > 0) {
      let right = proof.rightPeaks[proof.rightPeaks.length - 1];
      for (let i = proof.rightPeaks.length - 2; i >= 0; i--) {
        right = sha256v([MMR_BAG_DOMAIN, proof.rightPeaks[i], right]);
      }
      cur = sha256v([MMR_BAG_DOMAIN, cur, right]);
    }
    for (const lp of proof.leftPeaks) {
      cur = sha256v([MMR_BAG_DOMAIN, lp, cur]);
    }
    return { computedRoot: cur, valid: bytesEq(cur, proof.root) };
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
  // Solana PDA Derivation & DRGCHN01 Legacy Transaction Builder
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

  function buildOpenChannelSolIx({ programIdBytes, ownerBytes, userBytes, workerBytes, modelId, openSlot, depositLamports }) {
    const nonce = channelNonce(openSlot, ownerBytes);
    const configPda = findProgramAddress([asciiBytes("config")], programIdBytes).address;
    const modelPda = findProgramAddress([asciiBytes("model"), u64LE(modelId)], programIdBytes).address;
    const bondPda = findProgramAddress([asciiBytes("operator"), workerBytes], programIdBytes).address;
    const channelPda = findProgramAddress(
      [asciiBytes("channel"), userBytes, workerBytes, nonce],
      programIdBytes
    ).address;
    const data = concatBytes([
      new Uint8Array([7]), // OPEN_CHANNEL
      nonce,
      userBytes,
      u64LE(depositLamports),
      new Uint8Array([9]),
    ]);
    return {
      nonce,
      channelPda,
      channelPdaBase58: bytesToBase58(channelPda),
      instruction: {
        programId: programIdBytes,
        accounts: [
          { pubkey: ownerBytes, isSigner: true, isWritable: true },
          { pubkey: channelPda, isSigner: false, isWritable: true },
          { pubkey: configPda, isSigner: false, isWritable: false },
          { pubkey: modelPda, isSigner: false, isWritable: false },
          { pubkey: bondPda, isSigner: false, isWritable: false },
          { pubkey: SYSTEM_PROGRAM_ID, isSigner: false, isWritable: false },
        ],
        data,
      },
    };
  }

  root.dreggCrypto = {
    ready,
    hexToBytes, bytesToHex, asciiBytes, utf8Encode, utf8Decode, concatBytes, bytesEq,
    u16LE, u32LE, u64LE, readU16LE, readU32LE, readU64LE, randomBytes,
    bytesToBase58, base58ToBytes, bytesToBase64, base64ToBytes,
    sha256, sha256v, turboShake256,
    edIsOnCurve, ed25519KeypairFromSeed, ed25519Sign, ed25519Verify,
    channelNonce, channelStateMessage, mmrBuildAndProve, mmrVerifyProof,
    findProgramAddress, buildUnsignedLegacyTx, buildOpenChannelSolIx,
    zc: ZC,
  };
})(typeof self !== "undefined" ? self : globalThis);
