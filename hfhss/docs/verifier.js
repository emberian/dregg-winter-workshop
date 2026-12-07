// SPDX-License-Identifier: Apache-2.0 OR MIT
// Dark-PoUW browser verifier — thin JS glue over real compiled Rust `hfhss_wire.wasm`
// (crates/hfhss-wire -> wasm32-unknown-unknown). Zero hand-ported JS BigInt crypto math.
(function (root) {
  "use strict";

  const PRIMES5 = [251, 241, 239, 233, 229];
  const Q5 = 771400770593n;
  const H5 = 385700385296n;
  const P61 = (1n << 61n) - (1n << 54n) + 1n;
  const M61 = (1n << 61n) - 1n;
  const SUB_R = 16;
  const PTQ1_TILE = 128;
  const PTQ1_BLOCK_BYTES = 28;
  const DS = { LEAF: 0x10, NODE: 0x11, NOISE: 0x12, TICKET: 0x13, FREIVALDS: 0x14, SEED: 0x17 };

  let W = null;
  function initWasm(instance) {
    W = instance.exports;
  }
  function requireWasm() {
    if (!W) throw new Error("hfhss_wire.wasm not initialized; await DarkPoUW.ready first");
    return W;
  }

  let ready;
  if (typeof module !== "undefined" && module.exports && typeof require === "function") {
    const fs = require("node:fs");
    const path = require("node:path");
    const bytes = fs.readFileSync(path.join(__dirname, "hfhss_wire.wasm"));
    initWasm(new WebAssembly.Instance(new WebAssembly.Module(bytes)));
    ready = Promise.resolve();
  } else {
    ready = fetch("hfhss_wire.wasm", { cache: "no-store" })
      .then((res) => {
        if (!res.ok) throw new Error("HTTP " + res.status);
        return res.arrayBuffer();
      })
      .then((buf) => WebAssembly.instantiate(buf))
      .then(({ instance }) => {
        initWasm(instance);
      });
  }

  // ---------------------------------------------------------------- WASM memory helpers
  function withAlloc(bytes, fn) {
    const w = requireWasm();
    const ptr = w.wasm_alloc(bytes);
    try {
      return fn(ptr, w);
    } finally {
      w.wasm_dealloc(ptr, bytes);
    }
  }
  function copyU8(u8) {
    const w = requireWasm();
    const ptr = w.wasm_alloc(u8.length);
    new Uint8Array(w.memory.buffer, ptr, u8.length).set(u8);
    return ptr;
  }
  function copyI8(i8) {
    const w = requireWasm();
    const ptr = w.wasm_alloc(i8.length);
    new Int8Array(w.memory.buffer, ptr, i8.length).set(i8);
    return ptr;
  }
  function copyI32(i32) {
    const w = requireWasm();
    const ptr = w.wasm_alloc(i32.length * 4);
    new Int32Array(w.memory.buffer, ptr, i32.length).set(i32);
    return ptr;
  }
  function copyI64(arr) {
    const w = requireWasm();
    const ptr = w.wasm_alloc(arr.length * 8);
    const view = new BigInt64Array(w.memory.buffer, ptr, arr.length);
    for (let i = 0; i < arr.length; i++) view[i] = typeof arr[i] === "bigint" ? arr[i] : BigInt(arr[i]);
    return ptr;
  }
  function readResultBytes() {
    const w = requireWasm();
    const ptr = w.wasm_result_ptr();
    const len = w.wasm_result_len();
    return new Uint8Array(w.memory.buffer, ptr, len).slice();
  }

  // ---------------------------------------------------------------- encoding helpers
  function hex(b) {
    let s = "";
    for (const x of b) s += x.toString(16).padStart(2, "0");
    return s;
  }
  function unhex(s) {
    if (s.length % 2) throw new Error("odd hex");
    const out = new Uint8Array(s.length / 2);
    for (let i = 0; i < out.length; i++) out[i] = parseInt(s.substr(2 * i, 2), 16);
    return out;
  }
  function unb64(s) {
    if (typeof atob === "function") {
      const bin = atob(s);
      const out = new Uint8Array(bin.length);
      for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
      return out;
    }
    return new Uint8Array(Buffer.from(s, "base64"));
  }
  function unpackI40Le(raw) {
    const n = raw.length / 5;
    const out = new Float64Array(n);
    for (let i = 0, o = 0; i < n; i++, o += 5) {
      const lo = (raw[o] | (raw[o + 1] << 8) | (raw[o + 2] << 16) | (raw[o + 3] << 24)) >>> 0;
      const hi = raw[o + 4] >= 128 ? raw[o + 4] - 256 : raw[o + 4];
      out[i] = hi * 4294967296 + lo;
    }
    return out;
  }
  function splitPath(flat) {
    if (flat.length % 32) throw new Error("bad Merkle path length");
    const out = [];
    for (let o = 0; o < flat.length; o += 32) out.push(flat.slice(o, o + 32));
    return out;
  }
  function flattenPath(path) {
    const out = new Uint8Array(path.length * 32);
    for (let i = 0; i < path.length; i++) out.set(path[i], 32 * i);
    return out;
  }
  function bytesEq(a, b) {
    if (a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
    return true;
  }
  const enc = (s) => new TextEncoder().encode(s);
  function now() {
    return typeof performance !== "undefined" ? performance.now() : Date.now();
  }

  // ---------------------------------------------------------------- WASM crypto wrappers
  function turboShake256(domain, msg, outLen = 32) {
    const w = requireWasm();
    const pMsg = copyU8(msg);
    const pOut = w.wasm_alloc(outLen);
    try {
      w.wasm_turboshake256(domain, pMsg, msg.length, pOut, outLen);
      return new Uint8Array(w.memory.buffer, pOut, outLen).slice();
    } finally {
      w.wasm_dealloc(pMsg, msg.length);
      w.wasm_dealloc(pOut, outLen);
    }
  }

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

  function ed448IsValidPk(pk57) {
    if (!pk57 || pk57.length !== ED448_PK_LEN) return false;
    const w = requireWasm();
    const pPk = copyU8(pk57);
    try {
      return w.wasm_ed448_is_valid_pk(pPk) !== 0;
    } finally {
      w.wasm_dealloc(pPk, ED448_PK_LEN);
    }
  }

  function ed448PubkeyFromSeed(seed57) {
    if (!seed57 || seed57.length !== ED448_SEED_LEN) throw new Error("Ed448 seed must be 57 bytes");
    const w = requireWasm();
    const pSeed = copyU8(seed57);
    const pPk = w.wasm_alloc(ED448_PK_LEN);
    try {
      w.wasm_ed448_pubkey_from_seed(pSeed, pPk);
      return new Uint8Array(w.memory.buffer, pPk, ED448_PK_LEN).slice();
    } finally {
      w.wasm_dealloc(pSeed, ED448_SEED_LEN);
      w.wasm_dealloc(pPk, ED448_PK_LEN);
    }
  }

  function ed448Sign(seed57, msg) {
    if (!seed57 || seed57.length !== ED448_SEED_LEN) throw new Error("Ed448 seed must be 57 bytes");
    const w = requireWasm();
    const m = msg instanceof Uint8Array ? msg : new Uint8Array(msg);
    const mAlloc = Math.max(1, m.length);
    const pSeed = copyU8(seed57);
    const pMsg = w.wasm_alloc(mAlloc);
    if (m.length > 0) new Uint8Array(w.memory.buffer, pMsg, m.length).set(m);
    const pSig = w.wasm_alloc(ED448_SIG_LEN);
    try {
      w.wasm_ed448_sign(pSeed, pMsg, m.length, pSig);
      return new Uint8Array(w.memory.buffer, pSig, ED448_SIG_LEN).slice();
    } finally {
      w.wasm_dealloc(pSeed, ED448_SEED_LEN);
      w.wasm_dealloc(pMsg, mAlloc);
      w.wasm_dealloc(pSig, ED448_SIG_LEN);
    }
  }

  function ed448VerifyStrict(pk57, msg, sig114) {
    if (!pk57 || !sig114 || pk57.length !== ED448_PK_LEN || sig114.length !== ED448_SIG_LEN) return false;
    const w = requireWasm();
    const m = msg instanceof Uint8Array ? msg : new Uint8Array(msg);
    const mAlloc = Math.max(1, m.length);
    const pPk = copyU8(pk57);
    const pMsg = w.wasm_alloc(mAlloc);
    if (m.length > 0) new Uint8Array(w.memory.buffer, pMsg, m.length).set(m);
    const pSig = copyU8(sig114);
    try {
      return w.wasm_ed448_verify_strict(pPk, pMsg, m.length, pSig) !== 0;
    } finally {
      w.wasm_dealloc(pPk, ED448_PK_LEN);
      w.wasm_dealloc(pMsg, mAlloc);
      w.wasm_dealloc(pSig, ED448_SIG_LEN);
    }
  }

  function x448PublicKey(sk56) {
    if (!sk56 || sk56.length !== X448_LEN) throw new Error("X448 secret key must be 56 bytes");
    const w = requireWasm();
    const pSk = copyU8(sk56);
    const pPk = w.wasm_alloc(X448_LEN);
    try {
      w.wasm_x448_public_key(pSk, pPk);
      return new Uint8Array(w.memory.buffer, pPk, X448_LEN).slice();
    } finally {
      w.wasm_dealloc(pSk, X448_LEN);
      w.wasm_dealloc(pPk, X448_LEN);
    }
  }

  function x448Mul(sk56, u56) {
    if (!sk56 || !u56 || sk56.length !== X448_LEN || u56.length !== X448_LEN) {
      throw new Error("X448 inputs must be 56 bytes");
    }
    const w = requireWasm();
    const pSk = copyU8(sk56);
    const pU = copyU8(u56);
    const pOut = w.wasm_alloc(X448_LEN);
    try {
      const ok = w.wasm_x448_mul(pSk, pU, pOut);
      return ok !== 0 ? new Uint8Array(w.memory.buffer, pOut, X448_LEN).slice() : null;
    } finally {
      w.wasm_dealloc(pSk, X448_LEN);
      w.wasm_dealloc(pU, X448_LEN);
      w.wasm_dealloc(pOut, X448_LEN);
    }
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
    const w = requireWasm();
    const rec = receipt instanceof Uint8Array ? receipt : new Uint8Array(receipt);
    const prog = programId instanceof Uint8Array ? programId : new Uint8Array(programId);
    if (prog.length !== 32) throw new Error("programId must be 32 bytes");
    let custFlat = custodianPks;
    if (!(custFlat instanceof Uint8Array)) {
      custFlat = new Uint8Array(nCustodians * ED448_PK_LEN);
      for (let i = 0; i < nCustodians; i++) custFlat.set(custodianPks[i], i * ED448_PK_LEN);
    }
    let prevFlat = prevCommits;
    if (!(prevFlat instanceof Uint8Array)) {
      prevFlat = new Uint8Array(nCustodians * 32);
      for (let i = 0; i < nCustodians; i++) prevFlat.set(prevCommits[i], i * 32);
    }
    const recAlloc = Math.max(1, rec.length);
    const pRec = w.wasm_alloc(recAlloc);
    if (rec.length > 0) new Uint8Array(w.memory.buffer, pRec, rec.length).set(rec);
    const pProg = copyU8(prog);
    const pCust = copyU8(custFlat);
    const pPrev = copyU8(prevFlat);
    try {
      const rc = w.wasm_verify_erasure_receipt(
        pRec,
        rec.length,
        pProg,
        BigInt(jobId),
        nCustodians,
        pCust,
        pPrev,
        settlementBind ? 1 : 0
      );
      return { ok: rc === 0, code: rc, error: ERASURE_REJECT_NAMES[rc] || "MalformedEncoding" };
    } finally {
      w.wasm_dealloc(pRec, recAlloc);
      w.wasm_dealloc(pProg, 32);
      w.wasm_dealloc(pCust, custFlat.length);
      w.wasm_dealloc(pPrev, prevFlat.length);
    }
  }

  function merkleRoot(leaf, idx, path) {
    const w = requireWasm();
    const flat = flattenPath(path);
    const pLeaf = copyU8(leaf);
    const pPath = copyU8(flat);
    const pOut = w.wasm_alloc(32);
    try {
      const idxLeft = Number(w.wasm_merkle_root(pLeaf, BigInt(idx), pPath, flat.length, pOut));
      return { root: new Uint8Array(w.memory.buffer, pOut, 32).slice(), idxLeft };
    } finally {
      w.wasm_dealloc(pLeaf, 32);
      w.wasm_dealloc(pPath, flat.length);
      w.wasm_dealloc(pOut, 32);
    }
  }

  function stripLeafHash(which, t, b0, b1, sub, data) {
    const w = requireWasm();
    const pData = copyU8(data);
    const pOut = w.wasm_alloc(32);
    try {
      w.wasm_strip_leaf_hash(which, t, b0, b1, sub, pData, data.length, pOut);
      return new Uint8Array(w.memory.buffer, pOut, 32).slice();
    } finally {
      w.wasm_dealloc(pData, data.length);
      w.wasm_dealloc(pOut, 32);
    }
  }

  function ptq1Trit(blk, off, e) {
    const slice = off === 0 ? blk.subarray(0, PTQ1_BLOCK_BYTES) : blk.subarray(off, off + PTQ1_BLOCK_BYTES);
    return withAlloc(PTQ1_BLOCK_BYTES, (p, w) => {
      new Uint8Array(w.memory.buffer, p, PTQ1_BLOCK_BYTES).set(slice);
      return w.wasm_ptq1_trit(p, e);
    });
  }

  function ptq1EncodeBlock(trits, dF16) {
    const w = requireWasm();
    const t8 = trits instanceof Int8Array ? trits : Int8Array.from(trits);
    const pT = copyI8(t8);
    const pOut = w.wasm_alloc(PTQ1_BLOCK_BYTES);
    try {
      w.wasm_ptq1_encode_block(pT, dF16, pOut);
      return new Uint8Array(w.memory.buffer, pOut, PTQ1_BLOCK_BYTES).slice();
    } finally {
      w.wasm_dealloc(pT, t8.length);
      w.wasm_dealloc(pOut, PTQ1_BLOCK_BYTES);
    }
  }

  function ptq1BlockLeafHash(bl, bj, blocks, q) {
    if (blocks.length !== PTQ1_TILE * PTQ1_BLOCK_BYTES || q.length !== PTQ1_TILE) throw new Error("bad PTQ1_0 block size");
    const w = requireWasm();
    const q8 = q instanceof Int8Array ? q : Int8Array.from(q);
    const pB = copyU8(blocks);
    const pQ = copyI8(q8);
    const pOut = w.wasm_alloc(32);
    try {
      w.wasm_ptq1_block_leaf_hash(bl, bj, pB, pQ, pOut);
      return new Uint8Array(w.memory.buffer, pOut, 32).slice();
    } finally {
      w.wasm_dealloc(pB, blocks.length);
      w.wasm_dealloc(pQ, q8.length);
      w.wasm_dealloc(pOut, 32);
    }
  }

  function decodePtq1BlockModP(blocks, q, p) {
    const w = requireWasm();
    const q8 = q instanceof Int8Array ? q : Int8Array.from(q);
    const pB = copyU8(blocks);
    const pQ = copyI8(q8);
    const pOut = w.wasm_alloc(PTQ1_TILE * PTQ1_TILE);
    try {
      w.wasm_decode_ptq1_block_mod_p(pB, pQ, p, pOut);
      return new Uint8Array(w.memory.buffer, pOut, PTQ1_TILE * PTQ1_TILE).slice();
    } finally {
      w.wasm_dealloc(pB, blocks.length);
      w.wasm_dealloc(pQ, q8.length);
      w.wasm_dealloc(pOut, PTQ1_TILE * PTQ1_TILE);
    }
  }

  function decodePtq1SliceInt8(blocks, q, k, n) {
    const w = requireWasm();
    const q8 = q instanceof Int8Array ? q : Int8Array.from(q);
    const pB = copyU8(blocks);
    const pQ = copyI8(q8);
    const pOut = w.wasm_alloc(k * n);
    try {
      const ok = w.wasm_decode_ptq1_slice_int8(pB, blocks.length, pQ, q8.length, k, n, pOut);
      if (!ok) throw new Error("invalid PTQ1_0 slice");
      return new Int8Array(w.memory.buffer, pOut, k * n).slice();
    } finally {
      w.wasm_dealloc(pB, blocks.length);
      w.wasm_dealloc(pQ, q8.length);
      w.wasm_dealloc(pOut, k * n);
    }
  }

  function rankModP(m, r, p) {
    const w = requireWasm();
    const pM = copyU8(m);
    try {
      return w.wasm_rank_mod_p(pM, r, p);
    } finally {
      w.wasm_dealloc(pM, m.length);
    }
  }

  function blockAdmissible(block, r, p) {
    const w = requireWasm();
    const pB = copyU8(block);
    const pOut = w.wasm_alloc(7 * 4);
    try {
      w.wasm_block_admissible_detailed(pB, block.length, r, p, pOut);
      const [status, full, minOff, wa, wb, kron, half] = new Uint32Array(w.memory.buffer, pOut, 7);
      const sub = r >> 2;
      const offMin = (3 * sub) >> 2;
      if (status === 0) return { ok: true, full, minOff, kron };
      if (status === 1) return { ok: false, reason: "bad block dims" };
      if (status === 2) return { ok: false, reason: `full rank ${full}/${r} < ${r - 1}`, full };
      if (status === 3) return { ok: false, code: "off-diagonal", reason: `off-diag 32×32 (${wa},${wb}) rank ${minOff}/${sub} < ${offMin} (full=${full}/${r})`, full, minOff };
      return { ok: false, code: "kronecker", reason: `Kronecker 16×16 rank ${kron}/16 (half ${half}) below 12 (full=${full}/${r}, min_off32=${minOff}/${sub})`, full, minOff, kron };
    } finally {
      w.wasm_dealloc(pB, block.length);
      w.wasm_dealloc(pOut, 7 * 4);
    }
  }

  function verifyPtq1Opening(pf, d, p, reg, opening) {
    if (d.r !== PTQ1_TILE || d.k !== reg.k || d.n !== reg.n) return { ok: false, detail: "registered dims mismatch" };
    if (!opening || opening.blocks.length !== PTQ1_TILE * PTQ1_BLOCK_BYTES || opening.q.length !== PTQ1_TILE) {
      return { ok: false, detail: "bad PTQ1_0 opening size" };
    }
    const depth = Math.ceil(Math.log2((reg.k / PTQ1_TILE) * (reg.n / PTQ1_TILE)));
    if (opening.path.length !== depth) return { ok: false, detail: "PTQ1 path depth differs from registry shape" };
    const leafIdx = pf.l * (reg.n / PTQ1_TILE) + pf.j;
    const leaf = ptq1BlockLeafHash(pf.l, pf.j, opening.blocks, opening.q);
    const { root: got, idxLeft } = merkleRoot(leaf, leafIdx, opening.path);
    if (idxLeft !== 0 || !bytesEq(got, reg.root)) {
      return { ok: false, reason: "registered-root", detail: `PTQ1_0 block (${pf.l},${pf.j}) Merkle root 0x${hex(got).slice(0, 16)}… ≠ registered root 0x${hex(reg.root).slice(0, 16)}…` };
    }
    const block = decodePtq1BlockModP(opening.blocks, opening.q, p);
    let mismatches = 0;
    for (let row = 0; row < PTQ1_TILE; row++) {
      const off = row * PTQ1_TILE + pf.sv * SUB_R;
      for (let v = 0; v < SUB_R; v++) {
        if (block[off + v] !== pf.b_strip[row * SUB_R + v]) mismatches++;
      }
    }
    if (mismatches > 0) {
      return { ok: false, reason: "strip-mismatch", detail: `decoded PTQ1_0 strip sv=${pf.sv} differs from pf.b_strip in ${mismatches}/2048 bytes (stacked-H / unbound weight!)` };
    }
    const bytes = opening.blocks.length + opening.q.length + 32 * opening.path.length;
    return { ok: true, block, detail: `block (${pf.l},${pf.j}) leaf #${leafIdx}, depth ${opening.path.length}, ${bytes} B opening → registered root 0x${hex(reg.root).slice(0, 16)}…; 2048/2048 strip bytes match` };
  }

  function verifyRegisteredPtq1(pf, d, p, reg, opening) {
    const op = verifyPtq1Opening(pf, d, p, reg, opening);
    if (!op.ok) return op;
    const adm = blockAdmissible(op.block, PTQ1_TILE, p);
    if (!adm.ok) return { ok: false, detail: `block inadmissible: ${adm.reason}` };
    return { ok: true, detail: `PTQ1_0 block (${pf.l},${pf.j}) verified: full=${adm.full}/128, min_off32=${adm.minOff}/32, kron16=${adm.kron}/16`, adm };
  }

  function decodeProof(cbor) {
    const w = requireWasm();
    const pC = copyU8(cbor);
    try {
      const ok = w.wasm_decode_proof_cbor(pC, cbor.length);
      if (!ok) throw new Error("CBOR: invalid deterministic v2 WinningTileProof");
      const raw = readResultBytes();
      const dv = new DataView(raw.buffer, raw.byteOffset, raw.byteLength);
      const t = dv.getUint16(0, true), i = dv.getUint16(2, true), l = dv.getUint16(4, true), j = dv.getUint16(6, true);
      const su = raw[8], sv = raw[9];
      const m_sub = raw.slice(10, 266);
      const aLen = dv.getUint32(266, true), bLen = dv.getUint32(270, true);
      const paLen = dv.getUint32(274, true), pbLen = dv.getUint32(278, true);
      let off = 282;
      const a_strip = raw.slice(off, off + aLen); off += aLen;
      const b_strip = raw.slice(off, off + bLen); off += bLen;
      const a_path = splitPath(raw.slice(off, off + paLen)); off += paLen;
      const b_path = splitPath(raw.slice(off, off + pbLen));
      const proof = { t, i, l, j, su, sv, m_sub, a_strip, b_strip, a_path, b_path };
      const sizes = { m_sub: 256, a_strip: aLen, b_strip: bLen, a_path: paLen, b_path: pbLen };
      sizes.cbor_framing = cbor.length - (256 + aLen + bLen + paLen + pbLen);
      sizes.total = cbor.length;
      return { proof, sizes };
    } finally {
      w.wasm_dealloc(pC, cbor.length);
    }
  }

  function encodeProof(pf) {
    const w = requireWasm();
    const pa = flattenPath(pf.a_path), pb = flattenPath(pf.b_path);
    const pM = copyU8(pf.m_sub), pA = copyU8(pf.a_strip), pB = copyU8(pf.b_strip);
    const pPa = copyU8(pa), pPb = copyU8(pb);
    try {
      w.wasm_encode_proof_cbor(pf.t, pf.i, pf.l, pf.j, pf.su, pf.sv, pM, pA, pf.a_strip.length, pB, pf.b_strip.length, pPa, pa.length, pPb, pb.length);
      return readResultBytes();
    } finally {
      w.wasm_dealloc(pM, 256); w.wasm_dealloc(pA, pf.a_strip.length); w.wasm_dealloc(pB, pf.b_strip.length);
      w.wasm_dealloc(pPa, pa.length); w.wasm_dealloc(pPb, pb.length);
    }
  }

  function ticketFor(h, pf, sub) {
    const w = requireWasm();
    const pS = copyU8(h.sigma), pR = copyU8(h.root), pSub = copyU8(sub);
    try {
      return BigInt.asUintN(64, w.wasm_single_ticket(pS, BigInt(h.eta), pR, pf.t, pf.i, pf.l, pf.j, pf.su, pf.sv, pSub, 0));
    } finally {
      w.wasm_dealloc(pS, 32); w.wasm_dealloc(pR, 32); w.wasm_dealloc(pSub, 256);
    }
  }

  function noisedSubtile(h, pf, r, p, a_strip, b_strip, stats) {
    const w = requireWasm();
    const pS = copyU8(h.sigma), pR = copyU8(h.root), pA = copyU8(a_strip), pB = copyU8(b_strip);
    const pOut = w.wasm_alloc(256), pAtt = w.wasm_alloc(8);
    try {
      w.wasm_noised_subtile(pS, BigInt(h.eta), pR, pf.t, pf.i, pf.l, pf.j, pf.su, pf.sv, r, p, pA, pB, pOut, pAtt);
      if (stats && stats.attempts) {
        const att = new Uint32Array(w.memory.buffer, pAtt, 2);
        stats.attempts.push(att[0], att[1]);
      }
      return new Uint8Array(w.memory.buffer, pOut, 256).slice();
    } finally {
      w.wasm_dealloc(pS, 32); w.wasm_dealloc(pR, 32); w.wasm_dealloc(pA, a_strip.length);
      w.wasm_dealloc(pB, b_strip.length); w.wasm_dealloc(pOut, 256); w.wasm_dealloc(pAtt, 8);
    }
  }

  function operandWidth(absMax) {
    const bits = absMax === 0n ? 0 : absMax.toString(2).length;
    return Math.min(8, Math.ceil((bits + 1) / 8));
  }

  function operandDigest(tag, vals, rows, cols, width) {
    const w = requireWasm();
    const pOut = w.wasm_alloc(32);
    if (width === 1) {
      const i8 = vals instanceof Int8Array ? vals : Int8Array.from(vals);
      const pV = copyI8(i8);
      try {
        w.wasm_operand_digest_i8(tag, pV, rows, cols, pOut);
        return new Uint8Array(w.memory.buffer, pOut, 32).slice();
      } finally {
        w.wasm_dealloc(pV, i8.length); w.wasm_dealloc(pOut, 32);
      }
    }
    const pV = copyI64(vals);
    try {
      w.wasm_operand_digest_i64(tag, pV, rows, cols, width, pOut);
      return new Uint8Array(w.memory.buffer, pOut, 32).slice();
    } finally {
      w.wasm_dealloc(pV, vals.length * 8); w.wasm_dealloc(pOut, 32);
    }
  }

  function settleQ5Lift(bc, wArr, y5, z, t, k, n, root) {
    const t0 = now();
    if (![t, k, n].every((v) => Number.isSafeInteger(v) && v > 0)) return { ok: false, reason: "invalid dimensions" };
    if (bc.length !== t * k || y5.length !== t * n || z.length !== t * n || wArr.length !== k * n) {
      return { ok: false, reason: "shape mismatch" };
    }
    for (let q = 0; q < wArr.length; q++) {
      if (!Number.isInteger(wArr[q]) || Math.abs(wArr[q]) > 127) return { ok: false, reason: "weight outside signed PTQ1 range" };
    }
    const H5n = Number(H5);
    for (let q = 0; q < bc.length; q++) {
      const v = bc[q];
      if (!Number.isSafeInteger(v) || Math.abs(v) > H5n) return { ok: false, reason: "|B_c| exceeds (Q5-1)/2" };
    }
    for (let q = 0; q < y5.length; q++) {
      const v = y5[q];
      if (!Number.isSafeInteger(v) || Math.abs(v) > H5n) return { ok: false, reason: "|Y5| exceeds (Q5-1)/2" };
    }
    for (let q = 0; q < z.length; q++) {
      const v = z[q];
      if (!Number.isSafeInteger(v) || v > 2147483647 || v < -2147483648) return { ok: false, reason: "|Z| exceeds i32" };
    }
    const rangeMs = now() - t0;

    const t1 = now();
    const wasm = requireWasm();
    const w8 = wArr instanceof Int8Array ? wArr : Int8Array.from(wArr);
    const z32 = z instanceof Int32Array ? z : Int32Array.from(z);
    const pBc = copyI64(bc), pW = copyI8(w8), pY5 = copyI64(y5), pZ = copyI32(z32), pCtx = copyU8(root);
    const pMeta = wasm.wasm_alloc(6 * 8);
    try {
      wasm.wasm_settle_q5_lift(pBc, bc.length, pW, w8.length, pY5, y5.length, pZ, z32.length, t, k, n, pCtx, pMeta, 0);
      const meta = new BigUint64Array(wasm.memory.buffer, pMeta, 6);
      const okFlag = meta[0] === 1n;
      const errCode = Number(meta[1]);
      const colL1 = meta[2];
      const zMax = meta[3];
      const badPLen = Number(meta[4]);
      const badMLen = Number(meta[5]);
      const legMs = now() - t1;
      if (errCode !== 0) {
        const reasons = {
          1: "invalid dimensions", 2: "shape mismatch", 3: "weight outside signed PTQ1 range",
          4: "|B_c| exceeds (Q5-1)/2", 5: "|Y5| exceeds (Q5-1)/2",
          6: "|Z| exceeds z_max = " + zMax, 7: "bound exceeds p61*M61/2",
        };
        return { ok: false, reason: reasons[errCode] || "settlement error" };
      }
      const rawBad = readResultBytes();
      const dv = new DataView(rawBad.buffer, rawBad.byteOffset, rawBad.byteLength);
      const badRows = { p61: [], m61: [] };
      for (let i = 0; i < badPLen; i++) badRows.p61.push(dv.getUint32(4 * i, true));
      for (let i = 0; i < badMLen; i++) badRows.m61.push(dv.getUint32(4 * (badPLen + i), true));
      return {
        ok: okFlag,
        reason: okFlag ? null : "Freivalds",
        badRows,
        zMax,
        colL1,
        timings: { range: rangeMs, probes: legMs, w_times_v: 0, rows: 0 },
      };
    } finally {
      wasm.wasm_dealloc(pBc, bc.length * 8);
      wasm.wasm_dealloc(pW, w8.length);
      wasm.wasm_dealloc(pY5, y5.length * 8);
      wasm.wasm_dealloc(pZ, z32.length * 4);
      wasm.wasm_dealloc(pCtx, 32);
      wasm.wasm_dealloc(pMeta, 6 * 8);
    }
  }

  // ---------------------------------------------------------------- full public check & vector loader
  function loadOpening(raw) {
    if (!raw) return null;
    const qRaw = unb64(raw.q_b64);
    return {
      blocks: unb64(raw.blocks_b64),
      q: new Int8Array(qRaw.buffer, qRaw.byteOffset, qRaw.length).slice(),
      path: splitPath(unb64(raw.path_b64)),
      bytes: raw.bytes,
    };
  }

  function loadVector(js) {
    const s = js.settlement;
    let bc, w, wColOffset = 0, nSettle = js.dims.n;
    if (s.b_c_i40_b64) {
      bc = unpackI40Le(unb64(s.b_c_i40_b64));
      const wBlks = unb64(s.w_ptq1_blocks_b64);
      const wQRaw = unb64(s.w_ptq1_q_b64);
      const wQ = new Int8Array(wQRaw.buffer, wQRaw.byteOffset, wQRaw.length);
      wColOffset = s.col_offset || 0;
      nSettle = s.n_cols;
      w = decodePtq1SliceInt8(wBlks, wQ, js.dims.k, nSettle);
    } else {
      bc = s.b_c.slice();
      const wBytes = unb64(s.w_int8_b64);
      w = new Int8Array(wBytes.buffer, wBytes.byteOffset, wBytes.length).slice();
    }
    const reg = js.registered_ptq1 ? { k: js.registered_ptq1.k, n: js.registered_ptq1.n, root: unhex(js.registered_ptq1.root) } : null;
    return {
      raw: js,
      header: { sigma: unhex(js.header.sigma), eta: BigInt(js.header.eta), root: unhex(js.header.root) },
      target: BigInt(js.target),
      dims: { ...js.dims },
      t_tok: js.t_tok,
      primes: js.primes.slice(),
      cbor: unhex(js.proof_cbor_hex),
      registered_ptq1: reg,
      ptq1_opening: loadOpening(js.ptq1_opening),
      bc, w, w_col_offset: wColOffset, n_settle: nSettle,
      y5: s.y5.slice(), z: s.z.slice(),
    };
  }

  function perms() {
    return W ? Number(W.wasm_keccak_perms()) : 0;
  }

  function verifyAll(pub) {
    requireWasm();
    const steps = [];
    const T0 = now();
    const perm0 = perms();
    const step = (id, name, fn) => {
      const t0 = now();
      let res;
      try { res = fn(); } catch (e) { res = { ok: false, detail: String(e.message || e) }; }
      steps.push({ id, reason: res.reason, name, ok: res.ok, detail: res.detail, ms: now() - t0 });
      return res.ok;
    };
    const { header: h, target, dims: d, primes } = pub;
    const r = d?.r;
    let pf = pub.proof, sizes = pub.sizes;
    let headerMs = null;
    const finish = (ok, verdict) => ({
      ok, verdict, steps, totalMs: now() - T0,
      headerMs: headerMs !== null ? headerMs : (now() - T0),
      perms: perms() - perm0, sizes, proof: pf,
    });

    if (!pf) {
      if (!step("encoding", "Decode deterministic CBOR (RFC 8949 §4.2)", () => {
        const dec = decodeProof(pub.cbor);
        pf = dec.proof; sizes = dec.sizes;
        return { ok: true, detail: `${pub.cbor.length} B, 7 keys sorted, minimal heads, schema v2 (Rust WASM)` };
      })) return finish(false, "REJECTED: malformed proof encoding");
    }

    const subs = r / SUB_R;
    const rowTiles = Math.ceil(d?.m / r);
    const rowsInTile = (bi) => Math.min(d.m - bi * r, r);
    const stripsInTile = (bi) => rowsInTile(bi) / SUB_R;
    if (!step("coordinates", "Coordinates, TM=16 short-tile bounds & residue ranges", () => {
      if (![d?.m, d?.k, d?.n, r, pub.t_tok].every((v) => Number.isSafeInteger(v) && v > 0) ||
          r !== PTQ1_TILE || d.m % SUB_R || d.k % r || d.n % r || pub.t_tok > d.m)
        return { ok: false, detail: "invalid job dimensions" };
      if (!Array.isArray(primes) || primes.length !== PRIMES5.length || primes.some((p, i) => p !== PRIMES5[i]))
        return { ok: false, detail: `planes must be the registered primes ${PRIMES5.join(", ")}` };
      if (![pf.t, pf.i, pf.l, pf.j, pf.su, pf.sv].every((i) => Number.isSafeInteger(i) && i >= 0))
        return { ok: false, detail: "invalid proof coordinates" };
      if (pf.t >= primes.length || pf.i >= rowTiles || pf.l >= d.k / r || pf.j >= d.n / r || pf.su >= stripsInTile(pf.i) || pf.sv >= subs)
        return { ok: false, detail: "coordinates out of range" };
      if (pf.m_sub.length !== SUB_R * SUB_R || pf.a_strip.length !== SUB_R * r || pf.b_strip.length !== r * SUB_R)
        return { ok: false, detail: "strip length" };
      const p = primes[pf.t];
      for (const arr of [pf.m_sub, pf.a_strip, pf.b_strip]) for (const x of arr) if (x >= p) return { ok: false, detail: `byte ${x} >= p = ${p}` };
      return { ok: true, detail: `plane t=${pf.t} (p=${p}), dims ${d.m}×${d.k}×${d.n}, tile (${pf.i},${pf.l},${pf.j}), sub (${pf.su},${pf.sv})` };
    })) return finish(false, "REJECTED: proof out of range");
    const p = primes[pf.t];

    if (!step("ticket", "TurboSHAKE256 ticket < difficulty target", () => {
      const ticket = ticketFor(h, pf, pf.m_sub);
      const detail = `ticket 0x${ticket.toString(16).padStart(16, "0")} ${ticket < target ? "<" : "≥"} target 0x${target.toString(16).padStart(16, "0")}`;
      return { ok: ticket < target, detail };
    })) return finish(false, "REJECTED: ticket ≥ difficulty target");

    const spa = (d.m / SUB_R) * (d.k / r), spb = (d.k / r) * (d.n / SUB_R);
    const idxA = pf.t * spa + pf.i * subs * (d.k / r) + pf.l * stripsInTile(pf.i) + pf.su;
    const idxB = primes.length * spa + pf.t * spb + (pf.l * (d.n / r) + pf.j) * subs + pf.sv;
    for (const [label, leafFn, idx, path] of [
      ["A' (ciphertext)", () => stripLeafHash(0x41, pf.t, pf.i, pf.l, pf.su, pf.a_strip), idxA, pf.a_path],
      ["W (weights)", () => stripLeafHash(0x42, pf.t, pf.l, pf.j, pf.sv, pf.b_strip), idxB, pf.b_path],
    ]) {
      if (!step(label.startsWith("A") ? "ciphertext-path" : "weight-path", `Merkle path, ${label} strip → header.root`, () => {
        if (path.length !== Math.ceil(Math.log2(primes.length * (spa + spb)))) return { ok: false, detail: "strip path depth differs from job shape" };
        const { root: got, idxLeft } = merkleRoot(leafFn(), idx, path);
        const ok = idxLeft === 0 && bytesEq(got, h.root);
        return { ok, detail: ok ? `leaf #${idx}, depth ${path.length}, root 0x${hex(h.root).slice(0, 16)}…` : `leaf #${idx}, depth-${path.length} path recomputes 0x${hex(got).slice(0, 16)}… ≠ header.root` };
      })) return finish(false, `REJECTED: Merkle root mismatch on the ${label} strip`);
    }

    let diff = 0;
    const noiseStats = { attempts: [] };
    if (!step("noise-replay", `GL_${r}(F_${p}) noise replay & O(r²) 16×16 sub-tile product`, () => {
      const got = noisedSubtile(h, pf, r, p, pf.a_strip, pf.b_strip, noiseStats);
      for (let q = 0; q < 256; q++) if (got[q] !== pf.m_sub[q]) diff++;
      return { ok: diff === 0, detail: diff === 0 ? `256/256 entries exact; E_R, F_L ∈ GL_${r}(F_${p}) after ${noiseStats.attempts.join(" / ")} draw(s)` : `${diff}/256 entries differ from A'_strip · B'_strip mod ${p}` };
    })) return Object.assign(finish(false, `REJECTED: sub-tile ≠ A'_strip · B'_strip mod ${p}`), { diff });

    if (!pub.registered_ptq1 || !pub.ptq1_opening || !pub.bc || !pub.w || !pub.y5 || !pub.z)
      return finish(false, "REJECTED: missing registered opening or settlement operands");
    if (!Number.isSafeInteger(pub.t_tok) || pub.t_tok < 1 || pub.t_tok > d.m)
      return finish(false, "REJECTED: invalid settlement row count");
    {
      let decodedBlock = null;
      if (!step("weight-opening", "PTQ1_0 weight Merkle opening → registered root & trit decode", () => {
        const res = verifyPtq1Opening(pf, d, p, pub.registered_ptq1, pub.ptq1_opening);
        if (res.ok) decodedBlock = res.block;
        return res;
      })) return finish(false, "REJECTED: PTQ1_0 registered weight binding failed");

      let admRes = null;
      if (!step("block-rank", "Block admissibility: full 128×128 (≥127), 12× off-diag 32×32 (≥24), Kronecker 16×16 (≥12)", () => {
        admRes = blockAdmissible(decodedBlock, PTQ1_TILE, p);
        return admRes.ok
          ? { ok: true, detail: `full=${admRes.full}/128, min_off32=${admRes.minOff}/32, kron16=${admRes.kron}/16 over GF(${p})` }
          : { ok: false, reason: admRes.code, detail: admRes.reason };
      })) return Object.assign(finish(false, `REJECTED: inadmissible weight block (${admRes.reason})`), { adm: admRes });
    }
    headerMs = now() - T0;

    {
      const colStart = pf.j * r + pf.sv * SUB_R;
      const nSettle = pub.n_settle ?? d.n;
      const wOff = pub.w_col_offset ?? (nSettle === d.n ? 0 : undefined);
      if (!step("strip-operands", "Opened strips match public ciphertext B_c & PTQ1_0 weight slice (mod p)", () => {
        const t = pub.t_tok, k = d.k;
        for (let u = 0; u < SUB_R; u++) {
          const row = pf.i * r + pf.su * SUB_R + u;
          for (let kk = 0; kk < r; kk++) {
            const col = pf.l * r + kk;
            const want = row < t ? ((pub.bc[row * k + col] % p) + p) % p : 0;
            if (pf.a_strip[u * r + kk] !== want) return { ok: false, detail: `A-strip (${u},${kk}) ≠ B_c mod ${p}` };
          }
        }
        if (!Number.isSafeInteger(wOff) || !Number.isSafeInteger(nSettle) || wOff < 0 ||
            nSettle <= 0 || wOff + nSettle > d.n || colStart < wOff || colStart + SUB_R > wOff + nSettle)
          return { ok: false, detail: "winning column strip outside settlement slice" };
        for (let kk = 0; kk < r; kk++) for (let v = 0; v < SUB_R; v++) {
          const wv = pub.w[(pf.l * r + kk) * nSettle + (colStart - wOff) + v];
          if (pf.b_strip[kk * SUB_R + v] !== ((wv % p) + p) % p) return { ok: false, detail: `W-strip (${kk},${v}) ≠ W mod ${p}` };
        }
        return { ok: true, detail: `2048 A-strip + 2048 W-strip bytes match public ciphertext & cols [${wOff}..${wOff + nSettle})` };
      })) return finish(false, "REJECTED: opened strips mismatch public operands");
    }

    {
      const nSettle = pub.n_settle ?? d.n;
      let sres;
      if (!step("settlement-bounds", "Settlement v2 range bounds: |B_c|, |Y5| ≤ (Q5−1)/2, |Z| ≤ z_max, 2·bound < p61·M61", () => {
        sres = settleQ5Lift(pub.bc, pub.w, pub.y5, pub.z, pub.t_tok, d.k, nSettle, h.root);
        if (!sres.ok && sres.reason !== "Freivalds") return { ok: false, detail: sres.reason };
        return { ok: true, detail: `${pub.t_tok}×${nSettle} outputs (full K=${d.k}), max ‖W_col‖₁=${sres.colL1}, z_max=${sres.zMax}` };
      })) return finish(false, "REJECTED: settlement claim out of range");
      const tm = sres.timings;
      steps[steps.length - 1].ms = Math.max(0, steps[steps.length - 1].ms - (tm.probes + tm.w_times_v + tm.rows));
      const legMs = tm.probes + tm.w_times_v + tm.rows;
      const both = !sres.badRows.p61.length && !sres.badRows.m61.length;
      steps.push({
        id: "freivalds", reason: both ? undefined : "product-mismatch",
        name: "Dual-prime Freivalds (p61⁵ × M61³): B_c·(W v) ≡ (Y5 + Q5·Z)·v",
        ok: both,
        ms: legMs,
        detail: both
          ? `all ${pub.t_tok} rows exact in F_{p61⁵} and F_{M61}³ (Rust WASM, per-probe error ≤ 2⁻¹⁸³)`
          : `p61 leg fails rows [${sres.badRows.p61.join(",")}], M61 leg fails rows [${sres.badRows.m61.join(",")}]`,
      });
      if (!both) return finish(false, "REJECTED: v2 dual-prime p61⁵ × M61³ Freivalds check failed");
    }
    return finish(true, `VERIFIED — registered PTQ1_0 proof and exact settlement of ${pub.t_tok} × ${pub.n_settle ?? d.n} outputs (Rust WASM)`);
  }

  function selfTest(kats) {
    const w = requireWasm();
    const res = [];
    for (const k of kats.turboshake256) {
      const got = hex(turboShake256(k.domain, unhex(k.msg), 32));
      res.push({ name: `TurboSHAKE256(0x${k.domain.toString(16)}, ${k.msg.length / 2}B)`, ok: got === k.digest });
    }
    const msg = enc("web-kat");
    const pMsg = copyU8(msg), pMods = w.wasm_alloc(64 * 4), pBelow = w.wasm_alloc(16 * 8);
    let mods, below;
    try {
      w.wasm_field_stream_draws(DS.FREIVALDS, pMsg, msg.length, 251, 64, pMods, P61, 16, pBelow);
      mods = Array.from(new Uint32Array(w.memory.buffer, pMods, 64));
      below = Array.from(new BigUint64Array(w.memory.buffer, pBelow, 16), (x) => x.toString());
    } finally {
      w.wasm_dealloc(pMsg, msg.length); w.wasm_dealloc(pMods, 64 * 4); w.wasm_dealloc(pBelow, 16 * 8);
    }
    res.push({ name: "FieldStream.next_mod(251)", ok: mods.every((x, i) => x === kats.next_mod_251[i]) });
    res.push({ name: "FieldStream.next_below(p61)", ok: below.every((x, i) => x === kats.next_below_p61[i]) });
    if (kats.ptq1_trits && kats.ptq1_block_hex) {
      const encBlk = ptq1EncodeBlock(kats.ptq1_trits, 0x3c00);
      const decOk = kats.ptq1_trits.every((t, i) => ptq1Trit(encBlk, 0, i) === t);
      res.push({ name: "PTQ1_0 28B codec roundtrip", ok: decOk && hex(encBlk) === kats.ptq1_block_hex });
    }
    const h5n = Number(H5);
    const aDig = hex(operandDigest(0x41, [1, -2, h5n, -h5n, 0, 77], 2, 3, operandWidth(H5)));
    const wDig = hex(operandDigest(0x57, new Int8Array([127, -127, 0, 5, -1, 3]), 3, 2, 1));
    res.push({
      name: "v2 operandDigest KAT",
      ok: aDig === "591beb2bb81141493e1eb30eb44b8c219690d8183f80f348f7e30d4bf0de40be" &&
          wDig === "c3abc0e34694f8e91b67efe8eed521710b4d24c759c84d2226bac8466d4cbc16",
    });
    return res;
  }

  // ---------------------------------------------------------------- five interactive tampers
  function clonePub(v) {
    return {
      ...v,
      header: { ...v.header },
      dims: { ...v.dims },
      registered_ptq1: v.registered_ptq1 ? { ...v.registered_ptq1 } : null,
      ptq1_opening: v.ptq1_opening ? {
        blocks: v.ptq1_opening.blocks.slice(),
        q: v.ptq1_opening.q.slice(),
        path: v.ptq1_opening.path.slice(),
        bytes: v.ptq1_opening.bytes,
      } : null,
      bc: v.bc, w: v.w, y5: v.y5, z: v.z,
    };
  }
  function minedHeader(tv) {
    return { sigma: unhex(tv.header.sigma), eta: BigInt(tv.header.eta), root: unhex(tv.header.root) };
  }

  function structuredTamper(v, tv, seedLabel) {
    const wasm = requireWasm();
    const pub = clonePub(v);
    const { m, k, n } = tv.dims;
    const label = enc("dark-pouw/web-tamper-a/" + seedLabel);
    const pLbl = copyU8(label);
    const pBc = wasm.wasm_alloc(m * k * 8);
    let bc;
    try {
      wasm.wasm_reconstruct_tamper_bc(pLbl, label.length, m * k, pBc);
      bc = Float64Array.from(new BigInt64Array(wasm.memory.buffer, pBc, m * k), (x) => Number(x));
    } finally {
      wasm.wasm_dealloc(pLbl, label.length);
      wasm.wasm_dealloc(pBc, m * k * 8);
    }
    const opening = loadOpening(tv.ptq1_opening);
    const wArr = decodePtq1SliceInt8(opening.blocks, opening.q, k, n);
    const pLeft = copyI64(bc), pW = copyI8(wArr);
    const pY5 = wasm.wasm_alloc(m * n * 8), pZ = wasm.wasm_alloc(m * n * 4);
    let y5, z;
    try {
      wasm.wasm_zc_q5_product(pLeft, m, pW, k, n, pY5, pZ);
      y5 = Float64Array.from(new BigInt64Array(wasm.memory.buffer, pY5, m * n), (x) => Number(x));
      z = new Int32Array(wasm.memory.buffer, pZ, m * n).slice();
    } finally {
      wasm.wasm_dealloc(pLeft, m * k * 8); wasm.wasm_dealloc(pW, wArr.length);
      wasm.wasm_dealloc(pY5, m * n * 8); wasm.wasm_dealloc(pZ, m * n * 4);
    }
    return {
      ...pub, dims: { ...tv.dims }, header: minedHeader(tv), cbor: unhex(tv.proof_cbor_hex),
      target: BigInt(tv.target), registered_ptq1: { ...tv.registered_ptq1, root: unhex(tv.registered_ptq1.root) },
      ptq1_opening: opening, t_tok: m, bc, w: wArr, y5, z, n_settle: n, w_col_offset: 0,
    };
  }

  const tampers = {
    stackedH(v) {
      const tv = v.raw.tamper_vectors.stacked_h;
      const pub = clonePub(v);
      pub.header = minedHeader(tv);
      pub.cbor = unhex(tv.proof_cbor_hex);
      pub.ptq1_opening = loadOpening(tv.ptq1_opening);
      const pf = decodeProof(pub.cbor).proof;
      pub.w_col_offset = pf.j * pub.dims.r + pf.sv * SUB_R;
      for (const key of ["bc", "w", "y5", "z"]) pub[key] = pub[key].slice().fill(0);
      return { pub, info: { eta: tv.header.eta } };
    },
    lowRankShift(v) {
      return { pub: structuredTamper(v, v.raw.tamper_vectors.lowrank_shift, "lowrank_shift"), info: v.raw.rust.t2_ranks };
    },
    kroneckerH128(v) {
      return { pub: structuredTamper(v, v.raw.tamper_vectors.kronecker_h128, "walsh_hadamard_h128"), info: v.raw.rust.t3_ranks };
    },
    flipPtq1Trit(v) {
      const pub = clonePub(v);
      const pf = decodeProof(v.cbor).proof;
      const open = pub.ptq1_opening;
      let flipCol = 0, flipRow = 0, before = 0;
      outer: for (let vv = 0; vv < SUB_R; vv++) {
        const col = pf.sv * SUB_R + vv;
        const bo = col * PTQ1_BLOCK_BYTES;
        for (let row = 0; row < PTQ1_TILE; row++) {
          const tr = ptq1Trit(open.blocks, bo, row);
          if (tr !== 0) { flipCol = col; flipRow = row; before = tr; break outer; }
        }
      }
      const bo = flipCol * PTQ1_BLOCK_BYTES;
      const trits = new Int8Array(PTQ1_TILE);
      for (let row = 0; row < PTQ1_TILE; row++) trits[row] = ptq1Trit(open.blocks, bo, row);
      trits[flipRow] = -before;
      const dF16 = open.blocks[bo + 26] | (open.blocks[bo + 27] << 8);
      open.blocks.set(ptq1EncodeBlock(trits, dF16), bo);
      return { pub, info: { row: flipRow, col: flipCol, before, after: -before, scale: open.q[flipCol] } };
    },
    forgeY(v) {
      const pub = clonePub(v);
      pub.y5 = v.y5.slice();
      pub.y5[0] += 1;
      return { pub, info: { before: v.y5[0], after: pub.y5[0] } };
    },
  };

  const api = {
    ready,
    encodeProof, tampers,
    turboShake256, hex, unhex, unb64, unpackI40Le, decodeProof, verifyAll, settleQ5Lift, selfTest, loadVector,
    operandDigest, operandWidth,
    ticketFor, noisedSubtile, stripLeafHash, merkleRoot,
    ptq1Trit, ptq1EncodeBlock, ptq1BlockLeafHash, decodePtq1BlockModP, decodePtq1SliceInt8, rankModP, blockAdmissible, verifyPtq1Opening, verifyRegisteredPtq1,
    ED448_SEED_LEN, ED448_PK_LEN, ED448_SIG_LEN, X448_LEN,
    ed448IsValidPk, ed448PubkeyFromSeed, ed448Sign, ed448VerifyStrict, x448PublicKey, x448Mul, verifyErasureReceipt,
    PRIMES5, Q5, H5, P61, M61, SUB_R, PTQ1_TILE, PTQ1_BLOCK_BYTES,
    perms,
  };
  if (typeof module !== "undefined" && module.exports) module.exports = api;
  else root.DarkPoUW = api;
})(typeof self !== "undefined" ? self : this);
