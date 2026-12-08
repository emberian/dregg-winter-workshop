// Runs panzk_passkey.wasm off the main thread. All cryptography, snapshot serialization/AEAD, and
// DRGDEL02 DelegationBundle verification live inside the WebAssembly module; this worker only
// marshals length-prefixed byte slices in and out of linear memory.
let wasm;
const TIERS = { Everyday80: 0, Standard128: 1 };
const TIER_NAMES = ["Everyday80", "Standard128"];

async function init() {
  const res = await fetch("panzk_passkey.wasm");
  const { instance } = await WebAssembly.instantiate(await res.arrayBuffer(), {});
  wasm = instance.exports;
  return { maxClientDataJSON: wasm.pz_max_client_data_json() };
}

const enc = new TextEncoder();
const dec = new TextDecoder();
const u16 = (n) => { const b = new Uint8Array(2); new DataView(b.buffer).setUint16(0, n, true); return b; };
const u32 = (n) => { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n >>> 0, true); return b; };
const i32 = (n) => { const b = new Uint8Array(4); new DataView(b.buffer).setInt32(0, n | 0, true); return b; };
const u64 = (n) => { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(n), true); return b; };
const readU16 = (b, o = 0) => new DataView(b.buffer, b.byteOffset + o, 2).getUint16(0, true);
const readI32 = (b, o = 0) => new DataView(b.buffer, b.byteOffset + o, 4).getInt32(0, true);
const readU32 = (b, o = 0) => new DataView(b.buffer, b.byteOffset + o, 4).getUint32(0, true);
const readU64 = (b, o = 0) => Number(new DataView(b.buffer, b.byteOffset + o, 8).getBigUint64(0, true));

function pack(fields) {
  const total = fields.reduce((n, f) => n + 4 + f.length, 0);
  const out = new Uint8Array(total);
  let at = 0;
  for (const f of fields) {
    out.set(u32(f.length), at);
    out.set(f, at + 4);
    at += 4 + f.length;
  }
  return out;
}

function unpack(bytes) {
  const out = [];
  const dv = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 0;
  while (at < bytes.length) {
    if (at + 4 > bytes.length) throw new Error("truncated packed response length");
    const len = dv.getUint32(at, true);
    at += 4;
    if (at + len > bytes.length) throw new Error("truncated packed response field");
    out.push(bytes.slice(at, at + len));
    at += len;
  }
  return out;
}

function call(name, fields) {
  const req = pack(fields);
  const ptr = wasm.pz_alloc(req.length);
  new Uint8Array(wasm.memory.buffer, ptr, req.length).set(req);
  const t0 = performance.now();
  let code;
  try {
    code = wasm[name](ptr, req.length);
  } catch (trap) {
    const why = dec.decode(new Uint8Array(wasm.memory.buffer, wasm.pz_result_ptr(), wasm.pz_result_len()));
    throw new Error(why || String(trap));
  }
  const ms = performance.now() - t0;
  wasm.pz_free(ptr, req.length);
  const out = new Uint8Array(wasm.memory.buffer, wasm.pz_result_ptr(), wasm.pz_result_len()).slice();
  return { code, ms, out };
}

const tierByte = (t) => new Uint8Array([TIERS[t]]);

function packCoordsQ7(coords) {
  const out = new Uint8Array(coords.length * 2);
  const dv = new DataView(out.buffer);
  for (let i = 0; i < coords.length; i++) dv.setInt16(i * 2, coords[i] | 0, true);
  return out;
}

function unpackCoordsQ7(bytes) {
  const dv = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const out = [];
  for (let i = 0; i + 2 <= bytes.length; i += 2) out.push(dv.getInt16(i, true));
  return out;
}

function packKvEntries(entries) {
  const out = new Uint8Array(entries.length * 76);
  for (let i = 0; i < entries.length; i++) {
    const e = entries[i];
    const base = i * 76;
    out.set(e.prefixHmac, base);
    out.set(u64(e.modelId), base + 32);
    out.set(u32(e.tokenCount), base + 40);
    out.set(e.kvCommitment, base + 44);
  }
  return out;
}

function unpackKvEntries(bytes) {
  const out = [];
  for (let base = 0; base + 76 <= bytes.length; base += 76) {
    out.push({
      prefixHmac: bytes.slice(base, base + 32),
      modelId: readU64(bytes, base + 32),
      tokenCount: readU32(bytes, base + 40),
      kvCommitment: bytes.slice(base + 44, base + 76),
    });
  }
  return out;
}

const handlers = {
  async init() {
    return init();
  },
  register({ qx, qy, blind }) {
    const r = call("register_credential_commitment", [qx, qy, blind]);
    if (r.code !== 0) throw new Error(dec.decode(r.out));
    return { coseKey: r.out.slice(0, 77), commitment: r.out.slice(77), ms: r.ms };
  },
  prove(a) {
    const seed = crypto.getRandomValues(new Uint8Array(32));
    const r = call("prove_webauthn_assertion", [
      tierByte(a.tier), enc.encode(a.rpId), enc.encode(a.origin), a.challenge,
      a.pubkeyXY, a.authData, a.clientDataJSON, a.derSig, seed, a.blind,
      new Uint8Array([a.requireUV ? 1 : 0]), u32(a.storedSignCount >>> 0),
    ]);
    if (r.code !== 0) throw new Error(dec.decode(r.out));
    return { proof: r.out, ms: r.ms };
  },
  verify(a) {
    const r = call("verify_webauthn_proof", [
      tierByte(a.tier), enc.encode(a.rpId), enc.encode(a.origin), a.challenge,
      a.commitment, new Uint8Array([a.requireUV ? 1 : 0]), u32(a.storedSignCount >>> 0),
      u32(a.cdjLen), a.proof,
    ]);
    if (r.code < 0) throw new Error(dec.decode(r.out));
    return { accepted: r.code === 0, reason: dec.decode(r.out), ms: r.ms };
  },
};

// Tab session, structured DRGSNAP1 vault, and DRGDEL02 DelegationBundle:
function chan(name, fields, okCodes = [0]) {
  const r = call(name, fields);
  if (!okCodes.includes(r.code)) throw new Error(dec.decode(r.out) || `${name} returned ${r.code}`);
  return r;
}

function buildTabVoucherBinding(frame, chainId, payRoot, maxTicks, unitPrice) {
  if (frame.length !== 108) throw new Error(`expected 108 B DTIK0001 frame, got ${frame.length}`);
  const out = new Uint8Array(184);
  out.set(enc.encode("DVCH0001"), 0);
  out.set(frame.slice(8, 108), 8);
  out.set(chainId, 108);
  out.set(payRoot, 140);
  out.set(u32(maxTicks), 172);
  out.set(u64(unitPrice), 176);
  return out;
}

Object.assign(handlers, {
  chanNew({ epoch, seed }) { return { pk: chan("chan_new", [u64(epoch), seed]).out }; },
  chanChallenge({ channelId, spendCap, expiryEpoch }) {
    return { challenge: chan("chan_challenge", [channelId, u64(spendCap), u64(expiryEpoch)]).out };
  },
  delegationChallengeFor({ pk, epoch, channelId, spendCap, expiryEpoch }) {
    return {
      challenge: chan("delegation_challenge_for", [
        pk, u64(epoch), channelId, u64(spendCap), u64(expiryEpoch),
      ]).out,
    };
  },
  sessionOpen({ prf, nonce }) { return { wrapped: chan("session_open", [prf, nonce]).out }; },
  sessionRestore({ prf, epoch, pk, wrapped }) {
    const r = chan("session_restore", [prf, u64(epoch), pk, wrapped], [0, 1]);
    return { ok: r.code === 0, reason: r.code === 0 ? "" : dec.decode(r.out) };
  },
  sessionRestoreAnchored({ prf, epoch, pk, wrapped, minAnchor }) {
    const r = chan("session_restore_anchored", [prf, u64(epoch), pk, wrapped, minAnchor], [0, 1]);
    return { ok: r.code === 0, reason: r.code === 0 ? "" : dec.decode(r.out) };
  },
  tabInit({ tabId, allowanceId, chainId, maxTicks, unitPrice }) {
    const r = chan("tab_init", [tabId, allowanceId, chainId, u32(maxTicks), u64(unitPrice)], [0, 1]);
    if (r.code === 1) return { ok: false, reason: dec.decode(r.out), ms: r.ms };
    return { ok: true, payRoot: r.out, ms: r.ms };
  },
  tabEmitTick({ tabId, tick }) {
    const r = chan("tab_emit_tick", [tabId, u32(tick)], [0, 1]);
    if (r.code === 1) return { ok: false, reason: dec.decode(r.out), ms: r.ms };
    return { ok: true, frame: r.out, ms: r.ms };
  },
  tabEmitLoop({ tabId, count }) {
    const r = chan("tab_emit_loop", [tabId, u32(count)]);
    return { last: r.out, ms: r.ms };
  },
  tabVerifyVoucher({ chainId, payRoot, maxTicks, wire }) {
    const r = chan("tab_verify_voucher", [chainId, payRoot, u32(maxTicks), wire], [0, 1]);
    return { ok: r.code === 0, reason: r.code === 0 ? "" : dec.decode(r.out) };
  },
  kvPrefixTag({ prefix }) {
    const r = chan("kv_prefix_tag", [prefix]);
    return { hmac: r.out };
  },
  snapshotLatchAnchor() {
    const r = chan("snapshot_latch_anchor", []);
    return { anchor: r.out };
  },
  snapshotSeal({ nonce, steering, kvEntries, note }) {
    const hasSt = steering ? new Uint8Array([1]) : new Uint8Array([0]);
    const layer = u16(steering ? steering.layerIdx : 0);
    const scale = i32(steering ? steering.scaleMilli : 0);
    const label = enc.encode(steering ? steering.label : "");
    const coords = steering ? packCoordsQ7(steering.coordsQ7) : new Uint8Array(0);
    const kv = packKvEntries(kvEntries || []);
    const r = chan("snapshot_seal", [nonce, hasSt, layer, scale, label, coords, kv, enc.encode(note || "")]);
    return { blob: r.out, ms: r.ms };
  },
  snapshotOpen({ blob }) {
    const r = call("snapshot_open", [blob]);
    if (r.code !== 0) return { ok: false, reason: dec.decode(r.out), ms: r.ms };
    const f = unpack(r.out);
    const cpRaw = f[2];
    const checkpoint = cpRaw.length === 176 ? {
      tabId: cpRaw.slice(0, 32),
      allowanceId: cpRaw.slice(32, 64),
      chainId: cpRaw.slice(64, 96),
      payRoot: cpRaw.slice(96, 128),
      maxTicks: readU32(cpRaw, 128),
      tick: readU32(cpRaw, 132),
      unitPrice: readU64(cpRaw, 136),
      preimage: cpRaw.slice(144, 176),
    } : null;
    const steering = f[3][0] === 1 ? {
      layerIdx: readU16(f[4], 0),
      scaleMilli: readI32(f[5], 0),
      label: dec.decode(f[6]),
      coordsQ7: unpackCoordsQ7(f[7]),
    } : null;
    return {
      ok: true,
      ms: r.ms,
      snapshot: {
        epoch: readU64(f[0], 0),
        revision: readU64(f[1], 0),
        checkpoint,
        steering,
        kvEntries: unpackKvEntries(f[8]),
        note: dec.decode(f[9]),
      },
    };
  },
  vaultSeal({ nonce, aad, plaintext }) { return { blob: chan("vault_seal", [nonce, aad, plaintext]).out }; },
  vaultOpen({ aad, blob }) {
    const r = chan("vault_open", [aad, blob], [0, 1]);
    return r.code === 0 ? { ok: true, plaintext: r.out } : { ok: false };
  },
  chanClear() { chan("chan_clear", []); return {}; },
  delegationBundlePack(a) {
    const voucherBinding = a.voucherBinding
      ? a.voucherBinding
      : (a.frame ? buildTabVoucherBinding(a.frame, a.chainId, a.payRoot, a.maxTicks, a.unitPrice) : new Uint8Array(0));
    const r = chan("delegation_bundle_pack", [
      tierByte(a.tier), enc.encode(a.rpId), enc.encode(a.origin), a.commitment,
      new Uint8Array([a.requireUV ? 1 : 0]), u32(a.storedSignCount >>> 0), u32(a.cdjLen >>> 0),
      a.pk, u64(a.epoch), a.channelId, u64(a.spendCap), u64(a.expiryEpoch), a.proof,
      voucherBinding,
    ]);
    return { bundle: r.out, voucherBinding, ms: r.ms };
  },
  delegationBundleVerify({ bundle }) {
    const r = chan("delegation_bundle_verify", [bundle], [0, 1]);
    if (r.code === 1) return { accepted: false, reason: dec.decode(r.out), ms: r.ms };
    const f = unpack(r.out);
    const vp = f[10];
    return {
      accepted: true,
      ms: r.ms,
      summary: {
        tier: TIER_NAMES[f[0][0]] || String(f[0][0]),
        rpId: dec.decode(f[1]),
        origin: dec.decode(f[2]),
        commitment: f[3],
        pkChan: f[4],
        epoch: readU64(f[5], 0),
        channelId: f[6],
        spendCap: readU64(f[7], 0),
        expiryEpoch: readU64(f[8], 0),
        challenge: f[9],
        voucher: vp.length === 184 ? {
          tabId: vp.slice(8, 40),
          allowanceId: vp.slice(40, 72),
          tick: readU32(vp, 72),
          preimage: vp.slice(76, 108),
          chainId: vp.slice(108, 140),
          payRoot: vp.slice(140, 172),
          maxTicks: readU32(vp, 172),
          unitPrice: readU64(vp, 176),
        } : null,
      },
    };
  },
});

self.onmessage = async (e) => {
  const { id, type, args } = e.data;
  try {
    self.postMessage({ id, ok: true, result: await handlers[type](args) });
  } catch (err) {
    self.postMessage({ id, ok: false, error: String(err && err.message || err) });
  }
};
