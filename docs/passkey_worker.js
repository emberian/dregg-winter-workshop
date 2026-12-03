// Runs panzk_passkey.wasm off the main thread. All cryptography is the WebAssembly module's; this
// file only moves bytes in and out of its linear memory.
let wasm;
const TIERS = { Everyday80: 0, Standard128: 1 };

async function init() {
  const res = await fetch("panzk_passkey.wasm");
  const { instance } = await WebAssembly.instantiate(await res.arrayBuffer(), {});
  wasm = instance.exports;
  return { maxClientDataJSON: wasm.pz_max_client_data_json() };
}

const u32 = (n) => new Uint8Array(new Uint32Array([n]).buffer);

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

function call(name, fields) {
  const req = pack(fields);
  const ptr = wasm.pz_alloc(req.length);
  new Uint8Array(wasm.memory.buffer, ptr, req.length).set(req);
  const t0 = performance.now();
  let code;
  try {
    code = wasm[name](ptr, req.length);
  } catch (trap) {
    const why = new TextDecoder().decode(new Uint8Array(wasm.memory.buffer, wasm.pz_result_ptr(), wasm.pz_result_len()));
    throw new Error(why || String(trap));
  }
  const ms = performance.now() - t0;
  wasm.pz_free(ptr, req.length);
  const out = new Uint8Array(wasm.memory.buffer, wasm.pz_result_ptr(), wasm.pz_result_len()).slice();
  return { code, ms, out };
}

const enc = new TextEncoder();
const tierByte = (t) => new Uint8Array([TIERS[t]]);

const handlers = {
  async init() {
    return init();
  },
  register({ qx, qy, blind }) {
    const r = call("register_credential_commitment", [qx, qy, blind]);
    if (r.code !== 0) throw new Error(new TextDecoder().decode(r.out));
    return { coseKey: r.out.slice(0, 77), commitment: r.out.slice(77), ms: r.ms };
  },
  prove(a) {
    const seed = crypto.getRandomValues(new Uint8Array(32));
    const r = call("prove_webauthn_assertion", [
      tierByte(a.tier), enc.encode(a.rpId), enc.encode(a.origin), a.challenge,
      a.pubkeyXY, a.authData, a.clientDataJSON, a.derSig, seed, a.blind,
      new Uint8Array([a.requireUV ? 1 : 0]), u32(a.storedSignCount >>> 0),
    ]);
    if (r.code !== 0) throw new Error(new TextDecoder().decode(r.out));
    return { proof: r.out, ms: r.ms };
  },
  verify(a) {
    const r = call("verify_webauthn_proof", [
      tierByte(a.tier), enc.encode(a.rpId), enc.encode(a.origin), a.challenge,
      a.commitment, new Uint8Array([a.requireUV ? 1 : 0]), u32(a.storedSignCount >>> 0),
      u32(a.cdjLen), a.proof,
    ]);
    if (r.code < 0) throw new Error(new TextDecoder().decode(r.out));
    return { accepted: r.code === 0, reason: new TextDecoder().decode(r.out), ms: r.ms };
  },
};

self.onmessage = async (e) => {
  const { id, type, args } = e.data;
  try {
    self.postMessage({ id, ok: true, result: await handlers[type](args) });
  } catch (err) {
    self.postMessage({ id, ok: false, error: String(err && err.message || err) });
  }
};
