// Live WebAuthn passkey -> zero-knowledge proof studio. The browser's real authenticator signs;
// panzk_passkey.wasm (in passkey_worker.js) proves and verifies. No cryptography lives here.
(function () {
  "use strict";
  const $ = (id) => document.getElementById(id);
  const hex = (b) => Array.from(b, (x) => x.toString(16).padStart(2, "0")).join("");
  const rpId = location.hostname;

  const worker = new Worker("passkey_worker.js");
  let nextId = 1;
  const pending = new Map();
  worker.onmessage = (e) => {
    const { id, ok, result, error } = e.data;
    const p = pending.get(id);
    pending.delete(id);
    ok ? p.resolve(result) : p.reject(new Error(error));
  };
  const rpc = (type, args) => new Promise((resolve, reject) => {
    const id = nextId++;
    pending.set(id, { resolve, reject });
    worker.postMessage({ id, type, args });
  });

  const state = { credential: null, last: null, errors: [] };
  window.passkeyStudio = state;

  const log = (msg) => { $("studio-log").textContent += msg + "\n"; };
  const set = (id, text) => { $(id).textContent = text; };
  const tier = () => $("studio-tier").value;
  const busy = (on) => document.querySelectorAll("#studio button").forEach((b) => { b.disabled = on || b.dataset.needs && !state[b.dataset.needs]; });

  async function run(label, f) {
    busy(true);
    try { await f(); }
    catch (err) {
      state.errors.push(String(err.message || err));
      log(`${label} failed: ${err.message || err}`);
      set("studio-status", `${label} failed: ${err.message || err}`);
    }
    finally { busy(false); }
  }

  const ready = rpc("init").then((r) => {
    state.maxClientDataJSON = r.maxClientDataJSON;
    set("studio-status", `panzk_passkey.wasm loaded in a worker (clientDataJSON up to ${r.maxClientDataJSON} bytes)`);
    busy(false);
  });

  async function createPasskey() {
    await ready;
    const cred = await navigator.credentials.create({
      publicKey: {
        rp: { name: "panzk studio", id: rpId },
        user: { id: crypto.getRandomValues(new Uint8Array(16)), name: "demo", displayName: "panzk demo" },
        challenge: crypto.getRandomValues(new Uint8Array(32)),
        pubKeyCredParams: [{ alg: -7, type: "public-key" }],
        authenticatorSelection: { residentKey: "preferred", userVerification: "preferred" },
        attestation: "none",
        extensions: { prf: {} },
      },
    });
    const spki = new Uint8Array(cred.response.getPublicKey());
    const xy = spki.slice(spki.length - 64);
    if (spki[spki.length - 65] !== 0x04) throw new Error("the credential key is not an uncompressed P-256 point");
    const blind = crypto.getRandomValues(new Uint8Array(32));
    const reg = await rpc("register", { qx: xy.slice(0, 32), qy: xy.slice(32), blind });
    state.credential = { id: new Uint8Array(cred.rawId), xy, blind, commitment: reg.commitment, coseKey: reg.coseKey };
    set("studio-commit", hex(reg.commitment));
    set("studio-qx", hex(xy.slice(0, 32)));
    set("studio-status", "Passkey created; the credential key is committed as SHA-256(COSE_Key || blind).");
    log(`created credential ${hex(state.credential.id).slice(0, 16)}…, commitment ${hex(reg.commitment).slice(0, 16)}…`);
    busy(false);
  }

  async function verifyWith(proof, challenge) {
    const c = state.last;
    return rpc("verify", {
      tier: c.tier, rpId, origin: location.origin, challenge, commitment: state.credential.commitment,
      requireUV: false, storedSignCount: 0, cdjLen: c.cdjLen, proof,
    });
  }

  async function signAndProve() {
    await ready;
    const cr = state.credential;
    const challenge = crypto.getRandomValues(new Uint8Array(32));
    const a = await navigator.credentials.get({
      publicKey: {
        challenge, rpId, userVerification: "preferred",
        allowCredentials: [{ id: cr.id, type: "public-key" }],
      },
    });
    const authData = new Uint8Array(a.response.authenticatorData);
    const cdj = new Uint8Array(a.response.clientDataJSON);
    const derSig = new Uint8Array(a.response.signature);
    log(`assertion: authData ${authData.length} B, clientDataJSON ${cdj.length} B, DER signature ${derSig.length} B`);
    const t = tier();
    set("studio-status", `Proving in ${t} (wasm32 +simd128, worker)…`);
    const p = await rpc("prove", {
      tier: t, rpId, origin: location.origin, challenge, pubkeyXY: cr.xy, authData,
      clientDataJSON: cdj, derSig, blind: cr.blind, requireUV: false, storedSignCount: 0,
    });
    state.last = { tier: t, challenge, proof: p.proof, cdjLen: cdj.length, proveMs: p.ms };
    const v = await verifyWith(p.proof, challenge);
    Object.assign(state.last, { verified: v.accepted, verifyMs: v.ms });
    set("studio-prove-ms", `${p.ms.toFixed(0)} ms`);
    set("studio-verify-ms", `${v.ms.toFixed(0)} ms`);
    set("studio-proof-kb", `${(p.proof.length / 1024).toFixed(1)} KB`);
    set("studio-cdj", `${cdj.length} B`);
    set("studio-verdict", v.accepted ? "verified: true" : `verified: false (${v.reason})`);
    set("studio-status", `${t}: proved in ${p.ms.toFixed(0)} ms, verified in ${v.ms.toFixed(0)} ms, ${p.proof.length} bytes.`);
    log(`${t}: prove ${p.ms.toFixed(1)} ms, verify ${v.ms.toFixed(1)} ms, proof ${p.proof.length} B, clientDataJSON ${cdj.length} B`);
    state.proved = true;
    busy(false);
  }

  async function tamper(kind) {
    const c = state.last;
    let proof = c.proof, challenge = c.challenge;
    if (kind === "proof") { proof = proof.slice(); proof[proof.length >> 1] ^= 1; }
    else { challenge = challenge.slice(); challenge[0] ^= 1; }
    const v = await verifyWith(proof, challenge);
    state.last[`tampered_${kind}`] = v.accepted;
    set("studio-tamper", `${kind} flipped one bit -> ${v.accepted ? "ACCEPTED (bug)" : "rejected"} (${v.ms.toFixed(0)} ms)`);
    log(`tamper ${kind}: accepted=${v.accepted} ${v.reason}`);
    busy(false);
  }

  // One tap: the authenticator's single assertion carries the delegation challenge (so the same
  // signature feeds the zero-knowledge proof) and the `prf` extension (so the same gesture
  // yields the vault key and unwraps the channel key). Nothing here handles key material.
  const enc = new TextEncoder();
  const PRF_SALT = enc.encode("DRGCHN/PRF-SALT/v1");
  const STORE = "panzk.session.v1";
  const b64 = (b) => btoa(String.fromCharCode(...b));
  const unb64 = (s) => Uint8Array.from(atob(s), (c) => c.charCodeAt(0));
  const rand = (n) => crypto.getRandomValues(new Uint8Array(n));
  state.tap = null;
  state.epoch = 1;

  async function oneTapLogin() {
    await ready;
    const cr = state.credential;
    const stored = JSON.parse(localStorage.getItem(STORE) || "null");
    const returning = !!stored;
    let epoch, pk;
    if (returning) {
      epoch = stored.epoch; pk = unb64(stored.pk);
    } else {
      epoch = state.epoch++;
      pk = (await rpc("chanNew", { epoch, seed: rand(32) })).pk;
    }
    const challenge = (await rpc("delegationChallengeFor", { pk, epoch })).challenge;
    const a = await navigator.credentials.get({
      publicKey: {
        challenge, rpId, userVerification: "preferred",
        allowCredentials: [{ id: cr.id, type: "public-key" }],
        extensions: { prf: { eval: { first: PRF_SALT } } },
      },
    });
    const prfResult = a.getClientExtensionResults().prf;
    if (!prfResult || !prfResult.results || !prfResult.results.first) throw new Error("the authenticator returned no prf output");
    const prf = new Uint8Array(prfResult.results.first);
    if (prf.length !== 32) throw new Error(`prf output is ${prf.length} bytes, expected 32`);

    let wrapped;
    if (returning) {
      const r = await rpc("sessionRestore", { prf, epoch, pk, wrapped: unb64(stored.wrapped) });
      if (!r.ok) throw new Error("wrapped channel key did not authenticate under this prf");
      wrapped = unb64(stored.wrapped);
    } else {
      wrapped = (await rpc("sessionOpen", { prf, nonce: rand(12) })).wrapped;
    }

    // Vault: open last session's episode if present, then seal a new one.
    const aad = enc.encode("episode");
    let recovered = null;
    if (stored && stored.vault) {
      const o = await rpc("vaultOpen", { aad, blob: unb64(stored.vault) });
      if (!o.ok) throw new Error("stored vault blob did not authenticate");
      recovered = new TextDecoder().decode(o.plaintext);
    }
    const episode = JSON.stringify({ at: epoch, note: "prefers concise answers", n: (stored && stored.n || 0) + 1 });
    const sealed = (await rpc("vaultSeal", { nonce: rand(12), aad, plaintext: enc.encode(episode) })).blob;
    const reopened = new TextDecoder().decode((await rpc("vaultOpen", { aad, blob: sealed })).plaintext);
    const flipped = sealed.slice(); flipped[flipped.length - 1] ^= 1;
    const tamperRejected = !(await rpc("vaultOpen", { aad, blob: flipped })).ok;

    // Voucher: a DRGCHN/STATE/v1 message signed by the delegated channel key.
    const channel = rand(32);
    const v = await rpc("chanSign", { channel, seq: 1, cumFee: 2000, mmrRoot: rand(32), receiptLeaf: rand(32) });
    const verified = (await rpc("chanVerify", { pk, message: v.message, signature: v.signature })).ok;
    const wrongKey = (await rpc("chanVerify", { pk: rand(32), message: v.message, signature: v.signature })).ok;
    const loop = await rpc("chanSignLoop", { channel, count: 10000 });

    // Zero-knowledge delegation: the same assertion, proved against the same challenge.
    const authData = new Uint8Array(a.response.authenticatorData);
    const cdj = new Uint8Array(a.response.clientDataJSON);
    const derSig = new Uint8Array(a.response.signature);
    const t = tier();
    set("studio-status", `1-tap: proving the delegation in ${t}…`);
    const p = await rpc("prove", {
      tier: t, rpId, origin: location.origin, challenge, pubkeyXY: cr.xy, authData,
      clientDataJSON: cdj, derSig, blind: cr.blind, requireUV: false, storedSignCount: 0,
    });
    state.last = { tier: t, challenge, proof: p.proof, cdjLen: cdj.length, proveMs: p.ms };
    const d = await verifyWith(p.proof, challenge);
    Object.assign(state.last, { verified: d.accepted, verifyMs: d.ms });
    state.proved = true;

    localStorage.setItem(STORE, JSON.stringify({ epoch, pk: b64(pk), wrapped: b64(wrapped), vault: b64(sealed), n: JSON.parse(episode).n }));
    state.tap = {
      returning, epoch, pk: hex(pk), prfBytes: prf.length, wrappedBytes: wrapped.length,
      voucherMessageBytes: v.message.length, voucherVerified: verified, voucherWrongKeyAccepted: wrongKey,
      signUsEach: loop.ms * 1000 / 10000,
      vaultRoundtrip: reopened === episode, vaultTamperRejected: tamperRejected, vaultRecovered: recovered,
      delegationVerified: d.accepted, proofBytes: p.proof.length, proveMs: p.ms, verifyMs: d.ms,
    };
    set("studio-tap-voucher", `${v.message.length} B state, ${verified ? "verified" : "FAILED"}, ${state.tap.signUsEach.toFixed(1)} µs/sign`);
    set("studio-tap-vault", reopened === episode && tamperRejected ? (recovered ? "restored + sealed" : "sealed + reopened") : "FAILED");
    set("studio-tap-delegate", d.accepted ? `ZK delegation verified (${(p.proof.length / 1024).toFixed(1)} KB)` : "FAILED");
    set("studio-status", `1-tap ${returning ? "returning" : "first"} login: epoch ${epoch}, prf 32 B, delegation ${d.accepted ? "verified" : "rejected"}.`);
    log(`1-tap: pk_chan ${hex(pk).slice(0, 16)}…, voucher ${v.message.length} B, ${state.tap.signUsEach.toFixed(1)} µs/sign over 10000, vault ${state.tap.vaultRoundtrip}, delegation ${d.accepted}`);
    busy(false);
  }

  $("studio-tap").addEventListener("click", () => run("1-tap login", oneTapLogin));
  $("studio-create").addEventListener("click", () => run("create", createPasskey));
  $("studio-prove").addEventListener("click", () => run("prove", signAndProve));
  $("studio-tamper-proof").addEventListener("click", () => run("tamper", () => tamper("proof")));
  $("studio-tamper-challenge").addEventListener("click", () => run("tamper", () => tamper("challenge")));
  window.addEventListener("error", (e) => state.errors.push(e.message));
  busy(true);
})();
