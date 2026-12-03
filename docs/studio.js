// Live WebAuthn passkey -> zero-knowledge proof studio, PRF-sealed DRGSNAP1 episodic/steering
// snapshot vault, DRGDEL01 DelegationBundle exporter, and read-only Solana Devnet DRGCHN01
// channel inspector. All cryptography runs inside panzk_passkey.wasm (in passkey_worker.js).
(function () {
  "use strict";
  const $ = (id) => document.getElementById(id);
  const hex = (b) => Array.from(b, (x) => x.toString(16).padStart(2, "0")).join("");
  const enc = new TextEncoder();
  const dec = new TextDecoder();
  const b64 = (b) => {
    let s = "";
    for (let i = 0; i < b.length; i++) s += String.fromCharCode(b[i]);
    return btoa(s);
  };
  const unb64 = (s) => Uint8Array.from(atob(s), (c) => c.charCodeAt(0));
  const rand = (n) => crypto.getRandomValues(new Uint8Array(n));
  const rpId = location.hostname;

  // Base58 codec for Solana Devnet addresses (zero external dependencies).
  const B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
  function toBase58(bytes) {
    let n = 0n;
    for (let i = 0; i < bytes.length; i++) n = (n << 8n) + BigInt(bytes[i]);
    let out = "";
    while (n > 0n) {
      out = B58[Number(n % 58n)] + out;
      n /= 58n;
    }
    for (let i = 0; i < bytes.length && bytes[i] === 0; i++) out = "1" + out;
    return out || "1";
  }

  const MAINNET_GENESIS = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d";
  const DEVNET_PROGRAM_DEFAULT = "Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En";
  const PRF_SALT = enc.encode("DRGCHN/PRF-SALT/v1");
  const STORE = "panzk.session.v2";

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

  const state = {
    credential: null,
    last: null,
    tap: null,
    hasSession: false,
    memoryCleared: false,
    lockedWhileCleared: null,
    bundleReady: false,
    bundle: null,
    devnet: { synced: false, slot: null, genesis: null, counts: null, accounts: [], channelLookup: null, error: null },
    epoch: 1,
    errors: [],
  };
  window.passkeyStudio = state;

  const log = (msg) => { const el = $("studio-log"); if (el) el.textContent += msg + "\n"; };
  const set = (id, text) => { const el = $(id); if (el) el.textContent = text; };
  const tier = () => $("studio-tier").value;
  const busy = (on) => document.querySelectorAll("#studio button").forEach((b) => {
    b.disabled = on || Boolean(b.dataset.needs && !state[b.dataset.needs]);
  });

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

  function readSteeringConfig() {
    const layerIdx = Math.max(0, Math.min(65535, Number($("studio-steer-layer").value) || 16));
    const gain = Number($("studio-steer-gain").value);
    const scaleMilli = Math.round((Number.isFinite(gain) ? gain : 1.25) * 1000);
    const label = ($("studio-steer-label").value || "concise-technical-v1").trim().slice(0, 256);
    const coordsQ7 = ($("studio-steer-coords").value || "256,-128,64,512,-384,96,0,-16")
      .split(",")
      .map((s) => Number(s.trim()))
      .filter((n) => Number.isFinite(n))
      .map((n) => Math.max(-32768, Math.min(32767, Math.round(n))));
    if (!coordsQ7.length) coordsQ7.push(128);
    return { layerIdx, scaleMilli, label, coordsQ7 };
  }

  function readKvConfig() {
    return {
      prefixText: $("studio-kv-prefix").value || "system: dark-pouw v1 | model #1\nuser: ",
      tokenCount: Math.max(1, Number($("studio-kv-tokens").value) || 1024) >>> 0,
      modelId: Math.max(1, Number($("studio-model-id").value) || 1),
    };
  }

  async function createPasskey() {
    await ready;
    localStorage.removeItem(STORE);
    state.hasSession = false;
    state.bundleReady = false;
    state.bundle = null;
    const cred = await navigator.credentials.create({
      publicKey: {
        rp: { name: "panzk studio", id: rpId },
        user: { id: rand(16), name: "demo", displayName: "panzk demo" },
        challenge: rand(32),
        pubKeyCredParams: [{ alg: -7, type: "public-key" }],
        authenticatorSelection: { residentKey: "preferred", userVerification: "preferred" },
        attestation: "none",
        extensions: { prf: {} },
      },
    });
    const spki = new Uint8Array(cred.response.getPublicKey());
    const xy = spki.slice(spki.length - 64);
    if (spki[spki.length - 65] !== 0x04) throw new Error("the credential key is not an uncompressed P-256 point");
    const blind = rand(32);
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
    const challenge = rand(32);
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

  async function oneTapLogin() {
    await ready;
    const cr = state.credential;
    const stored = JSON.parse(localStorage.getItem(STORE) || "null");
    const returning = !!stored;
    let epoch, pk;
    if (returning) {
      epoch = stored.epoch;
      pk = unb64(stored.pk);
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
    if (!prfResult || !prfResult.results || !prfResult.results.first) {
      throw new Error("the authenticator returned no prf output");
    }
    const prf = new Uint8Array(prfResult.results.first);
    if (prf.length !== 32) throw new Error(`prf output is ${prf.length} bytes, expected 32`);

    let wrapped;
    if (returning) {
      const r = await rpc("sessionRestore", { prf, epoch, pk, wrapped: unb64(stored.wrapped) });
      if (!r.ok) throw new Error(`wrapped channel key rejected: ${r.reason}`);
      wrapped = unb64(stored.wrapped);
    } else {
      wrapped = (await rpc("sessionOpen", { prf, nonce: rand(12) })).wrapped;
    }

    const steeringCfg = readSteeringConfig();
    const kvCfg = readKvConfig();
    const kvTag = (await rpc("kvPrefixTag", { prefix: enc.encode(kvCfg.prefixText) })).hmac;

    let recoveredSnapshot = null;
    let recoveredSeq = null;
    let recoveredCumFee = null;
    let recoveredChannelPda = null;
    let recoveredSteering = null;
    let kvPrefixHit = false;
    let recoveredTokenCount = 0;

    if (returning && stored.snapshot) {
      const opened = await rpc("snapshotOpen", { blob: unb64(stored.snapshot) });
      if (!opened.ok) throw new Error(`DRGSNAP1 snapshot failed to authenticate: ${opened.reason}`);
      recoveredSnapshot = opened.snapshot;
      if (recoveredSnapshot.checkpoint) {
        recoveredChannelPda = recoveredSnapshot.checkpoint.channelPda;
        recoveredSeq = recoveredSnapshot.checkpoint.seq;
        recoveredCumFee = recoveredSnapshot.checkpoint.cumFee;
      }
      recoveredSteering = recoveredSnapshot.steering;
      const kvMatch = recoveredSnapshot.kvEntries.find((e) => hex(e.prefixHmac) === hex(kvTag));
      if (kvMatch) {
        kvPrefixHit = true;
        recoveredTokenCount = kvMatch.tokenCount;
      }
    }

    // Channel state progression (monotonic DRGCHN01 signer inside WASM):
    const channel = recoveredChannelPda || rand(32);
    let lastVoucher = null;
    let rollbackRejected = false;
    if (returning && recoveredSeq !== null) {
      // Prove anti-rollback: re-signing at the recovered seq must be refused!
      const replayTry = await rpc("chanSignTracked", {
        channel, seq: recoveredSeq, cumFee: recoveredCumFee, mmrRoot: rand(32), receiptLeaf: rand(32),
      });
      rollbackRejected = replayTry.ok === false;
      const nextStep = await rpc("chanSignTracked", {
        channel, seq: recoveredSeq + 1, cumFee: recoveredCumFee + 2500, mmrRoot: rand(32), receiptLeaf: rand(32),
      });
      if (!nextStep.ok) throw new Error(`advancing recovered channel failed: ${nextStep.reason}`);
      lastVoucher = nextStep;
    } else {
      for (const [sq, fee] of [[1, 2500], [2, 5000], [3, 7500]]) {
        const step = await rpc("chanSignTracked", {
          channel, seq: sq, cumFee: fee, mmrRoot: rand(32), receiptLeaf: rand(32),
        });
        if (!step.ok) throw new Error(`monotonic sign seq=${sq} failed: ${step.reason}`);
        lastVoucher = step;
      }
      const replayTry = await rpc("chanSignTracked", {
        channel, seq: 3, cumFee: 7500, mmrRoot: rand(32), receiptLeaf: rand(32),
      });
      rollbackRejected = replayTry.ok === false;
    }

    const activeSeq = returning && recoveredSeq !== null ? recoveredSeq + 1 : 3;
    const activeCumFee = returning && recoveredCumFee !== null ? recoveredCumFee + 2500 : 7500;
    const verified = (await rpc("chanVerify", { pk, message: lastVoucher.message, signature: lastVoucher.signature })).ok;
    const wrongKey = (await rpc("chanVerify", { pk: rand(32), message: lastVoucher.message, signature: lastVoucher.signature })).ok;
    const loop = await rpc("chanSignLoop", { channel, count: 10000 });

    // Seal structured versioned DRGSNAP1 snapshot (checkpoint + steering + blinded KV prefix index):
    const kvCommitment = recoveredSnapshot && recoveredSnapshot.kvEntries[0]
      ? recoveredSnapshot.kvEntries[0].kvCommitment
      : rand(32);
    const noteText = JSON.stringify({ at: epoch, n: (recoveredSnapshot ? recoveredSnapshot.revision : 0) + 1 });
    const sealed = (await rpc("snapshotSeal", {
      nonce: rand(12),
      steering: recoveredSteering || steeringCfg,
      kvEntries: [{ prefixHmac: kvTag, modelId: kvCfg.modelId, tokenCount: kvCfg.tokenCount, kvCommitment }],
      note: noteText,
    })).blob;
    const reopened = await rpc("snapshotOpen", { blob: sealed });
    const flipped = sealed.slice();
    flipped[flipped.length - 1] ^= 1;
    const tamperRejected = !(await rpc("snapshotOpen", { blob: flipped })).ok;

    // Zero-knowledge delegation proof over SHA-256("DRGCHN/PASSKEY-DELEGATE/v1" || pk || epoch):
    const authData = new Uint8Array(a.response.authenticatorData);
    const cdj = new Uint8Array(a.response.clientDataJSON);
    const derSig = new Uint8Array(a.response.signature);
    const t = tier();
    set("studio-status", `1-tap: proving ${t} passkey-to-channel delegation…`);
    const p = await rpc("prove", {
      tier: t, rpId, origin: location.origin, challenge, pubkeyXY: cr.xy, authData,
      clientDataJSON: cdj, derSig, blind: cr.blind, requireUV: false, storedSignCount: 0,
    });
    state.last = { tier: t, challenge, proof: p.proof, cdjLen: cdj.length, proveMs: p.ms };
    const d = await verifyWith(p.proof, challenge);
    Object.assign(state.last, { verified: d.accepted, verifyMs: d.ms });
    state.proved = true;

    // Pack and verify canonical DRGDEL01 DelegationBundle (ready for dreggference-node / keygate):
    const packedBundle = await rpc("delegationBundlePack", {
      tier: t, rpId, origin: location.origin, commitment: cr.commitment, requireUV: false,
      storedSignCount: 0, cdjLen: cdj.length, pk, epoch, proof: p.proof,
      voucherMsg: lastVoucher.message, voucherSig: lastVoucher.signature,
    });
    const verifiedBundle = await rpc("delegationBundleVerify", { bundle: packedBundle.bundle });

    // Tamper checks on DRGDEL01 DelegationBundle (epoch splice + voucher signature bit flip):
    const epochSpliced = await rpc("delegationBundlePack", {
      tier: t, rpId, origin: location.origin, commitment: cr.commitment, requireUV: false,
      storedSignCount: 0, cdjLen: cdj.length, pk, epoch: epoch + 99, proof: p.proof,
      voucherMsg: lastVoucher.message, voucherSig: lastVoucher.signature,
    });
    const epochSpliceCheck = await rpc("delegationBundleVerify", { bundle: epochSpliced.bundle });
    const badSigBundle = packedBundle.bundle.slice();
    badSigBundle[badSigBundle.length - 1] ^= 1;
    const badSigCheck = await rpc("delegationBundleVerify", { bundle: badSigBundle });

    // Persist ONLY untrusted ciphertexts & public identifiers (0 bytes of prf, vault_key, or plaintext steering):
    localStorage.setItem(STORE, JSON.stringify({
      epoch,
      pk: b64(pk),
      wrapped: b64(wrapped),
      snapshot: b64(sealed),
    }));

    const channelB58 = toBase58(channel);
    const activeSteering = reopened.ok && reopened.snapshot.steering ? reopened.snapshot.steering : steeringCfg;
    const bundleManifest = {
      format: "DRGDEL01",
      version: 1,
      tier: t,
      rp_id: rpId,
      origin: location.origin,
      key_commitment_hex: hex(cr.commitment),
      pk_chan_hex: hex(pk),
      pk_chan_base58: toBase58(pk),
      epoch,
      delegation_challenge_hex: hex(challenge),
      proof_bytes: p.proof.length,
      drgchn01_voucher: {
        domain: "DRGCHN/STATE/v1",
        channel_pda_base58: channelB58,
        channel_pda_hex: hex(channel),
        seq: activeSeq,
        cum_fee: activeCumFee,
        message_hex: hex(lastVoucher.message),
        user_sig_hex: hex(lastVoucher.signature),
        keygate_tag4_preview: [4, hex(channel), activeSeq, activeCumFee, 2500],
      },
      bundle_base64: b64(packedBundle.bundle),
    };
    state.bundle = {
      bytes: packedBundle.bundle,
      manifest: bundleManifest,
      verified: verifiedBundle.accepted,
      verifyMs: verifiedBundle.ms,
      epochSpliceRejected: !epochSpliceCheck.accepted,
      voucherTamperRejected: !badSigCheck.accepted,
    };
    state.bundleReady = true;
    state.hasSession = true;
    state.memoryCleared = false;

    state.tap = {
      returning,
      epoch,
      pk: hex(pk),
      pkBase58: toBase58(pk),
      prfBytes: prf.length,
      wrappedBytes: wrapped.length,
      channelPdaHex: hex(channel),
      channelPdaBase58: channelB58,
      seq: activeSeq,
      cumFee: activeCumFee,
      recoveredSeq,
      recoveredCumFee,
      recoveredChannelPdaHex: recoveredChannelPda ? hex(recoveredChannelPda) : null,
      rollbackRejected,
      voucherMessageBytes: lastVoucher.message.length,
      voucherVerified: verified,
      voucherWrongKeyAccepted: wrongKey,
      signUsEach: (loop.ms * 1000) / 10000,
      vaultRoundtrip: reopened.ok && reopened.snapshot.note === noteText,
      vaultTamperRejected: tamperRejected,
      vaultRecovered: recoveredSnapshot ? recoveredSnapshot.note : null,
      snapshotBytes: sealed.length,
      snapshotRevision: reopened.ok ? reopened.snapshot.revision : 0,
      steering: activeSteering,
      recoveredSteering,
      kvPrefixHmacHex: hex(kvTag),
      kvPrefixHit,
      recoveredTokenCount,
      delegationVerified: d.accepted,
      proofBytes: p.proof.length,
      proveMs: p.ms,
      verifyMs: d.ms,
      bundleBytes: packedBundle.bundle.length,
      bundleVerified: verifiedBundle.accepted,
      bundleEpochTamperRejected: !epochSpliceCheck.accepted,
      bundleVoucherTamperRejected: !badSigCheck.accepted,
    };

    set("studio-prove-ms", `${p.ms.toFixed(0)} ms`);
    set("studio-verify-ms", `${d.ms.toFixed(0)} ms`);
    set("studio-proof-kb", `${(p.proof.length / 1024).toFixed(1)} KB`);
    set("studio-cdj", `${cdj.length} B`);
    set("studio-verdict", d.accepted ? "verified: true" : `verified: false (${d.reason})`);

    set("studio-tap-voucher", `${lastVoucher.message.length} B DRGCHN01 · seq=${activeSeq} fee=${activeCumFee} · ${state.tap.signUsEach.toFixed(1)} µs/sign`);
    set("studio-tap-vault", reopened.ok && tamperRejected
      ? (returning ? `DRGSNAP1 rev ${state.tap.snapshotRevision} restored + advanced (${sealed.length} B)` : `DRGSNAP1 rev 1 sealed (${sealed.length} B)`)
      : "FAILED");
    set("studio-tap-delegate", verifiedBundle.accepted
      ? `DRGDEL01 verified (${(packedBundle.bundle.length / 1024).toFixed(1)} KB, ${t})`
      : "FAILED");

    set("studio-snap-checkpoint", returning
      ? `Restored seq=${recoveredSeq}, fee=${recoveredCumFee} on ${channelB58.slice(0, 10)}… -> signed seq=${activeSeq}, fee=${activeCumFee} (rollback rejected: ${rollbackRejected})`
      : `Opened ${channelB58.slice(0, 10)}… · signed seq=1..3, cum_fee=${activeCumFee} (rollback rejected: ${rollbackRejected})`);
    set("studio-snap-steering", `layer ${activeSteering.layerIdx} · gain ${(activeSteering.scaleMilli / 1000).toFixed(2)} · "${activeSteering.label}" · [${activeSteering.coordsQ7.join(", ")}]`);
    set("studio-snap-kv", returning && kvPrefixHit
      ? `HIT ${hex(kvTag).slice(0, 16)}… -> ${recoveredTokenCount} tokens cached (0 re-prefill)`
      : `Indexed ${hex(kvTag).slice(0, 16)}… -> ${kvCfg.tokenCount} tokens committed (model #${kvCfg.modelId})`);
    set("studio-bundle-summary", `DRGDEL01 v1 · ${packedBundle.bundle.length.toLocaleString("en-US")} B · verified=${verifiedBundle.accepted} (${verifiedBundle.ms.toFixed(0)} ms) · epoch/sig tamper rejected=${state.tap.bundleEpochTamperRejected && state.tap.bundleVoucherTamperRejected}`);
    set("studio-bundle-json", JSON.stringify({ ...bundleManifest, bundle_base64: `${bundleManifest.bundle_base64.slice(0, 64)}… (${packedBundle.bundle.length} B)` }, null, 2));

    set("studio-status", `1-tap ${returning ? "device-switch recovery" : "first delegation"} (${t}): epoch ${epoch}, seq=${activeSeq}, cum_fee=${activeCumFee}, DRGDEL01 verified=${verifiedBundle.accepted}.`);
    log(`1-tap (${returning ? "restored" : "fresh"}, ${t}): pk_chan=${toBase58(pk).slice(0, 10)}… ch=${channelB58.slice(0, 10)}… seq=${activeSeq} fee=${activeCumFee} kvHit=${kvPrefixHit} bundle=${packedBundle.bundle.length} B`);
    busy(false);
  }

  async function clearWasmMemory() {
    await ready;
    await rpc("chanClear", {});
    state.hasSession = false;
    state.memoryCleared = true;
    const stored = JSON.parse(localStorage.getItem(STORE) || "null");
    let locked = true;
    if (stored && stored.snapshot) {
      try {
        const res = await rpc("snapshotOpen", { blob: unb64(stored.snapshot) });
        locked = !res.ok;
      } catch (_err) {
        locked = true;
      }
    }
    state.lockedWhileCleared = locked;
    set("studio-snap-checkpoint", `WASM linear memory wiped (chan_clear); vault locked=${locked}. Tap 3 to recover from PRF!`);
    set("studio-tap-vault", "locked (keys zeroized in WASM)");
    set("studio-status", "Simulated browser close / device switch: WASM keys zeroized; only ciphertext remains in storage.");
    log(`memory cleared: chan_clear zeroized WASM session, vault locked=${locked}`);
    busy(false);
  }

  async function reverifyExportedBundle() {
    if (!state.bundle) return;
    const v = await rpc("delegationBundleVerify", { bundle: state.bundle.bytes });
    state.bundle.verified = v.accepted;
    state.bundle.verifyMs = v.ms;
    set("studio-bundle-summary", `Re-verified DRGDEL01 (${state.bundle.bytes.length.toLocaleString("en-US")} B) in ${v.ms.toFixed(1)} ms -> accepted=${v.accepted}`);
    log(`re-verified DRGDEL01 bundle: accepted=${v.accepted} (${v.ms.toFixed(1)} ms)`);
  }

  function copyExportedBundle() {
    if (!state.bundle || !navigator.clipboard) return;
    navigator.clipboard.writeText(JSON.stringify(state.bundle.manifest, null, 2)).then(() => {
      set("studio-status", "Copied verifiable DelegationBundle JSON manifest to clipboard.");
    });
  }

  function downloadExportedBundle() {
    if (!state.bundle) return;
    const blob = new Blob([state.bundle.bytes], { type: "application/octet-stream" });
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url;
    a.download = `panzk-epoch-${state.bundle.manifest.epoch}.drgdel`;
    a.click();
    URL.revokeObjectURL(url);
  }

  // ---------------------------------------------------------------------------
  // Read-Only Live Solana Devnet DRGCHN01 & Registry Inspector
  // ---------------------------------------------------------------------------
  function readU16LE(b, o) { return b[o] | (b[o + 1] << 8); }
  function readU32LE(b, o) { return (b[o] | (b[o + 1] << 8) | (b[o + 2] << 16) | (b[o + 3] << 24)) >>> 0; }
  function readU64LE(b, o) {
    let v = 0n;
    for (let i = 7; i >= 0; i--) v = (v << 8n) | BigInt(b[o + i]);
    return Number(v);
  }

  function decodeDevnetAccount(pubkey, raw) {
    const tag8 = raw.length >= 8 ? String.fromCharCode(...raw.slice(0, 8)) : "";
    if (tag8 === "DRGCONF4" && raw.length >= 178) {
      const dreggMint = toBase58(raw.slice(40, 72));
      const colProg = toBase58(raw.slice(104, 136));
      const treasuryBps = readU16LE(raw, 136);
      const slashBps = readU16LE(raw, 138);
      const challengeWindowSlots = readU64LE(raw, 148);
      const activeOps = readU32LE(raw, 172);
      return {
        kind: "ProtocolConfig",
        pubkey,
        dreggMint,
        colProg,
        treasuryBps,
        slashBps,
        challengeWindowSlots,
        activeOps,
        summary: `${pubkey.slice(0, 10)}… | DRGCONF4 mint=${dreggMint.slice(0, 8)}… active_ops=${activeOps} treasury=${treasuryBps}bps (0 in $DREGG) slash=${slashBps}bps`,
      };
    }
    if (tag8 === "DRGREG02" && raw.length >= 13) {
      const count = readU32LE(raw, 8);
      return {
        kind: "OperatorRegistry",
        pubkey,
        count,
        summary: `${pubkey.slice(0, 10)}… | DRGREG02 registered_operators=${count}`,
      };
    }
    if (tag8 === "DRGMODL2" && raw.length >= 136) {
      const modelId = readU64LE(raw, 8);
      const merkleRoot = hex(raw.slice(52, 84));
      const dimK = readU32LE(raw, 84);
      const dimN = readU32LE(raw, 88);
      const numLayers = readU32LE(raw, 96);
      const admissible = raw[100] === 1;
      const royaltyBps = readU16LE(raw, 133);
      const shape = numLayers > 1 ? `ModelManifest(${numLayers} matrices)` : `${dimK}x${dimN}`;
      return {
        kind: "ModelRecord",
        pubkey,
        modelId,
        numLayers,
        dimK,
        dimN,
        admissible,
        royaltyBps,
        merkleRoot,
        summary: `${pubkey.slice(0, 10)}… | DRGMODL2 model=#${modelId} ${shape} admissible=${admissible} royalty=${royaltyBps}bps root=${merkleRoot.slice(0, 12)}…`,
      };
    }
    if (tag8 === "DRGOPBD4" && raw.length >= 148) {
      const operator = toBase58(raw.slice(8, 40));
      const bonded = readU64LE(raw, 72);
      const unbonding = readU64LE(raw, 80);
      const cleanEpochs = readU64LE(raw, 104);
      const slashedCount = readU32LE(raw, 128);
      const active = raw[137] === 1;
      return {
        kind: "OperatorBond",
        pubkey,
        operator,
        bonded,
        unbonding,
        cleanEpochs,
        slashedCount,
        active,
        summary: `${pubkey.slice(0, 10)}… | DRGOPBD4 op=${operator.slice(0, 8)}… bonded=${bonded} clean=${cleanEpochs} slashed=${slashedCount} active=${active}`,
      };
    }
    if (tag8 === "DRGCHN01" && raw.length >= 216) {
      const user = toBase58(raw.slice(8, 40));
      const workerKey = toBase58(raw.slice(40, 72));
      const modelId = readU64LE(raw, 72);
      const depositCap = readU64LE(raw, 112);
      const settledSeq = readU64LE(raw, 120);
      const settledCumFee = readU64LE(raw, 128);
      const settledMmrRoot = hex(raw.slice(136, 168));
      const status = raw[208] === 0 ? "Open" : "Closing";
      return {
        kind: "Channel",
        pubkey,
        user,
        worker: workerKey,
        modelId,
        depositCap,
        settledSeq,
        settledCumFee,
        settledMmrRoot,
        status,
        summary: `${pubkey.slice(0, 10)}… | DRGCHN01 user=${user.slice(0, 8)}… worker=${workerKey.slice(0, 8)}… model=#${modelId} settled_seq=${settledSeq} fee=${settledCumFee}/${depositCap} ${status}`,
      };
    }
    if (tag8 === "DRGCCS01" || tag8 === "DRGDISP1") {
      return { kind: "DisputeRecord", pubkey, summary: `${pubkey.slice(0, 10)}… | ${tag8} dispute case (${raw.length} B)` };
    }
    if (tag8 === "DRGCSL01" || tag8 === "DRGSLSH1") {
      return { kind: "SlashedMarker", pubkey, summary: `${pubkey.slice(0, 10)}… | ${tag8} PTJ1 slash marker` };
    }
    return { kind: "Other", pubkey, summary: `${pubkey.slice(0, 10)}… | ${raw.length} B` };
  }

  async function solanaRpc(url, method, params = []) {
    const res = await fetch(url, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
    });
    if (!res.ok) throw new Error(`HTTP ${res.status}`);
    const body = await res.json();
    if (body.error) throw new Error(body.error.message || JSON.stringify(body.error));
    return body.result;
  }

  async function syncSolanaDevnet() {
    const url = ($("devnet-rpc-url").value || "").trim();
    const programId = ($("devnet-program-id").value || DEVNET_PROGRAM_DEFAULT).trim();
    const channelQuery = ($("devnet-channel-pda").value || "").trim();
    state.devnet = { synced: false, slot: null, genesis: null, counts: null, accounts: [], channelLookup: null, error: null };
    if (!url || /mainnet/i.test(url)) {
      state.devnet = { synced: false, slot: null, genesis: null, counts: null, accounts: [], channelLookup: null, error: "Mainnet-Beta endpoints are blocked" };
      set("devnet-status", "BLOCKED: Mainnet-Beta RPC endpoints are strictly refused; inspect Devnet or localnet only.");
      return;
    }
    set("devnet-status", `Querying ${url} for ${programId}…`);
    try {
      const [genesis, slot, rawAccounts] = await Promise.all([
        solanaRpc(url, "getGenesisHash"),
        solanaRpc(url, "getSlot", [{ commitment: "confirmed" }]),
        solanaRpc(url, "getProgramAccounts", [programId, { encoding: "base64", commitment: "confirmed" }]),
      ]);
      if (genesis === MAINNET_GENESIS) {
        state.devnet = { synced: false, slot: null, genesis, counts: null, accounts: [], channelLookup: null, error: "Mainnet-Beta genesis hash blocked" };
        set("devnet-status", "BLOCKED: Genesis hash matches Solana Mainnet-Beta.");
        return;
      }
      const counts = { ProtocolConfig: 0, OperatorRegistry: 0, ModelRecord: 0, OperatorBond: 0, Channel: 0, SlashedMarker: 0, DisputeRecord: 0 };
      const decoded = rawAccounts.map((acc) => {
        const raw = unb64(acc.account.data[0]);
        const d = decodeDevnetAccount(acc.pubkey, raw);
        if (Object.prototype.hasOwnProperty.call(counts, d.kind)) counts[d.kind]++;
        return d;
      });

      let channelLookup = null;
      if (channelQuery) {
        const info = await solanaRpc(url, "getAccountInfo", [channelQuery, { encoding: "base64", commitment: "confirmed" }]);
        if (info && info.value && info.value.data && info.value.data[0]) {
          channelLookup = decodeDevnetAccount(channelQuery, unb64(info.value.data[0]));
        } else {
          const offChain = state.tap && state.tap.channelPdaBase58 === channelQuery
            ? `unopened off-chain voucher ready (local seq=${state.tap.seq}, cum_fee=${state.tap.cumFee})`
            : "account not opened on-chain yet";
          channelLookup = { kind: "Unopened", pubkey: channelQuery, summary: `${channelQuery.slice(0, 10)}… | ${offChain}` };
        }
      }

      state.devnet = { synced: true, slot, genesis, programId, counts, accounts: decoded, channelLookup, error: null };
      set("devnet-slot", slot.toLocaleString("en-US"));
      set("devnet-configs-models", `${counts.ProtocolConfig} / ${counts.ModelRecord}`);
      set("devnet-operators", `${counts.OperatorBond} bonded (${counts.SlashedMarker} slashed)`);
      set("devnet-channels", `${counts.Channel} open`);
      const lines = decoded.map((d) => `• [${d.kind}] ${d.summary}`);
      if (channelLookup) {
        let deltaNote = "";
        if (channelLookup.kind === "Channel" && state.tap && state.tap.channelPdaBase58 === channelQuery) {
          const unpaid = Math.max(0, state.tap.cumFee - channelLookup.settledCumFee);
          deltaNote = ` | studio off-chain seq=${state.tap.seq} unpaid_delta=${unpaid}`;
        }
        lines.push(`→ [Lookup] ${channelLookup.summary}${deltaNote}`);
      }
      set("devnet-log", lines.join("\n") || "0 program accounts found.");
      set("devnet-status", `Synced ${decoded.length} live account(s) on ${programId.slice(0, 10)}… at slot ${slot.toLocaleString("en-US")} (genesis ${genesis.slice(0, 10)}…).`);
    } catch (err) {
      state.devnet = { synced: false, slot: null, genesis: null, counts: null, accounts: [], channelLookup: null, error: String(err.message || err) };
      set("devnet-status", `Devnet RPC unreachable (${err.message || err}); local WASM prover & verifier remain active.`);
    }
  }

  $("studio-tap").addEventListener("click", () => run("1-tap login", oneTapLogin));
  $("studio-create").addEventListener("click", () => run("create", createPasskey));
  $("studio-prove").addEventListener("click", () => run("prove", signAndProve));
  $("studio-clear-mem").addEventListener("click", () => run("clear memory", clearWasmMemory));
  $("studio-verify-bundle").addEventListener("click", () => run("verify bundle", reverifyExportedBundle));
  $("studio-copy-bundle").addEventListener("click", copyExportedBundle);
  $("studio-download-bundle").addEventListener("click", downloadExportedBundle);
  $("studio-tamper-proof").addEventListener("click", () => run("tamper", () => tamper("proof")));
  $("studio-tamper-challenge").addEventListener("click", () => run("tamper", () => tamper("challenge")));
  $("devnet-sync-btn").addEventListener("click", syncSolanaDevnet);
  $("devnet-use-studio-pda").addEventListener("click", () => {
    if (state.tap && state.tap.channelPdaBase58) {
      $("devnet-channel-pda").value = state.tap.channelPdaBase58;
    }
  });
  window.addEventListener("error", (e) => state.errors.push(e.message));
  busy(true);
})();
