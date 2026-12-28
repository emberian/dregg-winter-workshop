// SPDX-License-Identifier: AGPL-3.0-or-later
// Browser checks shared by the extension and the embedded wallet.
import assert from "node:assert/strict";
import { swapAnswer } from "./swap-observer.mjs";
export { swapAnswer };
import { generateKeyPairSync, sign } from "node:crypto";
import { base58, units } from "../wallet-ext/src/wire.ts";
import { statSync } from "node:fs";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { setTimeout as delay } from "node:timers/promises";

// At localnet genesis a buy costs 4,725,760 lamports per lot. At this
// budget, the 16/18 limit in the split editor still asks for just one lot.
export const DEMO_BUY_SOL = "0.005";

export function noteTotal(notes, unit) {
  let total = 0n;
  for (const line of notes) if (line.endsWith(" " + unit)) {
    const n = units(line.slice(0, -unit.length).trim().replaceAll(",", ""), unit === "SOL" ? 9 : 6);
    assert.notEqual(n, undefined, "unreadable note amount");
    total += n;
  }
  return total;
}

export function reviewPrivateBuy(review, quote, asset) {
  const line = /^([\d.]+)\s+tUSD\b/.exec(quote.replaceAll(",", ""));
  const minimum = line && units(line[1], 6);
  assert.ok(minimum > 0n, "missing quoted minimum payout");
  assert.match(review, /^Submit a shielded flow order/);
  assert.match(review, /Gives at most\s+0\.005 SOL, of a shielded note/);
  const terms = /For at least\s+(\d+) base units of asset (\d+)\b/.exec(review);
  assert.equal(terms?.[2], asset, "wallet is asking for a different asset");
  assert.equal(terms[1], String(minimum), "wallet minimum differs from the quote");
  return minimum;
}

// LiteSVM loads the vault and the private-note verifier as separate programs.
// A packaged demo keeps them together. A source build gives each crate a
// deploy directory. An explicitly pinned verifier must never be substituted.
export function localProofEnv(program = process.env.SOLANA_SQUARED_SBF_SO, env = process.env) {
  const named = env.DSIG_SOLANA_SBF_SO;
  const candidates = named ? [resolve(named)] : [
    ...(program ? [resolve(dirname(program), "dsig_solana_sbf.so")] : []),
    fileURLToPath(new URL("../../../dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so", import.meta.url)),
  ];
  for (const file of candidates) {
    const st = statSync(file, { throwIfNoEntry: false });
    if (st?.isFile() && st.size > 0) return { ...env, DSIG_SOLANA_SBF_SO: file };
  }
  if (named) throw new Error("DSIG_SOLANA_SBF_SO does not name a nonempty program: " + named);
  // A custody manifest may not need an additional program. Let the node
  // decide from its actual manifest.
  return env;
}

export async function getJson(url, init) {
  const r = await fetch(url, { cache: "no-store", signal: AbortSignal.timeout(15_000), ...init });
  const body = await r.json().catch(() => { throw new Error(url + ": HTTP " + r.status + " without JSON"); });
  if (!r.ok || body.error) throw new Error(url + ": HTTP " + r.status + " " + (body.error?.message ?? body.error ?? ""));
  return body.ok ?? body.result ?? body;
}

/** Exercise a page built for either a standalone node or a front with
 * its node mounted at /node. Let the server handle the actual assets. */
export async function recordNode(page, origin, answer) {
  await page.routeWebSocket(/.*/, () => {});
  await page.route(url => url.origin !== origin || url.pathname === "/networks" || url.pathname.startsWith("/node/"), route => {
    const request = route.request(), url = new URL(request.url());
    const path = url.origin === origin ? url.pathname.slice("/node".length) : url.pathname;
    const body = url.origin === origin && url.pathname === "/networks" ? { ok: [] }
      : answer ? { ok: answer(path, request.postData()) } : { error: "no node in this check" };
    return route.fulfill({ status: 200, contentType: "application/json", body: JSON.stringify(body) });
  });
}

// A page asks its server for the site's networks, and a node at an address of this machine whether it is a relay gateway.
// A node or a front that is neither says 404, and Chromium writes each such answer to the console as well.
export function optionalLook(url) {
  try { const path = new URL(url).pathname; return path === "/networks" || path.endsWith("/relays"); } catch { return false; }
}
// The console's own line for such an answer. Any status but 404 is still seen as a response.
export const optionalLine = m => /^Failed to load resource/.test(m.text()) && optionalLook(m.location().url);

/** Every answer of a page's servers that refuses something, as "path status: what it said", without the looks that may find nothing. */
export function refusals(page) {
  const all = [];
  page.on("response", async r => {
    if (r.status() < 400 || (r.status() === 404 && optionalLook(r.url()))) return;
    all.push(`${new URL(r.url()).pathname} ${r.status()}: ${(await r.text().catch(() => "")).slice(0, 300)}`);
  });
  return all;
}
/** What a node may refuse of what the page sent, and the wallet then does again by itself: a signature is for one batch and one state of the account, and others may close that
 *  batch first; one address may be sending too much at once; a node may be a batch behind in what it shows. */
export const doneAgain = refusal => /\/market 400: .*(signature|closed|a nullifier's insertion)|\/(submit|improve) 400: .*(signature|not the lane of batch|locked without it: seal it for the next)| 429: .*sending too much at once| 400: .*does not have the state of this ledger yet: ask again|\/next 503: .*the sequencer does not say which batch is next|\/slot-keys 400: .*ask again when it is locked/.test(refusal);

/** For `addInitScript`: the wallet in the page asks in a dialog under a closed shadow root, which a script has to read and answer as the visitor does. */
export function openDialogs() {
  const attach = Element.prototype.attachShadow;
  Element.prototype.attachShadow = function (o) { return attach.call(this, { ...o, mode: "open" }); };
}

async function poll(label, timeout, query) {
  const end = Date.now() + timeout;
  let last;
  do {
    try {
      const result = await query();
      if (result) return result;
    } catch (err) {
      if (err instanceof assert.AssertionError) throw err;
      last = err.message;
    }
    await delay(750);
  } while (Date.now() < end);
  throw new Error(label + " timed out after " + timeout / 1000 + " s" + (last ? ": " + last : ""));
}

// A local proof network exposes its funded public faucet separately from
// the node's private note faucet. Mirror the front's routing in Vite.
export function localProxy(node, faucetPort) {
  const rewrite = path => path.slice("/node".length);
  return {
    "/node/faucet": { target: "http://127.0.0.1:" + faucetPort, rewrite },
    "/node": { target: node, rewrite, ws: true },
  };
}

// A node running the ledger directly can also report settledBy=proof.
// Require the sealed venues key or the exact custody circuit the caller pinned.
export function proofNetwork(net, manifest, status, batchCircuit) {
  assert.equal(net.settledBy, "proof", "the node must settle by proof");
  assert.ok(net.vault && manifest.vault_address_hex === net.vault, "manifest for a different vault");
  assert.equal(manifest.execution?.mode, "l1-zk-proof");
  if (batchCircuit === undefined) {
    assert.match(manifest.execution.room ?? "", /^venues:(?!0{64}$)[0-9a-f]{64}$/, "expected the sealed venues room");
  } else {
    assert.match(batchCircuit, /^(?!0{64}$)[0-9a-f]{64}$/, "expected a nonzero batch circuit");
    assert.equal(manifest.execution.room, "custody:" + batchCircuit, "wrong custody room");
    assert.deepEqual(manifest.custody?.batch_circuit, [...Buffer.from(batchCircuit, "hex")], "wrong custody verifier circuit");
  }
  assert.equal(status.settled_by, "proof", "the node's status must agree with the manifest");
}

export async function readyNode(site, explicit, timeout = 90_000, requireFlow = false, batchCircuit) {
  const url = (explicit || site.replace(/\/+$/, "") + "/node").replace(/\/+$/, "");
  return poll("proof settlement at " + url, timeout, async () => {
    const [net, manifest, status, state] = await Promise.all(
      ["/network", "/manifest", "/status", "/state"].map(path => getJson(url + path)));
    proofNetwork(net, manifest, status, batchCircuit);
    if (!(BigInt(state.batches) > 0n)) throw new Error("waiting for the first certified batch");
    if (!(BigInt(status.l1_seq ?? 0) > 0n)) throw new Error("waiting for the first settled batch");
    if (requireFlow) {
      if (!net.flow?.epochKey || net.flow.keeper !== "sequencer") throw new Error("missing pinned keeper");
      if (!state.of?.account || !(BigInt(state.pool?.lamports) > 0n && BigInt(state.pool.tokens) > 0n)) throw new Error("unfunded pool");
      if (!manifest.custody && !/^(?!0{64})[0-9a-f]{64}$/.test(manifest.genesis_pool?.exit_verifier_hex ?? "")) {
        throw new Error("the manifest names neither custody programs nor an exit verifier");
      }
    }
    return url;
  });
}

// The status gives the next unsettled sequence. A state with N batches
// includes the batch numbered N - 1.
export async function waitForSettlement(url, batches, timeout = 300_000) {
  const count = BigInt(batches);
  assert.ok(count > 0n, "no batch to settle");
  await poll("L1 to settle through batch " + (count - 1n), timeout, async () => {
    const status = await getJson(url + "/status");
    assert.equal(status.settled_by, "proof", "settlement mode changed");
    return BigInt(status.l1_seq ?? 0) >= count;
  });
}

// A browser can lose its receipt after submission. The shared localnet's
// only prover may still be working on that batch when the next visitor
// asks for an account. Run after contexts close, preserving the failed test.
export function failedJourneyCleanup(env, timeout) {
  const site = "http://localhost:" + (Number(env.DEMO_BASE) + 90);
  const url = env.DEMO_NODE;
  if (env.DEMO_ONLY || !env.DEMO_NET_DIR || env.DEMO_SITE !== site || url !== site + "/node") return () => {};
  let waitedAt;
  return t => t.after(async () => {
    try {
      const status = await getJson(url + "/status", { redirect: "error" });
      assert.equal(status.settled_by, "proof", "settlement mode changed");
      const { certified_seq: last, l1_seq: next } = status;
      assert.ok(Number.isSafeInteger(last) && last >= 0 && Number.isSafeInteger(next) && next >= 0, "missing batch positions");
      // Snapshot the last certificate once. Do not chase the maker or
      // charge each subsequent failure for the same stalled L1 position.
      if (next > last || next === waitedAt) return;
      waitedAt = next;
      t.diagnostic("Failed journey left certified batches " + next + " through " + last + " awaiting L1");
      await waitForSettlement(url, BigInt(last) + 1n, timeout);
      t.diagnostic("L1 settled through batch " + last);
    } catch (e) {
      t.diagnostic("Settlement cleanup after failure: " + e.message);
    }
  });
}

// Solid changes the accessible name while busy and after a payment. Keep
// the actual sibling so a renamed or disabled button cannot hide the result.
export async function clickOutcome(button, timeout) {
  const out = await button.locator("xpath=../p[@data-is]").elementHandle({ timeout });
  // A repeat click can have exactly the same receipt text. Require a new
  // transition even when the entire busy interval fits between two polls.
  const changed = await out.evaluateHandle(el => {
    const state = { busy: false, observer: new MutationObserver(records => {
      if (el.dataset.is === "busy" || records.some(r => r.oldValue === "busy")) state.busy = true;
    }) };
    state.observer.observe(el, { attributes: true, attributeOldValue: true, attributeFilter: ["data-is"] });
    return state;
  });
  try {
    await button.click();
    const end = Date.now() + timeout;
    while (Date.now() < end) {
      const result = await out.evaluate(el => ({ is: el.dataset.is, text: el.innerText.trim(), attached: el.isConnected }));
      if (!result.attached) throw new Error("Action outcome detached before completion");
      if (["done", "failed", "unconfirmed"].includes(result.is) && await changed.evaluate(s => s.busy)) return result;
      await delay(120);
    }
    throw new Error("Timed out waiting for " + button);
  } finally {
    await changed.evaluate(s => s.observer.disconnect()).catch(() => {});
    await changed.dispose();
    await out.dispose();
  }
}

export async function fundedAccount(page, network, minimum, timeout) {
  const balance = page.getByRole("region", { name: network.name, exact: true }).locator("p.balance");
  const error = page.locator("main [data-is=failed], main [role=alert]").first();
  const end = Date.now() + timeout;
  while (Date.now() < end) {
    if (await error.isVisible()) throw new Error("Account opening: " + await error.innerText());
    const text = (await balance.allInnerTexts()).join("").replaceAll(",", "");
    if (/^[0-9.]+\s*SOL$/.test(text) && Number.parseFloat(text) >= minimum) return;
    await delay(150);
  }
  throw new Error("The public account did not receive " + minimum + " SOL");
}

// Spend::to_bytes starts with a root, two nullifiers and three commitments.
// The first input is the wallet's note. The first output funds the escrow.
export function flowEvidence(packet, receipt, epochKey, collection) {
  assert.ok(packet?.flowCiphertext && packet.flowAdmit && packet.spend, "missing Flow ciphertext, admission or spend");
  assert.ok(packet.epochKey === epochKey, "order used a different epoch key");
  for (const field of ["spend", "flowAdmit", "flowCiphertext"]) {
    const hex = packet[field];
    assert.ok(typeof hex === "string" && hex.length % 2 === 0 && /^[a-f0-9]+$/i.test(hex), "invalid " + field);
  }
  assert.ok(packet.spend.length > 384 && packet.spend.slice(192, 256) === packet.payout?.commitment, "wrong escrow commitment");
  if (collection) {
    const { request, payout } = collection;
    const allowed = ["venueId", "epochKey", "until", "spend", "flowCiphertext", "flowAdmit", "payout", "change", "admission", "crowd"];
    assert.ok(Object.keys(packet).every(k => allowed.includes(k)), "unexpected owner order field");
    assert.deepEqual(Object.keys(request).sort(), ["escrowCm", "goodsRecord", "moneyRecord", "proof"], "unexpected collection field");
    assert.ok(receipt.pendingSelfSettle && !receipt.waits && receipt.escrowCm === packet.payout.commitment, "unexpected pending order");
    assert.ok(request.escrowCm === receipt.escrowCm && request.proof && payout.money === request.moneyRecord?.commitment
      && payout.goods === request.goodsRecord?.commitment, "collection did not pay this escrow");
    receipt = payout;
  } else {
    assert.ok(packet.keeperCap && !receipt.pendingSelfSettle, "missing keeper capability or deferred payout");
  }
  assert.ok(!receipt.waits && receipt.money && receipt.goods && receipt.money !== receipt.goods, "no matching payout pair; seed a crossing maker before this run");
  return { input: packet.spend.slice(64, 128), money: receipt.money, goods: receipt.goods };
}

export async function checkClearing(response, url, before, network, timeout, owner) {
  const body = await swapAnswer(response, url, network.vault, timeout, true);
  const epochKey = network.flow.epochKey;
  let collection;
  if (body.ok.pendingSelfSettle && owner) {
    const reply = await owner();
    const result = await reply.json();
    if (!reply.ok() || !result.ok) throw new Error("POST /flow-settle: " + (result.error ?? reply.status()));
    collection = { request: reply.request().postDataJSON(), payout: result.ok };
  }
  const { input, money, goods } = flowEvidence(response.request().postDataJSON(), body.ok, epochKey, collection);
  assert.ok(!before.of.spent.includes(input) && ![money, goods].some(c => before.of.leaves.includes(c)), "replayed spend or payout");
  const seq = await poll("the wallet's nullifier and both payout notes in a fresh clearing batch", timeout, async () => {
    const state = await getJson(url + "/state");
    const c = state.cleared;
    if (c && Number(c.filled) >= 2 && BigInt(c.amount) > 0n && BigInt(c.seq) >= BigInt(before.batches)
        && state.of.spent.includes(input) && [money, goods].every(cm => state.of.leaves.includes(cm))) {
      // The desk retains only its latest clearing. Wait for the entire
      // observed state to settle even if a later trade already cleared.
      return BigInt(state.batches);
    }
  });
  await waitForSettlement(url, seq, timeout);
}

// Arm immediately before the click. Ignore responses from earlier requests
// even when one of those requests is still in flight.
// The embedded wallet can collect as soon as it sees the clearing. Listen
// before submission, even if the UI has not displayed the first receipt yet.
export function observeCollection(context, nodeUrl, timeout, collect) {
  let request;
  const start = req => {
    if (req.method() === "POST" && req.url() === nodeUrl + "/flow-settle") {
      request = req;
      context.off("request", start);
    }
  };
  context.on("request", start);
  return async () => {
    try {
      if (collect) await collect();
      return await poll("owner payout proof", timeout, () => request?.response());
    } finally { context.off("request", start); }
  };
}

export function observeSwap(context, nodeUrl) {
  let request;
  function start(req) {
    if (req.method() === "POST" && [nodeUrl + "/swap", nodeUrl + "/swap/keeper"].includes(req.url())) {
      request = req;
      context.off("request", start);
    }
  }
  context.on("request", start);
  // `wait`: how long the wallet may still take to send it, which proves an order before it does.
  return async (wait = 0) => {
    for (const end = Date.now() + wait; !request && Date.now() < end;) await delay(250);
    context.off("request", start);
    if (!request) throw new Error("The wallet did not submit to " + nodeUrl + "/swap" + (wait ? ` in ${wait / 1000} s` : ""));
    return (await request.response()) ?? { request: () => request, status: () => 0, json: async () => null };
  };
}

/** A key of a Solana wallet, which stays out of the page: the page gets signatures. */
export function solanaKey() {
  const k = generateKeyPairSync("ed25519").privateKey, publicKey = Buffer.from(k.export({ format: "jwk" }).x, "base64url"), address = base58(publicKey.toString("hex"));
  return { publicKey, address, sign: m => sign(null, m, k) };
}
/** Runs in the page, before its own scripts or at any time after: a Solana wallet that announces itself by the Wallet Standard, as Phantom does. */
export function announce({ address, publicKey }) {
  const bytes = h => Uint8Array.from(h.match(/../g), x => parseInt(x, 16)), hex = b => Array.from(b, x => x.toString(16).padStart(2, "0")).join("");
  const account = Object.freeze({ address, publicKey: bytes(publicKey), chains: ["solana:devnet"], features: ["solana:signTransaction", "solana:signMessage"] });
  let accounts = [];
  const wallet = Object.freeze({ version: "1.0.0", name: "Stand-in", icon: "data:image/svg+xml;base64," + btoa('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 8 8"><rect width="8" height="8" fill="#5b6ee1"/></svg>'), chains: ["solana:devnet"], get accounts() { return accounts; }, features: {
    "standard:connect": { version: "1.0.0", connect: async i => { if (!i?.silent) accounts = [account]; return { accounts }; } },
    "standard:events": { version: "1.0.0", on: () => () => {} },
    "solana:signMessage": { version: "1.1.0", signMessage: async (...all) => Promise.all(all.map(async i => ({ signedMessage: i.message, signature: bytes(await window.standInSigns(hex(i.message))) }))) },
    "solana:signTransaction": { version: "1.0.0", supportedTransactionVersions: ["legacy", 0], signTransaction: async (...all) => Promise.all(all.map(async i => {
      const t = new Uint8Array(i.transaction); t.set(bytes(await window.standInSigns(hex(t.subarray(65)))), 1); return { signedTransaction: t }; })) } } });
  const register = api => api.register(wallet);
  addEventListener("wallet-standard:app-ready", e => register(e.detail));
  dispatchEvent(new CustomEvent("wallet-standard:register-wallet", { detail: register }));
}
