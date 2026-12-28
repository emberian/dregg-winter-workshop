// SPDX-License-Identifier: AGPL-3.0-or-later
// What a stranger met on 2026-12-27: an old account called new after a reload, a balance that cannot be withdrawn whole, a swap told in raw units.
import assert from "node:assert/strict";
import test from "node:test";
import { plainly } from "../src/format.ts";
import { orderProgress, pendingProof, settledRange, settlementProgress } from "../src/lib/settlement_progress.ts";
import { PAYMENT_FEE, addressGate, mostOut, swapPrivacySummary } from "../src/lib/own_account.ts";
import { settledSwap } from "../wallet-ext/src/ledger.ts";
import { draw } from "../wallet-ext/src/ui.ts";

const storage = () => { const m = new Map(); return { getItem: k => m.get(k) ?? null, setItem: (k, v) => { m.set(k, v); } }; };
const V = { vault: "v", instance: "i" };
const vaultAt = seq => batch => settlementProgress(batch, { vault: { seq } }, true);

test("an address that was settled once stays given out after a reload into an unsettled batch", () => {
  const kept = storage();
  assert.equal(addressGate(kept, V, "a", 97, vaultAt(97)).done, false);
  assert.equal(addressGate(kept, V, "a", 97, vaultAt(98)).done, true);
  // The reload reads the account at the newest batch, which Solana has not settled.
  assert.equal(addressGate(kept, V, "a", 107, vaultAt(106)).done, true);
  // Another wallet and another vault are not that account.
  assert.equal(addressGate(kept, V, "b", 107, vaultAt(106)).done, false);
  assert.equal(addressGate(kept, { ...V, vault: "w" }, "a", 107, vaultAt(106)).done, false);
  assert.equal(addressGate(kept, V, "b", undefined, vaultAt(200)).done, false);
  assert.equal(addressGate(kept, { ...V, instance: "j" }, "a", 107, vaultAt(106)).done, false);
  assert.equal(addressGate(kept, undefined, "a", 1, vaultAt(200)).done, false);
});

test("a browser that keeps nothing still learns that the address is settled", () => {
  const none = { getItem() { throw new Error("denied"); }, setItem() { throw new Error("full"); } };
  assert.equal(addressGate(none, V, "a", 97, vaultAt(98)).done, true);
  assert.equal(addressGate(none, V, "a", 97, vaultAt(97)).done, false);
});

test("what can be withdrawn leaves the fee, and never less than nothing", () => {
  assert.equal(mostOut(139_940_017n), 139_935_017n);
  assert.equal(mostOut(PAYMENT_FEE), 0n);
  assert.equal(mostOut(0n), 0n);
});

test("a settled swap is told in SOL and in the token, with what came back", () => {
  const buy = plainly(settledSwap(false, "7777", 50_000_000n, 10_485_760n, 26_007_680n), "7777");
  assert.match(buy, /^You got 10\.48576 tUSD for 0\.02399232 SOL\. 0\.02600768 SOL were not traded/);
  const sell = plainly(settledSwap(true, "7777", 10_485_760n, 12_027_400n, 7_331_840n), "7777");
  assert.match(sell, /^You got 0\.0120274 SOL for 3\.15392 tUSD\. 7\.33184 tUSD were not traded/);
  assert.doesNotMatch(plainly(settledSwap(true, "7777", 1_048_576n, 4_000_000n, 0n), "7777"), /came back/);
  assert.match(plainly(settledSwap(false, "7777", 5n, 0n, 5n), "7777"), /^Nothing was traded/);
});

test("overview swap summary never claims only the sum is opened unless exit.legs is false", () => {
  const told = swapPrivacySummary(true);
  assert.match(told, /producers read yours/);
  assert.doesNotMatch(told, /Only the sum of the orders is opened/);
  const sealed = swapPrivacySummary(false);
  assert.match(sealed, /Only the sum of the orders is opened/);
  const loading = swapPrivacySummary(undefined);
  assert.match(loading, /Everybody in a batch gets one price/);
  assert.doesNotMatch(loading, /Only the sum of the orders is opened/);
});

function fakeDom() {
  const make = tag => {
    const node = {
      tagName: tag.toUpperCase(),
      className: "",
      textContent: "",
      children: [],
      append(...items) {
        for (const item of items) if (item !== "") this.children.push(item);
      },
      replaceChildren(...items) {
        this.children = [];
        this.append(...items);
      },
      addEventListener() {},
      setAttribute() {},
    };
    return node;
  };
  return { createElement: make };
}

test("long wallet dialogs keep their action row pinned with row answer", () => {
  const prev = globalThis.document;
  globalThis.document = fakeDom();
  try {
    const line = { attempt: async () => ({}), decide: async () => {} };
    const review = { title: "Private swap", shown: "ab".repeat(32), refused: null, effects: [{ level: "pay", label: "Give", text: "0.05 SOL" }] };

    const approvedRoot = globalThis.document.createElement("main");
    draw(approvedRoot, "intent", { origin: "https://example.test", review, network: "Devnet" }, line);
    assert.equal(approvedRoot.children.at(-1)?.className, "row answer");

    const refusedRoot = globalThis.document.createElement("main");
    draw(refusedRoot, "intent", { origin: "https://example.test", review: { ...review, refused: "unknown action" }, network: "Devnet" }, line);
    assert.equal(refusedRoot.children.at(-1)?.className, "row answer");

    const pinRoot = globalThis.document.createElement("main");
    draw(pinRoot, "network", { diff: [{ field: "name", from: null, to: "Devnet" }], anchor: { epoch: 1, quorum: 3, committeeSize: 4 } }, line);
    assert.equal(pinRoot.children.at(-1)?.className, "row answer");

    const changeRoot = globalThis.document.createElement("main");
    draw(changeRoot, "network", { diff: [{ field: "name", from: "Old", to: "New" }], anchor: { epoch: 2, quorum: 3, committeeSize: 4 } }, line);
    assert.equal(changeRoot.children.at(-1)?.className, "row answer");

    const discRoot = globalThis.document.createElement("main");
    draw(discRoot, "disclosure", { origin: "https://example.test", notes: [{ commitment: "11".repeat(32), leafIndex: 0, amount: "100", asset: "0".repeat(64), innocent: false }] }, line);
    assert.equal(discRoot.children.at(-1)?.className, "row answer");
  } finally {
    if (prev === undefined) delete globalThis.document;
    else globalThis.document = prev;
  }
});

test("proof work describes a wait and only the vault advances settlement", () => {
  const job = { what: "span", first: 9, last: 11, provers: [0], for_ms: 59000 };
  const at = (n, v, proving = [job], online = true) => settlementProgress(n, { vault: v, proving }, online);
  const vault = { seq: 9, frozen: false };
  assert.deepEqual(at(9, vault), { done: false, progress: "Proof in progress" });
  assert.equal(at(10, vault).progress, "Proof in progress · 1 earlier batch pending");
  assert.equal(at(11, vault).progress, "Proof in progress · 2 earlier batches pending");
  assert.equal(at(12, vault).progress, "Awaiting settlement · 3 earlier batches pending");
  assert.equal(at(9, vault, []).progress, "Awaiting settlement");
  assert.equal(at(9, vault, [{ ...job, provers: [] }]).progress, "Awaiting settlement");
  assert.equal(at(9, { ...vault, frozen: true }).progress, "Vault frozen");
  assert.equal(at(9, vault, [job], false).progress, "Settlement status unavailable");
  assert.equal(at(8, vault, [], false).done, true);
  assert.equal(at(11, { seq: 12 }).done, true);
  assert.equal(at(0, { seq: 0 }).done, false);
  for (const bad of [null, { seq: "10" }, { seq: Infinity }, { seq: -1 }, { seq: 11.5 }]) {
    assert.deepEqual(at(9, bad), { done: false, progress: "Settlement status unavailable" });
  }
  assert.equal(at(Number.MAX_SAFE_INTEGER + 1, vault).done, false);
});

test("a proof request can become active and disappear without settling the batch", () => {
  const task = { what: "span", first: 10, last: 12 };
  const status = { vault: { seq: 10 }, to_prove: [task] };
  const read = () => settlementProgress(12, status, true);
  assert.deepEqual(read(), { done: false, progress: "Proof requested · 2 earlier batches pending" });
  assert.equal(settlementProgress(13, status, true).progress, "Awaiting settlement · 3 earlier batches pending");
  status.proving = [{ ...task, provers: [0] }];
  assert.deepEqual(read(), { done: false, progress: "Proof in progress · 2 earlier batches pending" });
  status.proving = [{ ...task, provers: [] }];
  assert.equal(read().progress, "Proof requested · 2 earlier batches pending");
  status.to_prove = [];
  assert.deepEqual(read(), { done: false, progress: "Awaiting settlement · 2 earlier batches pending" });
  status.vault.seq = 13;
  assert.equal(read().done, true);
});

test("a jump in the settlement cursor reports all newly observed batches", () => {
  assert.deepEqual(settledRange(0, 1), { text: "Solana settled batch 0", seq: 0 });
  assert.deepEqual(settledRange(10, 13), { text: "Solana settled batches 10–12", seq: 12 });
  for (const pair of [[undefined, 10], [10, undefined], [12, 10], [10, 10], [0, Infinity], [-1, 3]]) {
    assert.equal(settledRange(...pair), undefined);
  }
});

test("a long earlier proof explains the queue without claiming the next account is in it", () => {
  const job = { what: "child", first: 24, last: 24, provers: [0], for_ms: 831108 };
  const status = { vault: { seq: 24, frozen: false }, proving: [job] };
  assert.deepEqual(pendingProof(status, true), { seq: 24, minutes: 13 });
  assert.equal(settlementProgress(24, status, true).progress, "Proof in progress for 13 min");
  assert.deepEqual(settlementProgress(25, status, true), {
    done: false, progress: "Awaiting settlement · Proving batch 24 for 13 min",
  });
  assert.equal(pendingProof(status, false), undefined);
  assert.equal(pendingProof({ ...status, vault: { seq: 24, frozen: true } }, true), undefined);
  for (const change of [{ for_ms: null }, { for_ms: "120000" }, { for_ms: 59999 }, { for_ms: Infinity },
    { provers: [] }, { provers: [-1] }, { last: 23 }, { first: 25, last: 25 }])
    assert.equal(pendingProof({ ...status, proving: [{ ...job, ...change }] }, true), undefined);
  status.vault.seq++;
  assert.equal(pendingProof(status, true), undefined);
  assert.equal(settlementProgress(24, status, true).done, true);
});

test("a public order still needs its own receipt after the batch settles", () => {
  const final = { done: true, progress: "Settled" };
  const pending = { done: false, progress: "Proof requested" };
  assert.deepEqual(orderProgress(pending, {}), pending);
  assert.deepEqual(orderProgress(final), final);
  for (const receipt of [{}, { settled: false }, { settled: "false" }])
    assert.deepEqual(orderProgress(final, receipt), { done: false, progress: "Waiting for the wallet to verify this order" });
  assert.deepEqual(orderProgress(pending, { settled: true }), final);
});
