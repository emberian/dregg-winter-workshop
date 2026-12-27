// SPDX-License-Identifier: AGPL-3.0-or-later
// Recording-mode adapters for praod-check.mjs. No signing key or node.
import { createSignal } from "solid-js";
import { render } from "solid-js/web";
import { Optimize } from "../src/views/optimize";
import { schedulePayment } from "../wallet-ext/src/praod";
import { Ledger } from "../wallet-ext/src/ledger";
import { Node } from "../wallet-ext/src/node";

// Cross a slot boundary during proof preparation and again in the wallet.
// Simulate 116 seconds of work under two cadences, then an idle ledger.
for (const elapsed of [58n, 23n, 0n]) {
  let slot = 71n, built = 0;
  const next = async () => slot;
  const plan = await schedulePayment(next, async target => {
    slot += elapsed; built++;
    return { slot: BigInt(target), salt: "same move" };
  }, async () => { slot++; });
  if (elapsed) slot++;
  const ready = await plan.at(String(slot));
  if (ready.slot !== slot || built !== (elapsed ? 2 : 1)) throw new Error("stale proof or redundant work");
}

const owner = "03".repeat(32);
const lists = new Map();
const [state, setState] = createSignal();
const node = new Node(location.origin + "/node");
const poll = window.poll = async () => setState(await node.state());
await poll();
const wallet = {
  account: { publicKey: owner }, oneTimeKey: async () => owner, lists: () => lists,
  network: async () => ({ proved: true, oneTime: true, sequencer: node.url, rpc: location.origin }),
  approve: async ({update}) => {
    if (!update.what.fund && !update.what.earn || update.fee !== 0n) throw new Error("Unexpected approval");
    return { change: null, from: owner, auth: ["ab"], tx: "08".repeat(32), until: "99" };
  },
  core: { call: x => {
    if (x.accountAt) return owner;
    if (x.verifyAccount) return { mine: true, plain: false, lamports: "10000000", nonce: "0", commitment: "01" + "00".repeat(49), under: owner };
    if (x.verifyBatch) return { seq: state().batches };
    throw new Error("Unexpected wallet call");
  } },
};
const ledger = new Ledger(wallet, {});
const session = { ledger: () => ledger, me: () => wallet.account, waits: () => false, actEntry: async f => {
  const entry = await f(ledger);
  await poll();
  return entry;
} };
const chain = { state, runs: () => ({ proved: true, provenTreasuries: true }), status: () => ({ settled_by: "proof" }) };
const [at, setAt] = createSignal(location.hash.split("/")[3] ?? "");
window.onhashchange = () => setAt(location.hash.split("/")[3] ?? "");
render(() => <Optimize chain={chain} session={session} at={at()} />, document.querySelector("main"));
