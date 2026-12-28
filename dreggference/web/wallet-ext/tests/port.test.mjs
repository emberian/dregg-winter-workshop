// SPDX-License-Identifier: AGPL-3.0-or-later
// A wallet of three devices in three browsers. A node is played, and so is each browser's wallet: it signs what `port.ts` asks and keeps count, as `wallet.ts` and the
// module do (`wallet-wasm/tests/port.rs` has the module itself). `node --test wallet-ext/tests/`
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { test } from "node:test";
import { FEE, FIRST, Missed, NEEDS, Ports, after, allowance, readTurnText, readWalletText, termsOf, turnText, walletText } from "../src/port.ts";
import { portLeft } from "../src/frozen-port.ts";
import { backupOf } from "../src/vault.ts";
import { Wallet } from "../src/wallet.ts";

const h = (n, x = "11") => x.repeat(n);
const digest = v => createHash("sha256").update(JSON.stringify(v)).digest("hex");
const network = { name: "Test", rpc: "http://127.0.0.1:1", sequencer: "http://127.0.0.1:2", bridge: h(32), vault: h(32), chain: h(50), instance: h(32), anchor: h(156), solana: null, programs: [], oneTime: true, notes: false };
// PAYEE, as people write it.
const base58 = () => "LbUiWL3xVV8hTFYBVdbTNrpDo41NKS6o3LHHuDzjfcY";
const PAYEE = "05".repeat(32), SIG = n => String(n).repeat(2 * 4440).slice(0, 2 * 4440);
const sol = n => BigInt(Math.round(n * 1e9));
const opening = (slot, frozenUntil, spent, times, amounts) => ({ wallet: "00".repeat(32), slot: String(slot), frozenUntil: String(frozenUntil), spent: String(spent), times: times.map(String), amounts: amounts.map(String) });
const words = hex => [0, 1, 2, 3].map(i => BigInt("0x" + hex.slice(16 * i, 16 * i + 16).match(/../g).reverse().join("")).toString());

/** A node with one ledger: the slot of the batch that it makes now, and the accounts under keys of programs. */
function node() {
  const net = { slot: 7n, programCalls: true, accounts: new Map(), proofs: new Map(), bodies: [], wrongProof: false };
  globalThis.fetch = async (url, init) => {
    const { pathname } = new URL(url), say = ok => new Response(JSON.stringify({ ok })), no = error => new Response(JSON.stringify({ error }), { status: 400 });
    if (pathname === "/network") return say({ programCalls: net.programCalls });
    if (pathname === "/next") return say({ seq: net.seq ?? "4", slot: String(net.slot) });
    if (pathname.startsWith("/light/account/")) return say(net.accounts.has(pathname.split("/").pop()) ? { package_hex: "00", owner_hex: null, data_hex: null, number: "0", escape: { self: null, port: pathname.split("/").pop() } } : null);
    // Numbers as the node reads them: digits, of any length.
    const text = init.body, body = JSON.parse(text.replace(/:(\d+)([,}])/g, ':"$1"$2').replace(/([[,])(\d+)(?=[,\]])/g, '$1"$2"'));
    net.bodies.push(text);
    if (pathname === "/submit" && body.kind === "create_account") {
      const made = { key: body.vk.join(), commitment: body.commitment.join(), nonce: 0n, lamports: 0n };
      net.accounts.set(digest([made.key, made.commitment]), made);
      return say({ seq: 3, promised: true });
    }
    if (pathname === "/custody/port/prove") {
      const before = net.accounts.get(body.account_hex);
      if (!before || body.signatures_hex.filter(Boolean).length < NEEDS[body.tier]) return no("the wallet's port refuses this turn: its devices did not sign it, or it is past a cap, or the wallet is frozen");
      const turn = { slot: body.slot, tier: body.tier, debit: body.debit, fee: body.fee }, o = body.before;
      const next = after(net.terms, { wallet: o.wallet_hex, slot: o.slot, frozenUntil: o.frozen_until, spent: o.spent, times: o.times, amounts: o.amounts }, turn);
      const call = { account_hex: body.account_hex, commitment_hex: net.wrongProof ? h(32, "ee") : commitment(next), nonce: Number(body.nonce), debit: Number(body.debit), fee: Number(body.fee),
        payee_hex: body.debit === "0" ? null : body.terms.payee_hex, salt_hex: body.salt_hex, proof_hex: digest(body) };
      net.proofs.set(call.proof_hex, { slot: BigInt(body.slot), commitment: commitment(next), nonce: BigInt(body.nonce) });
      // As the node of the node half answers: the call, bare.
      return new Response(JSON.stringify(call));
    }
    if (pathname === "/custody/port") {
      const a = net.accounts.get(body.account_hex), p = net.proofs.get(body.proof_hex);
      if (!a || !p || p.slot !== net.slot || p.nonce < a.nonce || p.commitment !== body.commitment_hex || BigInt(body.debit) > a.lamports) return no("the proof is not of this turn in this batch");
      Object.assign(a, { commitment: words(p.commitment).join(), nonce: p.nonce + 1n, lamports: a.lamports - BigInt(body.debit) });
      net.paid = { to: body.payee_hex, lamports: BigInt(body.debit) - BigInt(body.fee) };
      net.slot += 1n;
      return say({ seq: 4, promised: true });
    }
    return no("no such thing here");
  };
  return net;
}
const commitment = state => digest(["state", state]);

/** A browser with a wallet in it: the checking module, which makes keys and addresses of what it is given, and the wallet that signs and keeps count. */
function browser(net, name) {
  const store = new Map(), devices = new Map(), asked = [];
  const core = { call(r) {
    if (r.portAccount) {
      const { terms, first } = r.portAccount, key = digest(["key", terms]), c = commitment(first);
      return { key, commitment: c, address: digest([words(key).join(), words(c).join()]), terms: digest(terms) };
    }
    if (r.verifyAccount) {
      const a = net.accounts.get(r.verifyAccount.account.address), unwords = l => l.split(",").map(w => BigInt(w).toString(16).padStart(16, "0").match(/../g).reverse().join("")).join("");
      return { seq: "3", lamports: String(a.lamports), nonce: String(a.nonce), commitment: unwords(a.commitment) + "00".repeat(18), under: net.under ?? unwords(a.key), mine: false, plain: false, held: null };
    }
    throw new Error("not played: " + JSON.stringify(r).slice(0, 120));
  } };
  const by = { core, lists: () => ({ get: async k => structuredClone(store.get(k)), set: async (k, v) => { store.set(k, structuredClone(v)); } }), network: async () => network, pins: async () => ({}),
    portDevice: async () => { const key = digest(["device", name, devices.size]); devices.set(key, new Map()); return key; },
    portDevices: async () => [...devices].map(([device, signed]) => ({ device, signed: signed.size ? String([...signed.keys()].reduce((a, b) => a > b ? a : b)) : null })),
    approve: async ({ port }) => {
      asked.push(port);
      const signed = devices.get(port.device), place = port.terms.devices.indexOf(port.device), count = BigInt(port.nonce);
      const message = digest([port.terms, port.before, port.nonce, port.slot, port.tier, port.debit, port.fee, port.salt]);
      if (!signed || place < 0) throw new Error("Blind signing refused: this wallet is none of the three devices.");
      if ([...signed].some(([at, m]) => at > count || at === count && m !== message)) throw new Error("Blind signing refused: this device has signed something else for this count, or for a later one.");
      signed.set(count, message);
      const signatures = [...port.signatures];
      signatures[place] = SIG(place + 1);
      return { signatures, uses: [], account: core.call({ portAccount: { terms: port.terms, first: port.first, number: port.number } }).address, commitment: commitment(after(port.terms, port.before, port)) };
    } };
  return { ports: new Ports(by), by, store, asked, devices };
}

/** Three browsers, and a wallet of theirs that the first opened and Solana paid into. */
async function three(lamports = sol(1)) {
  const net = node(), [a, b, c] = ["a", "b", "c"].map(name => browser(net, name));
  const keys = [await a.ports.device(), await b.ports.device(), await c.ports.device()];
  const terms = termsOf(keys, "LbUiWL3xVV8hTFYBVdbTNrpDo41NKS6o3LHHuDzjfcY", { window: 10n, perTx: sol(0.005), hot: sol(0.008), standard: sol(0.012), freezeFor: 3n, drawdown: sol(0.02) });
  const kept = await a.ports.open(terms, "Savings");
  net.terms = kept.terms;
  net.accounts.get(kept.address).lamports = lamports;
  const text = walletText((await a.ports.standing(kept.address)).kept);
  await b.ports.add(text); await c.ports.add(text);
  return { net, a, b, c, at: kept.address, kept };
}

test("the state after a turn is the program's, and what the terms have against a turn is said", () => {
  const p = { charter: h(32), devices: [h(32, "a1"), h(32, "a2"), h(32, "a3")], payee: PAYEE, window: "10", perTx: "5000000", hot: "8000000", standard: "12000000", freezeFor: "3", drawdown: "20000000" };
  const turn = (slot, tier, debit, fee) => ({ slot: String(slot), tier, debit: String(debit), fee: String(fee) });
  // The turns of `wallet-wasm/tests/port.rs`, which the module and the emitted program are held to.
  const paid = after(p, FIRST, turn(1, "hot", 5_000_000, 5_000));
  assert.deepEqual(paid, opening(1, 0, 5_000_000, [0, 0, 0, 1], [0, 0, 0, 5_000_000]));
  const twice = after(p, paid, turn(2, "standard", 7_000_000, 5_000));
  assert.deepEqual(twice, opening(2, 0, 12_000_000, [0, 0, 1, 2], [0, 0, 5_000_000, 7_000_000]));
  const frozen = after(p, twice, turn(3, "freeze", 0, 0));
  assert.deepEqual(frozen, opening(3, 6, 12_000_000, [0, 0, 1, 2], [0, 0, 5_000_000, 7_000_000]));
  const swept = after(p, frozen, turn(4, "cold", 30_000_000, 5_000));
  assert.deepEqual(swept, { ...frozen, slot: "4" });
  assert.deepEqual(after(p, swept, turn(5, "thaw", 0, 0)), { ...swept, slot: "5", frozenUntil: "0" });
  assert.deepEqual(FIRST, opening(0, 0, 0, [0, 0, 0, 0], [0, 0, 0, 0]), "a turn leaves the state that it began from as it was");

  const spent = opening(50, 0, 18_000_000, [0, 0, 0, 0], [0, 0, 0, 0]), cold = opening(7, 10, 0, [0, 0, 0, 0], [0, 0, 0, 0]);
  const cases = [
    [FIRST, 1, "hot", 5_000_000, 5_000, null], [FIRST, 1, "hot", 5_000_001, 5_000, /One device pays at most 0.005 SOL at once/], [FIRST, 1, "hot", 5_000, 5_000, /beyond its fee/],
    [FIRST, 1, "standard", 12_000_000, 5_000, null], [FIRST, 1, "standard", 12_000_001, 5_000, /Two devices pay at most 0.012 SOL in 10 batches, and 0 SOL of that is paid/],
    [paid, 2, "hot", 3_000_000, 5_000, null], [paid, 2, "hot", 3_000_001, 5_000, /One device pays at most 0.008 SOL in 10 batches, and 0.005 SOL of that is paid/],
    [paid, 10, "hot", 4_000_000, 5_000, /0.005 SOL of that is paid/], [paid, 11, "hot", 4_000_000, 5_000, null],
    [paid, 2, "standard", 7_000_000, 5_000, null], [paid, 2, "standard", 7_000_001, 5_000, /Two devices pay at most/],
    [spent, 100, "hot", 2_000_000, 5_000, null], [spent, 100, "hot", 2_000_001, 5_000, /have paid 0.018 SOL of the 0.02 SOL that they ever pay/],
    [spent, 100, "standard", 2_000_001, 5_000, /All three pay past that/], [spent, 100, "cold", 2_000_001, 5_000, null],
    [cold, 8, "hot", 2_000_000, 5_000, /frozen up to slot 10/], [cold, 8, "standard", 2_000_000, 5_000, /frozen up to slot 10/], [cold, 8, "freeze", 0, 0, /frozen up to slot 10/],
    [cold, 8, "cold", 2_000_000, 5_000, null], [cold, 8, "thaw", 0, 0, null], [cold, 10, "hot", 2_000_000, 5_000, null],
    [FIRST, 1, "freeze", 1, 0, /move nothing/], [FIRST, 1, "freeze", 0, 0, null], [paid, 0, "hot", 1_000_000, 5_000, /last moved in slot 1/],
  ];
  for (const [before, slot, tier, debit, fee, why] of cases) {
    const run = () => after(p, before, turn(slot, tier, debit, fee));
    if (why) assert.throws(run, why, `${tier} of ${debit} at ${slot}`); else run();
  }
  // Four payments fit a window, and the fifth waits for the first to leave it.
  const four = opening(4, 0, 4_000_000, [1, 2, 3, 4], [1_000_000, 1_000_000, 1_000_000, 1_000_000]);
  assert.throws(() => after(p, four, turn(5, "hot", 1_000_000, 5_000)), /Four payments of one or two devices fit 10 batches. The next is good from slot 11/);
  assert.deepEqual(after(p, four, turn(11, "hot", 1_000_000, 5_000)).times, ["2", "3", "4", "11"]);
  assert.throws(() => after({ ...p, devices: [p.devices[0], p.devices[0], p.devices[2]] }, FIRST, turn(1, "cold", 9, 1)), /not the terms/);

  assert.deepEqual(allowance(p, FIRST, 1n), { hot: 5_000_000n, standard: 12_000_000n, frozen: false });
  assert.deepEqual(allowance(p, paid, 2n), { hot: 3_000_000n, standard: 7_000_000n, frozen: false });
  assert.deepEqual(allowance(p, spent, 100n), { hot: 2_000_000n, standard: 2_000_000n, frozen: false });
  assert.deepEqual(allowance(p, cold, 8n), { hot: 0n, standard: 0n, frozen: true });
  assert.deepEqual(allowance(p, four, 5n), { hot: 0n, standard: 0n, frozen: false });
  // What it says leaves is what the rule lets leave, and one lamport more is refused.
  for (const [state, slot] of [[FIRST, 1], [paid, 2], [spent, 100], [paid, 11]]) {
    const most = allowance(p, state, BigInt(slot));
    for (const tier of ["hot", "standard"]) {
      after(p, state, turn(slot, tier, most[tier], 5_000));
      assert.throws(() => after(p, state, turn(slot, tier, most[tier] + 1n, 5_000)));
    }
  }
});

test("a wallet and a turn go from device to device as text, whole or not at all", () => {
  const terms = termsOf([h(32, "a1"), " " + h(32, "A2").toLowerCase() + "\n", h(32, "a3")], "LbUiWL3xVV8hTFYBVdbTNrpDo41NKS6o3LHHuDzjfcY", { window: 10n, perTx: 5n, hot: 8n, standard: 12n, freezeFor: 3n, drawdown: 20n });
  assert.equal(terms.payee, PAYEE);
  const w = { terms: { ...terms, charter: h(32, "c4") }, first: FIRST, number: "0" }, state = opening(1, 0, 5, [0, 0, 0, 1], [0, 0, 0, 5]);
  const text = walletText({ ...w, name: "Savings", opening: state });
  assert.deepEqual(readWalletText(text), { ...w, name: "Savings", opening: state });
  assert.deepEqual(readWalletText(text.match(/.{1,40}/g).join("\n  ")), { ...w, name: "Savings", opening: state }, "as a mail program breaks it");
  assert.throws(() => readWalletText(text.slice(0, -9)), /not all of a wallet of three devices/);
  assert.throws(() => readWalletText("hello"), /This is not a wallet of three devices/);

  const turn = { before: state, nonce: "3", slot: "9", tier: "cold", debit: String(2n ** 61n + 1n), fee: "5000", salt: h(32, "5a"), signatures: [SIG(1), null, SIG(3)] };
  const sent = turnText(w, turn);
  assert.deepEqual(readTurnText(sent), { wallet: w, turn });
  assert.ok(sent.length < 14_000, "two signatures are " + sent.length + " characters");
  assert.throws(() => readTurnText(sent.slice(0, 900)), /not all of a turn/);
  assert.throws(() => readTurnText(sent.slice(0, 9_000)), /cut short/);
  assert.throws(() => readTurnText(sent.slice(0, sent.lastIndexOf("."))), /not all of a turn/);
  assert.throws(() => readTurnText(text), /This is not a turn of a wallet of three devices/);
  assert.throws(() => readTurnText(turnText(w, { ...turn, signatures: [SIG(1).slice(2), null, null] })), /cut short/);
  assert.throws(() => readTurnText(turnText(w, { ...turn, tier: "rotate" })), /Not a turn/);

  assert.throws(() => termsOf([h(32), h(32), h(32, "a3")], base58(PAYEE), { window: 1n, perTx: 1n, hot: 1n, standard: 1n, freezeFor: 1n, drawdown: 1n }), /three different keys/);
  assert.throws(() => termsOf([h(32, "a1"), h(32, "a2"), h(32, "a3")], base58(PAYEE), { window: 1n, perTx: 9n, hot: 8n, standard: 12n, freezeFor: 1n, drawdown: 20n }), /from the smallest to the largest/);
  assert.throws(() => termsOf([h(32, "a1"), h(32, "a2"), h(32, "a3")], base58(PAYEE), { window: 0n, perTx: 1n, hot: 1n, standard: 1n, freezeFor: 1n, drawdown: 1n }), /at least one batch/);
  assert.throws(() => termsOf([h(32, "a1"), h(32, "a2"), "a3"], base58(PAYEE), { window: 1n, perTx: 1n, hot: 1n, standard: 1n, freezeFor: 1n, drawdown: 1n }), /64 letters and digits/);
});
test("one device pays, and the others learn the wallet's state from it", async () => {
  const { net, a, b, at, kept } = await three();
  assert.equal(JSON.parse(net.bodies[0]).kind, "create_account");
  assert.deepEqual((await b.ports.standing(at)).place, 1);
  const before = await a.ports.standing(at);
  assert.deepEqual([before.current, before.place, before.nonce, before.left, before.slot, before.lamports], [true, 0, "0", "1022", "7", "1000000000"]);

  const done = await a.ports.begin(at, "hot", sol(0.004));
  assert.deepEqual(done, { done: true, seq: 4, paid: "4000000" });
  assert.deepEqual(net.paid, { to: kept.terms.payee, lamports: sol(0.004) });
  // What the wallet was asked to sign: the state that this browser kept, the account's count, the slot of the batch that was made then, the amount with its fee.
  const [asked] = a.asked;
  assert.deepEqual([asked.before, asked.nonce, asked.slot, asked.tier, asked.debit, asked.fee, asked.device], [FIRST, "0", "7", "hot", String(sol(0.004) + FEE), String(FEE), kept.terms.devices[0]]);
  // The account shows the state that the turn came to, and the browser that signed keeps that.
  const now = await a.ports.standing(at);
  assert.deepEqual([now.current, now.nonce, now.left, now.kept.opening.spent, now.kept.next], [true, "1", "1021", String(sol(0.004) + FEE), undefined]);
  // Another device took no part, and signs nothing from the state that it has.
  assert.equal((await b.ports.standing(at)).current, false);
  await assert.rejects(b.ports.begin(at, "hot", sol(0.001)), /Another device has moved the wallet/);
  assert.equal(b.asked.length, 0);
  await b.ports.add(walletText(now.kept));
  assert.equal((await b.ports.standing(at)).current, true);
  assert.deepEqual(await b.ports.begin(at, "hot", sol(0.003)), { done: true, seq: 4, paid: "3000000" });
  // Past the window's cap of one device the page says why, and the wallet is not asked.
  await b.ports.add(walletText((await b.ports.standing(at)).kept));
  await assert.rejects(b.ports.begin(at, "hot", sol(0.002)), /One device pays at most 0.008 SOL in 10 batches/);
  assert.equal(b.asked.length, 1);
});

test("two and three devices sign one turn, which goes round as text", async () => {
  const { net, a, b, c, at } = await three();
  const first = await a.ports.begin(at, "standard", sol(0.011));
  assert.deepEqual([first.done, first.have, first.need, first.slot], [false, 1, 2, "7"]);
  assert.equal(net.bodies.length, 1, "nothing is sent until enough devices have signed");
  const second = await b.ports.cosign(first.text);
  assert.deepEqual(second, { done: true, seq: 4, paid: "11000000" });
  assert.equal(b.asked[0].signatures[0], SIG(1), "the second device is shown the first one's signature");
  // Both that signed keep the state. The third did not, and the next turn's text brings it.
  for (const d of [a, b]) assert.equal((await d.ports.standing(at)).current, true);
  assert.equal((await c.ports.standing(at)).current, false);
  const cold = await c.ports.cosign((await a.ports.begin(at, "cold", sol(0.5))).text);
  assert.deepEqual([cold.done, cold.have, cold.need], [false, 2, 3]);
  assert.equal((await c.ports.standing(at)).kept.opening.spent, String(sol(0.011) + FEE));
  assert.deepEqual(await b.ports.cosign(cold.text), { done: true, seq: 4, paid: "500000000" });
  assert.equal(net.accounts.get(at).lamports, sol(1) - sol(0.511) - 2n * FEE);
  // The turn that was sent is made of what the devices signed, with every digit of its numbers.
  const sent = JSON.parse(net.bodies.at(-1).replace(/:(\d+)([,}])/g, ':"$1"$2'));
  assert.deepEqual(Object.keys(sent).sort(), ["account_hex", "commitment_hex", "debit", "fee", "nonce", "payee_hex", "proof_hex", "salt_hex"]);
  assert.deepEqual([sent.account_hex, sent.debit, sent.fee, sent.nonce], [at, String(sol(0.5) + FEE), String(FEE), "1"]);
  // One device freezes it. Then one pays nothing, and all three end the freeze.
  assert.equal((await c.ports.begin(at, "freeze", 0n)).done, true);
  for (const d of [a, b]) await d.ports.add(walletText((await c.ports.standing(at)).kept));
  await assert.rejects(a.ports.begin(at, "hot", sol(0.001)), /frozen up to slot 12/);
  const thaw = await b.ports.cosign((await a.ports.begin(at, "thaw", 0n)).text);
  assert.deepEqual(await c.ports.cosign(thaw.text), { done: true, seq: 4, paid: "0" });
  assert.equal(JSON.parse(net.bodies.at(-1)).payee_hex, null);
});

test("a turn is for one batch, and what missed it is signed again for the next count", async () => {
  const { net, a, b, at } = await three();
  const first = await a.ports.begin(at, "standard", sol(0.01));
  // Somebody else's batch comes first.
  net.slot += 1n;
  await assert.rejects(b.ports.cosign(first.text), e => e instanceof Missed && /was for the batch of slot 7, which is over: the ledger makes slot 8 now/.test(e.message));
  assert.equal(b.asked.length, 0);
  // The first device has used the one-time key of count 0 on it. The account is where it was, so the turn is begun again with the next.
  const again = await a.ports.standing(at);
  assert.deepEqual([again.current, again.nonce, again.signed, again.left, again.kept.next?.slot], [true, "0", "0", "1021", "7"]);
  const second = await a.ports.begin(at, "standard", sol(0.01));
  assert.deepEqual([a.asked[1].nonce, a.asked[1].slot], ["1", "8"]);
  assert.deepEqual(await b.ports.cosign(second.text), { done: true, seq: 4, paid: "10000000" });
  assert.equal(net.accounts.get(at).nonce, 2n, "the account goes on from the count that was signed for");
  // The state that the missed turn would have come to is not the account's, and the one that the second came to is kept.
  const went = await a.ports.standing(at);
  assert.deepEqual([went.current, went.nonce, went.kept.next, went.kept.opening.spent], [true, "2", undefined, String(sol(0.01) + FEE)]);
  // A turn for a later batch waits for it, and is sent when the ledger is there.
  setTimeout(() => { net.slot += 1n; }, 1_200);
  assert.deepEqual(await a.ports.begin(at, "freeze", 0n, 1n), { done: true, seq: 4, paid: "0" });
  assert.equal(a.asked.at(-1).slot, "10");
});

test("a wallet signs for its own account under the pinned program, in a network that takes it", async () => {
  const { net, a, b, at } = await three();
  // A turn from a state that is not the account's.
  const text = (await a.ports.begin(at, "standard", sol(0.01))).text, { wallet, turn } = readTurnText(text);
  await assert.rejects(b.ports.cosign(turnText(wallet, { ...turn, before: { ...turn.before, spent: "1" } })), /begins from another state than the account has/);
  // More than the account holds.
  await assert.rejects(a.ports.begin(at, "cold", sol(2)), /The wallet holds 1 SOL, and this pays 2.000005 SOL with its fee/);
  // A node that proves another turn than the devices signed.
  net.wrongProof = true;
  await assert.rejects(b.ports.cosign(text), /The node made a proof of another turn than the devices signed. Nothing was sent/);
  assert.equal(net.accounts.get(at).nonce, 0n);
  net.wrongProof = false;
  // The same turn again, from its text, by a device that has signed it: the wallet is not asked twice.
  const whole = turnText(wallet, { ...turn, signatures: b.asked.at(-1).signatures.map((s, i) => s ?? (i === 1 ? SIG(2) : null)) });
  assert.deepEqual(await b.ports.send(whole), { done: true, seq: 4, paid: "10000000" });
  await assert.rejects(b.ports.send(text), /Not enough devices have signed this turn yet/);
  // An account at the address under another key than the terms make with the wallet's program.
  net.under = h(32, "77");
  await assert.rejects(a.ports.standing(at), /not under the key that these terms make with the wallet's program. Nothing is signed/);
  net.under = undefined;
  // A wallet that is none of the devices, and a network whose vault checks no proofs of programs.
  const d = browser(net, "d");
  await d.ports.add(walletText((await b.ports.standing(at)).kept));
  assert.equal((await d.ports.standing(at)).place, null);
  await assert.rejects(d.ports.begin(at, "hot", sol(0.001)), /none of the three devices/);
  net.programCalls = false;
  const key = await d.ports.device(), terms = termsOf([key, h(32, "a2"), h(32, "a3")], base58(), { window: 10n, perTx: sol(1), hot: sol(1), standard: sol(1), freezeFor: 3n, drawdown: sol(1) });
  await assert.rejects(d.ports.open(terms, ""), /takes no wallets of three devices/);
  assert.equal((await d.ports.kept()).length, 1, "what no network takes is not kept");
  await assert.rejects(d.ports.open(termsOf([h(32, "a1"), h(32, "a2"), h(32, "a3")], base58(), { window: 10n, perTx: sol(1), hot: sol(1), standard: sol(1), freezeFor: 3n, drawdown: sol(1) }), ""), /None of the three keys is a device key of this wallet/);
});

test("the wallet draws a tree for each device key, tells the module what that tree signed, and keeps what it signs before it gives it", async t => {
  const kept = new Map([["network", { ...network, vault: h(32, "aa") }]]), told = [];
  let fails = false, message = "m1";
  const core = { open() {}, takeJob: () => undefined, call(r) {
    if (r === "account") return { address: "me" };
    if (r.portDevice) return digest(["tree", r.portDevice.vault, r.portDevice.tree]);
    if (r.review) return { title: "", effects: [], shown: "s", refused: null };
    if (r.authorize) {
      const port = r.authorize.request.port;
      told.push([port.tree, port.signed.map(([count, m]) => count + " " + m)]);
      return { signatures: ["00", null, null], uses: [{ account: port.device, nonce: port.nonce, digest: message }], account: "at", commitment: "c" };
    }
    throw new Error("not played: " + JSON.stringify(r).slice(0, 120));
  } };
  const wallet = new Wallet(core, { get: async k => structuredClone(kept.get(k)), set: async (k, v) => { if (fails && k === "signed") throw new Error("The disk is full."); kept.set(k, structuredClone(v)); } },
    async kind => kind === "intent" ? "s" : true, async () => new Uint8Array());
  await wallet.create(await backupOf(new Uint8Array(32).fill(1)), "correct horse battery");
  const real = globalThis.fetch;
  t.after(() => { globalThis.fetch = real; });
  globalThis.fetch = async () => new Response(JSON.stringify({ ok: { seq: "1", slot: "10" } }));
  const one = await wallet.portDevice(), two = await wallet.portDevice(), tree = key => kept.get("devices")[h(32, "aa") + "/" + key];
  assert.notEqual(one, two, "a key is for one wallet, and the next is of another tree");
  assert.match(tree(one), /^[0-9]{1,20}$/);
  assert.deepEqual(await wallet.portDevices(), [{ device: one, signed: null }, { device: two, signed: null }]);
  const turn = (device, nonce) => wallet.approve({ port: { device, nonce } });
  await turn(one, "0");
  await turn(one, "0");
  message = "m2"; await turn(one, "4");
  assert.deepEqual(told, [[tree(one), []], [tree(one), ["0 m1"]], [tree(one), ["0 m1"]]]);
  assert.deepEqual(await wallet.portDevices(), [{ device: one, signed: "4" }, { device: two, signed: null }]);
  // What the module would sign a second message with is not given out, whatever the module does.
  message = "m3";
  await assert.rejects(turn(one, "4"), /This one-time key has signed something else/);
  assert.equal(kept.get("signed")[h(32, "aa") + "/" + one]["4"], "m2");
  // What cannot be kept is not given.
  fails = true; await assert.rejects(turn(two, "0"), /disk is full/); fails = false;
  // A key that this wallet did not make here, and a tree whose list is gone: the account has no other key to go on to, so nothing is signed.
  await assert.rejects(turn(h(32, "99"), "0"), /no such device key here, or no list of what it signed/);
  const all = kept.get("signed"); delete all[h(32, "aa") + "/" + one]; kept.set("signed", all);
  await assert.rejects(turn(one, "5"), /no such device key here, or no list of what it signed/);
  // In another network the wallet has no device keys.
  kept.set("network", { ...network, vault: h(32, "bb") });
  assert.deepEqual(await wallet.portDevices(), []);
  await assert.rejects(turn(two, "0"), /no such device key here/);
});

test("a device does not sign from the state before a batch that the committee has not certified yet", async () => {
  const { net, a, at } = await three();
  await a.ports.begin(at, "hot", sol(0.001));
  // The node has made the batch with the turn, and shows the account as the last certified header has it: before the turn.
  const account = net.accounts.get(at), now = { ...account };
  Object.assign(account, { commitment: words(commitment(FIRST)).join(), nonce: 0n });
  net.seq = "5";
  const lagging = await a.ports.standing(at);
  assert.deepEqual([lagging.behind, lagging.current, lagging.nonce, lagging.kept.next?.slot, lagging.slot], [1, true, "0", "7", "8"]);
  // It waits for the header, and begins from the state that the turn came to, with the account's count.
  setTimeout(() => { Object.assign(account, now); net.seq = "4"; }, 1_200);
  assert.deepEqual(await a.ports.begin(at, "hot", sol(0.002)), { done: true, seq: 4, paid: "2000000" });
  assert.deepEqual([a.asked[1].nonce, a.asked[1].before.spent], ["1", String(sol(0.001) + FEE)]);
});

test("recover the last settlement after later headers, without sending the history or recycling a device", async () => {
  const { a, at, kept, net } = await three();
  await a.ports.begin(at, "hot", sol(0.001));
  const lastSettled = (await a.ports.standing(at)).kept.opening;
  net.slot++;
  await a.ports.begin(at, "freeze", 0n);
  const current = (await a.ports.standing(at)).kept;
  assert.notDeepEqual(current.opening, lastSettled);
  assert.deepEqual(current.earlier, [lastSettled]);
  assert.equal(readWalletText(walletText(current)).earlier, undefined);
  const restarted = new Ports(a.by);
  restarted.checkExit = x => {
    if (commitment(x.state) !== commitment(lastSettled)) throw new Error("another state");
  };
  const x = restarted.recoverExit((await restarted.kept())[0], { vault: network.vault, root: h(32), inbox: "3", opening: "00" });
  assert.deepEqual(x.state, lastSettled);
  a.devices.get(kept.terms.devices[0]).set(1023n, "exit");
  assert.equal((await restarted.standing(at)).left, "0");
  await restarted.forget(at);
  await assert.rejects(restarted.open(kept.terms, "Again"), /sharing a key/);
});

test("what three devices take out is what the turns of one or two left", () => {
  const record = (tag, size, at, n) => { const d = new Uint8Array(size); d.set(new TextEncoder().encode(tag)); new DataView(d.buffer).setBigUint64(at, n, true); return d; };
  const count = n => record("SSQECNT0", 16, 8, n), share = n => record("SSQETAKN", 48, 40, n);
  assert.equal(portLeft("7", undefined, undefined), "7");
  assert.equal(portLeft("7", undefined, count(3n)), "4");
  assert.equal(portLeft("7", undefined, count(7n)), "0");
  assert.equal(portLeft("7", share(4n), count(7n)), "4", "a receipt that was issued keeps its amount");
  assert.throws(() => portLeft("7", undefined, count(8n)), /counts more/);
  assert.throws(() => portLeft("7", count(1n), undefined), /something else/);
});
