// SPDX-License-Identifier: AGPL-3.0-or-later
// Negative security tests for Ledger and Wallet guards driven over the node's HTTP interface:
// batch-sequence spoofing on inclusion lookup, exact-until premature one-time key re-signing,
// shieldReturn approved-note verification, keeper-required flow swaps, and colliding one-time key reuse.
import assert from "node:assert/strict";
import { test } from "node:test";
import { envelope, readTick } from "../src/payword.ts";
import { Ledger } from "../src/ledger.ts";
import { Names } from "../src/names.ts";
import { Wallet } from "../src/wallet.ts";
import { backupOf } from "../src/vault.ts";

const REAL_FETCH = globalThis.fetch;
const REAL_TIMEOUT = globalThis.setTimeout;

const h = (n, b = "11") => b.repeat(n);
const ME = "22".repeat(32);
const ANA = "a1".repeat(32);
const BASE58 = "LbUiWL3xVV8hTFYBVdbTNrpDo41NKS6o3LHHuDzjfcY";
const BASE_NET = {
  name: "Test",
  rpc: "http://127.0.0.1:1",
  sequencer: "http://127.0.0.1:2",
  bridge: h(32),
  vault: h(32),
  chain: h(50),
  instance: h(32),
  anchor: h(156),
  solana: h(50),
  programs: [],
  oneTime: true,
  notes: true,
};

const word = n => {
  const b = Buffer.alloc(8);
  b.writeBigUInt64LE(BigInt(n));
  return b.toString("hex");
};
const item = (tag, words) => word(tag) + word(0).repeat(3) + words;
const tape = txs =>
  word(0).repeat(20) +
  txs.map(t => item(6, t + word(0).repeat(8)) + item(8, word(0).repeat(36)) + item(10, word(0).repeat(4))).join("") +
  item(3, "");

function harness(t, opts = {}) {
  t.after(() => {
    globalThis.fetch = REAL_FETCH;
    globalThis.setTimeout = REAL_TIMEOUT;
  });
  if (opts.fastTimers) {
    globalThis.setTimeout = (f, ms, ...x) => REAL_TIMEOUT(f, Math.min(ms, 2), ...x);
  }
  const net = {
    batches: [["00".repeat(32)]],
    nextSlot: opts.nextSlot ?? 2,
    accounts: new Map([[ANA, { nonce: 3, lamports: 1_000_000_000, tokens: 1000, asset: 7 }]]),
    sent: [],
    signings: 0,
    approves: 0,
    approveReqs: [],
    state: opts.state ?? {},
    takes: opts.takes ?? (() => ({})),
    verifyBatchSeq: opts.verifyBatchSeq ?? null,
    approveOverride: opts.approveOverride ?? null,
    untilOverride: opts.untilOverride ?? null,
  };
  const make = txs => {
    net.batches.push(txs);
    return String(net.batches.length - 1);
  };
  const network = { ...BASE_NET, ...(opts.network ?? {}) };
  const store = new Map();
  globalThis.fetch = async (url, init) => {
    const { pathname, port } = new URL(url);
    const say = (ok, status = 200) => new Response(JSON.stringify(status === 200 ? { ok } : { error: ok }), { status });
    if (port === "1") {
      const { method } = JSON.parse(init.body);
      return new Response(JSON.stringify({ jsonrpc: "2.0", id: 1, result: method.startsWith("getMinimum") ? 890880 : { context: {}, value: 0 } }));
    }
    if (pathname === "/status") return say({ settled_by: "proof", batches: net.batches.length });
    if (pathname === "/state") {
      return say({ batches: String(net.batches.length), slot: String(net.nextSlot), commitment: "s", light: "00", of: null, pool: null, window: [], ...net.state });
    }
    if (pathname === "/next") {
      return say({ seq: String(net.batches.length), slot: String(net.nextSlot) });
    }
    if (pathname === "/gate") {
      return say(null);
    }
    if (pathname.startsWith("/light/account/")) {
      const a = net.accounts.get(pathname.split("/").pop());
      return say(a ? { package_hex: "00", owner_hex: null, data_hex: null, number: null, escape: { one_time: "00" } } : null);
    }
    if (pathname.startsWith("/light/batch/")) {
      const seq = Number(pathname.split("/").pop());
      return say({
        seq: String(seq),
        handoffs_hex: "",
        header_hex: word(seq),
        cert_hex: "00".repeat(12),
        availability_hex: "00".repeat(55),
        exits: [],
        data_hex: tape(net.batches[seq] ?? []),
      });
    }
    if (opts.desk && init?.body && (pathname.startsWith("/payword-") || pathname === "/renew")) {
      return say(await opts.desk(pathname, JSON.parse(init.body)));
    }
    if (pathname === "/submit") {
      const a = JSON.parse(init.body);
      net.sent.push(a);
      const r = net.takes(a, net.sent.length);
      return say({ seq: Number(r.seq) });
    }
    return say("no such thing here", 404);
  };
  const core = {
    call(r, bytes) {
      if (r.accountAt) return ANA;
      if (r.link) return { address: (r.link.seed + network.vault).slice(0, 64), key: h(32) };
      if (r.verifyLight) return { seq: String(net.batches.length - 1), postState: "s", signers: 3, soundnessBits: 80 };
      if (r.verifyAccount) {
        const a = net.accounts.get(r.verifyAccount.account.address);
        return {
          seq: String(net.batches.length - 1),
          mine: true,
          held: null,
          plain: false,
          under: h(32),
          commitment: h(50),
          nonce: String(a.nonce),
          lamports: String(a.lamports),
          asset: String(a.asset ?? 0),
          tokens: String(a.tokens ?? 0),
        };
      }
      if (r.verifyBatch) {
        const asked = String(Buffer.from(bytes.subarray(0, 8)).readBigUInt64LE());
        return { seq: net.verifyBatchSeq ? net.verifyBatchSeq(asked) : asked };
      }
      if (r.exits) return [];
      if (r.places) return { vault: BASE58, records: [BASE58] };
      throw new Error("unexpected core call: " + JSON.stringify(r).slice(0, 120));
    },
  };
  const party = {
    core,
    account: { address: BASE58, publicKey: ME },
    network: async () => network,
    pins: async () => ({}),
    lists: () => ({
      get: async k => structuredClone(store.get(k)),
      set: async (k, v) => { store.set(k, structuredClone(v)); },
    }),
    approve: async req => {
      net.approves += 1;
      net.approveReqs.push(req);
      if (net.approveOverride) return net.approveOverride(req);
      const u = req.update;
      net.signings += 1;
      const [kind] = Object.entries(u.what)[0];
      const tx = Buffer.from(await crypto.subtle.digest("SHA-256", Buffer.from(`${kind}:${u.salt}:${net.signings}`))).toString("hex");
      const until = net.untilOverride ? String(net.untilOverride(net.signings)) : String(net.nextSlot + 10);
      net.lastSigned = { tx, until, nonce: u.nonce };
      return { auth: ["aa" + net.signings], change: null, from: ANA, to: null, tx, until, paid: null };
    },
    holdings: async () => [],
    claims: async () => [],
    oneTimeKey: async () => h(32),
    madeOneTime: async () => {},
  };
  const ledger = new Ledger(party, new Names(async () => { throw new Error("no names"); }));
  return { net, make, ledger };
}

test("a lying node that returns another batch's proof cannot confirm an unexecuted payment", async t => {
  // Batch inclusion verification must reject evidence whose verified sequence differs from the requested batch.
  const { net, make, ledger } = harness(t, {
    fastTimers: true,
    // Node claims batch 1 includes our tx, but the verified batch proof actually belongs to batch 2.
    verifyBatchSeq: asked => String(Number(asked) + 1),
  });
  net.takes = () => {
    make([net.lastSigned.tx]);
    return { seq: "1" };
  };
  await assert.rejects(ledger.give(1000n), /The node shows another batch/);
});

test("a one-time-key payment is not re-signed while the next slot still equals its last valid slot", async t => {
  // At next.slot === signed.until the first signature is still valid; re-signing would burn a second key and risk double execution.
  const { net, make, ledger } = harness(t, {
    fastTimers: true,
    nextSlot: 5,
    untilOverride: () => 8,
  });
  net.takes = (_, tries) => {
    if (tries === 1) {
      // First batch omits our tx and advances next.slot to signed.until (8).
      // The first signature remains valid in slot 8 and is resent as it is without re-signing.
      net.nextSlot = 8;
      return { seq: make([]) };
    }
    // Second attempt at slot 8 succeeds with the original signature.
    return { seq: make([net.lastSigned.tx]) };
  };
  const e = await ledger.give(1000n);
  assert.equal(e.status, "done");
  assert.equal(net.signings, 1, "must not burn a second one-time key while slot === until");
  assert.equal(net.sent.length, 2);
  assert.deepEqual(net.sent[1], net.sent[0], "resend at slot === until must submit the original signed transaction");
});

test("a return shield refuses notes whose count, asset, token amount, or native change differ from approval", async t => {
  // Before submitting a shieldReturn, the ledger verifies that every returned note matches what the user approved.
  const rec = (tag = "cc") => ({ commitment: h(32, tag), ciphertext: h(64, "dd"), body: h(48, "ee") });
  const note = (amount, tag = "cc") => ({ amount: String(amount), owner: h(32, "ab"), salt: h(32, "cd"), record: rec(tag) });
  const of = { account: h(32, "44"), asset: "7", spent: [], leaves: [], records: [] };

  const badCases = [
    ["null returned notes", 100n, null],
    ["missing change note when change > 0", 100n, [["7", note(500)]]],
    ["extra third note when change > 0", 100n, [["7", note(500)], ["0", note(100)], ["0", note(1)]]],
    ["two notes when change is 0", 0n, [["7", note(500)], ["0", note(0)]]],
    ["wrong token asset id", 100n, [["8", note(500)], ["0", note(100)]]],
    ["wrong token amount", 100n, [["7", note(499)], ["0", note(100)]]],
    ["wrong native change asset", 100n, [["7", note(500)], ["7", note(100)]]],
    ["wrong native change amount", 100n, [["7", note(500)], ["0", note(99)]]],
  ];

  for (const [label, change, returned] of badCases) {
    const { net, ledger } = harness(t, {
      state: { of },
      approveOverride: async () => ({ auth: ["aa"], change: null, from: ANA, to: null, tx: h(32, "99"), until: "99", returned }),
    });
    await assert.rejects(ledger.shieldReturn(7n, 500n, change), /did not return the approved notes/, label);
    assert.equal(net.sent.length, 0, `${label}: must not submit mismatched notes`);
  }

  // Positive control with change > 0: exact returned notes and records are submitted intact.
  const { net, make, ledger } = harness(t, {
    state: { of },
    approveOverride: async () => ({ auth: ["aa"], change: null, from: ANA, to: null, tx: h(32, "77"), until: "99", returned: [["7", note(500, "c1")], ["0", note(100, "c2")]] }),
  });
  net.takes = () => ({ seq: make([h(32, "77")]) });
  const ok = await ledger.shieldReturn(7n, 500n, 100n);
  assert.equal(ok.status, "done");
  assert.equal(net.sent.length, 1);
  assert.equal(net.sent[0].kind, "shield");
  assert.deepEqual(
    net.sent[0].notes.map(n => [String(n.asset), String(n.amount)]),
    [["7", "500"], ["0", "100"]],
  );
  assert.deepEqual(
    net.sent[0].records.map(r => r.commitment_hex),
    [h(32, "c1"), h(32, "c2")],
  );

  // Positive control with change = 0: single token note succeeds.
  const zero = harness(t, {
    state: { of },
    approveOverride: async () => ({ auth: ["aa"], change: null, from: ANA, to: null, tx: h(32, "78"), until: "99", returned: [["7", note(500, "c3")]] }),
  });
  zero.net.takes = () => ({ seq: zero.make([h(32, "78")]) });
  const okZero = await zero.ledger.shieldReturn(7n, 500n, 0n);
  assert.equal(okZero.status, "done");
  assert.equal(zero.net.sent.length, 1);
  assert.equal(zero.net.sent[0].notes.length, 1);
  assert.equal(zero.net.sent[0].records[0].commitment_hex, h(32, "c3"));
});

test("a keeperless flow swap is refused before approval on a vault that requires a keeper", async t => {
  // A vault whose exit legs require keeper collection fails before wallet approval or submission when useKeeper is false.
  const flowNet = {
    proved: true,
    flow: { keeper: "http://127.0.0.1:2", epochKey: h(32, "55"), buyLotFee: "0" },
  };
  const ofBase = { account: h(32, "44"), asset: "7", spent: [], leaves: [], records: [], proofMode: "l1_proof" };
  const pool = { lamports: "1000000000", tokens: "1000000000" };

  const { net, ledger } = harness(t, {
    network: flowNet,
    state: { of: { ...ofBase, exit: { legs: true } }, pool },
  });
  await assert.rejects(ledger.swap(false, 1000n, 1n, undefined, false), /This vault requires a keeper/);
  assert.equal(net.approves, 0, "must refuse before asking the wallet to approve");
  assert.equal(net.sent.length, 0, "must submit nothing to the node");

  // Positive control 1: one approval, then acknowledgement of just its local receipt.
  const withKeeper = harness(t, {
    network: flowNet,
    state: { of: { ...ofBase, exit: { legs: true } }, pool },
    approveOverride: async req => req.flowReceipt ? {} : ({
      spend: h(160, "ab"),
      nullifier: h(32, "cd"),
      until: "99",
      settled: { waits: true },
    }),
  });
  const e1 = await withKeeper.ledger.swap(false, 1000n, 1n, undefined, true);
  assert.equal(e1.status, "done");
  assert.equal(withKeeper.net.approves, 2);
  const [submission, cleanup] = withKeeper.net.approveReqs;
  assert.equal(submission.submitFlowOrder.useKeeper, true);
  assert.equal(submission.submitFlowOrder.collectForMe, undefined);
  assert.equal(submission.submitFlowOrder.receiptId, e1.id);
  assert.deepEqual(cleanup, { flowReceipt: { id: e1.id, recorded: true, intent: e1.offer.intent } });
  assert.equal(e1.draft, undefined);

  // Positive control 2: a vault with exit.legs === false permits a keeperless swap.
  const noLegs = harness(t, {
    network: flowNet,
    state: { of: { ...ofBase, exit: { legs: false } }, pool },
    approveOverride: async req => req.flowReceipt ? {} : ({
      spend: h(160, "ab"),
      nullifier: h(32, "ce"),
      until: "99",
      settled: { waits: true },
    }),
  });
  const e2 = await noLegs.ledger.swap(false, 1000n, 1n, undefined, false);
  assert.equal(e2.status, "done");
  assert.ok(noLegs.net.approveReqs.some(r => r.submitFlowOrder && r.submitFlowOrder.useKeeper === false));
});

test("a wallet refuses to release a second signature when a one-time key nonce collides on another digest", async t => {
  // If the signing module attempts to reuse a recorded (account, nonce) for a different digest, the wallet refuses and preserves the original digest.
  t.after(() => { globalThis.fetch = REAL_FETCH; });
  globalThis.fetch = async () => new Response(JSON.stringify({ ok: { seq: "1", slot: "10" } }));

  const kept = new Map([["network", { ...BASE_NET, vault: h(32, "aa") }]]);
  let callN = 0;
  const core = {
    open() {},
    takeJob: () => undefined,
    call(r) {
      if (r === "account") return { address: "me" };
      if (r.oneTimeKeyIn) return h(32, "12");
      if (r.accountAt) return h(32, "34");
      if (r.review) return { title: "", effects: [], shown: "s", refused: null };
      if (r.authorize) {
        callN += 1;
        // Calls 1 and 2 sign the same digest (idempotent reuse is allowed); call 3 reuses nonce "3" on a different digest.
        return {
          auth: ["00"],
          uses: [{ account: h(32, "34"), nonce: "3", digest: callN <= 2 ? "digest_a" : "digest_b" }],
        };
      }
      throw new Error("unexpected call: " + JSON.stringify(r));
    },
  };
  const wallet = new Wallet(
    core,
    { get: async k => structuredClone(kept.get(k)), set: async (k, v) => { kept.set(k, structuredClone(v)); } },
    async kind => (kind === "intent" ? "s" : true),
    async () => new Uint8Array(),
  );
  await wallet.create(await backupOf(new Uint8Array(32).fill(7)), "correct horse battery");
  await wallet.madeOneTime();
  await wallet.approve({ update: { nonce: "3", salt: h(32, "01"), what: { leave: { to: h(32, "02") } }, until: "0" } });
  // Positive control: recording the exact same digest for nonce "3" again is permitted.
  await wallet.approve({ update: { nonce: "3", salt: h(32, "01"), what: { leave: { to: h(32, "02") } }, until: "0" } });
  await assert.rejects(
    wallet.approve({ update: { nonce: "3", salt: h(32, "03"), what: { leave: { to: h(32, "04") } }, until: "0" } }),
    /This one-time key has signed something else/,
  );
  // Stored record remains pinned to the original digest.
  const signed = kept.get("signed");
  assert.equal(signed[h(32, "aa") + "/" + h(32, "34")]["3"], "digest_a");
});

test("a streamed payment posts two proofs, never the private tick or refund witness", async t => {
  const of = { account: ANA, asset: "7", leaves: [], spent: [], records: [], payWord: true };
  const cm = h(32, "aa"), nf = h(32, "bb"), paid = h(32, "cd"), tabNF = h(32, "ab");
  const frame = Buffer.from("DTIK0001").toString("hex") + h(100);
  const calls = [];
  const { ledger } = harness(t, {
    state: { l1Proved: true, of },
    approveOverride(r) {
      if (r.payWordOpen) return {
        channelCommitment: cm, nullifier: nf, spend: "01", change: { commitment: "02" },
        payRoot: h(32), chanSecret: h(32, "88"), saltIn: h(24), payerRefundOwner: h(32, "66"),
        refundAddress: h(1584), refundCoins: h(32, "33"),
      };
      if (r.payWordTick) {
        assert.equal(r.payWordTick.leafIndex, "0");
        assert.equal(r.payWordTick.k, "1");
        return { frame };
      }
      assert.equal(r.payWordSettle.authNonce, "32");
      assert.equal(r.payWordSettle.frame, frame);
      return { settlement: "03", payeeRecord: { commitment: paid }, nullifier: tabNF, payeeCommitment: paid };
    },
    async desk(path, body) {
      calls.push([path, body]);
      if (path === "/payword-open") {
        assert.equal((await ledger.tabs())[0].commitment, cm);
        of.leaves.push(cm);
        of.spent.push(nf);
        return { channelLeafIndex: "100" }; // the client must find the actual commitment
      }
      of.leaves.push(paid);
      of.spent.push(tabNF);
      return {};
    },
  });
  await ledger.openTab(`DRGPAYW/v1/request/${ME}/32`, 50n, 2n, 80n);
  await ledger.advanceTab(cm);
  assert.equal(calls.length, 1);
  const token = envelope((await ledger.tabs())[0]);
  assert.equal("refundNonce" in readTick(token), false);
  const withCount = (k, maxTicks) => "DRGPAYW/v1/" + JSON.stringify({ ...readTick(token), k, maxTicks });
  assert.equal(readTick(withCount("16", "16")).k, "16");
  for (const bad of [withCount("17", "17"), withCount("99", "99"), withCount("3", "2"), withCount("1", "17")]) {
    await assert.rejects(ledger.closeTab({ token: bad }), /payment tick/);
    assert.equal(calls.length, 1);
  }
  assert.throws(() => readTick(token.replace(frame, frame.slice(2))));
  await assert.rejects(ledger.closeTab({ token: token.replace(ANA, h(32, "f2")) }), /another network/);
  await ledger.closeTab({ token });
  assert.deepEqual(calls, [
    ["/payword-open", { spend: "01", changeRecord: { commitment: "02" } }],
    ["/payword-settle", { settlement: "03", payeeRecord: { commitment: paid } }],
  ]);
});

test("private transfers retain a large asset id in the wallet and post only renewal records", async t => {
  const of = { account: ANA, asset: "0", leaves: [], spent: [], records: [] };
  const asset = ((1n << 63n) + 7n).toString(), paid = h(32, "f1"), change = h(32, "f2"), nf = h(32, "c1");
  const payments = [];
  const { ledger, net } = harness(t, {
    state: { l1Proved: true, of },
    approveOverride({ shieldedPay }) {
      assert.equal(shieldedPay.asset, asset);
      assert.equal(shieldedPay.lamports, "401");
      assert.equal(shieldedPay.to, ME);
      return { nullifier: nf, spend: "ab", payout: { commitment: paid }, change: { commitment: change } };
    },
    async desk(path, body) {
      payments.push([path, body]);
      of.leaves.push(paid, change);
      of.spent.push(nf);
      return {};
    },
  });
  await ledger.payNote(asset, 401n, ME);
  assert.deepEqual(payments, [["/renew", { spend: "ab", kept: { commitment: paid }, rest: { commitment: change } }]]);
  of.asset = "7";
  await assert.rejects(ledger.payNote(asset, 401n, ME), /does not hold/);
  await assert.rejects(ledger.payNote(String(1n << 64n), 401n, ME), /Invalid asset/);
  assert.equal(net.approves, 1);
});
