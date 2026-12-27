// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { test } from "node:test";
import { isBucketBorderError, replaceBuckets, syncShieldedBuckets, verificationBuckets } from "../src/bucket-history.ts";

function reply(first_epoch, from, epoch, buckets) {
  return {
    first_epoch,
    from,
    epoch,
    buckets,
    notes_hex: "aa",
    account: { package_hex: "00", escape: { self: "bb" } },
  };
}

/** Stateful atomic in-memory mirror of the IndexedDB BucketStore. */
function makeStore(initial, opts = {}) {
  let state = initial ? {
    first: initial.first,
    epoch: initial.epoch,
    closed: initial.closed.map(b => [...b]),
    open: [...initial.open],
  } : null;
  let rememberCalls = 0, replaceCalls = 0;
  return {
    snapshot: () => state && {
      first: state.first,
      epoch: state.epoch,
      closed: state.closed.map(b => [...b]),
      open: [...state.open],
    },
    counts: () => ({ rememberCalls, replaceCalls }),
    store: {
      resume: async (_pool, cursor) => {
        const memory = BigInt(cursor);
        if (!state) return { from: "0", memory, closed: [], hasHead: false };
        return { from: state.epoch, memory, closed: state.closed.map(b => [...b]), hasHead: true };
      },
      remember: async (_pool, b) => {
        rememberCalls++;
        if (opts.failRemember) throw opts.failRemember;
        const closed = state ? [...state.closed] : [];
        for (let i = 0; i < b.buckets.length - 1; i++) closed.push([...b.buckets[i]]);
        state = { first: b.first_epoch, epoch: b.epoch, closed, open: [...b.buckets.at(-1)] };
      },
      replace: async (_pool, b) => {
        replaceCalls++;
        if (opts.failReplace) throw opts.failReplace; // Atomic tx abort leaves `state` untouched.
        if (b.from !== b.first_epoch) throw new Error("A full bucket replacement must start at the account's first epoch.");
        state = {
          first: b.first_epoch,
          epoch: b.epoch,
          closed: b.buckets.slice(0, -1).map(e => [...e]),
          open: [...b.buckets.at(-1)],
        };
      },
    },
  };
}

const initialCache = { first: "7", epoch: "8", closed: [["nf1", "nf2"]], open: [] };

test("border-shift recovery restarts at non-zero first_epoch and atomically replaces the cache", async () => {
  const fetched = [];
  let calls = 0;
  const mem = makeStore(initialCache);
  const out = await syncShieldedBuckets({
    pool: "p",
    cursor: "0",
    hasHoldings: true,
    store: mem.store,
    fetchBuckets: async from => {
      fetched.push(from);
      if (from === "8") return reply("7", "8", "8", [["nf2"]]);
      if (from === "7") return reply("7", "7", "8", [["nf1"], ["nf2"]]);
      throw new Error("unexpected from=" + from);
    },
    verify: (res, b) => {
      calls++;
      const v = verificationBuckets(res, b);
      if (calls === 1) {
        assert.deepEqual(v, { from: "7", buckets: [["nf1", "nf2"], ["nf2"]] });
        throw new Error("a nullifier no validator recorded: Insert");
      }
      assert.deepEqual(v, { from: "7", buckets: [["nf1"], ["nf2"]] });
      return ["recovered"];
    },
  });
  assert.deepEqual(out, ["recovered"]);
  assert.deepEqual(fetched, ["8", "7"]);
  assert.deepEqual(mem.counts(), { rememberCalls: 0, replaceCalls: 1 });
  assert.deepEqual(mem.snapshot(), { first: "7", epoch: "8", closed: [["nf1"]], open: ["nf2"] });
});

test("transient network error on initial fetch leaves cached history intact", async () => {
  const fetched = [];
  const mem = makeStore(initialCache);
  await assert.rejects(
    syncShieldedBuckets({
      pool: "p",
      cursor: "0",
      hasHoldings: true,
      store: mem.store,
      fetchBuckets: async from => { fetched.push(from); throw new Error("network timeout"); },
      verify: () => { throw new Error("should not reach verify"); },
    }),
    /network timeout/,
  );
  assert.deepEqual(fetched, ["8"]);
  assert.deepEqual(mem.counts(), { rememberCalls: 0, replaceCalls: 0 });
  assert.deepEqual(mem.snapshot(), initialCache);
});

test("storage quota error in rememberBuckets leaves cached history intact", async () => {
  const fetched = [];
  const mem = makeStore(initialCache, { failRemember: new Error("QuotaExceededError") });
  await assert.rejects(
    syncShieldedBuckets({
      pool: "p",
      cursor: "0",
      hasHoldings: true,
      store: mem.store,
      fetchBuckets: async from => { fetched.push(from); return reply("7", "8", "8", [["nf2"]]); },
      verify: () => ["ok"],
    }),
    /QuotaExceededError/,
  );
  assert.deepEqual(fetched, ["8"]);
  assert.deepEqual(mem.counts(), { rememberCalls: 1, replaceCalls: 0 });
  assert.deepEqual(mem.snapshot(), initialCache);
});

test("non-border verification error (e.g. bad account proof) leaves cached history intact", async () => {
  const fetched = [];
  const mem = makeStore(initialCache);
  await assert.rejects(
    syncShieldedBuckets({
      pool: "p",
      cursor: "0",
      hasHoldings: true,
      store: mem.store,
      fetchBuckets: async from => { fetched.push(from); return reply("7", "8", "8", [["nf2"]]); },
      verify: () => { throw new Error("Invalid certified account proof."); },
    }),
    /Invalid certified account proof/,
  );
  assert.deepEqual(fetched, ["8"]);
  assert.deepEqual(mem.counts(), { rememberCalls: 0, replaceCalls: 0 });
  assert.deepEqual(mem.snapshot(), initialCache);
});

test("recovery retry fetch failure leaves original cached history intact and readable", async () => {
  const fetched = [];
  const mem = makeStore(initialCache);
  await assert.rejects(
    syncShieldedBuckets({
      pool: "p",
      cursor: "0",
      hasHoldings: true,
      store: mem.store,
      fetchBuckets: async from => {
        fetched.push(from);
        if (from === "8") return reply("7", "8", "8", [["nf2"]]);
        throw new Error("retry network timeout");
      },
      verify: () => { throw new Error("a nullifier no validator recorded: Insert"); },
    }),
    /retry network timeout/,
  );
  assert.deepEqual(fetched, ["8", "7"]);
  assert.deepEqual(mem.counts(), { rememberCalls: 0, replaceCalls: 0 });
  assert.deepEqual(mem.snapshot(), initialCache);
  assert.deepEqual(await mem.store.resume("p", "0"), { from: "8", memory: 0n, closed: [["nf1", "nf2"]], hasHead: true });
});

test("recovery retry verification failure leaves original cached history intact and readable", async () => {
  const fetched = [];
  let calls = 0;
  const mem = makeStore(initialCache);
  await assert.rejects(
    syncShieldedBuckets({
      pool: "p",
      cursor: "0",
      hasHoldings: true,
      store: mem.store,
      fetchBuckets: async from => {
        fetched.push(from);
        if (from === "8") return reply("7", "8", "8", [["nf2"]]);
        return reply("7", "7", "8", [["nf1"], ["nf2"]]);
      },
      verify: () => {
        calls++;
        if (calls === 1) throw new Error("a nullifier no validator recorded: Insert");
        throw new Error("The bucket commitment does not match the certified account.");
      },
    }),
    /does not match the certified account/,
  );
  assert.deepEqual(fetched, ["8", "7"]);
  assert.deepEqual(mem.counts(), { rememberCalls: 0, replaceCalls: 0 });
  assert.deepEqual(mem.snapshot(), initialCache);
  assert.deepEqual(await mem.store.resume("p", "0"), { from: "8", memory: 0n, closed: [["nf1", "nf2"]], hasHead: true });
});

test("recovery atomic replace QuotaExceededError leaves original cached history intact and readable", async () => {
  const fetched = [];
  let calls = 0;
  const mem = makeStore(initialCache, { failReplace: new Error("QuotaExceededError") });
  await assert.rejects(
    syncShieldedBuckets({
      pool: "p",
      cursor: "0",
      hasHoldings: true,
      store: mem.store,
      fetchBuckets: async from => {
        fetched.push(from);
        if (from === "8") return reply("7", "8", "8", [["nf2"]]);
        return reply("7", "7", "8", [["nf1"], ["nf2"]]);
      },
      verify: () => {
        calls++;
        if (calls === 1) throw new Error("a nullifier no validator recorded: Insert");
        return ["recovered"];
      },
    }),
    /QuotaExceededError/,
  );
  assert.deepEqual(fetched, ["8", "7"]);
  assert.deepEqual(mem.counts(), { rememberCalls: 0, replaceCalls: 1 });
  assert.deepEqual(mem.snapshot(), initialCache);
  assert.deepEqual(await mem.store.resume("p", "0"), { from: "8", memory: 0n, closed: [["nf1", "nf2"]], hasHead: true });
});

test("replaceBuckets refuses a reply that does not start at first_epoch (kills N54)", async () => {
  await assert.rejects(
    replaceBuckets("pool-prefix-guard", reply("7", "8", "8", [["nf2"]])),
    /must start at the account's first epoch/,
  );
});

test("rolled-back nullifier checkpoint is refused and never triggers border-shift cache replacement", async () => {
  assert.equal(isBucketBorderError(new Error("Rolled-back nullifier checkpoint.")), false);
  assert.equal(isBucketBorderError(new Error("Epoch cursor mismatch.")), true);
  const fetched = [];
  const mem = makeStore(initialCache);
  await assert.rejects(
    syncShieldedBuckets({
      pool: "p",
      cursor: "0",
      hasHoldings: true,
      store: mem.store,
      fetchBuckets: async from => { fetched.push(from); return reply("7", "8", "8", [["nf2"]]); },
      verify: () => { throw new Error("Rolled-back nullifier checkpoint."); },
    }),
    /Rolled-back/,
  );
  assert.deepEqual(fetched, ["8"]);
  assert.deepEqual(mem.counts(), { rememberCalls: 0, replaceCalls: 0 });
  assert.deepEqual(mem.snapshot(), initialCache);
});
