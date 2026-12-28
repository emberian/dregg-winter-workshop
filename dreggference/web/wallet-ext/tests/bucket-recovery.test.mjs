// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { test } from "node:test";
import { memoryBucketStore, rememberBuckets, replaceBuckets, resumeBuckets, syncShieldedBuckets, verificationBuckets } from "../src/bucket-history.ts";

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

test("a reopened Node wallet checks the full history without forgetting earlier spends", async () => {
  const store = memoryBucketStore();
  const sync = (pool, cursor, buckets, ok = true) => syncShieldedBuckets({
    store, pool, cursor, hasHoldings: true,
    fetchBuckets: async from => {
      assert.equal(from, "0");
      return reply("7", "7", String(6 + buckets.length), buckets);
    },
    verify: (resume, b) => {
      if (!ok) throw new Error("invalid account opening");
      return verificationBuckets(resume, b);
    },
  });
  await sync("a", "0", [["n1"], ["n2"]]);
  await assert.rejects(sync("a", "8", [["n1", "n3"]]), /leaves out spends/);
  await assert.rejects(sync("a", "0", [["n1", "n2", "n3"]], false), /invalid account opening/);
  assert.deepEqual(await store.recorded("a"), ["n1", "n2"]);
  await sync("b", "0", [["other"]]);
  assert.deepEqual(await sync("a", "0", [["n1", "n2"], ["n4"]]), { from: "7", buckets: [["n1", "n2"], ["n4"]] });
  await assert.rejects(store.replace("a", reply("7", "8", "8", [[]])), /full nullifier history/);
  assert.deepEqual(await store.recorded("a"), ["n1", "n2", "n4"]);
  assert.deepEqual(await store.recorded("b"), ["other"]);
});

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
      recorded: async () => state ? [...state.closed.flat(), ...state.open] : [],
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

// --- A node that answers with an older state, which the committee did sign ---

/** What the saved history needs of IndexedDB: transactions that commit when nothing is asked of them any more, or not at all. */
function memoryIndexedDB() {
  let kept = { heads: new Map(), epochs: new Map() };
  const id = k => JSON.stringify(k);
  const within = (k, r) => k >= r.lower && (r.openEnd ? k < r.upper : k <= r.upper);
  globalThis.IDBKeyRange = { bound: (lower, upper, _openStart = false, openEnd = false) => {
    if (id(lower) > id(upper) || id(lower) === id(upper) && openEnd) throw new Error("DataError");
    return { lower: id(lower), upper: id(upper), openEnd };
  } };
  const transaction = () => {
    const now = { heads: new Map(kept.heads), epochs: new Map(kept.epochs) }, tx = { error: null };
    let asked = 0, over = false;
    const ask = act => {
      if (over) throw new Error("TransactionInactiveError");
      const r = {};
      asked++;
      setImmediate(() => { if (over) return; r.result = act(); asked--; r.onsuccess?.(); settle(); });
      return r;
    };
    const settle = () => setImmediate(() => { if (over || asked) return; over = true; kept = now; tx.oncomplete?.(); });
    const store = m => ({
      get: k => ask(() => m.get(id(k))),
      put: (v, k) => ask(() => { m.set(id(k), structuredClone(v)); }),
      add: (v, k) => ask(() => { assert.ok(!m.has(id(k))); m.set(id(k), structuredClone(v)); }),
      delete: k => ask(() => { for (const x of [...m.keys()]) if (typeof k === "object" && "lower" in k ? within(x, k) : x === id(k)) m.delete(x); }),
      getAll: r => ask(() => [...m.keys()].filter(x => within(x, r)).sort().map(x => m.get(x))),
    });
    tx.objectStore = name => store(now[name]);
    tx.abort = () => { if (over) throw new Error("InvalidStateError"); over = true; setImmediate(() => tx.onabort?.()); };
    return tx;
  };
  globalThis.indexedDB = { open: () => { const r = { result: { transaction, close() {} } }; setImmediate(() => r.onsuccess()); return r; } };
}
memoryIndexedDB();

/** A verifier that has just been loaded, of an answer under the older state, whose spends are `signed`. */
const loaded = signed => (resume, b) => {
  const all = verificationBuckets(resume, b).buckets.flat();
  if (signed.join() !== all.join()) throw new Error("not the nullifiers of the validator's state");
  return all;
};

test("after a reload, an older signed state cut into other epochs does not take a recorded spend back", async () => {
  await rememberBuckets("old", reply("7", "7", "8", [["nf1", "nf2"], []]));
  const verify = loaded(["nf1"]);
  const before = await resumeBuckets("old", "0");
  // In epoch 7 only the first spend, which the saved prefix contradicts, so the whole history is read again.
  const old = { 7: reply("7", "7", "8", [["nf1"], []]), 8: reply("7", "8", "8", [[]]) };
  const taken = [];
  await assert.rejects(syncShieldedBuckets({
    pool: "old", cursor: "0", hasHoldings: true, fetchBuckets: async from => old[from],
    verify: (r, b) => { const all = verify(r, b); taken.push(all); return all; },
  }), /leaves out spends/);
  assert.deepEqual(taken, [], "the verifier has not taken it either, or the next answer would be read against it");
  assert.deepEqual(await resumeBuckets("old", "0"), before);
});

test("the saved history is only replaced by one that begins with all of it", async () => {
  await rememberBuckets("one", reply("7", "7", "8", [["nf1", "nf2"], ["nf3"]]));
  const before = await resumeBuckets("one", "0");
  for (const buckets of [[["nf1", "nf2"], []], [["nf1"], ["nf3"]], [["nf2", "nf1"], ["nf3"]], [[], []]]) {
    await assert.rejects(replaceBuckets("one", reply("7", "7", "8", buckets)), /leaves out spends/);
    assert.deepEqual(await resumeBuckets("one", "0"), before);
  }
  await assert.rejects(replaceBuckets("one", reply("7", "8", "8", [["nf1", "nf2", "nf3"]])), /must start at the account's first epoch/);
  // The same spends and one more, with the borders elsewhere.
  await replaceBuckets("one", reply("7", "7", "9", [["nf1"], ["nf2", "nf3"], ["nf4"]]));
  assert.deepEqual(await resumeBuckets("one", "0"), { from: "9", memory: 0n, closed: [["nf1"], ["nf2", "nf3"]], hasHead: true });
});

test("a history of one epoch is held to as well", async () => {
  await rememberBuckets("single", reply("7", "7", "7", [["nf1"]]));
  await assert.rejects(replaceBuckets("single", reply("7", "7", "7", [[]])), /leaves out spends/);
  await replaceBuckets("single", reply("7", "7", "8", [[], ["nf1"]]));
  assert.deepEqual(await resumeBuckets("single", "0"), { from: "8", memory: 0n, closed: [[]], hasHead: true });
});

test("what the wallet says to an older state is no reason to read the whole history again", async () => {
  const fetched = [], mem = makeStore(initialCache);
  await assert.rejects(syncShieldedBuckets({
    pool: "p", cursor: "8", hasHoldings: true, store: mem.store,
    fetchBuckets: async from => { fetched.push(from); return reply("7", "8", "8", [[]]); },
    verify: () => { throw new Error("The node shows an older state of the notes than this wallet has seen."); },
  }), /older state/);
  assert.deepEqual([fetched, mem.counts(), mem.snapshot()], [["8"], { rememberCalls: 0, replaceCalls: 0 }, initialCache]);
});

test("a verifier that has forgotten the account does not make the wallet take an older signed state", async () => {
  // It holds one account at a time, so the wallet's other account takes its place. What is saved still has every spend.
  await rememberBuckets("other", reply("7", "7", "8", [["nf1"], ["nf2"]]));
  const before = await resumeBuckets("other", "0"), verify = loaded(["nf1"]);
  // The older state fits all that is closed, so the verifier takes it. It is asked twice: the second answer is read against the first.
  for (const cursor of ["0", "8"]) {
    let read = false;
    await assert.rejects(syncShieldedBuckets({
      pool: "other", cursor, hasHoldings: true, fetchBuckets: async () => reply("7", "8", "8", [[]]),
      verify: (r, b) => { read = true; return cursor === "0" ? verify(r, b) : verificationBuckets(r, b); },
    }), /rolled back a recorded nullifier/);
    assert.ok(read);
    assert.deepEqual(await resumeBuckets("other", "0"), before);
  }
});
