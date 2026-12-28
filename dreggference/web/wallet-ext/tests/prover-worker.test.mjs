// SPDX-License-Identifier: AGPL-3.0-or-later
import { strict as assert } from "node:assert";
import test from "node:test";

// Minimal valid WebAssembly binary exporting:
//   memory (1 page), ssq_alloc(n)->ptr, ssq_free(p,n), ssq_prewarm(), ssq_gpu(), ssq_prove(p,n)->u64, ssq_check(p,n)->u64
// Behavior of ssq_prove(p, n):
//   - Copies job bytes at memory[p..p+n] (already placed by answered()), writes sentinel 0xde,0xad,0xbe,0xef at offset 4096
//     (and leaves job bytes at p), increments a counter at memory[0] (global instance state).
//   - If memory[p] == 0xff: executes `unreachable` (traps with WebAssembly.RuntimeError, leaving memory dirty unless caller wipes!).
//   - If memory[p] == 0xfe: returns status=1 + "bad witness" (non-fatal application error).
//   - Otherwise: returns status=0 + [counter_byte, prewarm_flag_byte] at offset 8192.
function makeTestProverWasm() {
  const leb = n => {
    const out = [];
    do { let b = n & 0x7f; n >>>= 7; if (n) b |= 0x80; out.push(b); } while (n);
    return out;
  };
  const sleb = n => {
    const out = [];
    let more = true;
    while (more) {
      let b = n & 0x7f; n >>= 7;
      if ((n === 0 && (b & 0x40) === 0) || (n === -1 && (b & 0x40) !== 0)) more = false; else b |= 0x80;
      out.push(b);
    }
    return out;
  };
  const str = s => [...leb(s.length), ...[...s].map(c => c.charCodeAt(0))];
  const sec = (id, body) => [id, ...leb(body.length), ...body];
  const vec = items => [...leb(items.length), ...items.flat()];

  // Types:
  // 0: () -> ()
  // 1: (i32) -> (i32)
  // 2: (i32, i32) -> ()
  // 3: (i32, i32) -> (i64)
  const types = sec(1, vec([
    [0x60, 0, 0],
    [0x60, 1, 0x7f, 1, 0x7f],
    [0x60, 2, 0x7f, 0x7f, 0],
    [0x60, 2, 0x7f, 0x7f, 1, 0x7e],
  ]));

  // Functions:
  // 0: ssq_alloc (type 1)
  // 1: ssq_free (type 2)
  // 2: ssq_prewarm (type 0)
  // 3: ssq_gpu (type 0)
  // 4: ssq_prove (type 3)
  // 5: ssq_check (type 3)
  const funcs = sec(3, vec([[1], [2], [0], [0], [3], [3]]));
  // Memory: 1 page min (64 KiB)
  const mem = sec(5, vec([[0x00, 1]]));
  const exports = sec(7, vec([
    [...str("memory"), 0x02, 0],
    [...str("ssq_alloc"), 0x00, 0],
    [...str("ssq_free"), 0x00, 1],
    [...str("ssq_prewarm"), 0x00, 2],
    [...str("ssq_gpu"), 0x00, 3],
    [...str("ssq_prove"), 0x00, 4],
    [...str("ssq_check"), 0x00, 5],
  ]));

  const body = (locals, instrs) => {
    const b = [...vec(locals), ...instrs, 0x0b];
    return [...leb(b.length), ...b];
  };
  // ssq_alloc(n): always return 1024 (bump-free fixed job buffer in test wasm)
  const fnAlloc = body([], [0x41, ...sleb(1024)]);
  // ssq_free(p, n): no-op
  const fnFree = body([], []);
  // ssq_prewarm(): memory[4] = 1
  const fnPrewarm = body([], [0x41, 4, 0x41, 1, 0x3a, 0, 0]);
  // ssq_gpu(): no-op
  const fnGpu = body([], []);
  // ssq_prove(p, n):
  //   memory[4096..4100] = 0xefbeadde (little-endian 0xde,0xad,0xbe,0xef)
  //   if memory[p] == 0xff -> unreachable
  //   memory[0] = memory[0] + 1
  //   if memory[p] == 0xfe -> memory[8192]=1, memory[8193]=69 ('E'), return (8192<<32)|2
  //   memory[8192]=0, memory[8193]=memory[0], memory[8194]=memory[4], return (8192<<32)|3
  const fnProve = body([], [
    // i32.store(4096, 0xefbeadde)
    0x41, ...sleb(4096), 0x41, ...sleb(-272716322), 0x36, 2, 0,
    // if (i32.load8_u(local 0) == 0xff) unreachable
    0x20, 0, 0x2d, 0, 0, 0x41, ...sleb(0xff), 0x46,
    0x04, 0x40,
      0x00, // unreachable
    0x0b,
    // memory[0] += 1
    0x41, 0, 0x41, 0, 0x2d, 0, 0, 0x41, 1, 0x6a, 0x3a, 0, 0,
    // if (i32.load8_u(local 0) == 0xfe) { memory[8192]=1; memory[8193]=69; return (8192<<32)|2; }
    0x20, 0, 0x2d, 0, 0, 0x41, ...sleb(0xfe), 0x46,
    0x04, 0x40,
      0x41, ...sleb(8192), 0x41, 1, 0x3a, 0, 0,
      0x41, ...sleb(8193), 0x41, 69, 0x3a, 0, 0,
      0x42, ...sleb(8192), 0x42, 32, 0x86, 0x42, 2, 0x84, 0x0f,
    0x0b,
    // memory[8192] = 0; memory[8193] = memory[0]; memory[8194] = memory[4]; return (8192<<32)|3
    0x41, ...sleb(8192), 0x41, 0, 0x3a, 0, 0,
    0x41, ...sleb(8193), 0x41, 0, 0x2d, 0, 0, 0x3a, 0, 0,
    0x41, ...sleb(8194), 0x41, 4, 0x2d, 0, 0, 0x3a, 0, 0,
    0x42, ...sleb(8192), 0x42, 32, 0x86, 0x42, 3, 0x84,
  ]);
  // ssq_check(p, n): return (8192<<32)|1 with memory[8192]=0
  const fnCheck = body([], [
    0x41, ...sleb(8192), 0x41, 0, 0x3a, 0, 0,
    0x42, ...sleb(8192), 0x42, 32, 0x86, 0x42, 1, 0x84,
  ]);

  const code = sec(10, vec([fnAlloc, fnFree, fnPrewarm, fnGpu, fnProve, fnCheck]));
  return new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, ...types, ...funcs, ...mem, ...exports, ...code]);
}

const TEST_WASM = makeTestProverWasm();

test("Part A: inWorker keeps one warm worker across jobs, prewarms, respawns only on fatal crash, and closes on lock", async () => {
  const { inWorker, STOPPED } = await import("../src/prover.ts");
  let spawned = 0;
  let terminated = 0;
  let prewarmed = 0;
  const workers = [];

  class FakeWorker {
    onmessage = null;
    onerror = null;
    onmessageerror = null;
    dead = false;
    jobs = 0;
    constructor() { spawned++; workers.push(this); }
    postMessage(msg) {
      if (this.dead) return;
      queueMicrotask(() => {
        if (this.dead) return;
        if (msg.prewarm) {
          prewarmed++;
          this.onmessage?.({ data: { id: msg.id, ready: true } });
          return;
        }
        this.jobs++;
        const first = msg.job[0];
        if (first === 0xfe) {
          this.onmessage?.({ data: { id: msg.id, error: "bad witness", fatal: false } });
        } else if (first === 0xff) {
          this.onmessage?.({ data: { id: msg.id, error: STOPPED, fatal: true } });
        } else if (first === 0xfd) {
          // Simulate child thread crash broadcast on `msg.stopped` while worker is blocked
          const ch = new BroadcastChannel(msg.stopped);
          ch.postMessage("died");
          ch.close();
        } else if (first === 0xfc) {
          throw new Error("sync postMessage failure");
        } else {
          const proof = new Uint8Array([spawned, this.jobs, first]);
          this.onmessage?.({ data: { id: msg.id, proof } });
        }
      });
    }
    terminate() { if (!this.dead) { this.dead = true; terminated++; } }
  }

  const prove = inWorker(() => new FakeWorker());
  assert.equal(typeof prove.prewarm, "function", "inWorker must expose prewarm()");
  assert.equal(typeof prove.close, "function", "inWorker must expose close()");

  await prove.prewarm("spends");
  assert.equal(spawned, 1, "prewarm spawns one persistent worker");
  assert.equal(prewarmed, 1);

  const p1 = await prove(new Uint8Array([11]));
  const p2 = await prove(new Uint8Array([22]));
  assert.deepEqual([...p1], [1, 1, 11]);
  assert.deepEqual([...p2], [1, 2, 22]);
  assert.equal(spawned, 1, "second job must reuse the warm worker");
  assert.equal(terminated, 0, "warm worker must not be terminated after normal proof");

  // Non-fatal application error must keep the warm worker alive.
  await assert.rejects(prove(new Uint8Array([0xfe])), /bad witness/);
  assert.equal(terminated, 0, "non-fatal error must keep warm worker alive");
  const p3 = await prove(new Uint8Array([33]));
  assert.deepEqual([...p3], [1, 4, 33]);

  // Fatal RuntimeError / STOPPED with a queued Job 2: Job 2 must NOT post to dead worker; it must respawn cleanly!
  const fatalP = prove(new Uint8Array([0xff]));
  const queuedAfterFatalP = prove(new Uint8Array([44]));
  await assert.rejects(fatalP, new RegExp(STOPPED.replace(".", "\\.")));
  assert.equal(terminated, 1, "fatal error must terminate worker before queued job runs");
  const p4 = await queuedAfterFatalP;
  assert.deepEqual([...p4], [2, 1, 44]);
  assert.equal(spawned, 2, "queued job after fatal crash must spawn fresh worker");

  // Synchronous postMessage throw must reject promptly (never hang) and reset cleanly.
  const origPost = workers[1].postMessage.bind(workers[1]);
  workers[1].postMessage = () => { throw new Error("sync postMessage boom"); };
  await assert.rejects(prove(new Uint8Array([66])), /sync postMessage boom/);
  assert.equal(terminated, 2, "sync postMessage failure must terminate worker");
  workers[1].postMessage = origPost;
  const pAfterSyncErr = await prove(new Uint8Array([67]));
  assert.deepEqual([...pAfterSyncErr], [3, 1, 67]);

  // Child thread crash on BroadcastChannel(stopped) terminates blocked worker.
  await assert.rejects(prove(new Uint8Array([0xfd])), new RegExp(STOPPED.replace(".", "\\.")));
  assert.equal(terminated, 3, "stopped channel must terminate blocked worker");

  // Explicit close (e.g. wallet lock) terminates warm worker cleanly.
  const p5 = await prove(new Uint8Array([55]));
  assert.deepEqual([...p5], [4, 1, 55]);
  await prove.close();
  assert.equal(terminated, 4, "close() must terminate warm worker");
});

test("Finding #2 & #5: prover(warm) serializes concurrent jobs, never runs job 2 on a trapped instance, and wipes linear memory on trap and close", async () => {
  const { prover, STOPPED } = await import("../src/prover.ts");
  const origInstantiate = WebAssembly.instantiate;
  const memories = [];
  let releaseFirstFetch;
  const firstFetchGate = new Promise(r => { releaseFirstFetch = r; });
  let fetchCalls = 0;

  WebAssembly.instantiate = async (mod, imports) => {
    const inst = await origInstantiate(mod, imports);
    memories.push(inst.exports.memory);
    return inst;
  };
  try {
    const load = async () => {
      fetchCalls++;
      if (fetchCalls === 1) await firstFetchGate;
      return TEST_WASM.slice();
    };
    const prove = prover(load, load, load, true);
    // Start two concurrent jobs BEFORE the first instantiation finishes.
    // Job 1 triggers a real WASM `unreachable` trap; Job 2 MUST NOT run on the trapped instance!
    const j1 = new Uint8Array([0xff, 0xaa, 0xbb, 0xcc]);
    const j2 = new Uint8Array([0x07, 0x08]);
    const p1 = prove(j1);
    const p2 = prove(j2);
    releaseFirstFetch();

    await assert.rejects(p1, new RegExp(STOPPED.replace(".", "\\.")));
    // Finding #5: linear memory of the trapped instance MUST be wiped to zero!
    assert.equal(memories.length >= 1, true);
    const trappedMem = new Uint8Array(memories[0].buffer);
    assert.equal(trappedMem.every(b => b === 0), true, "trapped WASM linear memory must be zeroed");

    // Finding #2: Job 2 must succeed on a fresh instance (counter=1, prewarmed=1), NOT on memories[0]!
    const res2 = await p2;
    assert.equal(memories.length, 2, "job 2 must instantiate a fresh WASM instance after job 1 trapped");
    assert.deepEqual([...res2], [1, 1], "job 2 must run on fresh prewarmed instance");

    // Subsequent job reuses warm instance 2 (counter=2).
    const res3 = await prove(new Uint8Array([0x09]));
    assert.deepEqual([...res3], [2, 1], "job 3 must reuse warm instance 2");

    // Close on lock wipes warm linear memory.
    assert.equal(typeof prove.close, "function", "prover() must expose close()");
    await prove.close();
    const closedMem = new Uint8Array(memories[1].buffer);
    assert.equal(closedMem.every(b => b === 0), true, "close() must wipe warm linear memory");

    // Close during a hung loader rejects & wipes pending job synchronously without blocking next generation.
    let neverResolves;
    const hungProve = prover(() => new Promise(r => { neverResolves = r; }), load, load, true);
    const hungJob = new Uint8Array([0x33, 0x44, 0x55]);
    const hungP = hungProve(hungJob);
    await new Promise(r => setTimeout(r, 5));
    await hungProve.close();
    await assert.rejects(hungP, new RegExp(STOPPED.replace(".", "\\.")));
    assert.equal(hungJob.every(b => b === 0), true, "pending job behind hung loader must be wiped immediately on close()");
    void neverResolves;
  } finally {
    WebAssembly.instantiate = origInstantiate;
  }
});

test("Finding #1: offscreen.ts owns the stopped channel, terminates a blocked proof-worker on child crash, and rejects waiting callers", async () => {
  const prevNav = Object.getOwnPropertyDescriptor(globalThis, "navigator");
  const prevChrome = globalThis.chrome;
  const prevSW = globalThis.ServiceWorker;
  const prevWorker = globalThis.Worker;

  class FakeServiceWorker { constructor(url) { this.scriptURL = url; } }
  const navSw = { onmessage: null };
  let terminated = 0;
  let lastStopped;
  let workerCount = 0;

  class BlockingWorker {
    onerror = null;
    onmessageerror = null;
    ports = [];
    constructor() { workerCount++; }
    postMessage(msg) {
      if (msg.stopped) lastStopped = msg.stopped;
      if (msg.reply) this.ports.push(msg.reply);
      // Block forever on job[0] === 0xfd (simulating Atomics.wait while child thread dies); reply normally otherwise.
      if (msg.job && msg.job[0] !== 0xfd && msg.reply) {
        queueMicrotask(() => {
          const proof = new Uint8Array([42]);
          msg.reply.postMessage({ proof }, [proof.buffer]);
          msg.reply.close();
        });
      }
    }
    terminate() { terminated++; for (const p of this.ports) p.close(); this.ports.length = 0; }
  }

  Object.defineProperty(globalThis, "navigator", { value: { serviceWorker: navSw }, configurable: true });
  globalThis.chrome = { runtime: { getURL: p => `chrome-extension://test/${p}` } };
  globalThis.ServiceWorker = FakeServiceWorker;
  globalThis.Worker = BlockingWorker;

  try {
    await import(`../src/offscreen.ts?t=${Date.now()}-${Math.random()}`);
    assert.equal(typeof navSw.onmessage, "function");
    const bg = new FakeServiceWorker("chrome-extension://test/background.js");

    const { port1, port2 } = new MessageChannel();
    const replyP = new Promise((resolve, reject) => {
      const t = setTimeout(() => reject(new Error("HANG: offscreen.ts did not reject waiting caller on stopped broadcast")), 250);
      port1.onmessage = ({ data }) => { clearTimeout(t); port1.close(); resolve(data); };
    });
    const job = new Uint8Array([0xfd, 1, 2, 3]);
    navSw.onmessage({ source: bg, ports: [port2], data: { job } });

    assert.equal(typeof lastStopped, "string", "offscreen.ts must pass a stopped channel name to proof-worker");
    // Simulate dead child thread broadcasting on `stopped` while proof-worker is blocked in Atomics.wait.
    const ch = new BroadcastChannel(lastStopped);
    ch.postMessage("thread-died");
    ch.close();

    const reply = await replyP;
    assert.equal(terminated, 1, "offscreen.ts must terminate the blocked worker");
    assert.match(reply.error, /stopped/i);

    // Next job spawns a fresh worker and succeeds.
    const ch2 = new MessageChannel();
    const okP = new Promise((resolve, reject) => {
      const t = setTimeout(() => reject(new Error("second job after crash timed out")), 250);
      ch2.port1.onmessage = ({ data }) => { clearTimeout(t); ch2.port1.close(); resolve(data); };
    });
    navSw.onmessage({ source: bg, ports: [ch2.port2], data: { job: new Uint8Array([1]) } });
    const ok = await okP;
    assert.deepEqual([...ok.proof], [42]);
    assert.equal(workerCount, 2);
    // Clean up offscreen.ts warm worker + BroadcastChannel so no handles stay open.
    navSw.onmessage({ source: bg, ports: [], data: { close: true } });
    assert.equal(terminated, 2);
  } finally {
    if (prevNav) Object.defineProperty(globalThis, "navigator", prevNav); else delete globalThis.navigator;
    if (prevChrome === undefined) delete globalThis.chrome; else globalThis.chrome = prevChrome;
    if (prevSW === undefined) delete globalThis.ServiceWorker; else globalThis.ServiceWorker = prevSW;
    if (prevWorker === undefined) delete globalThis.Worker; else globalThis.Worker = prevWorker;
  }
});

test("Finding #3 & #4: offscreen-client terminates worker on timeout, and lock/close bumps generation to reject in-flight and wipe pending jobs", async () => {
  const prevSelf = globalThis.self;
  const prevChrome = globalThis.chrome;
  const prevClients = globalThis.clients;

  let docOpen = false;
  let closeDocCalls = 0;
  let createDocCalls = 0;
  let releaseCreateDoc;
  let postedToClient = [];
  let clientClosedMessages = 0;

  const clientPorts = [];
  const fakeClient = {
    url: "chrome-extension://test/offscreen.html",
    postMessage(msg, transfer) {
      if (msg?.close) {
        clientClosedMessages++;
        for (const p of clientPorts) p.close();
        clientPorts.length = 0;
        return;
      }
      if (Array.isArray(transfer)) for (const x of transfer) if (x && typeof x.close === "function") clientPorts.push(x);
      postedToClient.push(msg);
      // Never reply (simulates hung worker / slow in-flight proof)
    },
  };

  globalThis.chrome = {
    runtime: {
      ContextType: { OFFSCREEN_DOCUMENT: "OFFSCREEN_DOCUMENT" },
      getURL: p => `chrome-extension://test/${p}`,
      getContexts: async () => docOpen ? [{ documentUrl: "chrome-extension://test/offscreen.html" }] : [],
    },
    offscreen: {
      Reason: { WORKERS: "WORKERS" },
      createDocument: async () => {
        createDocCalls++;
        if (releaseCreateDoc) {
          const p = releaseCreateDoc;
          releaseCreateDoc = null;
          await p;
        }
        docOpen = true;
      },
      closeDocument: async () => {
        closeDocCalls++;
        docOpen = false;
      },
    },
  };
  globalThis.clients = {
    matchAll: async () => docOpen ? [fakeClient] : [],
  };
  globalThis.self = globalThis;

  try {
    const { offscreenProver } = await import(`../src/offscreen-client.ts?t=${Date.now()}-${Math.random()}`);

    // Finding #3 + sibling invalidation: timeout MUST reject BOTH callers AND end the hung worker!
    const pTimeout = offscreenProver({ timeoutMs: 40 });
    const jTimeout = new Uint8Array([1, 2, 3, 4]);
    const jSibling = new Uint8Array([5, 6, 7, 8]);
    const pSib = pTimeout(jSibling);
    await assert.rejects(pTimeout(jTimeout), /stopped responding/i);
    await assert.rejects(pSib, /stopped responding/i);
    assert.equal(clientClosedMessages > 0 || closeDocCalls > 0, true, "timeout must end the hung offscreen worker");

    // Finding #4a: close() (wallet lock) rejects in-flight jobs immediately instead of waiting for timeout!
    docOpen = true;
    closeDocCalls = 0;
    clientClosedMessages = 0;
    postedToClient = [];
    const pLock = offscreenProver({ timeoutMs: 60_000 });
    assert.equal(typeof pLock.close, "function", "offscreenProver must expose close()");
    const jInflight = new Uint8Array([9, 8, 7, 6]);
    const inflightPromise = pLock(jInflight);
    await new Promise(r => setTimeout(r, 10));
    assert.equal(postedToClient.length, 1, "in-flight job should have been posted");
    const t0 = performance.now();
    await pLock.close();
    await assert.rejects(inflightPromise, /stopped/i);
    assert.equal(performance.now() - t0 < 200, true, "lock must reject in-flight job immediately");
    assert.equal(clientClosedMessages > 0 || closeDocCalls > 0, true, "lock must terminate worker / close offscreen doc");

    // Finding #4b: a job awaiting open()/createDocument when close() runs MUST reject immediately, wipe its witness,
    // NEVER post after lock, AND tear down the late-created offscreen document!
    docOpen = false;
    closeDocCalls = 0;
    postedToClient = [];
    let unlockCreate;
    releaseCreateDoc = new Promise(r => { unlockCreate = r; });
    const jPending = new Uint8Array([0x55, 0x66, 0x77, 0x88]);
    const pendingPromise = pLock(jPending);
    await new Promise(r => setTimeout(r, 10));
    await pLock.close();
    await assert.rejects(pendingPromise, /stopped/i);
    assert.equal(jPending.every(b => b === 0), true, "job from pre-lock generation must be wiped immediately on lock");
    unlockCreate();
    await new Promise(r => setTimeout(r, 10));
    assert.equal(postedToClient.length, 0, "job from pre-lock generation must NEVER be posted after lock");
    assert.equal(docOpen, false, "late createDocument resolving after close() must be torn down");
  } finally {
    if (prevSelf === undefined) delete globalThis.self; else globalThis.self = prevSelf;
    if (prevChrome === undefined) delete globalThis.chrome; else globalThis.chrome = prevChrome;
    if (prevClients === undefined) delete globalThis.clients; else globalThis.clients = prevClients;
  }
});

test("Finding #6: proof-worker does not permanently cache null after a transient threaded fetch failure", async () => {
  const prevSelf = globalThis.self;
  const prevCoi = Object.getOwnPropertyDescriptor(globalThis, "crossOriginIsolated");
  const prevNav = Object.getOwnPropertyDescriptor(globalThis, "navigator");
  const prevFetch = globalThis.fetch;
  const prevCompileStreaming = WebAssembly.compileStreaming;
  const prevWorker = globalThis.Worker;

  const selfObj = { onmessage: null };
  let threadFetches = 0;

  globalThis.self = selfObj;
  Object.defineProperty(globalThis, "crossOriginIsolated", { value: true, configurable: true });
  Object.defineProperty(globalThis, "navigator", { value: { hardwareConcurrency: 4 }, configurable: true });
  globalThis.fetch = async url => {
    const s = String(url);
    if (s.includes(".threads.wasm")) {
      threadFetches++;
      if (threadFetches === 1) return { ok: false, status: 503, arrayBuffer: async () => new ArrayBuffer(0) };
      // Second attempt: return valid single-mem wasm; withThreads will attempt Worker creation which we inspect.
      return { ok: true, status: 200, arrayBuffer: async () => TEST_WASM.slice().buffer };
    }
    return { ok: true, status: 200, arrayBuffer: async () => TEST_WASM.slice().buffer };
  };
  WebAssembly.compileStreaming = async resp => WebAssembly.compile(await resp.arrayBuffer());
  // Fail Worker start cleanly on attempt 2 only AFTER fetch succeeded, or succeed—all we need to observe is threadFetches >= 2!
  globalThis.Worker = class {
    constructor() { throw new Error("no thread worker in unit test"); }
  };

  try {
    await import(`../src/proof-worker.ts?t=${Date.now()}-${Math.random()}`);
    assert.equal(typeof selfObj.onmessage, "function");

    const callJob = async byte => {
      const { port1, port2 } = new MessageChannel();
      const resP = new Promise(resolve => {
        port1.onmessage = ({ data }) => { port1.close(); resolve(data); };
      });
      await selfObj.onmessage({ data: { job: new Uint8Array([byte]), reply: port2 } });
      return resP;
    };

    const r1 = await callJob(1);
    assert.equal(r1.error, undefined, `job 1 failed: ${r1.error}`);
    assert.equal(threadFetches, 1);

    const r2 = await callJob(2);
    assert.equal(r2.error, undefined, `job 2 failed: ${r2.error}`);
    assert.equal(threadFetches, 2, "second job must retry openThreaded instead of hitting cached null forever");
  } finally {
    if (prevSelf === undefined) delete globalThis.self; else globalThis.self = prevSelf;
    if (prevCoi) Object.defineProperty(globalThis, "crossOriginIsolated", prevCoi); else delete globalThis.crossOriginIsolated;
    if (prevNav) Object.defineProperty(globalThis, "navigator", prevNav); else delete globalThis.navigator;
    globalThis.fetch = prevFetch;
    WebAssembly.compileStreaming = prevCompileStreaming;
    if (prevWorker === undefined) delete globalThis.Worker; else globalThis.Worker = prevWorker;
  }
});

test("postJob subarray isolation in inWorker and offscreen-client preserves adjacent bytes and wipes failed copies", async () => {
  const { inWorker } = await import("../src/prover.ts");
  const { offscreenProver } = await import("../src/offscreen-client.ts");
  // 1. inWorker with a subarray view: transfers ONLY the 4 approved bytes, leaves parent adjacent bytes intact, wipes failed copy.
  const parent1 = new Uint8Array([0xaa, 1, 2, 3, 4, 0xbb]);
  const sub1 = parent1.subarray(1, 5);
  let sentPayload1;
  let sentTransfers1;
  let terminated1 = 0;
  const p1 = inWorker(() => ({
    onmessage: null,
    onerror: null,
    onmessageerror: null,
    postMessage(msg, transfer) {
      sentPayload1 = msg.job;
      sentTransfers1 = transfer;
      throw new Error("sync transfer failure");
    },
    terminate() { terminated1++; },
  }));
  await assert.rejects(p1(sub1), /sync transfer failure/);
  assert.equal(terminated1, 1);
  assert.deepEqual([...parent1], [0xaa, 0, 0, 0, 0, 0xbb], "only the approved subarray slice in parent1 may be zeroed");
  assert.notEqual(sentTransfers1[0], parent1.buffer, "must never transfer parent ArrayBuffer for a subarray view");
  assert.equal(sentPayload1.byteLength, 4);
  assert.equal(sentPayload1.every(b => b === 0), true, "copied payload must be zeroed on sync postMessage throw");

  // 2. offscreenProver with a subarray view: transfers ONLY approved bytes and closes port2 on sync throw.
  const prevChrome = globalThis.chrome;
  const prevClients = globalThis.clients;
  const parent2 = new Uint8Array([0xcc, 5, 6, 7, 8, 0xdd]);
  const sub2 = parent2.subarray(1, 5);
  let offPayload;
  let offTransfers;
  let postShouldThrow = false;
  globalThis.chrome = {
    runtime: {
      getURL: p => `chrome-extension://test/${p}`,
      getContexts: async () => [{ documentUrl: "chrome-extension://test/offscreen.html" }],
      ContextType: { OFFSCREEN_DOCUMENT: "OFFSCREEN_DOCUMENT" },
    },
    offscreen: {
      Reason: { WORKERS: "WORKERS" },
      createDocument: async () => {},
      closeDocument: async () => {},
    },
  };
  globalThis.clients = {
    matchAll: async () => [{
      url: "chrome-extension://test/offscreen.html",
      postMessage(msg, transfer) {
        if (msg.close) return;
        offPayload = msg.job;
        offTransfers = transfer;
        if (postShouldThrow) throw new Error("offscreen post failed");
        const port = transfer[0];
        const proof = new Uint8Array([99, msg.job.byteLength]);
        port.postMessage({ proof }, [proof.buffer]);
        port.close();
      },
    }],
  };
  try {
    const off = offscreenProver({ timeoutMs: 250 });
    const out = await off(sub2);
    assert.deepEqual([...out], [99, 4]);
    assert.deepEqual([...parent2], [0xcc, 0, 0, 0, 0, 0xdd], "offscreenProver must leave parent adjacent bytes intact");
    assert.notEqual(offTransfers[1], parent2.buffer, "offscreenProver must not transfer parent ArrayBuffer for a subarray view");
    assert.equal(offPayload.byteLength, 4);

    // Sync postMessage failure wipes copied payload and rejects cleanly without hanging on open port2.
    postShouldThrow = true;
    const parent3 = new Uint8Array([0xee, 9, 10, 0xff]);
    await assert.rejects(off(parent3.subarray(1, 3)), /offscreen post failed/);
    assert.deepEqual([...parent3], [0xee, 0, 0, 0xff]);
    assert.equal(offPayload.every(b => b === 0), true, "offscreen copied payload must be zeroed on throw");
    await off.close();
  } finally {
    globalThis.chrome = prevChrome;
    globalThis.clients = prevClients;
  }
});

test("Studio workers frame the Move witness once and load only the two public files", async () => {
  const { isMoveJob, frameMove, moduleOf, prover } = await import("../src/prover.ts");
  const original = globalThis.fetch;
  const calls = [];
  const bytes = name => name.endsWith("slbc") ? [2, 3] : [4, 5, 6];
  const job = new TextEncoder().encode("DRGAJOB1private");
  const tag = new TextEncoder().encode("DRGAJBW1");
  try {
    globalThis.fetch = async (name, options) => {
      assert.equal(options, undefined);
      calls.push(name);
      return new Response(Uint8Array.from(bytes(name)));
    };
    assert.ok(isMoveJob(job));
    const input = await frameMove(job);
    assert.deepEqual(calls, ["move.words.slbc", "move.words.slrn"]);
    assert.deepEqual([...input], [...tag, job.length,0,0,0,...job, 2,0,0,0,2,3, 3,0,0,0,4,5,6]);
    assert.equal(moduleOf(input, { pieces: 1, spends: 2, names: 3 }), 1);
    assert.equal(isMoveJob(input), false);
    await assert.rejects(frameMove(input), /not a move job/);
    assert.equal(calls.length, 2);
    input.fill(0);
    const fail = async () => { throw new Error("unexpected module load"); };
    const run = prover(fail, fail, fail);
    globalThis.fetch = async () => new Response(null, { status: 404 });
    await assert.rejects(run(job), /did not load/);
    assert.ok(job.every(b => b === 0));
    await run.close();
  } finally { globalThis.fetch = original; }
});

test("page workers give the art prover the bound move and clear both witness buffers", async () => {
  const { withProvingInput, STOPPED, moduleOf } = await import("../src/prover.ts");
  const files = ["public/circuit.slbc", "public/order.slrn"];
  const original = globalThis.fetch, calls = [];
  const raw = () => new TextEncoder().encode("DRGAJOB1private");
  try {
    globalThis.fetch = async name => {
      calls.push(name);
      return new Response(Uint8Array.of(name === files[0] ? 2 : 3));
    };
    const expected = Uint8Array.of(
      ...new TextEncoder().encode("DRGAJBW1"), 15,0,0,0,...raw(), 1,0,0,0,2, 1,0,0,0,3,
    );
    for (const fail of ["", "refusal", "trap"]) {
      const job = raw();
      let used;
      const result = withProvingInput(job, files, async input => {
        used = input;
        await Promise.resolve();
        assert.deepEqual(input, expected);
        assert.equal(moduleOf(input, { pieces: "art" }), "art");
        if (fail === "trap") throw new WebAssembly.RuntimeError("unreachable");
        if (fail) throw new Error("refused by prover");
        return 42;
      });
      if (fail === "trap") await assert.rejects(result, e => e.message === STOPPED);
      else if (fail) await assert.rejects(result, /refused by prover/);
      else assert.equal(await result, 42);
      assert.deepEqual(calls.splice(0), files);
      assert.ok(job.every(b => b === 0) && used.every(b => b === 0));
    }
    for (const job of [expected, new TextEncoder().encode("DRGNV2J1name")]) {
      await withProvingInput(job, files, async input => assert.equal(input, job));
      assert.equal(calls.length, 0);
    }
    const job = raw();
    globalThis.fetch = async () => new Response(null, { status: 404 });
    await assert.rejects(withProvingInput(job, files, async () => assert.fail()), /did not load/);
    assert.ok(job.every(b => b === 0));
  } finally { globalThis.fetch = original; }
});
