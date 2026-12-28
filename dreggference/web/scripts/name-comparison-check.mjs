// SPDX-License-Identifier: AGPL-3.0-or-later
// Exercise the explorer, IndexedDB, file picker, and real guest message port.
// Stand in for the node and the WASM checker at the two process boundaries.
import test from "node:test";
import { createServer } from "vite";
const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");

test("portable name receipts separate historical checks from fresh, read-only comparisons", async t => {
  const server = await createServer({
    cacheDir: "node_modules/.vite-name-comparison-check",
    server: { port: 0, host: "127.0.0.1", strictPort: false, hmr: false },
    plugins: [{
      name: "receipt-view",
      transform(source, id) {
        if (id.endsWith("/views/name-tree.tsx")) return source +
          '\nexport { createSignal }; export { render } from "solid-js/web";';
      },
    }],
  });
  t.after(() => server.close());
  await server.listen();
  const origin = "http://127.0.0.1:" + server.httpServer.address().port;
  const browser = await chromium.launch();
  t.after(() => browser.close());
  const page = await browser.newPage(), errors = [];
  page.on("pageerror", e => errors.push(e));
  await page.route(origin + "/test", r => r.fulfill({ contentType: "text/html", body: "<main></main>" }));
  await page.route(u => u.origin !== origin, r => { errors.push(Error("Unexpected external request")); return r.abort(); });
  await page.goto(origin + "/test");
  const passed = await page.evaluate(async () => {
    const { Receipts, render, createSignal } = await import("/src/views/name-tree.tsx");
    const { keep, receipts } = await import("/src/lib/receipts.ts");
    const root = document.querySelector("main"), passed = [], queries = [], checks = [], visits = [];
    const check = (why, ok) => { if (!ok) throw Error(why + " " + root.innerText.slice(-1300)); passed.push(why); };
    const tick = () => new Promise(resolve => requestAnimationFrame(resolve));
    const until = async (label, ready) => {
      const start = performance.now();
      while (!ready()) {
        if (performance.now() - start > 4000) throw Error(label + " " + root.innerText.slice(-1300));
        await tick();
      }
    };
    const button = name => [...root.querySelectorAll("button")].find(b => b.innerText === name);
    const lookup = () => button("Look up now");
    const originalAgent = () => root.querySelector('.receipt a[href^="#/apps/agent/"]')?.getAttribute("href");
    const { base58 } = await import("/wallet-ext/src/wire.ts");
    const result = () => root.querySelector("[data-comparison]");
    const upload = bytes => {
      const files = new DataTransfer(), input = root.querySelector("input[type=file]");
      files.items.add(new File([bytes], "wrong-name.receipt"));
      input.files = files.files;
      input.dispatchEvent(new Event("change", { bubbles: true }));
    };
    const bytes = (seq, tag = 0) => {
      const b = new Uint8Array(48);
      b[0] = tag;
      new DataView(b.buffer).setBigUint64(40, BigInt(seq), true);
      return b;
    };
    const network = { instance: "inst", vault: "vault", anchor: "anchor", proved: true };
    const [net, setNet] = createSignal(network), [head, setHead] = createSignal(9), [cursor, setCursor] = createSignal(6);
    const state = "00".repeat(50), owner = "11".repeat(32), agent = "22".repeat(32);
    const end = { slot: "agent", agent, verifier: "33".repeat(50), operations: "7", allowed: "3" };
    const place = { key: "44".repeat(50), owner, mode: 1, sequence: "1", expiry: "77", slots: [end], authority: "1152921504606846979" };
    const mounts = [{ segment: "team", owner: agent, key: place.key, sequence: "5", expiry: "88",
      authority: "18446744073709551615", child: owner, path: "team/hq", operations: place.authority }];
    const route = { name: { handle: "org" }, path: ["team"], slot: "agent", place, end, mounts };
    let fresh = route, hold, resume, closed = 0;
    const chain = {
      network: net, url: () => location.origin, link: () => ({ is: "up" }), status: () => ({ certified_seq: head(), settled_by: "proof" }),
      light: () => ({ seq: String(head()), postState: state }), settles: n => ({ done: n < cursor(), progress: "Awaiting settlement" }),
      batch: async seq => ({ seq, header: { seq: BigInt(seq), instance: "vault", postState: state }, digest: "batch" + seq, raw: { header_hex: "header" + seq } }),
    };
    const session = {
      me: () => undefined,
      resolve: () => { throw Error("Used saved contacts"); },
      async checkReceipt(header, b) {
        const batch = String(new DataView(b.buffer, b.byteOffset).getBigUint64(40, true));
        if (header !== "header" + batch) throw Error("Mismatched header");
        checks.push(batch);
        const of = { batch, instance: "inst", header: "batch" + batch, state: state.slice(0, 64), directorySlot: "7" };
        if (b[0] === 1) return { ...of, name: { key: owner }, path: [], slot: "", entry: null };
        if (b[0] === 2) return { ...of, ...route, name: { origin: "https://other.invalid", handle: "bob" } };
        if (b[0] === 3) return { ...of, ...route, instance: "other" };
        return { ...of, ...(batch === "6" ? route : fresh) };
      },
    };
    const original = window.fetch;
    window.fetch = (url, options) => {
      if (!String(url).includes("/explore/batch/")) return original(url, options);
      visits.push(String(url));
      return Promise.resolve(Response.json({ ok: {} }));
    };
    window.Worker = class {
      postMessage({ port, network: selected, custody }) {
        if (selected !== network || custody) throw Error("Not a guest");
        this.port = port;
        port.onmessage = async ({ data: { id, args: [request] } }) => {
          queries.push(request);
          if (hold) await new Promise(resolve => { resume = resolve; });
          const receipt = { batch: "9", bytes: bytes(9) };
          // A lying preview must not override the freshly checked receipt.
          port.postMessage({ reply: id, value: { result: { kind: "Lookup", of: { receipt, owner: agent, end } } } });
        };
      }
      terminate() { closed++; this.port.close(); }
    };
    await keep({ name: "~decoy", batch: "1000", instance: "inst", bytes: bytes(6), use: "Looked up" });
    const dispose = render(() => Receipts({ chain, session }), root);
    await until("saved receipt", () => button("Check"));
    button("Check").click();
    await until("historical check", lookup);
    check("no return link while the historical batch is pending", !originalAgent());
    setCursor(8);
    const originalRoute = "#/apps/agent/" + base58(agent);
    check("saved receipt opens only the checked agent address", originalAgent() === originalRoute && !queries.length);
    check("saved metadata cannot choose a locator or cause a lookup", !queries.length && checks.join() === "6" && root.innerText.includes("@org/team/agent"));
    lookup().click();
    await until("current check", result);
    check("guest gets the checked name, path and slot only", queries.length === 1 && JSON.stringify(queries[0]) ===
      JSON.stringify({ op: { kind: "walk", what: { root: { handle: "org" }, path: ["team"], slot: "agent" } } }));
    check("same endpoint, two distinct batches, current settlement pending", result().dataset.comparison === "same" &&
      result().dataset.mounts === "checked" && result().dataset.settled === "waits" && result().innerText.includes("Pending settlement") &&
      !result().querySelector('a[href="#/apps/named-agent"]') && checks.join() === "6,9");
    setCursor(10);
    check("the settled agent link contains no locator", result().querySelector('a[href="#/apps/named-agent"]') && queries.length === 1);
    const replacement = { ...end, agent: owner, verifier: "77".repeat(50) };
    fresh = { ...route, place: { ...place, slots: [replacement] }, end: replacement };
    lookup().click();
    await until("new verifier", result);
    check("changed agent on a second fresh read", result().dataset.comparison === "changed" && result().innerText.includes("agent verifier changed"));
    check("a different current agent cannot redirect a return", originalAgent() === originalRoute);
    upload(bytes(6));
    await until("import", () => checks.length === 4 && lookup());
    check("import only checks history and clears the earlier comparison", !result() && queries.length === 2);
    fresh = { ...route, ended: { at: 1, why: "noMount" }, place: undefined, end: undefined, mounts: undefined };
    lookup().click();
    await until("revocation", result);
    check("withdrawn delegation leaves historical evidence in place", result().dataset.comparison === "lost" &&
      result().innerText.includes("@org has nobody at") && root.innerText.includes("batch 6"));
    check("a reader can revisit the old address after revocation", originalAgent() === originalRoute);
    for (const change of [{ path: ["fake"] }, { slot: "pay" }, { name: { handle: "evil" } }, { instance: "elsewhere" }]) {
      fresh = { ...route, ...change };
      lookup().click();
      await until("refused wrong answer", () => lookup() && !lookup().disabled);
      check("wrong " + Object.keys(change)[0] + " cannot replace the comparison", !result() && root.querySelector('[data-is="failed"]'));
    }
    fresh = route;
    hold = true;
    lookup().click();
    await until("held guest", () => resume);
    setHead(10); resume();
    await until("stale answer", () => lookup() && !lookup().disabled);
    check("advancing the head discards an in-flight result", !result() && root.innerText.includes("behind"));
    setHead(9); resume = undefined;
    lookup().click();
    await until("second held guest", () => resume);
    upload(bytes(6, 1));
    await until("private receipt", () => root.innerText.includes("Key of a secret name"));
    resume(); await tick();
    const n = queries.length;
    check("a private key cannot launch a lookup or inherit an old answer", !lookup() && !result() && !originalAgent() && n === closed);
    upload(bytes(6, 2));
    await until("site receipt", () => root.innerText.includes("other.invalid"));
    check("a site cannot direct a lookup", !lookup() && !originalAgent() && !root.querySelector('a[href*="other.invalid"]'));
    upload(bytes(6, 3));
    await until("wrong deployment", () => root.innerText.includes("does not match"));
    check("another instance refuses the old receipt", !lookup() && !result() && queries.length === n);
    upload(bytes(6));
    await until("another import", lookup);
    resume = undefined;
    lookup().click();
    await until("held during switch", () => resume);
    setNet({ ...network, anchor: "other" }); resume(); await tick();
    check("a deployment switch removes the action and response", !lookup() && !result() && !originalAgent());
    check("only configured batch URLs, one saved receipt and every guest closed",
      visits.every(v => [6, 9].some(i => v === location.origin + "/explore/batch/" + i)) &&
      (await receipts("inst")).length === 1 && queries.length === closed);
    dispose();
    return passed;
  });
  if (errors.length) throw errors[0];
  for (const label of passed) t.diagnostic(label);
});
