// SPDX-License-Identifier: AGPL-3.0-or-later
// Render the registration page including its saved-name list. The recording
// session counts private lookups independently of the signed lease checks
// exercised with a wallet in wallet-ext/tests/ledger.test.mjs.
import test from "node:test";
import assert from "node:assert/strict";
import { paidName } from "./kept-settlement.mjs";
import { createServer } from "vite";
const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");

test("name management reads only on demand, checks again before signing and refreshes after a write", async t => {
  const server = await createServer({
    optimizeDeps: { include: ["@wallet-standard/core"] },
    server: { port: 0, strictPort: false, host: "127.0.0.1", hmr: false },
    plugins: [{
      name: "name-editor", enforce: "pre",
      resolveId(source, importer) {
        if (importer?.endsWith("/views/names.tsx") && source === "../objects") return "\0available-directory";
      },
      load(id) {
        if (id === "\0available-directory") return 'export const directoryWrite = () => window.canWrite(), directoryReadiness = () => "available", directory = () => ({}), objectHref = () => "";';
      },
      transform(code, id) {
        if (id.endsWith("/views/names.tsx")) return code +
          '\nexport { Search, createSignal }; export { render } from "solid-js/web";';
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
  await page.route(origin + "/test", route => route.fulfill({ contentType: "text/html", body: "<main></main>" }));
  await page.route(u => u.origin !== origin, route => route.abort());
  await page.goto(origin + "/test");
  const passed = await page.evaluate(async () => {
    const { render, createSignal, Search } = await import("/src/views/names.tsx");
    const root = document.querySelector("main"), passed = [], reads = [], writes = [];
    const tick = () => new Promise(resolve => setTimeout(resolve, 0));
    const check = (why, ok) => { if (!ok) throw Error(why + " " + root.innerText.slice(-700)); passed.push(why); };
    const button = label => [...root.querySelectorAll("button")].find(b => (b.getAttribute("aria-label") ?? b.innerText) === label);
    const click = async label => {
      const b = button(label);
      if (!b || b.disabled) throw Error("Unavailable: " + label + " " + root.innerText.slice(-600));
      b.click(); await tick();
    };
    const pin = "aa".repeat(32), key = "cc".repeat(50), path = pin + "/team";
    const [view, update] = createSignal({ account: {}, names: [], activity: [], network: { node: "private" } });
    const me = { address: "wallet", publicKey: "bb".repeat(32) };
    let slotIndex = "0", published;
    let network = { vault: "v", instance: "i", anchor: "a" }, head = "7", owner = pin, sequence = "1", onQuote;
    const chain = { network: () => network, light: () => ({ seq: head }) };
    const wallet = {
      lists: () => ({ get: async () => [] }),
      async directoryQuote() {
        onQuote?.();
        return { nextSlot: "19", committee: "c", lamports: "1000000", slots: "1000", graceSlots: "0" };
      },
    };
    let ledger = { wallet, async takeName(name, opts) {
      writes.push([name, opts]);
      if (opts.recordSeq) { sequence = String(opts.recordSeq); return; }
      const done = { id: "one", seq: "7", status: "done", moved: "-1000000", name,
        lease: { principalPin: pin, nameKey: key }, detail: "Registered @" + name + "." };
      update({ ...view(), names: [name, path], activity: [done] });
      return done;
    } };
    const session = {
      me: () => me, view, ledger: () => ledger, wallets: () => [], elsewhere: () => false,
      actEntry: run => run(ledger), act: run => run(ledger),
      async resolve(target) {
        const text = typeof target === "string" ? target : "@" + target.registered;
        reads.push(target);
        const place = { owner, key, sequence, slotIndex, mode: text.includes("/") ? 1 : 2, expiry: "90", authority: "a",
          solana: me.publicKey, slots: published ? [published] : [{ slot: "mount", segment: "child", child: pin, path: "hq", operations: "1" }] };
        return { kind: "Lookup", of: { name: text.slice(1), owner, changes: sequence, place, receipt: { batch: head } } };
      },
    };
    const [ready, setReady] = createSignal(true);
    window.canWrite = ready;
    const dispose = render(() => Search({ session, chain, initial: "", routes: false }), root);
    await tick();
    const input = root.querySelector('fieldset input[placeholder="@alice"]');
    input.value = "alice"; input.dispatchEvent(new Event("input", { bubbles: true }));
    await click("Register @alice");
    update({ ...view(), names: [...view().names] }); await tick();
    check("registration and overview mount no private readers", writes.length === 1 && !reads.length &&
      root.innerText.includes("Registered @alice.") && button("Manage @" + path));
    await click("Manage @alice");
    update({ ...view(), names: [...view().names] }); await tick();
    check("only the selected record opens and survives a balance refresh", reads.join() === "@alice" && button("Remove"));
    await click("Close @alice");
    await click("Manage @alice");
    check("reopening starts a fresh read even at the same head", reads.length === 2);
    await click("Remove");
    check("separate pre-write and post-write reads", reads.length === 4 && writes.length === 2 &&
      writes[1][1].recordSeq === 2n && writes[1][1].slot === "0" && !writes[1][1].slots.length);
    owner = "ff".repeat(32);
    await click("Remove");
    check("new owner with the same sequence blocks signing", reads.length === 5 && writes.length === 2 &&
      root.innerText.includes("no longer matches") && !button("Remove"));
    owner = pin;
    slotIndex = "9007199254740993";
    await click("Manage @" + path);
    check("a scoped name has its own editor", reads.at(-1).registered === path && button("Remove"));
    await click("Remove");
    check("scoped updates keep the owner path", writes.length === 3 && writes[2][0] === "team" && writes[2][1].mode === "scoped_public" && writes[2][1].slot === slotIndex);
    const scoped = path + "/hq";
    update({ ...view(), names: [...view().names, scoped] }); await tick();
    await click("Manage @" + scoped);
    check("review the entire registered path as a single record", reads.at(-1).registered === scoped && button("Remove"));
    await click("Manage @alice");
    for (const [why, change] of [
      ["checked head", () => { head = "8"; }],
      ["wallet", () => { ledger = { ...ledger }; }],
      ["private route", () => update({ ...view(), network: { node: "other" } })],
      ["deployment", () => { network = { ...network, anchor: "new" }; }],
      ["closed editor", () => button("Close @alice").click()],
    ]) {
      const before = reads.length;
      let changed = false;
      onQuote = () => { change(); changed = true; };
      await click("Remove");
      onQuote = undefined;
      check("review stops after a change involving the " + why, changed && writes.length === 3 && !button("Remove") &&
        reads.length === before + 1 && reads.at(-1) === "@alice");
      if (button("Close @alice")) await click("Close @alice");
      await click("Manage @alice");
    }
    const before = reads.length;
    update({ ...view(), names: [] }); await tick();
    update({ ...view(), names: ["alice"] }); await tick();
    check("a removed selection stays closed when the wallet list returns", reads.length === before && button("Manage @alice") && !button("Remove"));
    slotIndex = "3";
    await click("Manage @alice");
    slotIndex = "7";
    await click("Remove");
    check("a different row invalidates even the same record sequence", writes.length === 3 && root.innerText.includes("record has changed"));
    await click("Close @alice");
    slotIndex = undefined;
    await click("Manage @alice");
    await click("Remove");
    check("a reader without the original slot cannot sign an update", writes.length === 3 && root.innerText.includes("did not verify this record"));
    await click("Close @alice");
    slotIndex = "7";
    const { base58 } = await import("/wallet-ext/src/wire.ts");
    const agent = "af".repeat(32), digest = "ab".repeat(32) + "00".repeat(18);
    chain.state = () => ({ agents: [{ address: agent, mind: { digest } }] });
    let saved;
    const original = ledger.takeName;
    ledger.takeName = async (name, options) => {
      saved = options;
      setReady(false);
      await tick();
      check("an incoming batch leaves the publishing editor mounted", !!button("Close @alice"));
      setReady(true);
      await original(name, options);
      published = { ...options.slots.find(x => x.slot === "agent"), allowed: String((1n << 58n) - 1n) };
    };
    await click("Manage @alice");
    const publish = async () => {
      const chapter = [...root.querySelectorAll("details")].find(d => d.querySelector("summary")?.textContent === "Agent and custody");
      chapter.open = true;
      const field = chapter.querySelector("input");
      field.value = base58(agent);
      field.dispatchEvent(new Event("input", { bubbles: true }));
      await click("Name the agent");
      await tick();
    };
    await publish();
    check("publishing binds the checked row and the agent program", saved?.slot === "7" && published.verifier === digest && published.agent === agent);
    check("confirmed route is visible after the disclosure remounts", root.innerText.includes("@alice/agent leads to it."));
    ledger.takeName = async (name, options) => {
      await original(name, options);
      published = { ...published, verifier: "12".repeat(50) };
    };
    await publish();
    check("a different program on readback cannot announce a usable route", !root.innerText.includes("@alice/agent leads to it.") &&
      root.innerText.includes("Open the record again to check the agent"));
    await click("Close @alice");
    // The ordinary first check finished just before a certified batch arrived.
    const [tip, setTip] = createSignal({ seq: "8" });
    chain.light = tip;
    chain.link = () => ({ is: "up" });
    const pending = { id: "p", name: "post", status: "unconfirmed", detail: "Pending",
      lease: { from: "9", tx: "aa".repeat(32) } };
    const starts = [], checked = [];
    let complete = false;
    ledger.takeName = async name => {
      starts.push(name);
      update({ ...view(), activity: [pending] });
      return pending;
    };
    ledger.checkName = async id => {
      checked.push([id, tip().seq]);
      if (!complete) return pending;
      const done = { ...pending, seq: "15", moved: "-1000000", status: "done", detail: "Registered @post." };
      update({ ...view(), activity: [done], names: [...view().names, "post"] });
      return done;
    };
    input.value = "post"; input.dispatchEvent(new Event("input", { bubbles: true }));
    await click("Register @post");
    check("pending approval arms one read, without another signature", button("Stop waiting") && !checked.length && starts.join() === "post");
    setTip({ seq: "8" }); await tick();
    setTip({ error: "unchecked" }); await tick();
    check("same and unverified batches cannot start a read", !checked.length && button("Stop waiting"));
    setReady(false); await tick();
    check("the pending registration survives a transient readiness gap", button("Stop waiting") && !checked.length);
    setReady(true);
    setTip({ seq: "9" }); await tick();
    setTip({ seq: "10" }); await tick();
    check("first eligible checked batch triggers just one read", checked.length === 1 && checked[0].join() === "p,9" && !button("Stop waiting"));
    const later = "Check @post at the next batch";
    await click(later);
    await click("Stop waiting");
    setTip({ seq: "11" }); await tick();
    check("cancelled watch stays stopped", checked.length === 1);
    await click(later);
    update({ ...view(), network: { node: "another-route" } }); await tick();
    setTip({ seq: "12" }); await tick();
    check("a route switch drops the queued read", checked.length === 1 && !button("Stop waiting"));
    await click(later);
    ledger = { ...ledger };
    setTip({ seq: "13" }); await tick();
    check("a wallet switch drops the queued read", checked.length === 1 && !button("Stop waiting"));
    await click(later);
    await click("Check registration for @post");
    setTip({ seq: "14" }); await tick();
    check("manual check consumes a queued read", checked.length === 2 && checked[1].join() === "p,13");
    await click(later);
    complete = true;
    setTip({ seq: "15" }); await tick();
    check("original payment recovers once and appears as a managed name", checked.length === 3 && checked[2].join() === "p,15" &&
      root.innerText.includes("Lease payment of 0.001 SOL in batch 15.") && button("Manage @post") && starts.join() === "post");
    update({ ...view(), activity: [{ ...pending, id: "earlier", name: "prior" }] }); await tick();
    setTip({ seq: "16" }); await tick();
    check("history does not arm an automatic read", checked.length === 3);
    await click("Check @prior at the next batch");
    update({ ...view(), activity: [{ ...pending, id: "earlier", name: "prior", lease: { ...pending.lease, tx: "bc".repeat(32) } }] }); await tick();
    check("another payment in the same journal row cancels the read", !button("Stop waiting") && checked.length === 3);
    await click("Check @prior at the next batch");
    dispose();
    setTip({ seq: "17" }); await tick();
    check("leaving the page cancels a pending read", checked.length === 3 && starts.length === 1);
    return passed;
  });
  // A read can have finished in a different outcome while the original
  // button is back at idle. The lease must be visible for this handle.
  await page.setContent(`<section aria-label="Your name">
    <ul class="activity"><li><strong>@post</strong><p>Lease payment of 0.001 SOL in batch 15.</p></li></ul>
    <p id="checked" class="outcome" data-is="done">Registered @post.</p>
    <div class="go"><button>Register a name</button><p class="outcome" data-is="idle"></p></div>
  </section>`);
  const read = (handle = "post", price = "0.001 SOL") =>
    page.getByRole("region", { name: "Your name" }).evaluate(paidName, { handle, price });
  assert.equal(await read(), "15");
  assert.equal(await read("other"), undefined);
  await assert.rejects(read("post", "0.002 SOL"), /Unexpected lease payment/);
  await page.locator("strong").evaluate(el => { el.innerText = "@post2"; });
  assert.equal(await read(), undefined);
  await page.locator("strong").evaluate(el => { el.innerText = "@post"; });
  await page.locator("#checked").evaluate(el => { el.hidden = true; });
  assert.equal(await read(), undefined);
  await page.locator("#checked").evaluate(el => { el.hidden = false; el.dataset.is = "unconfirmed"; });
  assert.equal(await read(), undefined);
  await page.locator("#checked").evaluate(el => { el.dataset.is = "failed"; el.innerText = "Lease failed"; });
  await assert.rejects(read(), /Lease failed/);
  if (errors.length) throw errors[0];
  for (const label of passed) t.diagnostic(label);
});
