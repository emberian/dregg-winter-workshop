// SPDX-License-Identifier: AGPL-3.0-or-later
// Render the registration page including its saved-name list. The recording
// session counts private lookups independently of the signed lease checks
// exercised with a wallet in wallet-ext/tests/ledger.test.mjs.
import test from "node:test";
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
        if (id === "\0available-directory") return 'export const directoryWrite = () => true, directoryReadiness = () => "available", directory = () => ({}), objectHref = () => "";';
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
    let network = { vault: "v", instance: "i", anchor: "a" }, head = "7", owner = pin, sequence = "1", onQuote;
    const chain = { network: () => network, light: () => ({ seq: head }) };
    const wallet = {
      lists: () => ({ get: async () => [] }),
      async directoryQuote() {
        onQuote?.();
        return { committee: "c", lamports: "1000000", slots: "1000", graceSlots: "0" };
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
      me: () => me, view, ledger: () => ledger, wallets: () => [],
      actEntry: run => run(ledger), act: run => run(ledger),
      async resolve(target) {
        const text = typeof target === "string" ? target : "@" + target.registered;
        reads.push(target);
        const place = { owner, key, sequence, mode: text.includes("/") ? 1 : 2, expiry: "90", authority: "a",
          solana: me.publicKey, slots: [{ slot: "mount", segment: "child", child: pin, path: "hq", operations: "1" }] };
        return { kind: "Lookup", of: { name: text.slice(1), owner, changes: sequence, place, receipt: { batch: head } } };
      },
    };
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
      writes[1][1].recordSeq === 2n && !writes[1][1].slots.length);
    owner = "ff".repeat(32);
    await click("Remove");
    check("new owner with the same sequence blocks signing", reads.length === 5 && writes.length === 2 &&
      root.innerText.includes("no longer matches") && !button("Remove"));
    owner = pin;
    await click("Manage @" + path);
    check("a scoped name has its own editor", reads.at(-1).registered === path && button("Remove"));
    await click("Remove");
    check("scoped updates keep the owner path", writes.length === 3 && writes[2][0] === "team" && writes[2][1].mode === "scoped_public");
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
    dispose();
    return passed;
  });
  if (errors.length) throw errors[0];
  for (const label of passed) t.diagnostic(label);
});
