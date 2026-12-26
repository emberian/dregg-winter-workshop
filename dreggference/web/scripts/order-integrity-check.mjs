// SPDX-License-Identifier: AGPL-3.0-or-later
// From web/ with its wasm assets, run node scripts/order-integrity-check.mjs.
// Render the actual Solid components with a recording ledger. No node or account is used.
import { createServer } from "vite";
const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");
const server = await createServer({
  server: { port: 0, strictPort: false, host: "127.0.0.1", hmr: false },
  plugins: [{
    name: "order-check", enforce: "pre",
    resolveId(source, importer) {
      if (!importer?.endsWith("/src/session.ts")) return;
      if (source === "../wallet-ext/src/embedded") return "\0test-embedded";
      if (source === "./chain") return "\0test-chain";
    },
    load(id) {
      if (id === "\0test-chain") return 'export const checker = async () => ({}), walletBytes = () => {}, HOME = "/";';
      if (id === "\0test-embedded") return `
        export const extension = () => undefined;
        export const installEmbedded = ({ network }) => ({
          keeper: { exists: async () => true, ofPasskey: async () => undefined, pageLists: () => ({}), remove: async () => {} },
          wallet: { features: {
            "standard:events": { on() {} },
            "standard:connect": { connect: async () => ({ accounts: [{ address: "same", publicKey: new Uint8Array(32) }] }) },
            "solanasquared:verifyZodaLight": { network }
          } }
        });`;
    },
    transform(code, id) {
      // Expose the editor and Solid runtime to this test only.
      if (id.endsWith("/views/trade_cash.tsx")) return code +
        '\nexport { FlowCurveInstrument, createSignal }; export { render } from "solid-js/web";';
      if (id.endsWith("/views/ledger.tsx")) return code + "\nexport { NetworkList };";
      if (id.endsWith("/views/gate.tsx")) return code + "\nexport { Window };";
    },
  }],
});
let browser;
try {
  await server.listen();
  const origin = "http://127.0.0.1:" + server.httpServer.address().port;
  browser = await chromium.launch();
  const page = await browser.newPage();
  const errors = [];
  page.on("pageerror", e => { errors.push(e); console.error(e); });
  await page.route(origin + "/test", route => route.fulfill({ contentType: "text/html", body: "<main></main>" }));
  await page.route(u => u.origin !== origin, route => route.abort());
  await page.goto(origin + "/test");
  const checks = await page.evaluate(async () => {
    const { FlowCurveInstrument, render, createSignal } = await import("/src/views/trade_cash.tsx");
    const { Markets } = await import("/src/views/markets.tsx");
    const { Toasts } = await import("/src/views/toasts.tsx");
    const { Window: GateWindow } = await import("/src/views/gate.tsx");
    const { Rows } = await import("/src/ui.tsx");
    const root = document.querySelector("main"), passed = [];
    const check = (why, ok) => { if (!ok) throw Error(why + " — " + root.innerText.slice(0, 500)); passed.push(why); };
    const tick = () => new Promise(resolve => setTimeout(resolve, 0));
    const el = selector => root.querySelector(selector);
    const input = (target, value) => { target.value = value; target.dispatchEvent(new Event("input", { bubbles: true })); };
    const net = { flow: { size: "4096", base: "4096", step: "4096" }, rpc: "devnet", sealers: "aa" };
    const [batches, advance] = createSignal(1);
    const chain = {
      state: () => ({ of: {}, batches: String(batches()) }), url: () => location.origin, network: () => net, status: () => ({}),
      runs: () => ({ markets: true }), settles: n => ({ done: n < 5, seconds: 1 }),
    };
    const calls = [];
    let reply, ledger;
    const session = {
      me: () => ({ address: "here" }), elsewhere: () => undefined, asset: () => "1", accountKey: async () => "here",
      ledger: () => ledger, actEntry: run => run(ledger), act: run => run(ledger),
      view: () => ({ account: { mine: true, lamports: "1", tokens: "1" }, activity: [] }),
    };
    const record = kind => async (...args) => { calls.push([kind, ...args]); return kind; };
    ledger = {
      swap: async (...args) => { calls.push(args); return reply(); },
      goods: async () => [], basket: record("public"), sealedBasket: record("sealed"),
    };
    const editor = () => render(() => FlowCurveInstrument({ chain, session, pool: { lamports: 64n, tokens: 1n } }), root);
    const submit = () => el('[aria-label="Order breakdown"] .go button');
    const amount = () => el('[aria-label="Price limits"] input');
    const direction = () => el('[aria-label="Direction"] button:last-child');
    let dispose = editor();
    for (const value of ["", "1,500", "1.0000000001"]) {
      input(amount(), value); submit().click();
      check("invalid SOL: " + JSON.stringify(value), submit().disabled && !calls.length);
    }
    direction().click();
    for (const value of ["bad", "2.5"]) {
      input(amount(), value); submit().click();
      check("invalid or fractional lots: " + value, submit().disabled && !calls.length);
    }
    check("show exact lot size", root.innerText.includes("1.048576"));
    input(amount(), "3.145728");
    reply = () => ({ status: "done", detail: "received" });
    submit().click(); await tick();
    check("send exact atoms", calls.length === 1 && calls[0][0] && calls[0][1] === 3145728n && calls[0][2] === 201326592n);
    dispose();
    for (const fail of ["unconfirmed", "throw", "wallet"]) {
      dispose = editor(); calls.length = 0;
      el('[aria-label="How to split the order"] button:last-child').click();
      let finish;
      reply = () => {
        if (calls.length === 1) return new Promise(resolve => { finish = resolve; });
        if (fail === "throw" && calls.length === 3) throw new Error("Third failed");
        return { status: fail === "unconfirmed" ? fail : "done", detail: "second" };
      };
      submit().click(); direction().click();
      if (fail === "wallet") ledger = { ...ledger };
      finish({ status: "done", detail: "first" }); await tick();
      const receipts = root.querySelectorAll('[aria-label="Order receipts"] li');
      check(fail + " keeps receipts and stops", calls.length === ({ unconfirmed: 2, throw: 3, wallet: 1 })[fail] &&
        receipts.length === (fail === "wallet" ? 1 : 2) && calls.every(([sell]) => !sell) && submit().disabled);
      dispose();
    }

    const hall = { address: "ab", stores: ["a1", "a2"], batch: "1", closes: "4", ended: [], resolved: [], waiting: [], quotes: [],
      market: { goods: [{ name: "First" }, { name: "Second" }], most: "10", levels: 100, level: "1000000" } };
    chain.node = () => ({ markets: async () => {
      if (batches() === 2) throw Error("offline");
      return batches() === 4 ? null : { hall, slot: "1", gives: { to: ["here"] } };
    } });
    calls.length = 0;
    dispose = render(() => Markets({ chain, session, kind: "hall", address: hall.address, at: "", tools: () => null }), root); await tick();
    const form = () => el('[aria-label="Place an order"]'), place = () => form().querySelector(".go button");
    const [quantity, price] = form().querySelectorAll("input");
    input(quantity, "1.5"); place().click();
    check("reject fractional bundle", place().disabled && !calls.length);
    input(quantity, "3"); input(price, "oops"); place().click();
    check("reject bad bundle price", place().disabled && !calls.length);
    input(price, "0.07"); place().click(); await tick();
    el('[aria-label="Who can read it"] button:last-child').click(); place().click(); await tick();
    check("sealed and public orders keep levels and lots", calls.length === 2 && calls[0][0] === "sealed" && calls[1][0] === "public" &&
      calls.every(([, , , levels, lots]) => levels === 70n && lots === 3n));
    for (const n of [2, 3, 4]) {
      advance(n); await tick();
      check("market error, recovery and null at batch " + n, !!form() === (n === 3));
    }
    dispose();

    // Start with no indexed home so the test needs no external service.
    const { NetworkList } = await import("/src/views/ledger.tsx");
    const [status, setStatus] = createSignal();
    const explorer = { ...chain, network: () => undefined, link: () => ({ is: "up" }), status,
      settles: seq => ({ done: status().vault?.seq > seq }) };
    dispose = render(() => NetworkList({ chain: explorer }), root);
    const update = (certified_seq, seq) => setStatus({ certified_seq, settled_by: "proof", role: "client",
      vault: seq == null ? null : { seq, held_lamports: "0", deposits_waiting: 0 } });
    update(100, 97);
    check("certified 100, settled 96", root.innerText.includes("Certified · awaiting settlement") &&
      el('a[href="#/network/batch/96"]') && el('a[href="#/network/batch/100"]'));
    update(101, 102);
    check("react to a second status", !root.innerText.includes("awaiting settlement") &&
      root.querySelectorAll('a[href="#/network/batch/101"]').length === 2);
    for (const seq of [0, null]) {
      update(101, seq);
      check("no settled batch for vault sequence " + seq, !root.innerText.includes("Settled through"));
    }
    dispose();

    const entries = [{ status: "unconfirmed", detail: "Retry original" }, { offer: {} }, { seq: "5" }, { seq: "4" }];
    for (const entry of entries) {
      const activity = [{ at: Date.now(), id: "id", status: "done", detail: "", ...entry }];
      dispose = render(() => Toasts({ chain, session: { ...session, view: () => ({ activity }) } }), root);
      const stage = entry.seq === "4" ? 3 : entry.seq ? 2 : 1;
      check("toast stage " + stage, root.querySelectorAll(".stages-of i[data-on]").length === stage &&
        (stage > 1 || !root.innerText.includes("In the batch")) && (!entry.status || root.innerText.includes("Retry original")));
      dispose();
    }

    let finish;
    dispose = render(() => GateWindow({ checks: { run: async name => name === "prove_window"
      ? { made: new Uint8Array(1), ms: 1 } : new Promise(resolve => { finish = resolve; }) } }), root);
    el(".go button").click(); await tick();
    input(el("input"), "9");
    finish({ ok: true, ms: 1, lines: { rulings: "CLEAN CLEAN CLEAN CLEAN", digests: "" } }); await tick();
    check("stale gate verdict discarded", !el("[data-ruling]") && root.innerText.includes("Inputs changed"));
    dispose();

    const fresh = () => Array.from({ length: 1000 }, (_, id) => ({ id }));
    const [rows, setRows] = createSignal(fresh());
    let keys = 0;
    dispose = render(() => Rows({ get each() { return rows(); }, by: x => { keys++; return String(x.id); },
      children: x => { const field = document.createElement("input"); field.value = String(x.id); return field; } }), root);
    const first = el("input"); first.focus(); keys = 0; setRows(fresh());
    check("linear key evaluation and stable focus", keys === 1000 && document.activeElement === first);
    dispose();
    // A and B serve the same vault. Let B finish first, then release A's old overview.
    const { createSession } = await import("/src/session.ts");
    const { Ledger } = await import("/wallet-ext/src/ledger.ts");
    const [network, switchTo] = createSignal({ vault: "v", sequencer: "A" });
    let wallet, slow = Promise.withResolvers(), failSolana = true;
    Ledger.prototype.overview = async function () {
      const endpoint = (await this.wallet.network()).sequencer;
      if (endpoint === "A") await slow.promise;
      return { account: { seq: "1", endpoint }, solana: failSolana ? { error: "slow" } : { balance: "1" }, exits: [] };
    };
    const timers = new Set(), schedule = window.setTimeout, cancel = window.clearTimeout;
    window.setTimeout = (f, delay, ...args) => {
      const id = schedule(f, delay, ...args);
      if (delay === 5000) timers.add(id);
      return id;
    };
    window.clearTimeout = id => { timers.delete(id); cancel(id); };
    dispose = render(() => {
      wallet = createSession({ network, url: () => network()?.sequencer });
      return "";
    }, root);
    const initial = wallet.resume(); await tick();
    const old = wallet.ledger();
    switchTo(undefined);
    check("clear account on switch", !wallet.me() && !wallet.view());
    switchTo({ vault: "v", sequencer: "B" }); await wallet.resume();
    slow.resolve(); await initial;
    check("ignore A after B", wallet.view().account.endpoint === "B" && old !== wallet.ledger() &&
      (await wallet.ledger().wallet.network()).sequencer === "B");
    for (let i = 0; i < 5; i++) await wallet.refresh();
    check("one Solana retry", timers.size === 1);
    failSolana = false; await wallet.refresh();
    check("recovery clears retry", !timers.size);
    failSolana = true; await wallet.refresh(); await wallet.disconnect();
    check("disconnect clears retry and view", !timers.size && !wallet.view() && !wallet.me());
    slow = Promise.withResolvers();
    switchTo(undefined); switchTo({ vault: "other", sequencer: "A" });
    const pending = wallet.resume(); await tick();
    check("new account is waiting on its overview", wallet.me() && !wallet.view());
    await wallet.disconnect(); slow.resolve(); await pending;
    check("disconnect discards pending overview", !timers.size && !wallet.me() && !wallet.view() && !wallet.trouble());
    dispose();
    return passed;
  });
  if (errors.length) throw errors[0];
  for (const name of checks) console.log("ok ", name);
} finally {
  await browser?.close();
  await server.close();
}
