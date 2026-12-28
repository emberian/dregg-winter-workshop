// SPDX-License-Identifier: AGPL-3.0-or-later
// After each batch the page counts private orders as unavailable until its light client has the batch too. The form of a private order stays through that,
// with what was typed and with what came of an order that was under way; it sends nothing meanwhile. An offer whose wait ran out says that it is being sent at once, and why not.
import assert from "node:assert/strict";
import test from "node:test";
import { createServer } from "vite";
const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");

test("a private order's form keeps its draft and its answer when a batch comes, and says how trading at once goes", async t => {
  const server = await createServer({
    optimizeDeps: { include: ["@wallet-standard/core"] },
    server: { port: 0, strictPort: false, host: "127.0.0.1", hmr: false },
    plugins: [{
      name: "private-order-form", enforce: "pre",
      resolveId(source, importer) {
        if (!importer?.endsWith("/views/cash.tsx")) return;
        if (source === "../lib/settlement") return "\0readiness";
        if (source === "../flow-order") return "\0quotes";
      },
      load(id) {
        if (id === "\0readiness") return 'export const actionMethod = () => window.verified() ? "proof" : "unknown", flowProof = () => !window.refused(), flowReadiness = () => window.refused() ? "unsupported" : "available";';
        if (id === "\0quotes") return "export const lotSize = () => 1n, flowQuote = (_, sell, n) => ({ pays: n * 2n }), flowLot = () => ({ cost: 1n }), flowLimit = () => ({ fee: 5000n });";
      },
      transform(code, id) {
        if (id.endsWith("/views/trade_cash.tsx")) return code + '\nexport { createSignal } from "solid-js"; export { render } from "solid-js/web";';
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
    const { render, createSignal, TradeCash } = await import("/src/views/trade_cash.tsx");
    const root = document.querySelector("main"), passed = [], sent = [];
    const tick = () => new Promise(resolve => setTimeout(resolve, 20));
    const check = (why, ok) => { if (!ok) throw Error(why + " | " + root.innerText.slice(0, 900)); passed.push(why); };
    // Whatever the form asks that this test says nothing of is an empty answer.
    const answers = of => new Proxy(of, { get: (x, k) => k in x ? x[k] : () => undefined });
    const [verified, setVerified] = createSignal(true), [company, setCompany] = createSignal([]);
    const [refused, setRefused] = createSignal(false);
    window.verified = verified; window.refused = refused;
    const account = "11".repeat(32), state = { batches: "7", commitment: "c", light: "l", pool: { lamports: "1000000000000", tokens: "1000000000000" }, of: { account, asset: "5", recordsWhole: true, records: [] } };
    const network = { name: "Test", vault: "v", instance: "i", anchor: "a", flow: {} }, link = { is: "up" };
    const chain = answers({ url: () => "http://node", network: () => network, state: () => ({ ...state, slot: "10", window: company() }), status: () => ({}), link: () => link, light: () => undefined, runs: () => ({}) });
    const view = { account: {}, batch: undefined, activity: [], names: [], notes: [{ asset: "0", amount: "15000000", spent: false }] };
    const me = { address: "wallet", publicKey: "bb".repeat(32) };
    const [current, show] = createSignal(view);
    let answer, acted;
    const session = answers({
      me: () => me, view: current, asset: () => "5", showing: () => true, elsewhere: () => false, hasExtension: () => false,
      actEntry: run => new Promise((resolve, reject) => { void run({ swap: (...terms) => sent.push(terms) }); answer = { resolve, reject }; }),
      act: () => new Promise((resolve, reject) => { acted = { resolve, reject }; }),
    });
    const drop = render(() => TradeCash({ chain, session, kind: "notes", address: account }), root);
    await tick();
    const give = () => root.querySelector('input[aria-label="Give"]'), go = () => [...root.querySelectorAll(".go button")].find(b => /^(Swap|Choose)/.test(b.innerText));
    const batch = async () => { setVerified(false); await tick(); };
    check("the form is there", give() && go());
    give().value = "0.01"; give().dispatchEvent(new InputEvent("input", { bubbles: true })); await tick();
    const first = give();
    await batch();
    check("a draft stays while the newest batch is not verified", give() === first && give().value === "0.01");
    check("nothing can be sent meanwhile", go().disabled);
    setVerified(true); await tick();
    const when = name => [...root.querySelectorAll('[aria-label="When to trade"] button')].find(b => b.innerText === name);
    check("somebody alone is asked before the proof when to trade", go().disabled && go().innerText === "Choose when to trade" && root.innerText.includes("No other private order is waiting."));
    const order = (intent, more) => ({ intent, until: "99", ...more });
    setCompany([order("m", { crowd: "public_maker" }), order("a"), order("old", { until: "9" }), order("shut", { shut: true })]); await tick();
    check("the standing maker, an old and a closed order are no company", !!when("Trade now") && root.innerText.includes("One other private order is waiting."));
    setCompany([order("a"), order("b")]); await tick();
    check("with two others nothing is asked", !when("Trade now") && go().innerText === "Swap" && !go().disabled);
    setCompany([]); await tick();
    when("Trade now").click(); await tick();
    check("the draft can be sent once it is", give() === first && give().value === "0.01" && go().innerText === "Swap" && !go().disabled);
    go().click(); await tick();
    check("one order went to the wallet, and it says to trade now", sent.length === 1 && sent[0][5].tradeNow === true);
    await batch(); setVerified(true); await tick();
    answer.resolve({ status: "unconfirmed", detail: "The node has your order." }); await tick();
    const outcome = () => root.querySelector('.outcome[data-is="unconfirmed"]');
    check("its answer is shown though a batch came while it was under way", outcome()?.innerText.includes("The node has your order."));
    await batch(); setVerified(true); await tick();
    check("and stays when the next batch comes", outcome()?.innerText.includes("The node has your order.") && sent.length === 1);
    // The node answers an order before its batch. What it bought is the wallet's a moment later, and the form says so in place of a doubt.
    const done = () => root.querySelector('.outcome[data-is="done"]')?.innerText ?? "", sentNow = { status: "unconfirmed", detail: "No confirmed batch yet.", offer: { recovery: "pending", intent: "mine" } };
    go().click(); await tick(); answer.resolve(sentNow); await tick();
    check("an order whose batch is not there yet is still under way", sent.length === 2 && !done() && !outcome() && go() === undefined);
    show({ ...view, notes: [...view.notes, { asset: "5", amount: "1980000", spent: false }] }); await tick();
    check("then the form says what it bought", done().startsWith("You got 1.98 tUSD."));
    show(view); await tick();
    when("Wait for others").click(); await tick(); go().click(); await tick(); answer.resolve(sentNow); await tick();
    setCompany([order("mine")]); await tick();
    check("an order that waits is said to wait", sent.length === 3 && sent[2][5].tradeNow === false && done().startsWith("Your order waits for others"));
    setCompany([]); await tick();
    // The offer now waits, and its wait has run out. Trading at once is another act of the wallet, and the page says how it goes.
    show({ ...view, waiting: [{ id: "w", sell: false, amount: "5000000", least: "1038090", until: "4004", over: false, waited: true, windowNonPublic: 1, windowPublicMaker: 1 }] }); await tick();
    const offer = name => [...root.querySelectorAll("li button")].find(b => b.innerText === name), now = "Trade now (others may work out your order)";
    offer(now).click(); await tick();
    check("trading at once shows that it is under way", !offer(now) && [...root.querySelectorAll("li button")].some(b => b.disabled && b.innerText.startsWith("Proving")));
    show({ ...current() }); await tick();
    check("also when the wallet's list is read again", [...root.querySelectorAll("li button")].some(b => b.disabled && b.innerText.startsWith("Proving")));
    acted.reject(Error("The node does not answer.")); await tick();
    check("and why it did not go", root.querySelector('li .outcome[data-is="failed"]')?.innerText.includes("The node does not answer."));
    setRefused(true); await tick();
    check("the form closes when Solana no longer checks this account's proofs", !give() && !go() && root.innerText.includes("Private orders are unavailable"));
    drop();
    return passed;
  });
  for (const why of passed) t.diagnostic(why);
  if (errors.length) throw errors[0];
});

test("the wallet in the page keeps several signed orders, which `localStorage` does not hold", async t => {
  const server = await createServer({ optimizeDeps: { include: ["@wallet-standard/core"] }, server: { port: 0, strictPort: false, host: "127.0.0.1", hmr: false } });
  t.after(() => server.close());
  await server.listen();
  const origin = "http://127.0.0.1:" + server.httpServer.address().port, browser = await chromium.launch();
  t.after(() => browser.close());
  const context = await browser.newContext(), page = await context.newPage();
  await context.route(origin + "/test", route => route.fulfill({ contentType: "text/html", body: "<main></main>" }));
  await page.goto(origin + "/test");
  const at = "/wallet-ext/src/order-store.ts", old = "solana2-cipherclerk/2/pending-flow/old";
  const kept = await page.evaluate(async ([at, old]) => {
    const { isOrder, keepOrder, readOrder } = await import(at), order = n => ({ iv: "iv" + n, ciphertext: String(n).repeat(3_200_000) });
    let full = false;
    try { for (const n of [1, 2]) localStorage.setItem("probe" + n, JSON.stringify(order(n))); } catch { full = true; }
    localStorage.clear();
    localStorage.setItem(old, JSON.stringify(order(9)));
    const before = (await readOrder(old)).iv;
    await keepOrder(old, order(8));
    for (const n of [1, 2, 3]) await keepOrder("solana2-cipherclerk/2/pending-flow/" + n, order(n));
    return { full, before, left: Object.keys(localStorage), routes: [isOrder("pending-flow/1"), isOrder("activity"), isOrder("vault"), isOrder("flow-receipts/1")] };
  }, [at, old]);
  assert.deepEqual(kept, { full: true, before: "iv9", left: [], routes: [true, false, false, false] });
  // Another page of the site reads what this one kept, and nothing once the wallet is removed.
  const next = await context.newPage();
  await next.goto(origin + "/test");
  assert.deepEqual(await next.evaluate(async ([at, old]) => {
    const { dropOrders, readOrder } = await import(at), all = [old, ...[1, 2, 3].map(n => "solana2-cipherclerk/2/pending-flow/" + n)];
    const there = await Promise.all(all.map(async k => { const v = await readOrder(k); return [v.iv, v.ciphertext.length]; }));
    await dropOrders();
    return { there, after: await Promise.all(all.map(k => readOrder(k))).then(l => l.every(v => v === undefined)) };
  }, [at, old]), { there: [["iv8", 3_200_000], ["iv1", 3_200_000], ["iv2", 3_200_000], ["iv3", 3_200_000]], after: true });
});
