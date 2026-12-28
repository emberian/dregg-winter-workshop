// SPDX-License-Identifier: AGPL-3.0-or-later
// From web/ with its wasm assets, run node scripts/order-integrity-check.mjs.
// Render the actual Solid components with a recording ledger. No node or account is used.
import { createServer } from "vite";
const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");
const server = await createServer({
  // The session imports this after the first render. Keep one Solid runtime for the entire check.
  optimizeDeps: { include: ["@wallet-standard/core"] },
  server: { port: 0, strictPort: false, host: "127.0.0.1", hmr: false },
  plugins: [{
    name: "order-check", enforce: "pre",
    resolveId(source, importer) {
      if (importer?.endsWith("/src/main.tsx") && source === "./chain") return "\0explorer-chain";
      if (importer?.endsWith("/src/main.tsx") && source === "./session") return "\0explorer-session";
      if (!importer?.endsWith("/src/session.ts")) return;
      if (source === "../wallet-ext/src/embedded") return "\0test-embedded";
      if (source === "./chain") return "\0test-chain";
    },
    load(id) {
      if (id === "\0explorer-chain") return 'export const PLACE = location.origin, createChain = () => window.testChain;';
      if (id === "\0explorer-session") return 'export const createSession = () => window.testSession;';
      if (id === "\0test-chain") return 'export const checker = async () => ({}), walletBytes = () => {}, HOME = "/";';
      if (id === "\0test-embedded") return `
        export const extension = () => undefined;
        export const prepareEmbedded = ({ network }) => () => ({
          keeper: { exists: async () => true, ofPasskey: async () => undefined, pageLists: () => ({}), remove: async () => {},
            closeNaming: scope => window.closedNames.push(scope) },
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
    const { settlementProgress } = await import("/src/lib/settlement_progress.ts");
    const [batches, advance] = createSignal(1);
    const chain = {
      state: () => ({ of: {}, slot: "1", batches: String(batches()) }), url: () => location.origin, network: () => net,
      link: () => ({ is: "up" }), status: () => ({ settled_by: "proof" }),
      runs: () => ({ markets: true }), settles: n => settlementProgress(n, { vault: { seq: 5 } }, true), transport: () => undefined,
    };
    const calls = [];
    let reply, ledger;
    const session = {
      me: () => ({ address: "here" }), elsewhere: () => undefined, asset: () => "1", accountKey: async () => "here",
      ledger: () => ledger, actEntry: run => run(ledger), act: run => run(ledger),
      view: () => ({ account: { mine: true, lamports: "1", tokens: "1" }, activity: [] }),
      hasExtension: () => false, ofPasskey: async () => false,
    };
    const record = kind => async (...args) => { calls.push([kind, ...args]); return kind; };
    ledger = {
      swap: async (...args) => { calls.push(args); return reply(); },
      goods: async () => [], basket: record("public"), sealedBasket: record("sealed"),
    };
    // Solana checks the proofs of this account of notes. Without that the form sends nothing.
    const verified = { ...chain, state: () => ({ ...chain.state(), of: { account: "cc".repeat(32), asset: "1", proofMode: "l1_proof" } }) };
    const editor = (chain = verified) => render(() => FlowCurveInstrument({ chain, session, pool: { lamports: 64n, tokens: 1n } }), root);
    const submit = () => el('[aria-label="Order breakdown"] .go button');
    const amount = () => el('[aria-label="Price limits"] input');
    const direction = () => el('[aria-label="Direction"] button:last-child');
    let dispose = editor(chain);
    input(amount(), "1.5"); submit().click(); await tick();
    check("an account without a proof takes no order", submit().disabled && !calls.length);
    dispose(); dispose = editor();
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

    // A single public order and two local quotes. Only explicit submission asks the node about the selected one.
    {
      const [slot, nextSlot] = createSignal("7");
      const network = { ...net, anchor: "anchor", name: "One network", proved: true };
      const pool = "aa".repeat(32), book = "bb".repeat(32), unit = 1n << 64n;
      const snapshot = () => ({
        slot: slot(), asset: "1", feeParts: "1", l1Proved: true, claims: [], ownBookProofMode: "l1_proof",
        clmm: { address: pool, proofMode: "l1_proof", batchStepLimit: 8, sqrtPrice: String(unit * 5n / 2n),
          reserves: { lamports: "10000", tokens: "10000" }, liquidity: "1000", tick: 1,
          ticks: [1n, 2n, 3n, 4n].map((x, i) => ({ sqrtPrice: String(unit * x), net: ["1000", "0", "0", "-1000"][i] })) },
        books: slot() === "9" ? [] : [{ address: book, house: false, shared: true, proofMode: "l1_proof", batchStepLimit: 3,
          makers: ["cc".repeat(32)], slots: [{ maker: 1, seq: "1", ask: true, price: "7500000", qty: "100", owed: "0" }] }],
      });
      const requests = [], trades = [];
      let resolveQuote;
      const publicChain = { ...chain, network: () => network, link: () => ({ is: "up" }), runs: () => ({ proved: true, markets: true }),
        state: () => ({ slot: slot(), batches: slot(), commitment: "state" + slot(), of: { asset: "1" } }),
        node: () => ({ markets: async () => snapshot(), marketQuote: q => {
          requests.push(q);
          return new Promise(resolve => { resolveQuote = pays => resolve({ pays, proofSteps: 1, crosses: 1 }); });
        } }),
      };
      const opened = [];
      ledger = { ...ledger, checkSharedBook: async (anchor, state, m, address) => {
        if (m.slot === "13") throw Error("Missing posting nonces.");
        opened.push([anchor, state.commitment, m.slot, address]);
      }, trade: async (...args) => { trades.push(args); return "Reviewed."; } };
      const publicSession = { ...session, anyLedger: async () => ledger, view: () => ({ account: { mine: true, asset: "1", lamports: "5501", tokens: "100" } }) };
      dispose = render(() => Markets({ chain: publicChain, session: publicSession, kind: "clmm", address: pool, at: "", tools: () => null }), root);
      await tick();
      const btn = prefix => [...root.querySelectorAll(".form button")].find(b => b.textContent.startsWith(prefix));
      const give = () => el('[aria-label="Give"]'), bound = () => el(".slack label:last-child input");
      btn("Max").click();
      check("reserve the separate SOL fee once", give().value === "0.000000501");
      btn("0.5% less").click();
      input(bound(), "0.009");
      el(".form details").open = true;
      btn("Review Shared book").click();
      check("shared book identifies the checked account and the asset", opened.length === 1 &&
        opened[0].join() === ["anchor","state7","7",book].join() && root.innerText.includes("signed state at slot 7") &&
        root.innerText.includes("Asset 1") && root.innerText.includes("at least 0.000066 tUSD"));
      check("local review preserves amount and limit without contacting the node", !requests.length && !trades.length &&
        give().value === "0.000000501" && bound().value === "0.009" && el('[aria-label="Estimated receipt"]').textContent === "0.000066");
      btn("Use Concentrated pool").click();
      check("an alternative stays local until submission", !requests.length && root.innerText.includes("Both quotes pay the same amount."));
      input(give(), "0.0000005");
      check("changing the amount cannot silently drop a reference", btn("Place the order").disabled && !!btn("Remove comparison"));
      input(give(), "0.000000501");
      btn("Remove comparison").click();
      btn("Place the order").click();
      input(bound(), "0.008");
      resolveQuote("66"); await tick();
      check("a changed limit stops even an identical receipt", !trades.length && root.innerText.includes("Review it again"));
      btn("Place the order").click();
      nextSlot("8"); await tick();
      resolveQuote("66"); await tick();
      check("a refreshed snapshot requires review without changing venue", !trades.length && btn("Place the order").disabled &&
        give().value === "0.000000501" && bound().value === "0.008" && root.innerText.includes("Shared book"));
      btn("Review current quote").click();
      btn("Place the order").click(); resolveQuote("67"); await tick();
      check("the node cannot silently change the payout", !trades.length);
      btn("Place the order").click(); resolveQuote("66"); await tick();
      const [venue, sale, amountIn, least, priceLimit, pin] = trades[0];
      check("one order reaches the ledger with its reviewed terms", requests.length === 4 &&
        requests.every(q => q.venue === "book" && q.address === book && q.amount === "501" && !q.sell) &&
        trades.length === 1 && venue === book && !sale && amountIn === 501n && least === 66n && priceLimit === 8000000n &&
        pin.sell === false && pin.give === 501n && pin.slot === "8" && pin.commitment === "state8" && pin.address === book && pin.asset === "1" && pin.anchor === network.anchor);
      input(bound(), "0.009");
      input(el(".slack label:first-of-type input"), "3");
      btn("Use Concentrated pool").click();
      btn("Place the order").click(); resolveQuote("66"); await tick();
      check("the better minimum reaches the wallet with both addresses", trades.length === 2 &&
        trades[1][3] === 66n && trades[1][5].floor.address === pool && trades[1][5].floor.tolerance === 300n &&
        trades[1][5].floor.pays === 66n && trades[1][5].kind === "shared" && requests.length === 5);
      nextSlot("9"); await tick();
      check("an old comparison cannot follow a refresh", btn("Place the order").disabled && !!btn("Remove comparison"));
      btn("Remove comparison").click();
      input(bound(), "0.008");
      check("a missing book leaves the order and price limit in place", btn("Place the order").disabled &&
        bound().value === "0.008" && root.innerText.includes("No full fill within your limit.") && !btn("Review Concentrated pool"));
      input(bound(), "0.009");
      check("an eligible pool never replaces a missing book", btn("Place the order").disabled && !!btn("Review Concentrated pool"));
      btn("Review Concentrated pool").click();
      check("explicit pool review keeps the draft local", !btn("Place the order").disabled && requests.length === 5 &&
        trades.length === 2 && give().value === "0.000000501" && bound().value === "0.009");
      nextSlot("13"); await tick();
      btn("Review current quote")?.click();
      btn("Use Shared book").click();
      check("an unavailable shared account also disables its use as a floor", btn("Place the order").disabled &&
        root.innerText.includes("Missing posting nonces") && trades.length === 2);
      btn("Remove comparison").click();
      check("removing that floor leaves the pool available", !btn("Place the order").disabled);
      dispose();

      // The batch arrives before the light client. The new pool price and
      // the next draft must never be used to reconstruct the previous fill.
      {
        nextSlot("14");
        const [light, follow] = createSignal("14"), [activity, publish] = createSignal([]);
        const settled = { ...publicChain,
          light: () => ({ postState: "state" + light(), seq: String(Number(light()) - 1) }),
          state: () => ({ ...publicChain.state(), light: "00" }),
          node: () => ({
            markets: async () => {
              const m = snapshot();
              m.autopoieticVenues = [{}]; // show the other desk tabs
              m.sharedMinimum = { quote: "1", base: "1" };
              if (slot() === "15") m.clmm.sqrtPrice = String(unit * 8n / 3n);
              return m;
            },
            marketQuote: async () => ({ pays: "66", crosses: 1, proofSteps: 1 }),
          }),
        };
        const { plainly } = await import("/src/format.ts");
        const [owner, leave] = createSignal(publicSession.me());
        const visitor = { ...publicSession, me: owner, act: async run => plainly((await run(ledger)).detail, "1"),
          view: () => owner() && { ...publicSession.view(), activity: activity() } };
        const open = (kind, address) => render(() => Markets({ chain: settled, session: visitor, kind, address, at: "", tools: () => null }), root);
        let sent = 0;
        ledger = { ...ledger, trade: async (book, sell, give, least, limit, pin) => {
          const entry = { id: String(++sent), status: "done", detail: "Filled: 67 units of asset 1.", seq: "14",
            publicOrder: { venue: book ? "book" : "clmm", address: pin.address, sell, amount: String(give), asset: pin.asset } };
          publish([entry, ...activity()]);
          return entry;
        } };
        dispose = open("clmm", pool); await tick();
        const initial = give().value, insufficient = root.innerText.includes("Not enough SOL");
        input(give(), "0.000000501");
        const estimate = () => el('[aria-label="Estimated receipt"]').textContent;
        const quoted = estimate();
        btn("Place the order").click(); await tick();
        check("one pool order sent", sent === 1);
        nextSlot("15"); await tick();
        check("the draft stays inert until the new batch is checked", give().value === "0.000000501" && btn("Place the order").disabled);
        follow("15"); await tick();
        check("a fresh estimate replaces the old quote", quoted === "0.000066" && estimate() !== quoted && estimate() !== "–");
        const filled = "Filled: 0.000067 tUSD.";
        const answer = () => el('.form .go .outcome')?.innerText;
        check("the batch changes the quote but keeps the actual fill", answer() === filled);
        input(give(), "0.0000004");
        check("editing a new order keeps the previous answer", answer() === filled && el(".form .go").innerText.includes("0.000000501 SOL"));
        check("the first amount fits after fees", !insufficient && (!initial || Number(initial) <= 0.000000501));
        el(".desk-tabs button:nth-child(2)").click();
        check("the last fill is visible on the price ladder", root.innerText.includes(filled));
        el(".desk-tabs button:first-child").click();
        check("returning to trade keeps the draft", give().value === "0.0000004" && answer() === filled);
        dispose();
        const last = structuredClone(activity()[0]);
        publish([{ status: "done", detail: "Something else." }, last]);
        dispose = open("book", book); await tick();
        check("a fresh book page identifies the last pool order", answer() === filled && !!el('.go a[href^="#/markets/clmm/"]'));
        input(give(), "0.000000501");
        check("another order can be placed before a pending entry arrives", !btn("Place the order").disabled);
        const update = (status, detail) => publish([{ id: "2", status, detail, publicOrder: { ...last.publicOrder, address: book, venue: "book" } }, last]);
        update("working", "");
        btn("Place the order").click(); await tick();
        check("a pending order replaces the fill and cannot be sent twice", !root.innerText.includes(filled) && /Waiting/.test(answer()) && btn("Place the order").disabled && sent === 1);
        update("unconfirmed", "Check the account before trying again.");
        check("a lost answer remains uncertain", el(".form .go .outcome").dataset.is === "unconfirmed" && answer().includes("Check the account"));
        check("a new submission is explicitly a separate order", !btn("Place the order") && !!btn("Place a separate order") &&
          root.innerText.includes("may still fill") && sent === 1);
        update("done", "Not filled. The price was past your limit.");
        check("the wallet's reason replaces uncertainty", answer() === "Not filled. The price was past your limit.");
        leave(undefined);
        check("leaving the account removes the outcome without resending", !root.innerText.includes("past your limit") && sent === 1);
        dispose();
      }

      // The wallet links by order number. Slot zero is reused by another
      // maker while this page is open. Never collect that replacement.
      const owner = "cd".repeat(32), other = "cc".repeat(32), redeemed = [];
      const receipt = () => {
        const m = snapshot();
        const s = { maker: 1, seq: "2", orderId: "3", ask: false, price: "5000000", qty: "12499999", owed: "12500001" };
        const mine = { ...s, ...slot() === "11" ? { qty: "0", owed: "25000000" } : {},
          ...slot() === "12" ? { maker: 2, seq: "6", orderId: "7" } : {} };
        return { ...m, books: [{ ...m.books[0], makers: [owner, other], slots: [mine] }] };
      };
      nextSlot("10");
      const orderChain = { ...publicChain, node: () => ({ markets: async () => receipt() }) };
      ledger = { ...ledger, rest: async (...args) => { redeemed.push(args); return "Collected."; } };
      const maker = { ...publicSession, accountKey: async () => owner };
      const renderCollection = (id, visitor) => render(() => Markets({ chain: orderChain, session: visitor, kind: "book",
        address: book, at: "collect/" + id, tools: () => null }), root);
      dispose = renderCollection("3", maker); await tick();
      const take = label => [...root.querySelectorAll("button")].find(b => b.textContent === label);
      check("positions open the maker's partly filled order alone", !!take("Cancel and collect") && !take("Place the order") &&
        !take("Leave the offer") && root.innerText.includes("0.062494995 SOL + 12.500001 tUSD"));
      take("Cancel and collect").click(); await tick();
      const order = redeemed[0][4];
      check("collection review pins the address, asset, owner and both amounts before signing",
        order.review.commitment === "state10" && order.review.slot === "10" && order.address === book && order.orderId === "3" && order.collect.owner === owner && order.collect.asset === "1" &&
        order.collect.qty === "12499999" && order.collect.owed === "12500001" && order.collect.fee === 5000n);
      nextSlot("11"); await tick();
      check("a complete fill changes the review and leaves the earlier click intact",
        !take("Cancel and collect") && !!take("Collect proceeds") && root.innerText.includes("−0.000005 SOL + 25 tUSD") &&
        order.collect.qty === "12499999");
      nextSlot("12"); await tick();
      check("a reused slot cannot be collected under the old order number",
        !take("Cancel and collect") && !take("Collect proceeds") && !take("Leave the offer") && redeemed.length === 1);
      dispose();
      nextSlot("10");
      dispose = renderCollection("3", { ...maker, accountKey: async () => other }); await tick();
      check("a different wallet cannot act on the maker's link", !take("Cancel and collect") &&
        !take("Collect proceeds") && root.innerText.includes("no available collection"));
      dispose();
    }

    const hall = { address: "ab".repeat(32), proofMode: "l1_proof", stores: ["a1", "a2"], batch: "1", closes: "4", ended: [], resolved: [], waiting: [], quotes: [],
      market: { goods: [{ name: "First" }, { name: "Second" }], most: "10", levels: 100, level: "1000000" } };
    chain.node = () => ({ markets: async () => {
      if (batches() === 2) throw Error("offline");
      return batches() === 4 ? null : { hall, slot: "1", claims: [], books: [], clmm: { address: "ef", ticks: [], ranges: [] }, gives: { to: ["here"], lamports: "3", tokens: "4" } };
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
      // A read that fails keeps the draft and pauses it. A node without markets ends it.
      check("market error, recovery and null at batch " + n, n === 4 ? !form() : !!form().closest("[inert]") === (n === 2) && root.innerText.includes("Orders are paused") === (n === 2));
    }
    dispose();

    // The URL, slot, batch and account can all be reused after a deployment changes.
    {
      const [network, change] = createSignal({ ...net, anchor: "first" });
      const row = { venue: "hall", address: hall.address, proofMode: "l1_proof" };
      const market = { hall, slot: "1", claims: [], books: [], gives: { to: [] } };
      let delayed;
      const changing = { ...chain, network, node: () => ({ markets: () => {
        switch (network().anchor) {
          case "first": return new Promise(resolve => { delayed = resolve; });
          case "second": return Promise.resolve({ ...market, venueProofs: [row, { ...row, proofMode: "unproved" }] });
          default: return Promise.resolve({ ...market, venueProofs: [row] });
        }
      } }) };
      dispose = render(() => Markets({ chain: changing, session, kind: "hall", address: hall.address, at: "", tools: () => null }), root);
      await tick();
      change({ ...net, anchor: "second" }); await tick();
      const readOnly = () => !form() && root.innerText.includes("Trading needs current proof support") && root.innerText.includes("Store accounts");
      check("conflicting proof rows preserve only the market readout", readOnly());
      delayed({ ...market, venueProofs: [row] }); await tick();
      check("an old network reply cannot unlock the same address", readOnly());
      change({ ...net, anchor: "third" }); await tick();
      check("the exact account with a fresh proof has a real order form", !!form() && !form().closest("[inert]"));
      dispose();
    }

    // The house has placed nothing yet, and another visitor's order waits: the house's offers still meet the next one, as `MarketQuote::Hall` has it.
    advance(5);
    hall.quotes = [{ sell: true, basket: [0, 1], limit: "40000000", lots: "9" }];
    hall.waiting = [{ sell: false, basket: [0, 1], limit: "1000000", lots: "1", batch: "1", deposit: "d1", owner: "ee", house: false },
      { sell: true, basket: [0, 1], limit: "2000000", lots: "9", batch: "0", deposit: "d0", owner: "ee", house: false }];
    dispose = render(() => Markets({ chain, session, kind: "hall", address: hall.address, at: "", tools: () => null }), root); await tick();
    check("quote the house beside a waiting order, and none of the last batch", form().querySelector(".quote").innerText.includes("2 of 2 at 0.04 SOL"));
    dispose();
    hall.quotes = []; hall.waiting = [];

    // An extension that is set to another network has an address, and no ledger for this one: each of these throws before it makes a promise.
    const claims = { proofMode: "l1_proof", name: "Two legs", notes: "n", sets: "0", outcome: null, now: "5", reads: "rule", hall: null,
      watch: { asks: { of: "last" }, count: 1, from: "9", until: "9", every: "1", taken: 0, given: null },
      of: { address: "cd".repeat(32), legs: ["No", "Yes"], q: "1000", shape: { ranges: { cuts: ["1"] } }, deadline: "9", hall: null } };
    const markets = { hall, slot: "1", claims: [claims], books: [], clmm: { address: "ef", ticks: [], ranges: [] }, gives: { to: ["here"], lamports: "3", tokens: "4" } };
    chain.node = () => ({ markets: async () => markets, marketQuote: async ({ at }) => ({ pays: at.map(() => ["1", "2"]) }) });
    const apart = () => { throw Error("The wallet is pinned to another network."); };
    for (const [kind, address, shows] of [["hall", hall.address, "Place an order"], ["claims", "cd".repeat(32), "Your claims"]]) {
      dispose = render(() => Markets({ chain, session: { ...session, elsewhere: () => "Other", view: () => undefined, accountKey: apart, ledger: apart }, kind, address, at: "", tools: () => null }), root);
      await tick(); await tick();
      check("a wallet on another network leaves the page of the " + kind, !!el(`[aria-label="${shows}"]`) && !root.innerText.includes("Get test money\n"));
      dispose();
    }
    // Claims are of the wallet that was asked. The next one never sees them, also while its own are read.
    const [who, become] = createSignal("a1");
    let answer;
    ledger = { ...ledger, claimsIn: () => who() === "a1" ? Promise.resolve([{ leg: 1, amount: "7" }]) : new Promise(resolve => { answer = resolve; }) };
    dispose = render(() => Markets({ chain, session: { ...session, me: () => ({ address: who(), publicKey: who() }) }, kind: "claims", address: "cd".repeat(32), at: "", tools: () => null }), root);
    await tick(); await tick();
    const own = () => el('[aria-label="Your claims"]').innerText;
    check("claims of the open wallet", own().includes("7 of Yes"));
    become("b2");
    check("no claims of the last wallet", !own().includes("7 of Yes") && own().includes("Looking through the notes"));
    answer([{ leg: 0, amount: "2" }]); await tick();
    check("claims of the next wallet", own().includes("2 of No"));
    dispose();

    // Hold the outcome read open across unrelated batches. Replacing the
    // market object on each poll must not keep superseding this answer.
    let remaining = 30, reads = 0, finishScan, heldScan = false, paid;
    const holdings = () => [0, 1].map(leg => ({ leg, amount: String(remaining) }));
    ledger = { ...ledger,
      claimsIn: async () => {
        reads++;
        if (heldScan) await new Promise(resolve => { finishScan ??= resolve; });
        return paid ? holdings().slice(1) : holdings();
      },
      claimBack: async (_, n) => { remaining -= Number(n); return "Given back."; },
      claimPaid: async (...args) => { paid = args; return "Paid."; },
    };
    chain.node = () => ({
      markets: async () => ({ ...markets, claims: [{ ...claims, sets: String(remaining), notes: 2 * (31 - remaining),
        outcome: heldScan ? { number: "0", pays: ["1000", "0"] } : null }] }),
      marketQuote: async ({ at }) => ({ pays: at.map(() => ["1000", "0"]) }),
    });
    dispose = render(() => Markets({ chain, session: { ...session, me: () => ({ address: "a1", publicKey: "a1" }) },
      kind: "claims", address: "cd".repeat(32), at: "", tools: () => null }), root);
    await tick();
    const claimButton = prefix => [...root.querySelectorAll('[aria-label="Your claims"] button')].find(b => b.innerText.startsWith(prefix));
    for (let i = 0; i < 25; i++) {
      const back = claimButton("Give back");
      if (!back || back.disabled) throw Error("Cannot give back set " + (i + 1));
      back.click(); await tick(); advance(batches() + 1); await tick();
    }
    check("25 give-backs leave five sets", remaining === 5 && own().includes("5 of No"));
    heldScan = true; advance(batches() + 1); await tick();
    const started = reads;
    check("redeem waits for the final scan", claimButton("Redeem").disabled && !!finishScan);
    for (let i = 0; i < 8; i++) { advance(batches() + 1); await tick(); }
    finishScan(); await tick();
    check("unrelated batches do not starve Redeem", reads === started && !claimButton("Redeem").disabled);
    heldScan = false;
    claimButton("Redeem").click(); await tick();
    check("redeem the remaining five of the winning leg once", paid?.join("/") === claims.of.address + "/0/5/0" && !claimButton("Redeem") && own().includes("5 of Yes"));
    dispose();

    // A proved public hall and an unproved private market can reference the same outcome.
    {
      const address = "35".repeat(32), issuer = "36".repeat(32), network = { ...net, oneTime: true };
      const listing = { address: issuer, basisOf: claims.of.address, proofMode: "l1_proof", legs: claims.of.legs,
        cut: "1", publicationSlot: "15", deadline: "20", feed: { address: issuer, reporters: [] },
        hall: { address, proofMode: "l1_proof", closes: "14", orders: [], maxOrders: 8, cleared: false } };
      const snapshot = { ...markets, claims: [{ ...claims, dealer: null, proofMode: "unproved" }], bearerPartitions: [listing],
        venueProofs: [{ venue: "hall", address, proofMode: "l1_proof" }, { venue: "claims", address: issuer, proofMode: "l1_proof" },
          { venue: "claims", address: claims.of.address, proofMode: "unproved" }] };
      const mixed = { ...chain, network: () => network, node: () => ({ ...chain.node(), markets: async () => snapshot }) };
      ledger = { ...ledger, claimsIn: async () => [], hallBid: record("bid") };
      dispose = render(() => Markets({ chain: mixed, session, kind: "claims", address: claims.of.address, at: "", tools: () => null }), root);
      await tick();
      const bid = el('[aria-label="Public partition hall"]');
      check("public bids do not unlock private claims", bid?.innerText.includes("Check your receipt") &&
        !el('[aria-label="Make sets"]') && !!el('[aria-label="Your claims"]'));
      input(bid.querySelectorAll("input")[1], "0.01");
      bid.querySelector(".go button").click(); await tick();
      check("the public bid uses the hall account", calls.at(-1)?.join("/") === "bid/" + address + "/1/1/10000000");
      dispose();

      // A visitor without a wallet opens a second market. The bidder follows
      // its exact link on the same template and must never bid in the first hall.
      const { base58: encode } = await import("/wallet-ext/src/wire.ts");
      const feed = "37".repeat(32), reporters = ["38","39","40"].map(x => x.repeat(32));
      const source = { ...listing, participantOpened: false, q: "1000", opens: "14", prices: null,
        feed: { address: feed, reporters, rule: "two_of_three", time: "15", value: null },
        failurePrices: ["500", "500"], resolution: "awaiting_publication" };
      const approved = { basisOf: listing.basisOf, feed, reporters, publicationSlot: "15", rule: "two_of_three",
        address: "41".repeat(32), hall: "42".repeat(32), proofMode: "l1_proof",
        q: "100000001", cut: "251", closes: "15", deadline: "65", failurePrices: ["50000000","50000001"] };
      const fresh = { ...source, participantOpened: true, name: "At least 251", address: approved.address,
        cut: approved.cut, q: approved.q, opens: approved.closes, deadline: approved.deadline,
        failurePrices: approved.failurePrices, hall: { ...source.hall, address: approved.hall, closes: approved.closes } };
      const writes = [], book = { ...snapshot, bearerPartitions: [source], venueProofs: [...snapshot.venueProofs] };
      const desk = { ...mixed, node: () => ({
        markets: async () => structuredClone(book),
        marketQuote: async ({ venue, terms }) => ({ ...approved, cut: String(terms.cut.n), rule: venue === "open_partition" ? approved.rule : "" }),
        market: async act => {
          writes.push(act);
          book.bearerPartitions.push(fresh);
          book.venueProofs.push({ venue: "hall", address: approved.hall, proofMode: approved.proofMode },
            { venue: "claims", address: approved.address, proofMode: approved.proofMode });
          return approved;
        },
      }) };
      dispose = render(() => Markets({ chain: desk, session: { ...session, me: () => undefined, view: () => undefined },
        kind: "new", address: "", at: "", tools: () => null }), root);
      await tick();
      const form = () => el('[aria-label="Public binary market"]');
      const confirm = () => el('[aria-label="Confirm permanent terms"]');
      const edit = (i, x) => input(form().querySelectorAll("input")[i], x);
      edit(0, "250"); edit(1, "0.100000001");
      form().querySelector("button").click(); await tick();
      check("the draft quotes without opening", confirm()?.innerText.includes("0.050000001 SOL") && !writes.length);
      edit(0, approved.cut); await tick();
      check("changing the cutoff invalidates approval", !confirm());
      advance(batches() + 1); await tick();
      check("new snapshots keep the chosen reporter feed", form().querySelector("select").value === feed);
      form().querySelector("button").click(); await tick();
      confirm().querySelector("button").click(); await tick();
      const link = el('[aria-label="Market listed"] a')?.getAttribute("href");
      check("one reviewed opening yields the exact hall link", writes.length === 1 && writes[0].act === "open_partition" &&
        writes[0].terms.feed === feed && writes[0].terms.cut.n === 251n && writes[0].terms.q.n === 100000001n &&
        link === "#/markets/claims/" + encode(approved.basisOf) + "/hall/" + encode(approved.hall));
      dispose();
      dispose = render(() => Markets({ chain: desk, session, kind: "claims", address: approved.basisOf,
        at: link.split("/").slice(-2).join("/"), tools: () => null }), root);
      await tick();
      const halls = root.querySelectorAll('[aria-label="Public partition hall"]');
      check("the link shows only the new hall", halls.length === 1 && halls[0].innerText.includes(encode(approved.address)));
      input(halls[0].querySelectorAll("input")[1], "0.01");
      halls[0].querySelector(".go button").click(); await tick();
      check("the second visitor bids in the new hall", calls.at(-1)?.join("/") === "bid/" + approved.hall + "/1/1/10000000");
      dispose();
    }

    // About keeps lookups and frozen exits accessible through every registration state.
    {
      const { About } = await import("/src/views/about.tsx");
      const { directoryReadiness } = await import("/src/objects.ts");
      const key = "12".repeat(32);
      const [n, choose] = createSignal({ name: "Playground", rpc: "http://127.0.0.1", vault: key, bridge: "13".repeat(32), anchor: "first" });
      const [status, report] = createSignal({ settled_by: "proof", batches: 2 });
      const [kind, service] = createSignal("studio");
      const [batch, step] = createSignal(2);
      let setup = null;
      const observed = { ...chain, network: n, status, producers: () => undefined, runs: () => ({ names: true }),
        node: () => ({ names: async () => ({ key_hex: key, v2: setup }) }),
        state: () => ({ slot: "9", commitment: "root", light: "00", batches: String(batch()),
          venueProofs: [{ venue: kind(), address: key, proofMode: "l1_proof" }] }),
        light: () => ({ seq: String(batch() - 1), postState: "root" }) };
      dispose = render(() => About({ chain: observed }), root);
      await tick();
      const words = () => root.textContent;
      const register = () => root.querySelector('a[href="#/apps/names"]')?.textContent;
      check("About reports legacy proof status while directory setup is pending", words().includes("The node reports proof settlement.") &&
        words().includes("check its receipt") && register() === "Look up names" &&
        directoryReadiness(observed, "directoryV2") === "awaiting_setup");
      setup = { nextSlot: 2, scope: "21".repeat(32), snapshot: "22".repeat(32), dirStateCommit: "23".repeat(50) };
      step(3); report({ settled_by: "proof", batches: 3 }); await tick();
      check("same-account Studio cannot unlock About registration", register() === "Look up names" &&
        directoryReadiness(observed, "directoryV2") === "unknown");
      service("directoryV2"); await tick();
      check("the current directory account enables About registration", register() === "Register a name");
      report({ settled_by: "committee", batches: 3 }); await tick();
      check("About refuses explicit committee even on Playground", words().includes("No proof settlement") &&
        !words().includes("The node reports proof settlement.") && register() === "Look up names" &&
        !!root.querySelector('a[href="#/you/escape"]'));
      choose({ ...n(), anchor: "second", proved: true }); await tick();
      check("conflicting network evidence cannot authorize writes", words().includes("Settlement method unknown") &&
        register() === "Look up names");
      dispose();
    }

    // A failed issuer read retains the old public data without retaining permission to write.
    {
      const { directory, directoryReadiness } = await import("/src/objects.ts");
      const account = "11".repeat(32), rows = [{ venue: "credentials", address: account, proofMode: "l1_proof" }];
      let silent = false;
      const issuer = { ...chain, runs: () => ({ credentials: true }),
        state: () => ({ ...chain.state(), of: null, venueProofs: rows }),
        node: () => ({ credentials: async () => { if (silent) throw Error("offline"); return { account }; } }),
      };
      const dir = directory(issuer);
      await tick();
      check("the current issuer can enroll", directoryReadiness(issuer, "credentials") === "available");
      silent = true;
      await dir.refreshIssuer();
      check("a stale issuer stays visible without enrollment", dir.issuer()?.account === account &&
        directoryReadiness(issuer, "credentials") === "unknown");
    }

    // Start with no indexed home so the test needs no external service.
    const { NetworkList } = await import("/src/views/ledger.tsx");
    const [status, setStatus] = createSignal();
    const explorer = { ...chain, network: () => undefined, link: () => ({ is: "up" }), status,
      settles: seq => settlementProgress(seq, status(), true) };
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

    // The extension requires permission to see notes. The embedded wallet
    // already lives on the page. Both must match only the exact commitment.
    {
      const { InvoiceDrawer } = await import("/src/views/named_invoice.tsx");
      const { Cash } = await import("/src/views/cash.tsx");
      const f = await import("/scripts/note-box-fixture.mjs");
      const n = { asset: "0", commitment: f.record.commitment, amount: f.opened.amount, leafIndex: "1", spent: false };
      const other = { ...n, commitment: "bd".repeat(32), leafIndex: "3" };
      const [target, choose] = createSignal(), [address, switchHolder] = createSignal(f.holder);
      const [revealed, reveal] = createSignal(false), [seq, move] = createSignal(10);
      const [walletSeq, refresh] = createSignal(10), [spent, mark] = createSignal(false);
      const used = { ...n, spent: true };
      const tip = { seq: 10, digest: f.receipt.header, raw: { header_hex: "00" }, steps: [f.tx],
        header: { instance: f.network.vault, postState: "head10", inbox: 8n } };
      const core = { call(q) {
        if (q.verifyLight) return { digest: tip.digest };
        if (q.verifyAccount && q.verifyAccount.account.address === f.expected.box) return f.box;
        if (q.vaultV3) return { stateRoot: tip.header.postState, consumedSeq: "8" };
        throw Error("unexpected invoice call");
      } };
      const l = { wallet: { core, network: async () => f.network, pins: async () => ({}),
        lists: () => ({ get: async key => key === "note-box-receipts-v1" ? [f.saved] : undefined }) } };
      const state = () => ({ batches: String(seq() + 1), commitment: "head" + seq(), of: { ...f.of, asset: "7777" } });
      const network = { ...chain, light: () => undefined, network: () => f.network, state, url: () => f.network.sequencer,
        batch: async () => tip, node: () => ({ state, account: async () => ({ escape: { self: "00" }, package_hex: "00" }) }) };
      let shows = 0;
      const recipient = { ...session, me: () => ({ address: address() }), ledger: () => l,
        find: async () => ({ ...f.person, receipt: { batch: "10" } }), checkReceipt: async () => ({ ...f.receipt, batch: "10" }),
        scanNotes: async () => [f.opened], hasExtension: () => true, invoiceNote: target, selectInvoiceNote: choose,
        showing: revealed, show: async () => { shows++; reveal(true); }, trouble: () => undefined, waits: () => false, unsaved: () => false,
        view: () => ({ ...session.view(), batch: { seq: String(walletSeq()), postState: "head" + walletSeq() },
          waiting: [], notes: revealed() ? [other, spent() ? used : n] : [] }) };
      const findButton = name => [...root.querySelectorAll("button")].find(b => b.textContent.trim() === name);
      const original = window.fetch;
      window.fetch = (url, options) => new URL(url, location.href).origin === f.network.rpc
        ? Promise.resolve(Response.json({ result: { value: { owner: f.owner, lamports: 1, data: [btoa("\0".repeat(424)), "base64"] } } }))
        : original(url, options);
      try {
        location.hash = "#/markets/interchain/bridge";
        dispose = render(() => InvoiceDrawer({ chain: network, session: recipient }), root);
        findButton("Build a bridge invoice").click(); await tick();
        el("dialog[open] details summary").click();
        const rpc = [...root.querySelectorAll("dialog label")].find(x => x.textContent.includes("Trusted Solana RPC"));
        input(rpc.querySelector("input"), f.network.rpc);
        findButton("Check note credit").click();
        const link = () => [...root.querySelectorAll("dialog a")].find(a => a.textContent === "Open in Your notes");
        for (let i = 0; i < 40 && !link(); i++) await tick();
        if (!link()) throw Error("Receipt lookup did not produce a link. " + el("dialog details .outcome")?.textContent);
        check("verified receipt points to the private notes page", link().getAttribute("href") === "#/you/notes");
        link().click(); await tick();
        check("receipt closes and navigates without a note identifier", !el("dialog[open]") &&
          location.hash === "#/you/notes" && target()?.commitment === n.commitment && !shows);
        dispose();
      } finally { window.fetch = original; }
      dispose = render(() => Cash({ chain: network, session: recipient, kind: "balance", at: "add" }), root);
      const marked = () => [...root.querySelectorAll("ul.notes li")].filter(x => x.textContent.includes("From this invoice"));
      check("following an invoice keeps extension notes hidden", !shows && !revealed() && !root.innerText.includes("Saved invoice") && !!findButton("Show my notes"));
      findButton("Show my notes").click(); await tick();
      check("only the exact invoice matches a same-size note", marked().length === 1 && marked()[0].textContent.includes("note 1") &&
        root.innerText.includes("listed as unspent") && shows === 1);
      switchHolder("different");
      check("switching accounts hides the receipt and the marker", !marked().length && !root.innerText.includes("Saved invoice"));
      switchHolder(f.holder);
      move(11);
      check("advancing without a fresh opening drops the match", !marked().length && !root.innerText.includes("listed as unspent"));
      mark(true); refresh(11);
      check("fresh wallet reading can report that same note spent", marked().length === 1 && root.innerText.includes("listed as spent"));
      findButton("Clear selection").click(); await tick();
      check("clearing keeps the wallet view and drops the selection", !marked().length && root.querySelectorAll("ul.notes li").length === 2);
      dispose();
      reveal(false);
      choose({ holder: f.holder, vault: f.network.vault, anchor: f.network.anchor, commitment: n.commitment, amount: n.amount, landing: 10 });
      dispose = render(() => Cash({ chain: network, session: { ...recipient, hasExtension: () => false }, kind: "balance", at: "add" }), root);
      await tick();
      check("the embedded wallet still opens its own notes", revealed() && marked().length === 1);
      dispose();
    }

    const queued = [{ at: Date.now(), id: "queued", status: "done", seq: "100", detail: "", title: "Withdrawal" }];
    update(100, 97);
    dispose = render(() => Toasts({ chain: { ...chain, status, settles: explorer.settles },
      session: { ...session, view: () => ({ activity: queued }) } }), root);
    check("pending toast counts earlier batches", root.innerText.includes("3 earlier batches pending") && !root.innerText.includes("seconds"));
    update(100, 99);
    check("same toast follows the vault", root.innerText.includes("1 earlier batch pending"));
    update(100, null);
    check("missing vault drops old position", root.innerText.includes("Settlement status unavailable") && !root.innerText.includes("earlier batch"));
    update(100, 101);
    check("a span can settle the whole queue", root.querySelectorAll(".stages-of i[data-on]").length === 3 && !root.innerText.includes("pending"));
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
    window.closedNames = [];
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
    check("close name lookup for the old account", window.closedNames.includes("v/same"));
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
    window.setTimeout = schedule; window.clearTimeout = cancel;
    // Real tape offsets, little-endian words and shared directory links.
    const { steps, objectActs } = await import("/src/batch.ts");
    const { directory, followed, proofJobs, ticketSlabs, usableReserves } = await import("/src/objects.ts");
    const { hex, base58 } = await import("/wallet-ext/src/wire.ts");
    check("only positive reserves can be priced", !usableReserves(null) &&
      !usableReserves({ lamports: "1", tokens: "0" }) && !usableReserves({ lamports: "bad", tokens: "100" }) &&
      usableReserves({ lamports: "1", tokens: "100" }).tokens === 100n);
    const { When, Told } = await import("/src/views/explorer/parts.tsx");
    const bytes = new Uint8Array((20 + 16 + 40 + 40 + 8 + 4) * 8);
    const put = (i, n) => new DataView(bytes.buffer).setBigInt64(i * 8, BigInt(n), true);
    put(20, 6); put(36, 8); put(76, 8); put(116, 10); put(124, 3);
    put(40, 1); put(80, 2); put(68, -7); put(108, 7);
    bytes.set(new TextEncoder().encode("ssq-venu"), 29 * 8); put(30, 1);
    const [step] = steps(hex(bytes), () => "");
    const a = step.items[0].account, b = step.items[1].account;
    const act = (kind, key = a, salt = step.salt) => objectActs({ ...step, salt },
      address => address === key ? { kind, address, of: { inbox: [{ from: a, fee: "7" }] } } : undefined)[0]?.act;
    check("book and pool order salts", act("book") === "Order in" && act("clmm") === "Order in");
    check("range, spend, letter and bounty effects", act("clmm", b, "00".repeat(32)) === "Range in" &&
      act("notes") === "Shielded spend in" && act("agent", b) === "Letter to" && act("contract") === "Bounty improvement on");
    check("unknown account and untagged order stay generic", !act("account") && !act("book", a, "00".repeat(32)));
    dispose = render(() => When({ at: Date.now() - 189 * 86400000, chain: { status: () => ({ l1_slot: 120 }), link: () => ({ is: "up" }) }, slot: 100, slotMs: 500 }), root);
    check("local validator time uses the slot difference", root.innerText.includes("10 s ago")); dispose();
    const job = { what: "fold", first: 2, last: 5 }, work = { ...job, provers: [7], for_ms: 382 };
    const jobs = proofJobs({ proving: [work], to_prove: [job, { ...job, what: "root" }] });
    check("queue joins leases only for the same job", jobs.length === 2 && jobs[0].work.provers[0] === 7 && !jobs[1].work);
    const stock = { tickets: 16, first_given: 12, slabs: [{ slab: 1, epoch: "3", registered: 2, given: 4 }], wanted: [{ slab: 1, epoch: "3" }] };
    const slabs = ticketSlabs({ ticket_slabs: stock }, true);
    check("partial slab remains one record", slabs.length === 2 && slabs[1].wanted && slabs[1].given === 4);
    const evm = "01000000" + "0100000000000000" + "4c00000001000000" + "2a00000000000000" + a + b +
      "0000000001" + "6300000000000000" + b + "00" + "00000000";
    const [head] = followed(evm);
    check("execution and beacon heads are distinct", head.newest === 42n && head.hash === a && head.finality.slot === 99n && head.finality.committee === b);
    let refused = false;
    try { followed(evm + "00"); } catch { refused = true; }
    check("reject trailing chain data", refused);

    const net2 = { name: "Test", vault: "01", rpc: "test", oneTime: true, tickets: a };
    const policy = { schema: "1", must_show: "4", shown: ["0","0","1"], venue: a, profile: "standard128", range: ["18","150"] };
    const desk = { schema: "1", issuer: b, enrolled: 2, era: "3", venues: { faucet: policy, poll: policy },
      poll: { question: "Test?", acted: 1 }, faucet: { window: "3", lamports: "3", acted: 0 } };
    const agent = { address: "03".repeat(32), mind: { is: "brain", key: b, digest: a, name: "letters" }, memory: [],
      held: "30", treasury: "30", reserve: "10", spent: "2", epoch: "1", epoch_cap: "20", spent_epoch: "1", epoch_slots: "40",
      episodes: "0", least_fee: "7", room: 2, words: 4, inbox: [{ from: a, words: ["1","2"], fee: "7" }], dues: [], next: "cut" };
    const state2 = { agents: [agent], of: { account: b, pool: a, asset: "1", records: [], spent: [] }, slot: "8", batches: "2", pool: null,
      window: [{ intent: b, until: "10", shut: "Too few shares" }] };
    const node = { url: location.origin, account: async () => null, credentials: async () => desk, markets: async () => null,
      issuerList: async () => ({ era: "3", attestation: { issuer_epoch: "3", cred_root: a } }) };
    const responses = { "/chains": { followed_hex: evm }, "/manifest": { ticket_slab: { epoch: 1, threshold: 1, roots_hex: [a] } },
      "/explore": { newest: [] } };
    const fetchReal = window.fetch;
    let allocations = 0;
    window.fetch = (url, options) => {
      const path = new URL(url, location.href).pathname;
      if (path in responses || path.startsWith("/explore/")) return Promise.resolve(Response.json({ ok: responses[path] ?? { history: [], crossed: [] } }));
      if (path === "/ggm/ticket") { allocations++; throw Error("Browsing allocated a ticket"); }
      return fetchReal(url, options);
    };
    const [snapshot, connect] = createSignal();
    const [agentBrainPin, installBrain] = createSignal();
    window.testChain = { ...chain, agentBrainPin, savedExit: () => undefined, exitProblem: () => undefined, node: () => node, network: () => net2, link: () => ({ is: "up" }), state: snapshot,
      runs: () => ({ proved: true, credentials: true, markets: true, agents: true }), restarted: () => false, before: () => undefined, light: () => undefined, networks: () => [],
      status: () => ({ proving: [work], ticket_slabs: stock, vault: { seq: 4 }, settled_by: "proof" }) };
    window.testSession = { ...session, view: () => undefined, me: () => undefined, wallets: () => [], moved() {}, resume() {}, waits: () => false, passkeys: () => "no", opening: () => false,
      credentials: { handed: () => undefined }, crossing: async () => ({}) };
    const wait = async (test, message) => {
      for (let n = 0; n < 120; n++) { if (test()) return; await new Promise(r => setTimeout(r, 50)); }
      const dir = directory(window.testChain);
      throw Error(message + " at " + location.hash + ", directory " + (dir.loading() ? "loading" : dir.all().length) + ": " + document.body.innerText.slice(0, 750));
    };
    root.id = "app";
    location.hash = "#/markets/pool";
    connect(state2);
    await import("/src/main.tsx");
    await wait(() => root.innerText.includes("This pool takes no public orders"), "the page of the pool");
    check("singleton opens account and suppresses empty quotes", location.hash === "#/markets/pool/" + base58(a) &&
      !el(".quote,.sum output,.viz-svg") && root.textContent.includes("settles_with_claims") && root.textContent.includes("flow-order.json") && !root.textContent.includes("fission_order"));
    location.hash = "#/network/sealed";
    await wait(() => el('a[href="#/network/sealed/slab/1"]'), "ticket slabs");
    check("shut reason survives without slot sealing", root.innerText.includes("Too few shares"));
    location.hash = "#/network/sealed/slab/0";
    await wait(() => root.innerText.includes("Opening requires 1"), "first slab");
    check("inspecting tickets never allocates one", !allocations);
    location.hash = "#/network/chains";
    await wait(() => root.innerText.includes("Finalized beacon slot"), "single chain");
    check("single chain opens directly", root.innerText.includes("Ethereum") && root.innerText.includes("99"));
    location.hash = "#/network/provers/peer/7";
    await wait(() => el('a[href="#/network/provers/job/fold-2-5"]'), "prover jobs");
    check("proof frontier links last settled batch", el('a[href="#/network/batch/3"]'));
    const { flowProof } = await import("/src/lib/settlement.ts");
    const row = { venue: "flowCurve", address: b, proofMode: "l1_proof" };
    const hasFlow = (of, ...venueProofs) => flowProof({ of: { account: b, ...of }, ...(venueProofs.length ? { venueProofs } : {}) });
    check("only the notes account's private order proof enables swaps", hasFlow({}, row) && hasFlow({ proofMode: "l1_proof" }) &&
      !hasFlow({}, { ...row, address: a }) && !hasFlow({}, { ...row, venue: "swapClear" }) && !hasFlow({}, row, row) &&
      !hasFlow({ proofMode: "circuit_checked" }, row) && !hasFlow({ proofMode: "l1_proof" }, { ...row, proofMode: "committee_checked" }));
    net2.flow = { size: "4096", base: "284", step: "284" };
    window.testSession.showing = () => false;
    window.testSession.hasExtension = () => false;
    const market = { ...state2, pool: { lamports: "400000000000", tokens: "90000000000" } };
    connect(market);
    location.hash = "#/markets/notes/" + base58(b);
    await wait(() => root.innerText.includes("Private orders are unavailable"), "no proof for swaps");
    const splitOrder = () => root.textContent.includes("Split a private order across prices");
    check("no single or split private order without venue proof", !el('[aria-label="Order type"]') && !splitOrder());
    connect({ ...market, venueProofs: [row] });
    await wait(() => el('[aria-label="Order type"]') && splitOrder(), "private order forms");
    const swapCard = () => el('[aria-label="Private order"]');
    input(swapCard().querySelector('input[aria-label="Give"]'), "0.003");
    check("sub-lot swap explains the live cost", swapCard().textContent.includes("0.00472576 SOL") &&
      swapCard().querySelector('[role="alert"]').textContent.includes("whole lot"));
    Array.from(root.querySelectorAll("summary")).find(e => e.textContent.includes("Split a private order")).click();
    await wait(() => amount(), "private split editor");
    input(amount(), "0.003");
    const priceLimits = () => el('[aria-label="Price limits"]').textContent;
    check("split gives the same current cost per lot", priceLimits().includes("0.00472576 SOL"));
    connect({ ...market, venueProofs: [row], flowBuyLotFee: "5000" });
    check("both lot prices update with the fee", priceLimits().includes("0.00473076 SOL") && swapCard().textContent.includes("0.00473076 SOL"));
    // Keep the confirmed head unchanged while the producer, or the
    // transport to it, changes. Editors retain both drafts on a veto.
    input(amount(), "0.005");
    const sendSplit = () => [...root.querySelectorAll("button")].find(b => b.textContent.trim() === "Submit private order");
    const checkAgain = () => [...swapCard().querySelectorAll("button")].find(b => b.textContent.trim() === "Check again");
    const giveDraft = () => swapCard().querySelector('input[aria-label="Give"]').value;
    net2.flow.proofWindow = { first: "0", endExclusive: "64", required: true };
    let nextProposal;
    node.next = () => new Promise(resolve => { nextProposal = resolve; });
    connect({ ...market, venueProofs: [row] });
    await wait(() => nextProposal && swapCard().innerText.includes("Checking the next"), "checking producer");
    check("a pending proposal check disables the split", sendSplit()?.disabled);
    nextProposal({ seq: "79", slot: "88", flow_window: {
      next_seq: "79", first: "0", end_exclusive: "64", covered: false, refused: "expired" } });
    await wait(() => swapCard().innerText.includes("ended at batch 63"), "producer is past the order window");
    check("an expired producer keeps drafts and access to notes", giveDraft() === "0.003" && amount().value === "0.005" &&
      sendSplit()?.disabled && swapCard().querySelector('a[href="#/you/notes"]'));
    node.next = async () => { throw Error("offline"); };
    checkAgain().click();
    await wait(() => swapCard().innerText.includes("Cannot check"), "transient producer read failure");
    check("a missed read cannot erase a draft", amount().value === "0.005" && giveDraft() === "0.003" && sendSplit().disabled);
    node.next = async () => ({ seq: "63", slot: "94" });
    checkAgain().click();
    await wait(() => !sendSplit()?.disabled && !checkAgain(), "an available proposal after reconnect");
    check("refresh never submits either draft", amount().value === "0.005" && giveDraft() === "0.003");
    check("the final proposal warns that proving may outlast coverage", root.innerText.includes("Batch 63 is the last covered batch"));
    net2.flow.proofWindow = { first: "64", endExclusive: "128", required: true };
    node.next = async () => ({ seq: "80", slot: "1000", flow_window: {
      next_seq: "80", first: "64", end_exclusive: "128", covered: true, refused: null } });
    connect({ ...market, venueProofs: [row], batches: "3" });
    check("the previous scope cannot authorize the new proposal", sendSplit().disabled);
    await wait(() => sendSplit() && !sendSplit().disabled, "current private order window");
    check("a later interval counts from the producer, not the last local batch", root.innerText.includes("48 covered batches remain"));
    location.hash = "#/network/sealed";
    await wait(() => root.innerText.includes("Check next proposal"), "coverage in the order window");
    check("the explorer and wallet show the same coverage without allocating a ticket",
      root.innerText.includes("64–127") && root.innerText.includes("48 covered batches remain") && !allocations);
    location.hash = "#/markets/notes/" + base58(b);
    await wait(() => el('[aria-label="Order type"]') && splitOrder(), "return to notes");
    delete net2.flow.proofWindow;
    connect({ ...market, of: { ...market.of, proofMode: "circuit_checked" } });
    await wait(() => root.innerText.includes("Private orders are unavailable"), "proof withdrawn");
    check("both private order forms close when only a circuit is checked", !el('[aria-label="Order type"]') && !splitOrder());
    connect(state2);
    const { directoryProof } = await import("/src/lib/directory_proof.ts");
    const { appEnabled } = await import("/src/lib/action_outcome.ts");
    const address = "cd".repeat(32), dirPolicy = { venue: "directoryV2", address, proofMode: "l1_proof" };
    check("the directory proof matches the requested service and address", directoryProof({ venueProofs: [dirPolicy] }, address, "directoryV2") &&
      !["studio", "credentials"].some(service => directoryProof({ venueProofs: [dirPolicy] }, address, service)) &&
      !directoryProof({ venueProofs: [dirPolicy] }, "ab".repeat(32), "directoryV2") &&
      !directoryProof({ venueProofs: [dirPolicy, dirPolicy] }, address, "directoryV2") &&
      !directoryProof({ venueProofs: [{ ...dirPolicy, proofMode: "committee_checked" }] }, address, "directoryV2"));
    check("proof network with agents does not offer contracts", appEnabled(window.testChain, "agents") &&
      !appEnabled(window.testChain, "contracts") && !appEnabled({ ...window.testChain, status: () => ({ settled_by: "committee" }) }, "agents"));
    location.hash = "#/apps/agent";
    await wait(() => root.innerText.includes("Spending limits"), "agent");
    check("agent inbox, budget, brain and account evidence", location.hash === "#/apps/agent/" + base58(agent.address) &&
      root.innerText.includes("1 letter waiting") && root.textContent.includes("Epoch allowance spent0.000000002 SOL of 0.00000002 SOL") &&
      root.textContent.includes("The vault checks a batch proof") && !root.textContent.includes("accepts the committee certificate") &&
      el('a[href$="/agents/brain/' + b + '"]') && el('a[href$="/light/agent/' + agent.address + '"]'));
    const pin = "42".repeat(32);
    const rebalancer = { ...agent, mind: { ...agent.mind, name: "rebalancer", key: pin + "00".repeat(18),
      determinism: "checked_unique", obs_scope: "summary_and_first_letter" } };
    const installed = { ...state2, agents: [rebalancer], l1Proved: true,
      venueProofs: [{ venue: "agent", address: agent.address, l1Proved: true, proofMode: "l1_proof" }] };
    const cut = () => [...root.querySelectorAll("button")].find(x => x.textContent.trim() === "Cut off the letters");
    connect(installed);
    await wait(() => cut() && root.innerText.includes("Public observation"), "rebalancer form");
    check("the account proof alone cannot enable the rebalancer", cut().disabled);
    installBrain("43".repeat(32));
    check("a different installation cannot operate the agent", cut().disabled);
    installBrain(pin);
    check("matching program and account enable the rebalancer", !cut().disabled);
    installBrain(undefined);
    check("losing the installation disables the same action", cut().disabled);
    connect(state2);
    location.hash = "#/apps/credentials/poll";
    await wait(() => root.innerText.includes("Standard128"), "poll policy");
    el('a[href="#/apps/credentials/era/3"]').click();
    await wait(() => root.textContent.includes("Credential root"), "issuer era");
    const search = async (q, hash) => {
      el(".search-trigger").click();
      input(el(".lookup input"), q);
      el(".lookup form").requestSubmit();
      await wait(() => location.hash === hash && !el(".lookup input"), "search " + q);
    };
    await search("Ethereum", "#/network/chains/evm-1");
    await search(b, "#/network/sealed/order/" + b);
    check("search resolves chains and open intents", root.innerText.includes("Too few shares"));
    // The node never answers the first search. The next one goes at once.
    const usual = window.fetch;
    window.fetch = (url, options) => String(url).includes("/explore/find/77") ? new Promise(() => {}) : usual(url, options);
    el(".search-trigger").click();
    input(el(".lookup input"), "77"); el(".lookup form").requestSubmit(); await tick();
    check("a search is under way", el(".lookup .go button").disabled);
    input(el(".lookup input"), "batch 1"); await tick();
    el(".lookup form").requestSubmit();
    await wait(() => location.hash === "#/network/batch/1" && !el(".lookup input"), "a second search");
    check("a new search ends the one under way", true);
    window.fetch = usual;
    // Solana has answered for one account and not yet for the next.
    let solana;
    window.testSession.crossing = address => address === base58(a) ? Promise.resolve({ solana: { lamports: "7000000000", bytes: 0 } }) : new Promise((resolve, reject) => { solana = reject; });
    location.hash = "#/network/account/" + base58("0a".repeat(32));
    await wait(() => solana, "the first account");
    solana(Error("Solana is busy with the first")); await wait(() => root.innerText.includes("busy with the first"), "its error");
    location.hash = "#/network/account/" + base58("0b".repeat(32));
    await wait(() => root.innerText.includes("Asking Solana"), "the next account asks for itself");
    check("an account shows nothing of the last one", !root.innerText.includes("busy with the first"));
    const probe = document.createElement("div"); document.body.append(probe);
    dispose = render(() => Told({ chain: window.testChain, step, pool: "1" }), probe);
    check("batch links to the canonical shielded account", probe.querySelector('a[href="#/markets/notes/' + base58(b) + '"]'));
    dispose();
    const withdrawal = { ...step, items: [{ ...step.items[0], account: b }, { is: "exit", to: a, lamports: 7n }] };
    dispose = render(() => Told({ chain: window.testChain, step: withdrawal, pool: "1" }), probe);
    check("shielded withdrawal keeps the Solana amount and destination", probe.innerText.includes("Shielded spend in") &&
      probe.innerText.includes("0.000000007 SOL") && probe.querySelector('[title="' + base58(a) + '"]'));
    dispose();
    window.fetch = fetchReal;
    return passed;
  });
  if (errors.length) throw errors[0];
  for (const name of checks) console.log("ok ", name);
} finally {
  await browser?.close();
  await server.close();
}
