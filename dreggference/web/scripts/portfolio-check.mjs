// SPDX-License-Identifier: AGPL-3.0-or-later
// Run from web/. Real market tab, wallet Ledger, review and journal. Node,
// account verification and the signer use synthetic public test values.
import assert from "node:assert/strict";
import { createServer } from "vite";
const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");
const server = await createServer({
  server: { port: 0, host: "127.0.0.1", hmr: false },
  optimizeDeps: { include: ["@wallet-standard/core"] },
  plugins: [{
    name: "portfolio-check",
    transform(code, id) {
      if (id.endsWith("/views/market_instruments.tsx")) return code +
        '\nexport { createSignal }; export { render } from "solid-js/web";';
    },
  }],
});
let browser;
try {
  await server.listen();
  const origin = "http://127.0.0.1:" + server.httpServer.address().port;
  browser = await chromium.launch();
  const page = await browser.newPage({ viewport: { width: 1280, height: 850 } });
  const errors = [];
  page.on("pageerror", e => { errors.push(e.message); console.error(e); });
  await page.route(origin + "/test", r => r.fulfill({
    contentType: "text/html", body: '<link rel="stylesheet" href="/src/style.css"><main></main>',
  }));
  await page.route(u => u.origin !== origin, r => r.abort());
  await page.goto(origin + "/test");
  const beneficiary = await page.evaluate(async () => {
    const { MarketInstruments, render, createSignal } = await import("/src/views/market_instruments.tsx");
    const { Ledger } = await import("/wallet-ext/src/ledger.ts");
    const { Node, Unanswered, actionJson } = await import("/wallet-ext/src/node.ts");
    const { base58 } = await import("/wallet-ext/src/wire.ts");
    const { portfolioOrder, termsOf } = await import("/wallet-ext/src/portfolio-order.ts");
    const { planPair, portfolioMarkets } = await import("/wallet-ext/src/portfolio.ts");
    const key = i => i.toString(16).padStart(2, "0").repeat(32);
    const pay = key(8), claimant = key(7), mode = "l1_proof";
    const bearerPartitions = [1, 2].map(i => ({
      address: key(i), basisOf: key(10), name: "Index " + i, legs: ["Low", "High"], q: "101", cut: String(10*i),
      prices: null, proofMode: mode, deadline: "85", publicationSlot: "80", resolution: "awaiting_publication",
      hall: { closes: "20", address: key(i + 20) },
      feed: { address: key(3), time: "80", value: null, rule: "two_of_three", reporters: [4, 5, 6].map(key) },
    }));
    const venueProofs = bearerPartitions.map(v => ({ venue: "claims", address: v.address, proofMode: mode }));
    const [markets, set] = createSignal({ slot: "4", claims: [], bearerPartitions, venueProofs, marginPositions: [] });
    const net = { name: "Portfolio test", instance: key(9), proved: true, oneTime: true, anchor: key(18), vault: key(17),
      chain: key(16), bridge: key(14), sequencer: "https://test.invalid", rpc: "https://test.invalid" };
    const state = () => ({ slot: markets().slot, commitment: key(12), batches: markets().slot, light: "00",
      l1Proved: true, venueProofs: markets().venueProofs });
    const seq = () => String(Number(markets().slot) - 1);
    const status = () => ({ settled_by: "proof", batches: Number(markets().slot) });
    const chain = { state, status, network: () => net, light: () => ({ postState: key(12), seq: seq() }),
      runs: () => ({ markets: true }), url: () => location.origin, link: () => ({ is: "up" }) };
    const [balance, changeBalance] = createSignal("5151");
    const owner = () => ({ seq: seq(), nonce: markets().slot === "4" ? "5" : "6", lamports: balance(), under: key(13), mine: true, plain: false,
      commitment: "01" + "00".repeat(49) });
    const journal = new Map(), calls = { quotes: 0, approvals: 0, posts: 0 };
    let last, corrupt = false;
    const wallet = {
      account: { publicKey: key(19), address: base58(key(19)) },
      oneTimeKey: async () => key(13), network: async () => net, lists: () => journal,
      core: { call(r) {
        if (r.accountAt) return pay;
        if (r.verifyLight) return chain.light();
        if (r.verifyAccount) return r.verifyAccount.account.address === pay ? owner() :
          { ...owner(), mine: false, under: key(15) };
        throw Error("Unknown wallet operation");
      } },
      async approve({ update }) {
        calls.approvals++;
        const q = last.expected, f = update.what.margin.fund;
        if (markets().slot === "81") {
          const receive = update.what.margin.receive;
          if (f || receive.escrow !== q.home || receive.markets !== null || update.lamports !== 51n ||
              update.fee !== 0n || update.salt !== q.salt || q.keys.length !== 2) throw Error("Wrong pickup");
        } else if (f.escrow !== q.home || f.claimant !== claimant || f.payer !== pay || update.lamports !== 152n ||
            update.fee !== 5000n || update.until !== 19n || update.salt !== q.salt) throw Error("Wrong approval");
        return { auth: ["aabb"], uses: [{ account: pay, digest: q.message_hex, nonce: q.nonce }],
          change: null, tx: q.tx, until: q.until, from: pay, to: q.home };
      },
    };
    Object.assign(Node.prototype, {
      state: async () => state(), status: async () => status(), markets: async () => markets(),
      account: async () => ({ escape: { one_time: {} }, owner_hex: null, package_hex: "00" }),
      async marketQuote({ venue, order }) {
        calls.quotes++;
        const a = order.action;
        if (markets().slot === "81") {
          if (venue !== "margin" || a.do !== "release" || a.only !== "refund") throw Error("Wrong share");
          last = portfolioOrder("proof", state(), markets(), net.instance, pay, owner(), {
            kind: "release", escrow: markets().marginPositions[0].address, only: "refund",
          });
          if (actionJson(order) !== actionJson(last.order)) throw Error("Wrong receipt order");
          return last.expected;
        }
        if (venue !== "margin" || a.do !== "fund") throw Error("Wrong venue");
        const salt = a.salt.map(v => v.n.toString(16).padStart(16,"0").match(/../g).reverse().join("")).join("");
        const plan = planPair(portfolioMarkets(markets()), [[-1n,0n],[0n,-1n]]);
        last = portfolioOrder("proof", state(), markets(), net.instance, pay, owner(), {
          kind: "fund", claimant, markets: [key(1),key(2)], coef: [["-1","0"],["0","-1"]], terms: termsOf(plan), salt,
        });
        if (actionJson(order) !== actionJson(last.order)) throw Error("Wrong order");
        return corrupt ? { ...last.expected, posted: "151" } : last.expected;
      },
      async market(v) {
        calls.posts++;
        if (v.act !== "margin" || v.signature_hex !== "aabb" || actionJson(v.order) !== actionJson(last.order))
          throw Error("Wrong submission");
        throw new Unanswered("Lost reply");
      },
    });
    const ledger = new Ledger(wallet, {});
    const session = { ledger: () => ledger, actEntry: run => run(ledger), me: () => wallet.account,
      accountKey: () => ledger.here(), elsewhere: () => false, view: () => ({ account: owner() }) };
    window.portfolio = {
      mature() {
        changeBalance("0");
        const escrow = { ...last.expected, paidAlone: "claim", lockedLamports: "51", liabilityOwed: "101",
          excessCollateralRefund: "51" };
        set(m => ({ ...m, slot: "81", marginPositions: [escrow],
          bearerPartitions: bearerPartitions.map(v => ({ ...v, resolution: "resolved",
            prices: ["0","101"], feed: { ...v.feed, value: "25" } })),
          venueProofs: [...venueProofs, { venue: "polytopeMargin", address: escrow.address, proofMode: mode }],
        }));
      },
      enable: () => set(m => ({ ...m, marginShape: key(11) })), changeBalance,
      corrupt: on => { corrupt = on; }, calls, activity: () => ledger.activity(),
    };
    render(() => MarketInstruments({ chain, session, enabled: true, get all() { return markets(); },
      claim: key(10), hallRoute: "hall/" + base58(key(21)), refresh() {} }), document.querySelector("main"));
    return base58(claimant);
  });
  const button = name => page.getByRole("button", { name, exact: true });
  await button("Portfolio margin").click();
  const panel = page.getByRole("region", { name: "Plan a two-market payout" });
  const visible = async text => panel.getByText(text).first().waitFor();
  await visible(/no margin proof key/);
  assert.equal(await panel.locator("tbody tr").count(), 8);
  assert.equal(await panel.locator("tbody tr").first().locator("td").nth(1).innerText(), "101");
  await button("Prompt cover").click();
  await visible(/Prompt cover is for comparison only/);
  await button("At settlement").click();
  await page.evaluate(() => window.portfolio.enable());
  await visible(/Insufficient balance/);
  assert.equal(await button("Check funding").count(), 0);
  assert.deepEqual(await page.evaluate(() => window.portfolio.calls), { quotes: 0, approvals: 0, posts: 0 });
  await page.evaluate(() => window.portfolio.changeBalance("5152"));
  await panel.getByLabel(/Claimant’s Solana² account/).fill(beneficiary);
  await button("Check funding").click();
  const approve = panel.getByRole("button", { name: /Approve and lock/ });
  const checked = async () => {
    const failed = panel.locator('.outcome[data-is="failed"]');
    await approve.or(failed).first().waitFor();
    assert.ok(await approve.isVisible(), await failed.allTextContents().then(t => t.join(" ")));
  };
  await checked();
  for (const width of [1280, 390]) {
    await page.setViewportSize({ width, height: 850 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), "Portfolio fits " + width);
  }
  const units = panel.getByLabel("Market A · Low");
  await units.fill("-2");
  await visible(/Insufficient balance/);
  await units.fill("-1");
  assert.equal(await approve.count(), 0);
  await page.evaluate(() => window.portfolio.corrupt(true));
  await button("Check funding").click();
  await visible(/differ from this review/);
  assert.equal(await approve.count(), 0);
  assert.equal(await page.evaluate(() => window.portfolio.calls.approvals), 0);
  await page.evaluate(() => window.portfolio.corrupt(false));
  await button("Check funding").click();
  await checked();
  await approve.click();
  await visible(/payment may still enter a batch/);
  const seen = await page.evaluate(async () => ({ ...window.portfolio.calls, entry: (await window.portfolio.activity())[0] }));
  assert.equal(seen.approvals, 1);
  assert.equal(seen.posts, 1);
  assert.equal(seen.entry.status, "unconfirmed");
  assert.equal(seen.entry.venuePayment.cost, "152");
  assert.equal(seen.entry.venuePayment.fee, "5000");
  assert.ok(!("signature_hex" in seen.entry.venuePayment));
  // The deposit subsequently appeared, and the claimant has already
  // collected. The payer can pick up the remainder with an empty balance.
  await page.evaluate(() => window.portfolio.mature());
  const positions = page.getByRole("region", { name: "Your public positions" });
  await button("Check payment").click();
  await button("Approve receipt of 0.000000051 SOL").click();
  await positions.getByText(/payment may still enter a batch/).waitFor();
  const pickup = await page.evaluate(async () => ({ ...window.portfolio.calls, entry: (await window.portfolio.activity())[0] }));
  assert.equal(pickup.approvals, 2);
  assert.equal(pickup.posts, 2);
  assert.equal(pickup.entry.venuePayment.venue, seen.entry.venuePayment.venue);
  assert.equal(pickup.entry.venuePayment.cost, "-51");
  assert.equal(pickup.entry.venuePayment.fee, "0");
  assert.deepEqual(errors, []);
  console.log("PASS portfolio market tab, exact payouts, 1280/390 layout, admission, changed review, lost POST journal and fee-free refund");
} catch (e) {
  const page = browser?.contexts()[0]?.pages()[0];
  if (page) console.error(await page.evaluate(() => ({
    calls: window.portfolio?.calls, page: document.querySelector("main")?.innerText.slice(-2600),
  })).catch(() => "The page closed."));
  throw e;
} finally {
  await browser?.close();
  await server.close();
}
