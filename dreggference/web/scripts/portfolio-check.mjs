// SPDX-License-Identifier: AGPL-3.0-or-later
// Run from a built web tree. Real market tab, Ledger, wallet.wasm approval
// and journal. Explicit synthetic recording for node and account reads.
// No network accepts these signatures. Every POST loses its reply.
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
  const setup = async handoff => {
    const { MarketInstruments, render, createSignal } = await import("/src/views/market_instruments.tsx");
    const { Ledger } = await import("/wallet-ext/src/ledger.ts");
    const { Node, Unanswered, Unconfirmed, actionJson, words } = await import("/wallet-ext/src/node.ts");
    const { base58, hex } = await import("/wallet-ext/src/wire.ts");
    const { Core } = await import("/wallet-ext/src/core.ts");
    const { portfolioOrder, termsOf } = await import("/wallet-ext/src/portfolio-order.ts");
    const { planPair, portfolioMarkets } = await import("/wallet-ext/src/portfolio.ts");
    const key = i => i.toString(16).padStart(2, "0").repeat(32);
    const pins = { vault: key(17), instance: key(9), bridge: key(14), chain: "10".repeat(50) };
    const signer = await Core.load(await (await fetch("/src/wasm/wallet.wasm")).arrayBuffer());
    function testAccount(seed) {
      signer.open(new Uint8Array(32).fill(seed));
      const vk = signer.call({ oneTimeKeyIn: { vault: pins.vault } });
      return { vk, home: signer.call({ accountAt: { key: vk } }) };
    }
    // Fixed, disposable test wallets. Each fresh browser opens only its own
    // signer. The payer learns the claimant's public account before funding.
    const other = handoff ? undefined : testAccount(7);
    if (other) signer.lock();
    const me = testAccount(handoff ? handoff.owner === handoff.row.claimant ? 7 : 9 : 8);
    const here = me.home, signingKey = me.vk, mode = "l1_proof";
    const pay = handoff?.row.payer ?? here, claimant = handoff?.row.claimant ?? other.home;
    const bearerPartitions = [1, 2].map(i => ({
      address: key(i), basisOf: key(10), name: "Index " + i, legs: ["Low", "High"], q: "101", cut: String(10*i),
      prices: null, proofMode: mode, deadline: i === 1 ? "85" : "90", publicationSlot: "80", resolution: "awaiting_publication",
      hall: { closes: "20", address: key(i + 20) },
      feed: { address: key(3), time: "80", value: null, rule: "two_of_three", reporters: [4, 5, 6].map(key) },
    }));
    const venueProofs = bearerPartitions.map(v => ({ venue: "claims", address: v.address, proofMode: mode }));
    const [markets, set] = createSignal({ slot: "4", claims: [], bearerPartitions, venueProofs, marginPositions: [] });
    const net = { name: "Portfolio test", ...pins, proved: true, oneTime: true, anchor: key(18),
      sequencer: "https://test.invalid", rpc: "https://test.invalid" };
    const state = () => ({ slot: markets().slot, commitment: key(12), batches: markets().slot, light: "00",
      l1Proved: true, venueProofs: markets().venueProofs });
    const seq = () => String(Number(markets().slot) - 1);
    const [fresh, current] = createSignal(true);
    const status = () => ({ settled_by: fresh() ? "proof" : "committee", batches: Number(markets().slot) });
    const chain = { state, status, network: () => net, light: () => ({ postState: key(12), seq: seq() }),
      runs: () => ({ markets: true }), url: () => location.origin, link: () => ({ is: "up" }) };
    const [balance, changeBalance] = createSignal("5151");
    const owner = () => ({ seq: seq(), nonce: markets().slot === "4" ? "5" : "6", lamports: balance(), under: signingKey, mine: true, plain: false,
      commitment: "01" + "00".repeat(49) });
    const journal = new Map(), calls = { quotes: 0, approvals: 0, posts: 0 };
    let last, signature, change, corrupt = false;
    const wallet = {
      account: signer.call("account"),
      oneTimeKey: async () => signingKey, network: async () => net, lists: () => journal,
      core: { call(r) {
        if (r.accountAt) return signer.call(r);
        if (r.verifyLight) return chain.light();
        if (r.verifyAccount) return r.verifyAccount.account.address === here ? owner() :
          { ...owner(), mine: false, under: other.vk };
        throw Error("Unknown wallet operation");
      } },
      async approve({ update }) {
        calls.approvals++;
        const q = last.expected, f = update.what.margin.fund;
        if (update.maxFee !== update.fee) throw Error("Wrong fee limit");
        if (handoff) {
          const receive = update.what.margin.receive;
          if (here !== claimant || f || receive.escrow !== handoff.row.address ||
              JSON.stringify(receive.markets) !== JSON.stringify([key(1), key(2)]) ||
              update.lamports !== 101n || update.fee !== 0n || update.until !== 111n ||
              update.salt !== q.salt || q.keys.length !== 4) throw Error("Wrong first release");
        } else if (markets().slot === "81") {
          const receive = update.what.margin.receive;
          if (f || receive.escrow !== q.home || receive.markets !== null || update.lamports !== 51n ||
              update.fee !== 0n || update.salt !== q.salt || q.keys.length !== 2) throw Error("Wrong pickup");
        } else if (f.escrow !== q.home || f.claimant !== claimant || f.payer !== pay || update.lamports !== 152n ||
            update.fee !== 5000n || update.until !== 19n || update.salt !== q.salt) throw Error("Wrong approval");
        // A recovered wallet has no record of signed nonces. The other
        // recording represents a browser with the complete local history.
        const history = handoff?.recovered ? undefined : Array.from({ length: Number(q.nonce) }, (_, n) => String(n));
        const request = { update: { ...update, signed: history } };
        const review = signer.call({ review: { request, pins } });
        const expected = handoff?.recovered ? "Rotate this account’s signing key" :
          f ? "Fund a two-market portfolio" : "Receive a portfolio payment";
        const limit = handoff?.recovered ? review.effects.some(e => e.label === "Key change only")
          : review.effects.some(e => e.label === "Last valid slot" && e.text === q.until);
        if (review.refused || review.title !== expected || !limit)
          throw Error(review.refused ?? "Wrong wallet review");
        const signed = signer.call({ authorize: { request, pins, shown: review.shown,
          random: hex(crypto.getRandomValues(new Uint8Array(32))) } });
        if (handoff?.recovered) {
          if (signed.auth.length || signed.tx !== key(0) || signed.change?.account !== here)
            throw Error("A recovered wallet must approve a key change alone");
          change = signed.change;
          return signed;
        }
        if (signed.uses[0]?.digest !== q.message_hex || signed.tx !== q.tx || signed.change ||
            !/^[a-f0-9]{8880}$/.test(signed.auth[0])) throw Error("Wrong one-time authorization");
        signature = signed.auth[0];
        return signed;
      },
    };
    Object.assign(Node.prototype, {
      state: async () => state(), status: async () => status(), markets: async () => markets(),
      account: async () => ({ escape: { one_time: {} }, owner_hex: null, package_hex: "00" }),
      async marketQuote({ venue, order }) {
        calls.quotes++;
        const a = order.action;
        if (handoff) {
          if (venue !== "margin" || a.do !== "release" || a.only !== "claim" ||
              a.escrow_hex !== handoff.row.address || markets().slot !== "90") throw Error("Wrong claim");
          last = portfolioOrder("proof", state(), markets(), net.instance, here, owner(), {
            kind: "release", escrow: handoff.row.address, only: "claim",
          });
          if (actionJson(order) !== actionJson(last.order)) throw Error("Wrong first release order");
          return last.expected;
        }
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
      async submit(v) {
        if (!change || v.kind !== "change_key" || v.then !== null || v.auth_hex !== change.auth ||
            actionJson(v.account) !== actionJson(words(here)) || actionJson(v.next) !== actionJson(words(change.next)))
          throw Error("Expected only the approved key change");
        calls.rotations = (calls.rotations ?? 0) + 1;
        throw new Unconfirmed("Lost key change reply.");
      },
      async market(v) {
        calls.posts++;
        if (v.act !== "margin" || !signature || v.signature_hex !== signature || actionJson(v.order) !== actionJson(last.order))
          throw Error("Wrong submission");
        throw new Unanswered("Lost reply");
      },
    });
    const ledger = new Ledger(wallet, {});
    const session = { ledger: () => ledger, actEntry: run => run(ledger), me: () => wallet.account,
      accountKey: () => ledger.here(), elsewhere: () => false, view: () => ({ account: owner() }) };
    window.portfolio = {
      // A public listing only. No payer storage, signed order or prior review.
      listing() {
        const { address, claimant, payer, posted, coef, markets, positionSalt, termsHex, systemHex,
          vkHex, shapeHex, separableCollateral, savings, proofMode, lockedLamports } = last.expected;
        return { address, claimant, payer, posted, coef, markets, positionSalt, termsHex, systemHex, vkHex, shapeHex,
          separableCollateral, savings, proofMode, lockedLamports, settled: false, paidAlone: null,
          liabilityOwed: null, excessCollateralRefund: null };
      },
      current,
      record(slot, duplicate = false) {
        const row = slot === "90" ? { ...handoff.row, liabilityOwed: "101", excessCollateralRefund: "51" } : handoff.row;
        set(m => ({ ...m, slot, marginShape: key(11), marginPositions: duplicate ? [row, row] : [row],
          bearerPartitions: bearerPartitions.map(v => ({ ...v, resolution: "equal_split_at_deadline" })),
          venueProofs: [...venueProofs, { venue: "polytopeMargin", address: row.address, proofMode: mode }],
        }));
      },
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
    if (handoff) {
      const { PortfolioPage } = await import("/src/views/portfolio.tsx");
      changeBalance("0");
      window.portfolio.record("85");
      const address = location.hash.split("/").at(-1);
      const desk = { chain, session, get all() { return markets(); }, refresh() {} };
      render(() => PortfolioPage({ desk, address }), document.querySelector("main"));
      return;
    }
    render(() => MarketInstruments({ chain, session, enabled: true, get all() { return markets(); },
      claim: key(10), hallRoute: "hall/" + base58(key(21)), refresh() {} }), document.querySelector("main"));
    return base58(claimant);
  };
  const beneficiary = await page.evaluate(setup);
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
  const row = await page.evaluate(() => window.portfolio.listing());
  const { base58 } = await import("../wallet-ext/src/wire.ts");
  const link = "#/markets/portfolio/" + base58(row.address);
  assert.equal(await panel.getByRole("link", { name: "Check this position" }).getAttribute("href"), link);
  // Independent browsers read an explicitly synthetic listing. Nothing in
  // this recording asserts that a node accepted or settled either payment.
  for (const [owner, path, recovered] of [
    ["ff".repeat(32), link], [row.claimant, link + "x"], [row.claimant, link, true], [row.claimant, link],
  ]) {
    const guest = await browser.newPage({ viewport: { width: 390, height: 850 } });
    guest.on("pageerror", e => errors.push(e.message));
    await guest.route(origin + "/test", r => r.fulfill({
      contentType: "text/html", body: '<link rel="stylesheet" href="/src/style.css"><main></main>',
    }));
    await guest.route(u => u.origin !== origin, r => r.abort());
    await guest.goto(origin + "/test" + path);
    await guest.evaluate(setup, { owner, row, recovered });
    const position = guest.getByRole("region", { name: "Public position" });
    const check = position.getByRole("button", { name: "Check payment" });
    if (path !== link) {
      await position.getByText(/position is unavailable/).waitFor();
      assert.equal(await position.getByRole("button").count(), 0);
    } else if (owner !== row.claimant) {
      await guest.getByRole("button", { name: /Copy your Solana² account/ }).waitFor();
      await position.getByText(/Only the named claimant/).waitFor();
      await guest.evaluate(() => window.portfolio.record("90"));
      assert.equal(await check.count(), 0);
    } else {
      await position.getByRole("heading", { name: /^Claim ·/ }).waitFor();
      await position.getByText(/Deadline slot 85 · Equal split/).waitFor();
      await position.getByText(/Deadline slot 90 · Pending/).waitFor();
      await position.getByText(/Waiting for both outcomes/).waitFor();
      assert.equal(await check.count(), 0);
      await guest.evaluate(() => window.portfolio.record("90", true));
      await position.getByText(/position is unavailable/).waitFor();
      await guest.evaluate(() => { window.portfolio.current(false); window.portfolio.record("90"); });
      await position.getByText(/need current L1 proof/).waitFor();
      assert.equal(await check.count(), 0);
      await guest.evaluate(() => window.portfolio.current(true));
      await check.click();
      await position.getByRole("button", { name: "Approve receipt of 0.000000101 SOL" }).click();
      if (recovered) {
        await position.getByText(/Lost key change reply/).waitFor();
        assert.equal(await check.count(), 0);
        const rotated = await guest.evaluate(async () => ({ ...window.portfolio.calls, entries: await window.portfolio.activity() }));
        assert.equal(rotated.approvals, 1);
        assert.equal(rotated.rotations, 1);
        assert.equal(rotated.posts, 0);
        assert.equal(rotated.entries.length, 1);
        assert.equal(rotated.entries[0].status, "unconfirmed");
        assert.ok(!rotated.entries[0].venuePayment);
        await guest.close();
        continue;
      }
      await position.getByText(/payment may still enter a batch/).waitFor();
      const receipt = await guest.evaluate(async () => ({ ...window.portfolio.calls, entries: await window.portfolio.activity() }));
      assert.equal(receipt.approvals, 1);
      assert.equal(receipt.posts, 1);
      assert.equal(receipt.entries.length, 1);
      assert.equal(receipt.entries[0].status, "unconfirmed");
      assert.equal(receipt.entries[0].venuePayment.account, row.claimant);
      assert.equal(receipt.entries[0].venuePayment.venue, row.address);
      assert.equal(receipt.entries[0].venuePayment.cost, "-101");
      assert.equal(receipt.entries[0].venuePayment.fee, "0");
    }
    if (path !== link || owner !== row.claimant)
      assert.deepEqual(await guest.evaluate(() => window.portfolio.calls), { quotes: 0, approvals: 0, posts: 0 });
    await guest.close();
  }
  // The deposit subsequently appeared, and the claimant has already
  // collected. The payer can pick up the remainder with an empty balance.
  await page.evaluate(() => window.portfolio.mature());
  const positions = page.getByRole("region", { name: "Your public positions" });
  assert.equal(await positions.getByRole("link", { name: "View position" }).getAttribute("href"), link);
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
  console.log("PASS synthetic node recording, real wallet.wasm signatures, lost key-only reply, fresh claimant, two deadlines, missing/duplicate escrow, unrelated wallet, proof gate, portfolio market tab, exact payouts, 1280/390 layout, admission, changed review, lost POST journal and fee-free refund");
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
