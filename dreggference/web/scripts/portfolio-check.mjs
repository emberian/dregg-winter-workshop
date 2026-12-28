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
  const setup = async input => {
    const proposal = input?.proposal;
    const handoff = proposal ? undefined : input;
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
    const other = handoff || proposal ? undefined : testAccount(7);
    if (other) signer.lock();
    const me = testAccount(proposal?.author ? 7 : handoff ? handoff.owner === handoff.row.claimant ? 7 : 9 : 8);
    const here = me.home, signingKey = me.vk, mode = "l1_proof";
    const pay = handoff?.row.payer ?? here;
    const claimant = handoff?.row.claimant ?? proposal?.record?.home ?? other?.home ?? here;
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
          { ...owner(), mine: false, under: proposal?.record?.vk ?? other.vk };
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
        } else if (proposal) {
          if (f.escrow !== q.home || f.claimant !== claimant || f.payer !== here || update.lamports !== 253n ||
              update.fee !== 5000n || update.until !== 19n || update.salt !== q.salt ||
              JSON.stringify(f.coef) !== '[["-2","1"],["0","-1"]]') throw Error("Wrong proposed approval");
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
        const coef = proposal ? [[-2n,1n],[0n,-1n]] : [[-1n,0n],[0n,-1n]];
        const plan = planPair(portfolioMarkets({ ...markets(), bearerPartitions }), coef);
        last = portfolioOrder("proof", state(), markets(), net.instance, pay, owner(), {
          kind: "fund", claimant, markets: [key(1),key(2)], coef: coef.map(row => row.map(String)), terms: termsOf(plan), salt,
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
      payer: base58(pay),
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
    if (proposal) {
      // Real portfolio routing below the app shell. The connected browser
      // has never seen either this proposal or a position for these terms.
      const { TradeCash } = await import("/src/views/trade_cash.tsx");
      const [network, choose] = createSignal(net);
      chain.network = network;
      chain.node = () => ({ markets: async () => markets() });
      window.portfolio.wrongNetwork = on => choose(on ? { ...net, vault: key(99) } : net);
      window.portfolio.changed = on => set(m => ({ ...m, slot: String(Number(m.slot) + 1),
        bearerPartitions: [{ ...bearerPartitions[1], deadline: on ? "91" : "90" }, bearerPartitions[0]],
      }));
      window.portfolio.expired = rows => set(m => ({ ...m, slot: "91", marginPositions: rows,
        bearerPartitions: bearerPartitions.map(v => ({ ...v, resolution: "equal_split_at_deadline" })),
      }));
      window.portfolio.enable();
      if (!proposal.author) set(m => ({ ...m, bearerPartitions: [...bearerPartitions].reverse() }));
      changeBalance(proposal.author ? "0" : "5253");
      const route = () => location.hash.slice("#/markets/portfolio/".length);
      const [address, move] = createSignal(route());
      addEventListener("hashchange", () => move(route()));
      render(() => TradeCash({ chain, session, kind: "portfolio", get address() { return address(); } }), document.querySelector("main"));
      return { home: here, vk: signingKey };
    }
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
  await walkProposal(browser, origin, page, errors, setup, beneficiary);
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
  for (const page of browser?.contexts().flatMap(context => context.pages()) ?? []) console.error(await page.evaluate(() => ({
    calls: window.portfolio?.calls, page: document.querySelector("main")?.innerText.slice(-2600),
  })).catch(() => "The page closed."));
  throw e;
} finally {
  await browser?.close();
  await server.close();
}

async function walkProposal(browser, origin, page, errors, setup, beneficiary) {
  // Two new contexts. The claimant sends an unsigned link, and the payer
  // gets only the public node fixture plus that URL. Neither has an escrow.
  const blank = { quotes: 0, approvals: 0, posts: 0 };
  const fresh = async (url, proposal) => {
    const p = await browser.newPage({ viewport: { width: 390, height: 850 } });
    p.on("pageerror", e => { errors.push(e.message); console.error(e); });
    await p.route(u => u.origin !== origin, r => r.abort());
    await p.route(origin + "/", r => r.fulfill({
      contentType: "text/html", body: '<link rel="stylesheet" href="/src/style.css"><main></main>',
    }));
    await p.goto(url);
    const account = await p.evaluate(setup, { proposal });
    return { p, account };
  };
  const { p: sender, account: record } = await fresh(origin + "/#/markets/portfolio", { author: true });
  const payer = await page.evaluate(() => window.portfolio.payer);
  const draft = sender.getByRole("region", { name: "Plan a two-market payout" });
  await draft.getByLabel("Market A · Low").fill("-2");
  await draft.getByLabel("Market A · High").fill("1");
  await draft.getByText("Share a proposal before funding").click();
  await draft.getByLabel("Proposed payer and refund account").fill(payer);
  const reviewLink = draft.getByRole("link", { name: "Review proposal" });
  await draft.getByLabel("Proposed claimant account").fill("ff".repeat(32));
  const substituted = await reviewLink.evaluate(a => a.href);
  await draft.getByRole("button", { name: "I’m the claimant" }).click();
  const url = await reviewLink.evaluate(a => a.href);
  assert.notEqual(url, substituted);
  await reviewLink.click();
  await sender.getByText(/Only the named payer/).waitFor();
  assert.equal(await sender.getByRole("button", { name: "Check funding" }).count(), 0);
  assert.ok(url.startsWith(origin + "/#/markets/portfolio/proposal/v1."));
  await sender.context().grantPermissions(["clipboard-read", "clipboard-write"], { origin });
  await sender.getByRole("button", { name: "Copy proposal link" }).click();
  await sender.getByRole("button", { name: "Copied" }).waitFor();
  assert.equal(await sender.evaluate(() => navigator.clipboard.readText()), url);
  assert.deepEqual(await sender.evaluate(() => window.portfolio.calls), blank);
  await sender.close();

  const { p: receiver } = await fresh(url, { record });
  const panel = receiver.getByRole("region", { name: "Two-market proposal" });
  const check = panel.getByRole("button", { name: "Check funding" });
  const approve = panel.getByRole("button", { name: "Approve and lock 0.000000253 SOL" });
  const address = panel.getByLabel(/Confirm the claimant’s account/);
  const calls = () => receiver.evaluate(() => window.portfolio.calls);
  await address.waitFor();
  for (const text of [payer, beneficiary, "0.000000253 SOL", "0.000005253 SOL", "5,000 lamports",
    "85", "90", "19", "Below 10 · Low", "At or above 20 · High", "-2 units · 50 lamports per unit on failure",
    "1 unit · 51 lamports per unit on failure"]) {
    await panel.getByText(text, { exact: true }).first().waitFor();
  }
  const { base58 } = await import("../wallet-ext/src/wire.ts");
  const ids = [1,2].map(i => base58(Buffer.alloc(32, i).toString("hex")));
  assert.deepEqual(await panel.locator("dt").filter({ hasText: /^Issuer$/ }).locator("xpath=following-sibling::dd[1]").allTextContents(), ids);
  assert.equal(await panel.locator("tbody tr").count(), 8);
  for (const [name, values] of [["Low / Failure", ["-253","253","0"]], ["Failure / High", ["-150","150","103"]],
    ["Failure / Failure", ["-100","100","153"]]]) {
    assert.deepEqual(await panel.getByRole("row", { name: new RegExp(name) }).locator("td").allTextContents(), values);
  }
  assert.equal(await panel.locator("select").count(), 0);
  assert.equal(await address.inputValue(), "");
  assert.ok(await check.isDisabled());
  assert.ok(await receiver.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  // The substitute is itself well formed and has a fresh checksum.
  await receiver.goto(substituted);
  await panel.getByText(base58("ff".repeat(32)), { exact: true }).waitFor();
  await address.fill(beneficiary);
  await panel.getByText(/does not match the proposed claimant/).waitFor();
  assert.ok(await check.isDisabled());
  assert.deepEqual(await calls(), blank);
  await receiver.goto(url);
  await panel.getByText(beneficiary, { exact: true }).waitFor();
  await receiver.evaluate(() => window.portfolio.wrongNetwork(true));
  await panel.getByText(/different network/).waitFor();
  assert.equal(await check.count(), 0);
  await receiver.evaluate(() => window.portfolio.wrongNetwork(false));
  await address.waitFor();
  assert.equal(await address.inputValue(), "");
  await receiver.evaluate(() => window.portfolio.current(false));
  await panel.getByText(/need current L1 proof/).waitFor();
  assert.equal(await check.count(), 0);
  assert.deepEqual(await calls(), blank);
  await receiver.evaluate(() => window.portfolio.current(true));
  await address.fill(beneficiary);
  await check.click();
  await approve.waitFor();
  assert.deepEqual(await calls(), { ...blank, quotes: 1 });
  await receiver.evaluate(() => window.portfolio.changed(true));
  await panel.getByText(/terms changed/).waitFor();
  assert.equal(await approve.count(), 0);
  assert.equal(await check.count(), 0);
  await receiver.evaluate(() => window.portfolio.changed(false));
  await address.waitFor();
  assert.equal(await address.inputValue(), "");
  assert.equal(await approve.count(), 0);
  await address.fill(beneficiary);
  await check.click();
  await approve.click();
  await panel.getByText(/payment may still enter a batch/).waitFor();
  assert.equal(await approve.count(), 0);
  assert.deepEqual(await calls(), { quotes: 4, approvals: 1, posts: 1 });
  const row = await receiver.evaluate(() => window.portfolio.listing());
  assert.deepEqual(row.markets.map(base58), ids);
  assert.deepEqual(row.coef, [["-2","1"],["0","-1"]]);
  assert.deepEqual([base58(row.payer), base58(row.claimant), row.posted], [payer, beneficiary, "253"]);
  await receiver.evaluate(row => window.portfolio.expired([row]), row);
  const listed = panel.getByRole("link", { name: "View position " + base58(row.address), exact: true });
  await listed.waitFor();
  assert.equal(await listed.getAttribute("href"), "#/markets/portfolio/" + base58(row.address));
  assert.equal(await check.count(), 0);
  assert.equal(await approve.count(), 0);
  await receiver.evaluate(row => window.portfolio.expired([row, row]), row);
  await panel.getByText(/missing, ambiguous or closed/).waitFor();
  assert.equal(await listed.count(), 0);
  assert.deepEqual(await calls(), { quotes: 4, approvals: 1, posts: 1 });
  await receiver.close();
  console.log("PASS expired proposal finds the matching public escrow, duplicate address refused, no second payment");
  console.log("PASS pre-escrow claimant to fresh payer, reversed listings, both expiries, independent address, wrong network, proof refusal, stale review, wallet.wasm and one recorded POST");
}
