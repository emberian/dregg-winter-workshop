// SPDX-License-Identifier: AGPL-3.0-or-later
// In a built web tree with SOLANA_SQUARED_BIN, SOLANA_SQUARED_SBF_SO and
// DSIG_SOLANA_SBF_SO set, run DEMO_ONLY=portfolio node --test scripts/demo-journeys.test.mjs.
// Always starts an isolated localnet. Nothing is injected into the wallets.
// No reporter publishes. Each issuer must reach its own deadline.
import assert from "node:assert/strict";
import { Node, U64, words } from "../wallet-ext/src/node.ts";
import { address32, base58 } from "../wallet-ext/src/wire.ts";
import { settledBatches, signedAction } from "./settled-action.mjs";

export const feed = { source: 3, closes: 16, time: 17, reporters: ["31", "32", "33"].map(x => x.repeat(32)) };
const deadlines = [feed.time + 5, feed.time + 7];
const price = 1_000_001n, claim = price, refund = 500_001n, collateral = claim + refund, fee = 5_000n;
const valid = /^(?!0{64}$)[a-f0-9]{64}$/;
const button = (at, name) => at.getByRole("button", { name, exact: true });
const post = (req, path) => req.method() === "POST" && new URL(req.url()).pathname.endsWith(path);
const exact = req => JSON.parse(req.postData(), (_, v, ctx) => typeof v === "number" ? BigInt(ctx.source) : v);

// A later L1 sequence alone would also pass if the node ignored the order.
// Identify the exact signed leg, the escrow transition, any issuer reads
// and the fee inside the published, verified batch.
async function receipt(ask, net, from, signed, q, delta, cost, stage) {
  const matches = [];
  for await (const { head, tape } of settledBatches(ask, net, from)) {
    for (const tx of tape) {
      if (tx.digest !== q.tx) continue;
      const legs = tx.items.slice(0, -1), debit = tx.items.at(-1);
      assert.equal(tx.salt, q.salt);
      assert.deepEqual(legs.map(l => l.account), q.keys);
      assert.deepEqual([debit.is, debit.lamports], ["fee", cost]);
      for (const l of legs) assert.deepEqual([l.is, l.asset, l.amount], ["leg", "0", 0n]);
      const [vault] = legs, mine = legs.at(-1);
      assert.deepEqual([vault.key, vault.nonce, vault.signed, vault.lamports], [q.vkHex, stage, false, -delta - cost]);
      for (const issuer of legs.slice(1, -1)) assert.deepEqual([issuer.signed, issuer.lamports], [false, 0n]);
      assert.deepEqual([mine.account, mine.nonce, mine.until, mine.signed, mine.lamports],
        [signed.owner, signed.nonce, signed.action.order.until, true, delta]);
      matches.push(head.seq);
    }
  }
  assert.equal(matches.length, 1, "exactly one settled margin payment");
  return matches[0];
}

export async function walkPortfolio({ t, visitor, ask, until, net, sol, site, node, settle }) {
  assert.ok(net.oneTime && net.markets);
  const markets = () => ask("/markets"), initial = await markets();
  const sources = initial.bearerPartitions.filter(v => v.participantOpened === false);
  assert.equal(sources.length, 1);
  const source = sources[0];
  assert.deepEqual([source.feed.reporters, source.feed.value, source.publicationSlot, source.proofMode, source.hall.proofMode],
    [feed.reporters, null, String(feed.time), "l1_proof", "l1_proof"]);
  const observers = [];
  async function browser(who) {
    const v = await visitor(who);
    v.posts = [];
    v.page.on("request", req => {
      if (post(req, "/market")) v.posts.push(req);
      if (post(req, "/submit") && req.postDataJSON().kind === "create_account") v.created = exact(req);
    });
    observers.push(v);
    return v;
  }
  const account = async v => address32(await v.page.getByRole("button", { name: /^Copy your Solana² account:/ }).getAttribute("title"));
  async function participant(who) {
    const v = await browser(who);
    v.balance = await v.account();
    await v.go("markets/portfolio");
    v.owner = await account(v);
    assert.match(v.owner, valid);
    await settle();
    return v;
  }
  const payer = await participant("payer"), beneficiary = await participant("claimant");
  assert.notEqual(payer.owner, beneficiary.owner);
  const start = payer.balance + beneficiary.balance;
  t.diagnostic("Two public accounts funded on vault " + net.vault);

  const ids = [];
  await payer.go("markets/new");
  await until("the enrolled feed", async () => {
    const at = payer.panel("Public binary market");
    if (await at.getByText(/no enrolled feed/).isVisible() && !await payer.page.getByText("Updating markets.", { exact: false }).isVisible())
      throw new Error("This node does not offer the enrolled reporter feed at slot " + (await markets()).slot);
    return at.getByLabel("Reporter feed").isVisible();
  });
  for (const [i, cut] of [3, 7].entries()) {
    const form = payer.panel("Public binary market");
    await form.getByLabel("Reporter feed").selectOption(source.feed.address);
    await form.getByLabel(/Cutoff/).fill(String(cut));
    await form.getByLabel(/Price per set/).fill("0.001000001");
    await form.getByLabel(/Stop taking orders/).fill(String(feed.closes));
    await form.getByLabel(/Resolution deadline/).fill(String(deadlines[i]));
    await button(form, "Review market").click();
    const review = payer.panel("Confirm permanent terms");
    await until("market review", async () => { await payer.noFailure(); return review.isVisible(); });
    const issuer = address32(await review.locator("code").first().innerText());
    const hall = address32(await review.locator("code").last().innerText());
    await button(review, "Open public market").click();
    const listed = payer.panel("Market listed");
    await until("the reviewed market appears", async () => {
      await payer.noFailure();
      if (await listed.isVisible()) return true;
      const lookup = button(review, "Check the listing");
      if (await lookup.isVisible() && await lookup.isEnabled()) await lookup.click();
    });
    assert.equal(payer.posts.length, i + 1, "a listing lookup cannot replay the opening");
    assert.deepEqual(exact(payer.posts[i]), { act: "open_partition", terms: {
      feed: source.feed.address, cut: BigInt(cut), q: price, closes: BigInt(feed.closes), deadline: BigInt(deadlines[i]),
    } });
    const found = (await markets()).bearerPartitions.filter(x => x.address === issuer || x.hall?.address === hall);
    assert.equal(found.length, 1);
    const [m] = found;
    assert.deepEqual([m.address, m.hall.address, m.feed.address, m.opens, m.cut, m.deadline, m.q,
      m.participantOpened, m.proofMode, m.hall.proofMode], [issuer, hall, source.feed.address, String(feed.closes),
      String(cut), String(deadlines[i]), String(price), true, "l1_proof", "l1_proof"]);
    await settle();
    ids.push(issuer);
    t.diagnostic("Listed issuer " + issuer + " at cut " + cut + ", deadline " + deadlines[i]);
    if (!i) await button(listed, "Open another market").click();
    else await listed.getByRole("link", { name: "Plan a two-market payout" }).click();
  }
  assert.equal(new Set([source.address, ...ids]).size, 3);
  const planner = payer.panel("Plan a two-market payout");
  const selects = planner.locator("select");
  // Move the second selection out of A's way when necessary.
  if (await selects.nth(1).inputValue() === ids[0]) {
    const first = await selects.first().inputValue();
    await selects.nth(1).selectOption(first === ids[1] ? source.address : ids[1]);
  }
  await selects.first().selectOption(ids[0]);
  await selects.nth(1).selectOption(ids[1]);
  await planner.getByLabel("Market A · Below").fill("-1");
  await planner.getByLabel("Market A · At or above").fill("0");
  await planner.getByLabel("Market B · Below").fill("0");
  await planner.getByLabel("Market B · At or above").fill("-1");
  const profile = await markets();
  if (!profile.marginShape) {
    assert.equal(await button(planner, "Check funding").count(), 0);
    assert.fail(profile.marginUnavailable ?? "No margin proof key");
  }
  assert.match(profile.marginShape, valid);
  assert.equal(profile.marginShape, initial.marginShape, "margin profile changed during market creation");
  assert.ok(!profile.marginUnavailable);
  t.diagnostic("Advertised marginShape " + profile.marginShape);
  await planner.getByLabel(/Claimant’s Solana² account/).fill(base58(beneficiary.owner));

  let home;
  const path = () => "markets/portfolio/" + base58(home);
  const position = async () => {
    const rows = (await markets()).marginPositions.filter(x => x.address === home);
    assert.equal(rows.length, 1);
    const [r] = rows;
    assert.deepEqual([r.payer, r.claimant, r.markets, r.coef, r.posted, r.proofMode, r.shapeHex],
      [payer.owner, beneficiary.owner, ids, [["-1", "0"], ["0", "-1"]], String(collateral), "l1_proof", profile.marginShape]);
    return r;
  };

  async function activity(v, seq, title, delta) {
    await v.go("you");
    await v.page.reload();
    await until("the restored balance agrees with the settled payment", () => v.holds(v.balance));
    const entry = v.page.locator(".activity > li").filter({ has: v.page.getByRole("link", { name: "batch " + seq, exact: true }) });
    await entry.getByText(title, { exact: true }).waitFor();
    await entry.locator("small").filter({ hasText: /^Settled on Solana,/ }).waitFor();
    await entry.getByText((delta < 0n ? "−" : "+") + sol(delta < 0n ? -delta : delta), { exact: true }).waitFor();
  }

  async function pay(v, kind, delta, stage) {
    const fund = kind === "fund", cost = fund ? fee : 0n;
    const panel = fund ? planner : v.panel("Public position");
    const check = button(panel, fund ? "Check funding" : "Check payment");
    const approve = button(panel, fund ? "Approve and lock " + sol(collateral) : "Approve receipt of " + sol(delta));
    const before = v.posts.length;
    // The fresh browser lacks the ledger of previously used nonces. A
    // key-only change gets its own approval and never carries a payment.
    for (let changes = 0; ; changes++) {
      const quotes = [], rotations = [];
      const observe = res => {
        const req = res.request();
        if (post(req, "/markets/quote") && req.postDataJSON().venue === "margin") quotes.push(res);
        if (post(req, "/submit") && req.postDataJSON().kind === "change_key") rotations.push(res);
      };
      v.page.on("response", observe);
      try {
        await check.click();
        await until(kind + " review", async () => { await v.noFailure(); return approve.isVisible(); });
        assert.equal(quotes.length, 1);
        const { ok: q } = await quotes[0].json();
        assert.ok(q && q.proofMode === "l1_proof");
        assert.equal(q.shapeHex, profile.marginShape, "quote is for a different margin profile");
        if (fund) home = q.home;
        assert.match(home, valid);
        const keys = stage === 1n ? [home, ...ids, v.owner] : [home, v.owner];
        assert.deepEqual([q.home, q.address, q.payer, q.claimant, q.holder, q.keys, q.fee, q.lamports, q.posted],
          [home, home, payer.owner, beneficiary.owner, v.owner, keys, String(cost), String(delta), String(collateral)]);
        const order = exact(quotes[0].request()).order;
        assert.equal(order.until, BigInt(q.until));
        assert.ok(order.until >= BigInt(q.slot) && order.until <= BigInt(q.slot) + 20n);
        if (fund) {
          assert.ok(order.until < BigInt(feed.closes));
          assert.deepEqual(order.action, { do: "fund", markets: ids, claimant: beneficiary.owner, coef: [[-1n, 0n], [0n, -1n]],
            salt: words(q.positionSalt).map(x => x.n), fee, posted: collateral });
        } else assert.deepEqual(order.action, { do: "release", escrow_hex: home, only: kind });
        const from = BigInt((await ask("/state")).batches);
        await approve.click();
        const rotated = panel.getByText(/wallet rotated its key/i);
        await until(kind + " submitted or key changed", async () => {
          if (await rotated.isVisible()) return true;
          await v.noFailure();
          return v.posts.length > before;
        });
        if (await rotated.isVisible()) {
          assert.ok(changes < 2 && !fund, "unexpected key rotation");
          assert.equal(v.posts.length, before);
          assert.equal(rotations.length, 1);
          const change = exact(rotations[0].request());
          assert.deepEqual(change.account, order.owner_key);
          assert.equal(change.then, null);
          assert.ok(rotations[0].ok());
          await settle();
          await v.page.reload();
          assert.equal(await account(v), v.owner);
          t.diagnostic(v.who + " confirmed a key-only change before a new review");
          continue;
        }
        assert.equal(rotations.length, 0);
        assert.equal(v.posts.length, before + 1);
        const signed = signedAction({ request: () => v.posts[before] });
        assert.deepEqual([signed.action.act, signed.owner, signed.nonce, signed.action.order],
          ["margin", v.owner, BigInt(q.nonce), order]);
        await until(kind + " appears in the listing", async () => {
          await v.noFailure();
          const r = (await markets()).marginPositions.find(x => x.address === home);
          return r && (fund ? !r.paidAlone && !r.settled : kind === "claim" ? r.paidAlone === "claim" : r.settled);
        });
        await settle();
        const seq = await receipt(ask, net, from, signed, q, delta, cost, stage);
        v.balance += delta;
        t.diagnostic(kind + " · " + home + " · settled batch " + seq + " · " + delta + " lamports · tx " + q.tx);
        await activity(v, seq, fund ? "Fund a portfolio" : "Receive a portfolio payment", delta);
        assert.equal(v.posts.length, before + 1, "no replay on reload");
        return;
      } finally { v.page.off("response", observe); }
    }
  }

  await pay(payer, "fund", -collateral - fee, 0n);
  assert.equal((await position()).lockedLamports, String(collateral));
  await payer.go("markets/portfolio");
  const mine = payer.panel("Your public positions");
  await button(mine, "Copy position link").click();
  const url = site + "/#/" + path();
  await until("the exact shareable position link", async () => await payer.page.evaluate(() => window.__copied) === url);

  async function close(v) {
    await v.end();
    try {
      await v.go("you/keys");
      await button(v.page, "Show the recovery code").click();
      const recovery = (await v.page.locator("main p.code").innerText()).trim();
      assert.ok(/^(?:[\da-f]{6}-){11}[\da-f]{6}$/.test(recovery), "wallet recovery format");
      return { owner: v.owner, balance: v.balance, recovery };
    } finally {
      // Keep local test keys out of the journey's diagnostics and screenshots.
      await v.context.close();
    }
  }
  const first = await close(beneficiary), second = await close(payer);
  async function restore(name, saved) {
    const v = await browser(name);
    await v.page.goto(url);
    await v.panel("Public position").getByText(/Only the named claimant/).waitFor();
    assert.equal(await button(v.page, "Check payment").count(), 0);
    await v.go("you");
    await button(v.page, "I have a recovery code").click();
    try {
      await v.page.getByLabel("Recovery code").fill(saved.recovery);
      await button(v.page, "Open it").click();
      await until(name + " recovers the original balance", () => v.holds(saved.balance));
    } catch {
      await v.context.close();
      throw new Error(name + " could not recover the local test account");
    }
    await v.page.goto(url);
    v.owner = await account(v);
    v.balance = saved.balance;
    assert.equal(v.owner, saved.owner);
    assert.equal(v.posts.length, 0);
    return v;
  }
  const claimant = await restore("restored claimant", first);
  const view = claimant.panel("Public position");
  await view.getByRole("heading", { name: /^Claim ·/ }).waitFor();
  // The sequencer need not make empty blocks. Advance only by ordinary
  // numbered, empty account creations, just like multi_node/margin.rs.
  assert.equal(payer.created?.kind, "create_account");
  const clock = new Node(node);
  async function reach(target) {
    for (;;) {
      const now = BigInt((await markets()).slot);
      if (now >= BigInt(target)) return;
      const { vk, commitment } = payer.created;
      const tick = await clock.submit({ kind: "create_account", vk: vk.map(x => new U64(x)),
        commitment: commitment.map(x => new U64(x)), number: new U64(now + 1n), signer_pubkey_hex: null });
      await until("the local ledger advances", async () => BigInt((await ask("/state")).batches) > BigInt(tick.seq) &&
        BigInt((await markets()).slot) > now);
    }
  }
  await reach(deadlines[0]);
  assert.ok(BigInt((await markets()).slot) < BigInt(deadlines[1]));
  await view.getByText("Deadline slot " + deadlines[0] + " · Equal split").waitFor();
  await view.getByText("Deadline slot " + deadlines[1] + " · Pending").waitFor();
  assert.equal((await position()).liabilityOwed, null);
  assert.equal(await button(view, "Check payment").count(), 0);
  await reach(deadlines[1]);
  await settle();
  const due = await position();
  assert.deepEqual([due.liabilityOwed, due.excessCollateralRefund], [String(claim), String(refund)]);
  await pay(claimant, "claim", claim, 1n);
  const rest = await position();
  assert.deepEqual([rest.paidAlone, rest.lockedLamports, rest.settled], ["claim", String(refund), false]);
  await claimant.page.goto(url);
  await view.getByText(/Your share has been released/).waitFor();
  assert.equal(await button(view, "Check payment").count(), 0);
  await claimant.end();
  await claimant.context.close();
  const owner = await restore("restored payer", second);
  await owner.panel("Public position").getByRole("heading", { name: /^Refund ·/ }).waitFor();
  await pay(owner, "refund", refund, 2n);
  const final = await position();
  assert.deepEqual([final.paidAlone, final.lockedLamports, final.settled], [null, "0", true]);
  await owner.page.goto(url);
  await owner.panel("Public position").getByText(/All payments released/).waitFor();
  assert.equal(await button(owner.page, "Check payment").count(), 0);
  assert.deepEqual(observers.map(v => v.posts.length), [3, 0, 1, 1]);
  assert.equal(owner.balance + claimant.balance, start - fee);
  await owner.end();
}
