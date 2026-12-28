// SPDX-License-Identifier: AGPL-3.0-or-later
// Read the exact payment from the batch named by the restored wallet.
import assert from "node:assert/strict";
import { isDeepStrictEqual } from "node:util";
import { Node } from "../wallet-ext/src/node.ts";
import { address32, base58 } from "../wallet-ext/src/wire.ts";
import { money, sol } from "../src/format.ts";
import { actionFee, liveOpening, lpOrder, readGauge } from "../src/lib/venue.ts";
import { proofNetwork, waitForSettlement } from "./demo-checks.mjs";
import { waitForProof } from "./kept-settlement.mjs";
import { settledBatches, settledKey, signedAction } from "./settled-action.mjs";

const button = (root, name) => root.getByRole("button", { name, exact: true });
const account = async page => address32(await page.locator('main button[aria-label^="Copy your Solana² address:"]').first().getAttribute("title"));
const fact = (root, label) => root.locator("dt").filter({ hasText: new RegExp("^" + label + "$") }).locator("xpath=following-sibling::dd[1]");

async function press(v, desk, name, until) {
  await button(desk, name).click();
  return until(name + " receipt", async () => {
    await v.noFailure();
    const outcome = desk.locator(".outcome:is([data-is=done],[data-is=unconfirmed])").last();
    if (!await outcome.isVisible()) return;
    const text = await outcome.innerText();
    assert.equal(await outcome.getAttribute("data-is"), "done", text);
    return text;
  });
}

async function funded({ v, ask, net }) {
  const manifest = await ask("/manifest");
  proofNetwork(net, manifest, await ask("/status"));
  const balance = await v.account();
  return { balance, owner: await account(v.page), execution: manifest.execution };
}

async function restored({ t, v, ask, net, node, timeout, until }, user, title, detail, delta, venue) {
  if (detail) t.diagnostic(title + " · on page · " + detail);
  await v.go("you");
  await v.page.reload();
  user.balance += delta;
  await until(title + " balance after reload", () => v.holds(user.balance));
  assert.equal(await account(v.page), user.owner);
  const row = v.page.locator(".activity > li[data-is=done]").filter({ has: v.page.getByText(title, { exact: true }) });
  if (detail) await row.getByText(detail, { exact: true }).waitFor();
  await row.getByText((delta > 0n ? "+" : "") + sol(delta), { exact: true }).waitFor();
  const link = row.getByRole("link", { name: /^batch [0-9]+$/ });
  const seq = BigInt((await link.innerText()).split(" ")[1]);
  assert.equal(await link.getAttribute("href"), "#/network/batch/" + seq);
  await waitForProof(node, seq, user.execution, timeout);
  await row.locator("small").filter({ hasText: /^Settled on Solana,/ }).waitFor({ timeout });
  const hits = [];
  for await (const { head, tape } of settledBatches(ask, net, seq)) {
    if (BigInt(head.seq) !== seq) continue;
    for (const tx of tape) {
      const holder = tx.items.find(i => i.is === "leg" && i.account === user.owner);
      const market = tx.items.find(i => i.is === "leg" && i.account === venue);
      if (!holder || !market) continue;
      assert.deepEqual([holder.lamports, market.lamports, tx.items.at(-1)], [delta, -delta - actionFee, { is: "fee", lamports: actionFee }]);
      hits.push({ tx, holder, seq });
    }
  }
  assert.equal(hits.length, 1, "one settled payment by this holder at this venue");
  t.diagnostic(title + " · " + (detail || "Gauge advanced") + " · " + delta + " lamports · proof batch " + seq + " · tx " + hits[0].tx.digest);
  return hits[0];
}

export async function walkLadder(ctx, before) {
  const { v, ask, until } = ctx, desk = v.panel("Sweep lots"), user = await funded(ctx);
  const price = BigInt(before.bins.find(b => BigInt(b.openLots) > 0n).price);
  const lot = BigInt(before.lotSize), token = money(before.asset, lot, (await ask("/state")).of?.asset);
  assert.ok(price > actionFee && user.balance >= price + actionFee, "the faucet must cover one lot and its fee");
  for (const buy of [true, false]) {
    await v.go("markets/dark-ladder/" + base58(before.address));
    await button(desk, buy ? "Buy base" : "Sell base").click();
    assert.equal(await v.page.getByRole("button", { name: /^(Post limit|Tap out|Tap out one|Exit all|Submit signed action)$/ }).count(), 0,
      "proved darkLadder offers sweeps only");
    await desk.getByLabel("Lots to sweep").fill("1");
    const act = buy ? "Buy these lots" : "Sell these lots";
    await button(desk, act).waitFor();
    assert.ok(await button(desk, act).isDisabled(), "an unquoted sweep cannot be submitted");
    await button(desk, "Quote sweep").click();
    const from = before.cursor + (buy ? 0 : 1), to = before.cursor + (buy ? 1 : 0);
    assert.equal(await fact(desk, buy ? "Maximum cost" : "Minimum payout").innerText(), sol(price));
    assert.equal(await fact(desk, "Cursor after").innerText(), String(to));
    const detail = (buy ? "Got " : "Gave ") + token + ".";
    assert.equal(await press(v, desk, act, until), "Done. " + detail);
    const d = (await ask("/markets")).darkLadder, clear = d.lastClear;
    const lots = buy ? 1n : -1n, cost = price * lots;
    assert.deepEqual([d.address, d.cursor, d.backed, clear.certValid, clear.cursorBefore, clear.cursorAfter,
      BigInt(clear.netBaseOut), BigInt(clear.netQuoteIntoVault)], [before.address, to, true, true, from, to, lots, cost]);
    assert.equal(BigInt(d.quoteLamports), BigInt(before.quoteLamports) + (buy ? price : 0n));
    const { holder, seq } = await restored(ctx, user, buy ? "Bought from the price ladder" : "Sold to the price ladder",
      detail, -cost - actionFee, before.address);
    assert.deepEqual([holder.signed, holder.asset, holder.amount, seq], [true, before.asset, lots * lot, BigInt(clear.seq)]);
    if (buy) assert.equal(await fact(v.page, "Tokens").innerText(), token);
    else assert.equal(await v.page.locator("dt").filter({ hasText: /^Tokens$/ }).count(), 0);
  }
}

// Collect before the click, then identify the quote by the whole signed order.
// A later lookup can finish first. Account words and the random order number
// would lose precision through Playwright's postDataJSON.
const posted = req => JSON.parse(req.postData(), (_, v, ctx) => typeof v === "number" ? BigInt(ctx.source) : v);

async function lpAction(ctx, user, desk, address, name, action, delta) {
  const { v, until, ask } = ctx, { page } = v;
  const first = BigInt((await ask("/state")).batches);
  const quotes = [], writes = [];
  const observe = res => {
    const req = res.request();
    if (!res.ok() || req.method() !== "POST") return;
    if (req.url().endsWith("/markets/quote") && posted(req).venue === "venue_order") quotes.push(res);
    if (req.url().endsWith("/market") && posted(req).act === "venue_order") writes.push(res);
  };
  const tick = action.do === "tick";
  page.on("response", observe);
  let receipt;
  try {
    // The gauge owns one outcome outside the quote form. Read its status and
    // text together. A tick has only an Activity entry and returns to idle.
    const out = desk.locator(":scope > .outcome");
    await button(desk, name).click();
    receipt = await until(name + " outcome", async () => {
      const result = await out.evaluate(el => ({ state: el.dataset.is, text: el.innerText.trim() }));
      if (["failed", "unconfirmed"].includes(result.state)) assert.fail(result.text);
      if (writes.length && result.state === (tick ? "idle" : "done")) return result;
    });
  } finally {
    page.off("response", observe);
  }
  assert.equal(writes.length, 1, "one accepted LP order");
  const signed = signedAction(writes[0]), order = signed.action.order;
  assert.deepEqual([signed.owner, order.address, order.action, order.fee], [user.owner, address, action, actionFee]);
  const quote = quotes.find(r => isDeepStrictEqual(posted(r.request()).order, order));
  assert.ok(quote, "the signed LP order had a matching quote");
  const { ok: q } = await quote.json();
  assert.deepEqual([q.proofMode, q.holder, q.home, q.amount, q.lamports, BigInt(q.nonce), BigInt(q.until)],
    ["l1_proof", user.owner, address, "0", String(delta), signed.nonce, order.until]);
  const epoch = action.epoch ?? BigInt(q.slot) / user.epochSlots;
  let detail = "";
  if (tick) {
    assert.deepEqual(q.rights, []);
  } else {
    const lock = action.do === "lock";
    assert.equal(q.rights.length, 1);
    const [right] = q.rights;
    assert.deepEqual([BigInt(right.balance), BigInt(right.change), BigInt(right.kind)],
      [user.shares, lock ? action.shares : -action.shares, (1n << 62n) + epoch]);
    detail = lock ? `Bought ${action.shares} LP shares in epoch ${epoch}.`
      : `Redeemed 1 LP share from epoch ${epoch}. Net change of ${sol(delta)} after a ${actionFee}-lamport fee.`;
    assert.equal(receipt.text, lock ? "Done. " + detail : detail);
  }
  const title = tick ? "Ticked autopoietic gauge" : name;
  const { tx, holder, seq } = await restored(ctx, user, title, detail, delta, address);
  assert.ok(seq >= first, "the terminal Activity entry must be for a new batch");
  assert.deepEqual([tx.digest, holder.nonce, holder.amount], [q.tx, signed.nonce, 0n]);
  assert.deepEqual(tx.items.slice(0, -1).map(i => i.account), q.keys);
  return { tx, seq, epoch };
}

// A public exit quote is available to non-holders. Check the same holder cell
// under the finalized vault after both payments, and the wallet's SOL too.
async function checkPosition(ctx, user, fill, shares) {
  const cell = fill.tx.items[2].account;
  if (user.cell) assert.equal(cell, user.cell);
  user.cell = cell;
  const read = async key => {
    const a = await ctx.ask("/light/account/" + key);
    assert.ok(BigInt(a.seq) >= fill.seq);
    await waitForSettlement(ctx.node, BigInt(a.seq) + 1n, ctx.timeout);
    return settledKey(ctx.net, key, a);
  };
  const held = await read(cell), owner = await read(user.owner);
  const state = Buffer.from(held.commitment, "hex");
  assert.equal(state.readBigUInt64LE(), shares);
  assert.equal(held.commitment.slice(16, 64), user.owner.slice(16));
  assert.equal(BigInt(owner.lamports), user.balance);
  user.shares = shares;
  ctx.t.diagnostic(`${shares} settled shares in ${cell} at batch ${held.seq}, wallet ${sol(user.balance)}`);
}

export async function walkLiquidity(ctx, before) {
  const { v, ask, node } = ctx, { page } = v, desk = v.panel("$DREGG Liquidity & Dependency Gauges");
  const user = await funded(ctx), address = before.address, path = "markets/autopoietic-venue/" + base58(address);
  const gauge = readGauge(await new Node(node).marketQuote({ venue: "autopoietic_venue", address, opening: true }), address);
  const opening = liveOpening(gauge);
  user.epochSlots = opening.key.epochSlots;
  user.shares = 0n;
  // Leave two shares for the following gauge journey's one- and two-share quotes.
  // With every bin filled the opening deposit needs only the faucet's SOL.
  const cursor = opening.vault.depth ? null : opening.key.prices.length;
  const { order } = lpOrder(gauge, opening, 3n, false, cursor ?? 0);
  const price = opening.key.prices.reduce((a, b) => a + b, 0n);
  assert.equal(order.cash, -3n * price);
  assert.ok(!order.token && user.balance >= -order.cash + actionFee, "the grant must cover the LP reserves and fee");
  await v.go(path);
  await desk.getByLabel(/Shares to mint/).fill("3");
  if (cursor !== null) await desk.getByLabel(/Opening cursor/).fill(String(cursor));
  await desk.locator(".desk-line").filter({ hasText: "You deposit" }).getByText(sol(-order.cash), { exact: true }).waitFor();
  const lock = await lpAction(ctx, user, desk, address, "Buy these shares",
    { do: "lock", shares: 3n, open_at: cursor === null ? null : BigInt(cursor) }, order.cash - actionFee);
  await checkPosition(ctx, user, lock, 3n);
  const shares = async () => BigInt((await ask("/markets")).autopoieticVenues.find(r => r.address === address).totalShares);
  assert.ok(await shares() >= BigInt(before.totalShares) + 3n);

  const { epoch } = lock, exit = "Exit these shares";
  const quote = async n => {
    await v.go(path);
    await desk.locator('.cohort-table td[data-name="Epoch"]').filter({ hasText: new RegExp("^" + epoch + "$") }).waitFor();
    await button(desk, "Exit shares").click();
    await desk.getByLabel(/Issue epoch/).selectOption(String(epoch));
    const input = desk.getByLabel(/Shares to redeem/);
    await input.fill("0");
    await desk.getByRole("alert").filter({ hasText: /positive share count/ }).waitFor();
    assert.equal(await button(desk, exit).count(), 0, "zero shares cannot be redeemed");
    await input.fill(String(n));
    const status = await desk.locator(".lp-unlock").innerText();
    if (status !== "Redeemable") {
      assert.equal(status, "Locked until epoch " + (epoch + 1n).toLocaleString("en-US"));
      assert.equal(await button(desk, exit).count(), 0, "the issuing epoch cannot be redeemed");
      return false;
    }
    await desk.locator(".desk-line").filter({ hasText: "You receive" }).getByText(sol(n * price), { exact: true }).waitFor();
    assert.equal(await fact(desk, "Base lots / quote units").innerText(), "0 / " + (n * price).toLocaleString("en-US"));
    await button(desk, exit).waitFor();
    return true;
  };
  if (!await quote(1n)) {
    // On an idle localnet time alone does not make another batch. A tick
    // advances the two-slot demo epoch and charges just the published fee.
    await lpAction(ctx, user, desk, address, "Tick gauge & flush LP stream", { do: "tick" }, -actionFee);
    assert.ok(await quote(1n), "next epoch should be redeemable");
  }
  const burn = await lpAction(ctx, user, desk, address, exit, { do: "burn", epoch, shares: 1n }, price - actionFee);
  assert.ok(burn.seq > lock.seq && burn.tx.digest !== lock.tx.digest);
  await checkPosition(ctx, user, burn, 2n);
  assert.ok(await shares() >= BigInt(before.totalShares) + 2n);
  assert.ok(await quote(2n), "the remaining two shares can still be redeemed");
}
