// SPDX-License-Identifier: AGPL-3.0-or-later
// Same market as multi_node/shared_book_localnet.rs. Each participant uses the
// website in a fresh browser context. Only the observer reads the batch tape.
import assert from "node:assert/strict";
import { address32 } from "../wallet-ext/src/wire.ts";

const FEE = 5_000n, LOT = 25_000_000n, SOLD = 62_500_001n;
const GROSS = 6n * LOT + 5n * (SOLD - LOT);
const TOLL = (GROSS + 999n) / 1000n, PAID = GROSS - TOLL;
const LEAST = (PAID * 995n + 999n) / 1000n;
const bids = [[0, 4n], [0, 5n], [1, 5n], [1, 6n]];
const hex = /^(?!0{64}$)[a-f0-9]{64}$/;

function address(words) {
  assert.equal(words.length, 4);
  const b = Buffer.alloc(32);
  words.forEach((w, i) => b.writeBigUInt64LE(w, 8 * i));
  return b.toString("hex");
}

// An advance of the settlement cursor or even an equal payment by a
// different maker does not identify this order. Check both assets, the
// account's own signed nonce, and the book's position in the sequence.
export function bookTransfer(tape, { owner, nonce, action }, { book, asset, position, cash, tokens }) {
  assert.match(owner, hex);
  assert.notEqual(owner, book);
  assert.match(book, hex);
  assert.match(asset, /^[1-9][0-9]*$/);
  assert.equal(address(action.book ?? action.venue), book);
  assert.equal(action.once, nonce);
  assert.equal(action.fee, FEE);
  assert.equal(typeof action.until, "bigint");
  const matches = tape.filter(tx => tx.items.some(x => x.is === "leg" && x.account === owner && x.nonce === nonce));
  assert.equal(matches.length, 1, "expected one transaction for the signed nonce");
  const [{ digest, items }] = matches;
  assert.match(digest, hex);
  assert.equal(items.length, 3);
  const [venue, wallet, fee] = items;
  const read = leg => [leg.is, leg.account, leg.nonce, leg.signed, leg.asset, leg.amount, leg.lamports];
  assert.deepEqual(read(venue), ["leg", book, position, false, asset, -tokens, -cash]);
  assert.deepEqual(read(wallet), ["leg", owner, nonce, true, asset, tokens, cash - FEE]);
  assert.equal(wallet.until, action.until);
  assert.deepEqual([fee.is, fee.lamports], ["fee", FEE]);
  return digest;
}

// Price priority takes 4 before 2 and 3. At the tied price the older offer
// must fill in full. Even an exhausted offer occupies its place until paid.
export function checkBook(view, book, owners, posted, swept, collected = []) {
  const all = view.books.filter(b => b.shared);
  assert.equal(all.length, 1);
  const [b] = all;
  assert.deepEqual([b.address, b.proofMode, b.l1Proved, b.batchStepLimit, b.nextOrderId],
    [book, "l1_proof", true, 3, String(posted + 1)]);
  const active = b.slots.filter(s => s.maker !== 0);
  assert.equal(active.length, posted - collected.length);
  const paid = [0n, LOT, SOLD - 2n * LOT, LOT];
  for (let i = 0; i < posted; i++) {
    if (collected.includes(i + 1)) continue;
    const s = active.find(s => s.orderId === String(i + 1));
    assert.ok(s, "missing offer " + (i + 1));
    const [maker, price] = bids[i], owed = swept ? paid[i] : 0n;
    assert.deepEqual([b.makers[s.maker - 1], s.seq, s.ask, s.price, s.qty, s.owed],
      [owners[maker], String(i), false, String(price * 1_000_000n), String(LOT - owed), String(owed)]);
  }
  return b;
}

// In this isolated network the three grants and deposits are sequential.
// Bind the initial inventory trade and each paid exit to those same owners.
// A matching balance on Solana alone would also pass for an unrelated payer.
export function checkJourney(tape, { users, clmm, asset, bought, transfers }) {
  assert.equal(users.length, 3);
  for (const key of ["owner", "to"]) {
    for (const u of users) assert.match(u[key], hex);
    assert.equal(new Set(users.map(u => u[key])).size, 3);
  }
  const items = tape.flatMap(tx => tx.items);
  const deposits = items.filter(i => i.is === "deposit").map(i => [i.to, i.lamports]);
  assert.deepEqual(deposits, users.flatMap(u => [[u.owner, u.grant], [u.owner, u.deposit]]));
  const payments = tape.filter(tx => tx.items.some(i => ["leg", "exit", "fee"].includes(i.is)));
  assert.equal(payments.length, 1 + transfers.length + users.length);
  for (const tx of payments) {
    assert.match(tx.digest, hex);
    assert.deepEqual(tx.items.filter(i => i.is === "fee"), [{ is: "fee", lamports: FEE }]);
  }
  assert.equal(new Set(payments.map(tx => tx.digest)).size, payments.length);
  const [inventory, ...rest] = payments;
  assert.equal(inventory.salt.slice(16, 32), Buffer.from("ssq-prov").toString("hex"));
  const legs = inventory.items.filter(i => i.is === "leg");
  assert.equal(inventory.items.length, 3);
  assert.deepEqual(legs.map(i => [i.account, i.signed, i.asset, i.lamports, i.amount]), [
    [users[2].owner, false, asset, -400_000_000n - FEE, bought],
    [clmm, false, asset, 400_000_000n, -bought],
  ]);
  // Each digest was already opened against its own signed nonce by bookTransfer.
  assert.deepEqual(rest.slice(0, transfers.length).map(tx => tx.digest), transfers);
  for (const [i, u] of users.entries()) {
    const { items } = rest[transfers.length + i];
    assert.equal(items.length, 3);
    assert.deepEqual(items.filter(x => x.is === "exit"), [{ is: "exit", to: u.to, lamports: u.amount }]);
    const leg = items.find(x => x.is === "leg");
    assert.deepEqual([leg?.account, leg?.signed, leg?.lamports, leg?.amount], [u.owner, true, -u.amount - FEE, 0n]);
  }
}

// All three openings must still show the expected balances at the same
// final header. A valid opening from before the last exit is insufficient.
export function checkClosingBalances(head, asset, users, accounts, reserves, bought) {
  assert.equal(users.length, 3);
  assert.equal(accounts.length, users.length);
  assert.deepEqual(reserves, { lamports: "0", tokens: "0", fees: String(TOLL), withheld: "0" });
  let funding = 0n, returned = 0n, tokens = 0n;
  for (const [i, u] of users.entries()) {
    assert.equal(u.grant, 20_000_000n);
    const a = accounts[i];
    assert.deepEqual([a.seq, a.asset, a.lamports, a.tokens], [head.seq, asset, String(u.cash), String(u.tokens)]);
    funding += u.grant + u.deposit;
    returned += BigInt(a.lamports) + u.amount;
    tokens += BigInt(a.tokens);
  }
  assert.equal(tokens, bought);
  // Pool order, nine book actions and three withdrawals.
  assert.equal(funding, returned + 400_000_000n + BigInt(reserves.fees) + 13n * FEE);
}

export async function walkSharedBook({ t, visitor, ask, until, net, sol, airdrop, lamportsOnSolana, solanaKey, base58, settle }) {
  const { publicQuotes } = await import("../src/lib/public_quotes.ts");
  const { settledBatches, settledBook, settledKey, signedAction } = await import("./settled-action.mjs");
  const market = () => ask("/markets"), m = await market();
  assert.deepEqual([m.l1Proved, m.feeParts, m.clmm.proofMode, m.clmm.l1Proved, m.openSharedBook?.proofMode],
    [true, "10", "l1_proof", true, "l1_proof"]);
  assert.ok(!m.books.some(b => b.shared), "use a fresh market");
  const book = m.openSharedBook.address, house = m.books.find(b => b.house).address;
  const route = addr => "markets/book/" + base58(addr), clmm = "markets/clmm/" + base58(m.clmm.address);
  assert.equal(net.oneTime, true);
  const wallets = [], owners = [], digests = new Set();
  const start = BigInt((await ask("/state")).batches);
  let previous;
  const openingPath = "/light/account/" + book;
  let position = 0n, retained = 0n, held = 0n;
  const button = (at, name) => at.getByRole("button", { name, exact: typeof name === "string" });
  const decimal = n => sol(n).split(" ")[0];
  const isMarket = req => req.method() === "POST" && req.url().endsWith("/market");
  for (const who of ["first maker", "second maker", "seller"]) {
    const v = await visitor(who), cash = await v.account(), { solana } = await v.addresses();
    const deposit = wallets.length < 2 ? 300_000_000n : 500_000_000n;
    await airdrop(solana, 1_000_000_000);
    await v.go("you/crossing");
    await until(who + " sees the airdrop", async () => await v.panel("On Solana").locator("p.amount").innerText().catch(() => "") === "1 SOL");
    await v.page.getByLabel("Amount").first().fill(decimal(deposit));
    await button(v.page.locator("main .moves"), "Deposit to Solana²").click();
    const here = v.panel("On Solana²").locator("p.amount");
    await until(who + " funds the wallet", async () => {
      await v.noFailure();
      return await here.innerText().catch(() => "") === sol(cash + deposit);
    });
    await settle();
    const w = { ...v, grant: cash, deposit, cash: cash + deposit, tokens: 0n, posts: 0, receipts: [], solana };
    v.page.on("request", req => { if (isMarket(req)) w.posts++; });
    wallets.push(w);
  }
  assert.equal(new Set(wallets.map(w => w.solana)).size, 3);

  async function reopen(w) {
    const before = w.posts;
    await w.go("you");
    await w.page.reload();
    await until(w.who + " recovers " + sol(w.cash), () => w.holds(w.cash));
    assert.equal((await w.addresses()).solana, w.solana);
    for (const { seq, delta, title, excess } of w.receipts) {
      const item = w.page.locator(".activity > li").filter({
        has: w.page.getByRole("link", { name: "batch " + seq, exact: true }),
      }).filter({ has: w.page.getByText(title, { exact: true }) });
      await until(w.who + " sees the settled receipt for batch " + seq, async () => {
        const found = item.locator("small").filter({ hasText: /^Settled on Solana,/ });
        return await found.count() === 1 && await found.isVisible();
      });
      await item.getByText((delta < 0n ? "−" : "+") + sol(delta < 0n ? -delta : delta), { exact: true }).waitFor();
      await item.getByText("Fee of 0.000005 SOL", { exact: false }).waitFor();
      if (excess !== undefined) {
        await item.getByText("Received " + sol(excess) + " more than that quote.", { exact: false }).waitFor();
      }
    }
    assert.equal(w.posts, before, "reopening must not place another order");
  }

  async function submit(w, press, expected, change) {
    const from = BigInt((await ask("/state")).batches);
    let response, opening, submitted;
    // Capture the last successful opening before this visitor's POST, not a
    // background refresh after the order. Creation has no prior opening.
    const sending = req => { if (isMarket(req)) submitted = { req, opening }; };
    const see = r => {
      if (r.request().method() === "GET" && new URL(r.url()).pathname.endsWith(openingPath) && r.ok()) opening = r;
      if (isMarket(r.request()) && r.ok()) response = r;
    };
    w.page.on("request", sending);
    w.page.on("response", see);
    try {
      await press.click();
      await until(w.who + " sends " + expected.act, async () => { await w.noFailure(); return response; });
    } finally {
      w.page.off("response", see);
      w.page.off("request", sending);
    }
    assert.equal(submitted?.req, response.request());
    if (previous) {
      assert.ok(submitted.opening, w.who + " must read the existing book before posting");
      await settledBook(net, previous.head, previous.view, book, (await submitted.opening.json()).ok);
    }
    const ok = (await response.json()).ok;
    assert.equal(ok?.proofMode, "l1_proof");
    const signed = signedAction(response), { owner, nonce, action } = signed;
    assert.equal(action.signer_pubkey_hex, "");
    assert.equal(action.fee, FEE);
    for (const [key, value] of Object.entries(expected)) assert.equal(action[key], value, key);
    const i = wallets.indexOf(w);
    owners[i] ??= owner;
    assert.equal(owner, owners[i]);
    assert.ok(!owners.some((x, j) => j !== i && x === owner), "two wallets shared an account");
    await until("the order enters a batch", async () => BigInt((await ask("/state")).batches) > from);
    await settle();
    if (!change) {
      assert.equal(address(action.venue), m.clmm.address);
      assert.ok(BigInt(ok.paid) > 3n * LOT, "the seller needs inventory for four offers");
      w.tokens = BigInt(ok.paid);
      w.cash -= action.amount + FEE;
      return;
    }
    const [cash, tokens] = change;
    assert.equal(ok.filled, true);
    if (expected.act === "quote") assert.deepEqual(ok.gained, change.map(String));
    else assert.deepEqual([ok.paid, ok.proofSteps], [String(PAID), 3]);
    let tx, settled;
    for await (const { head, tape } of settledBatches(ask, net, from)) {
      if (!tape.some(step => step.items.some(x => x.is === "leg" && x.account === owner && x.nonce === nonce))) continue;
      assert.equal(tx, undefined);
      settled = head;
      tx = bookTransfer(tape, signed, { book, asset: m.asset, position, cash, tokens });
      const title = action.act === "order" ? "Order to a book" : action.qty ? "Offer in an order book" : "Offer taken out";
      w.receipts.push({ seq: head.seq, delta: cash - FEE, title,
        excess: action.act === "order" ? cash - action.least : undefined });
      t.diagnostic(w.who + " settled in batch " + head.seq + " tx " + tx + " cash " + cash + " tokens " + tokens);
    }
    assert.ok(tx && !digests.has(tx), "missing or repeated settled transfer");
    digests.add(tx);
    position++;
    w.cash += cash - FEE;
    w.tokens += tokens;
    retained -= cash;
    held -= tokens;
    const view = await market(), account = await ask(openingPath);
    const opened = await settledBook(net, settled, view, book, account);
    const fees = position > 4n ? TOLL : 0n;
    assert.deepEqual(opened.reserves, {
      lamports: String(retained - fees), tokens: String(held), fees: String(fees), withheld: "0",
    });
    if (action.act === "quote" && action.qty) {
      const slot = opened.slots.find(s => s.orderId === String(action.slot));
      assert.equal(slot?.postingNonce, String(nonce));
    }
    previous = { head: settled, view };
  }

  const seller = wallets[2];
  await seller.go(clmm);
  const pool = seller.panel("Trade with the pool");
  await pool.getByLabel("Give", { exact: true }).fill("0.4");
  await pool.getByText(/^1 SOL = [\d.]+ tUSD$/).waitFor();
  await submit(seller, button(pool, "Place the order"), { act: "order", sell: false, amount: 400_000_000n });
  const bought = seller.tokens;
  await reopen(seller);

  for (const [i, [maker, price]] of bids.entries()) {
    const w = wallets[maker];
    await w.go(route(i ? book : house));
    const panel = w.panel(i ? "Shared offers" : "Start the shared book");
    await button(panel, "Buy tUSD").click();
    await panel.getByLabel(/^Amount/).fill("25");
    await panel.getByLabel(/^Price/).fill(decimal(price * 1_000_000n));
    await submit(w, button(panel, "Leave the offer"),
      { act: "quote", ask: false, slot: BigInt(i + 1), qty: LOT, price: price * 1_000_000n }, [-price * LOT, 0n]);
    checkBook(previous.view, book, owners, i + 1, false);
    await reopen(w);
    // Neither maker observes the take. Recovery has to reread the book.
    if (i === 1 || i === 3) await w.page.goto("about:blank");
  }

  await seller.go(clmm);
  await button(pool, "Turn it around").click();
  await pool.locator("summary", { hasText: "Compare public quotes" }).click();
  const give = pool.getByLabel("Give", { exact: true });
  await give.fill("75.000001");
  const shared = pool.locator("li").filter({ hasText: "Shared book" });
  await shared.getByText(/Needs more than three offers/).waitFor();
  assert.equal(await shared.getByRole("button").count(), 0);
  await give.fill("62.500001");
  await shared.getByText(sol(PAID) + " · minimum " + sol(LEAST), { exact: true }).waitFor();
  await button(shared, /^Review Shared book /).click();
  const review = seller.panel("Review public order");
  await review.getByText("3 offers", { exact: true }).waitFor();
  await review.getByText("0.005 SOL/tUSD", { exact: true }).waitFor();
  // Deliberately loosen the percentage in this isolated run. Only the
  // alternative can then explain the minimum carried by the signature.
  await button(review, "0.5% less").click();
  await review.locator(".slack label input").first().fill("30");
  const live = await market();
  assert.equal(live.clmm.address, m.clmm.address);
  const [alternative] = publicQuotes(live, { sell: true, give: SOLD, tolerance: 3000n,
    slot: live.slot, asset: live.asset, limit: undefined }, (_, v) => v.proofMode === "l1_proof");
  const floor = alternative.fill?.pays;
  assert.ok(floor > (PAID * 7n + 9n) / 10n && floor < PAID, "pool must improve the loose minimum and pay less than the book");
  await button(review, /^Use Concentrated pool .* as minimum$/).click();
  await review.getByText("Estimated extra receipt of " + sol(PAID - floor) + ".", { exact: true }).waitFor();
  t.diagnostic("same " + SOLD + " atoms at slot " + live.slot + ", pool " + floor + ", shared " + PAID + ", fee " + FEE + " on either");
  await submit(seller, button(review, "Place the order"),
    { act: "order", sell: true, amount: SOLD, limit: "5000000", least: floor }, [PAID, -SOLD]);
  checkBook(previous.view, book, owners, 4, true);
  await reopen(seller);

  const collected = [];
  for (const [id, remaining, proceeds] of [
    [3, "12.499999", [62_499_995n, 12_500_001n]], [1, "25", [100_000_000n, 0n]],
    [2, "0", [0n, LOT]], [4, "0", [0n, LOT]],
  ]) {
    const [maker, price] = bids[id - 1], w = wallets[maker];
    await reopen(w);
    const positions = w.panel("Positions and holdings");
    const open = positions.locator('a[href^="#/' + route(book) + '/collect/"]');
    const link = positions.locator('a[href="#/' + route(book) + '/collect/' + id + '"]');
    await link.waitFor();
    assert.equal(await open.count(), 2 - collected.filter(n => bids[n - 1][0] === maker).length);
    await link.click();
    const row = w.panel("Collect an offer").locator("ul.log li");
    await row.getByText("Buys " + remaining + " tUSD at " + sol(price * 1_000_000n), { exact: true }).waitFor();
    const cash = proceeds[0] - FEE;
    const change = (cash < 0n ? "−" + sol(-cash) : sol(cash)) + " + " + decimal(proceeds[1] * 1000n) + " tUSD";
    await row.getByText(change, { exact: true }).waitFor();
    await submit(w, button(row, remaining === "0" ? "Collect proceeds" : "Cancel and collect"),
      { act: "quote", slot: BigInt(id), price: 0n, qty: 0n }, proceeds);
    collected.push(id);
    checkBook(previous.view, book, owners, 4, true, collected);
  }
  assert.equal(digests.size, 9);
  assert.deepEqual([held, retained], [0n, TOLL]);
  assert.deepEqual(wallets.map(w => w.tokens), [LOT, SOLD - LOT, bought - SOLD]);

  const users = [];
  for (const [i, amount] of [100_000_000n, 62_499_995n, PAID].entries()) {
    const w = wallets[i], to = solanaKey().address;
    await reopen(w);
    assert.equal(await lamportsOnSolana(to), 0);
    await w.go("you/pay");
    await button(w.page, "Withdraw").first().click();
    await w.page.getByLabel("Amount").first().fill(decimal(amount));
    await w.page.getByLabel("Solana address").first().fill(to);
    await w.page.locator("main .go button", { hasText: "Withdraw" }).first().click();
    await until(w.who + " receives " + sol(amount) + " on Solana", async () => {
      await w.noFailure();
      return BigInt(await lamportsOnSolana(to)) === amount;
    });
    await settle();
    w.cash -= amount + FEE;
    users.push({ owner: owners[i], grant: w.grant, deposit: w.deposit, to: address32(to), amount, cash: w.cash, tokens: w.tokens });
    await reopen(w);
    await w.end();
    t.diagnostic(w.who + " withdrew " + sol(amount) + " to " + to);
  }
  const history = [];
  let tip;
  for await (const { head, tape } of settledBatches(ask, net, start)) {
    tip ??= head;
    history.push(tape);
  }
  checkJourney(history.reverse().flat(), { users, clmm: m.clmm.address, asset: m.asset, bought, transfers: [...digests] });
  const finalBook = await settledBook(net, tip, await market(), book, await ask(openingPath));
  const accounts = [];
  for (const u of users) {
    accounts.push(await settledKey(net, u.owner, await ask("/light/account/" + u.owner)));
    assert.equal(BigInt(await lamportsOnSolana(base58(u.to))), u.amount);
  }
  checkClosingBalances(tip, m.asset, users, accounts, finalBook.reserves, bought);
  t.diagnostic(history.length + " settled batches after setup, 9 book updates, 8 pre-submit openings and 3 paid exits");
}
