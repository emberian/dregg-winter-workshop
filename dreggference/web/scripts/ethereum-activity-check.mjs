// Run from web/ with Playwright and Chrome. --live adds one public read.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { createServer } from "vite";
const { chromium } = createRequire(import.meta.url)("playwright");

const read = file => JSON.parse(readFileSync("public/" + file));
const { steps, vault, verifier, chainId } = read("proofs/sepolia.json");
const { escrow } = read("inference-deployment.json");
const calls = steps.map(s => ({
  hash: s.tx, to: s.to, from: s.from, block: s.block, time: s.timestamp, gas: s.gasUsed,
  selector: "0x" + readFileSync("public" + s.calldataUrl).subarray(0, 4).toString("hex"),
  value: s.valueWei, fee: s.feeWei, data_bytes: s.calldataBytes, paid_wei: s.exitWei,
  name: { deposit: "Deposit", transfer: "Transfer", publish: "Publish root", exit: "Withdraw" }[s.kind],
})).reverse();
const archive = {
  chain_id: chainId, first: calls.at(-1).block, head: calls[0].block, safe: calls[1].block,
  observed: calls[0].time, contracts: { vault, verifier, escrow }, partial: false, transactions: calls,
};
const server = await createServer({ server: { port: 0, strictPort: false, hmr: false } });
let browser;
try {
  await server.listen();
  browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
  const page = await browser.newPage({ viewport: {width: 1280, height: 960} });
  page.setDefaultTimeout(6000);
  const origin = new URL(server.resolvedUrls.local[0]).origin;
  const errors = [], requests = [];
  page.on("pageerror", error => errors.push(error.message));
  let feed = archive;
  await page.route("**/*", route => {
    const request = route.request();
    const url = new URL(request.url());
    if (url.origin !== origin || request.method() !== "GET") {
      errors.push(request.url());
      return route.abort();
    }
    if (url.pathname.startsWith("/v1/")) {
      requests.push(url.pathname + url.search);
      return route.fulfill({json:feed});
    }
    return route.continue();
  });

  const url = origin + "/#activity/ethereum";
  const rows = page.locator(".ea-rows a");
  const detail = page.locator(".ea .ac-detail");
  const search = page.getByRole("searchbox", {name: "Filter transactions"});
  const fits = () => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth &&
    Array.from(document.querySelectorAll(".ea-rows,.ea .ac-detail")).every(e => e.scrollWidth <= e.clientWidth));
  if (process.argv.includes("--live")) {
    const response = await fetch("https://fi-demo.dregg.pro/v1/eth/activity", {signal: AbortSignal.timeout(10000)});
    assert.equal(response.status, 200);
    feed = await response.json();
    await page.goto(url);
    await page.locator(".ea .ac-metrics").waitFor();
    assert.equal(await rows.count(), feed.transactions.length);
    console.log("Sepolia through", feed.head, "·", feed.transactions.length, "calls");
    feed = archive;
  }
  await page.goto(url + "/" + steps[1].tx);
  await detail.getByText(steps[1].tx).waitFor();
  assert.equal(await page.locator("#settlement-chain").inputValue(), "ethereum");
  assert.equal(await rows.count(), 5);
  assert.match(await rows.first().innerText(), /Included/);
  assert.match(await rows.nth(1).innerText(), /Safe/);
  for (const [i, step] of steps.entries()) {
    await page.locator('.ea-rows a[href$="' + step.tx + '"]').click();
    assert.equal(page.url(), url + "/" + step.tx);
    assert.equal(await detail.locator('a[href="#image/sepolia"]').count(), 1);
    assert.equal(await detail.locator('a[href="#image/sepolia%2F' + i + '"]').count(), 1);
    assert.equal(await detail.locator('a[href="https://sepolia.etherscan.io/tx/' + step.tx + '"]').count(), 2);
    assert.ok(await fits());
  }
  await detail.getByText("Inspect call").click();
  await page.locator("#image-view .eth-image").waitFor();
  assert.equal(await page.getByRole("slider", {name: "Computation time"}).inputValue(), "20");
  await page.goBack();
  await detail.getByText(steps[4].tx).waitFor();
  const reads = requests.length;
  await search.fill(steps[0].tx.toUpperCase());
  assert.equal(await rows.count(), 1);
  assert.match(await detail.innerText(), /200 wei/);
  await search.fill("0x" + "0".repeat(64));
  assert.equal(await rows.count(), 0);
  assert.equal(requests.length, reads);

  // The image picker uses pushState to preserve the player. The next page
  // should follow its network, while local computations keep the current one.
  await page.goto(origin + "/#image/sepolia");
  const picker = page.getByRole("combobox", { name: "Computation", exact: true });
  const checkNetwork = async (network, wallet, activity) => {
    assert.equal(await page.locator("#settlement-chain").inputValue(), network);
    assert.equal(await page.locator("[data-view-link=wallet]").getAttribute("href"), wallet);
    assert.equal(await page.locator("[data-view-link=activity]").getAttribute("href"), activity);
  };
  await page.locator("#image-view .eth-image").waitFor();
  await picker.selectOption({label: "Recursive history"});
  await page.waitForURL(/#image\/history%2F32$/);
  await checkNetwork("ethereum", "#sepolia", "#activity/ethereum");
  await picker.selectOption({label: "Private payment"});
  await page.waitForURL(/#image\/tx%2F/);
  await checkNetwork("solana", "#wallet", "#activity");
  await picker.selectOption({label: "Ethereum Sepolia"});
  await page.waitForURL(/#image\/sepolia$/);
  await checkNetwork("ethereum", "#sepolia", "#activity/ethereum");

  // Exercise a partial lease and a later refund with the opening filtered out.
  const channel = "0x" + "a".repeat(64);
  const lease = ["Refund", "Collect", "Open lease"].map((name, i) => ({
    ...calls[i], name, channel, to: escrow, hash: "0x" + String(i + 1).repeat(64),
    ticks: [undefined, 3, 4][i], value: i === 2 ? "4000000000000" : "0",
    paid_wei: ["1000000000000", "3000000000000", undefined][i],
  }));
  feed = {...archive, transactions: lease, safe: null};
  await page.setViewportSize({width: 320, height: 685});
  await page.emulateMedia({colorScheme:"dark"});
  await page.goto(url + "/" + lease[0].hash);
  await detail.getByText(lease[0].hash).waitFor();
  assert.equal(await detail.locator('a[href^="#image"]').count(), 0);
  assert.equal(await detail.locator(".ea-lease a").count(), 3);
  await search.fill("collect");
  assert.equal(await rows.count(), 1);
  assert.match(await detail.innerText(), /0.000003 ETH/);
  await detail.getByText("Open lease").click();
  assert.equal(await rows.count(), 3);
  assert.match(await detail.innerText(), /Tick limit/);
  assert.ok(await fits());
  await page.goto(url + "/" + "0x" + "0".repeat(64));
  await detail.getByText(/outside this snapshot/).waitFor();
  assert.equal(await detail.locator("a").count(), 0);
  feed = {...archive, partial: true, transactions: [calls.at(-1)]};
  await page.reload();
  await page.getByText(/Some receipts are still being checked/).waitFor();
  assert.equal(await rows.count(), 1);
  assert.ok(await fits());
  feed = {...archive, partial: "false"};
  await page.reload();
  await page.getByText(/activity is unavailable/).waitFor();
  assert.equal(await rows.count(), 0);
  feed = {...archive, chain_id: 1};
  await page.reload();
  await page.getByText(/activity is unavailable/).waitFor();
  assert.equal(await rows.count(), 0);
  assert.ok(requests.every(path => path === "/v1/eth/activity"));
  assert.deepEqual(errors, []);
  console.log("Activity links, finality, filtering, lease history, partial scans, narrow layout and wrong-chain refusal passed");
} finally {
  await browser?.close();
  await server.close();
}
