// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { getJson } from "./demo-checks.mjs";
import { sol, units } from "../src/format.ts";

const deposit = 100_000_000n;

// browser-network grants SOL inside the ledger only. The standalone demo
// supplies both balances. Never request funds on a visitor-supplied network.
export async function fundVisit(site, net, address, env = process.env) {
  if (!env.DEMO_NET_DIR || !env.DEMO_BASE) return false;
  const base = Number(env.DEMO_BASE);
  const rpc = "http://127.0.0.1:" + base;
  assert.ok(Number.isInteger(base) && base >= 1024 && base < 32680);
  assert.equal(site, "http://localhost:" + (base + 90));
  assert.equal(site, env.DEMO_SITE);
  assert.equal(env.DEMO_NODE, site + "/node");
  assert.equal(net.rpc, rpc);
  assert.equal(net.settledBy, "proof");
  assert.match(net.vault, /^[a-f0-9]{64}$/);
  const manifest = readFileSync(join(env.DEMO_NET_DIR, "network.toml"), "utf8").split(/\r?\n/);
  assert.ok(manifest.includes(`l1_rpc_url = "${rpc}"`) && manifest.includes(`vault_address_hex = "${net.vault}"`),
    "the local Solana RPC and vault must match this run");
  const signature = await getJson(rpc, { method: "POST", redirect: "error", headers: { "content-type": "application/json" },
    body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "requestAirdrop", params: [address, 200_000_000] }) });
  assert.equal(typeof signature, "string");
  assert.ok(signature.length);
  return true;
}

export async function visitDeposit({ page, site, net, address, lamports, until, pressed = () => {} }) {
  const panel = name => page.getByRole("region", { name, exact: true }).locator("p.amount");
  const here = panel("On Solana²"), there = panel("On Solana");
  const balance = async el => (await el.innerText({ timeout: 1000 }).catch(() => "")).trim();
  const before = await until("the visitor's public balance", async () => {
    const value = await balance(here);
    return value.endsWith(" SOL") && units(value.slice(0, -4).replaceAll(",", ""), 9);
  });
  if (await lamports(address) === 0 && await fundVisit(site, net, address)) {
    await until("the local airdrop is confirmed", async () => await lamports(address) >= 200_000_000);
  }
  const had = await lamports(address);
  assert.ok(BigInt(had) > deposit, "The first visit needs SOL on the deposit address as well as the ledger grant");
  await until("the page sees the Solana balance", async () => await balance(there) === sol(BigInt(had)));
  const moves = page.locator("main .moves");
  await moves.getByLabel("Amount").first().fill("0.1");
  pressed();
  await moves.getByRole("button", { name: "Deposit to Solana²", exact: true }).click();
  await until("Solana paid it in", async () => BigInt(await lamports(address)) <= BigInt(had) - deposit);
  await until("the ledger credited exactly the deposit", async () => await balance(here) === sol(before + deposit));
  const row = page.locator('main li[data-is="done"]').filter({ hasText: "Added from Solana" }).first();
  await until("the wallet identifies the deposit batch", async () => /batch \d+/i.test(await row.innerText({ timeout: 1000 }).catch(() => "")));
  return sol(deposit);
}
