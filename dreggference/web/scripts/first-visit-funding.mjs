// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { promisify } from "node:util";
import { getJson } from "./demo-checks.mjs";
import { sol, units } from "../src/format.ts";

const deposit = 100_000_000n;

const DEVNET = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";

/** A deployment's test on Devnet: the operator's key, which VISITOR_FUNDER_KEY names, sends the visitor 0.2 SOL with the `solana` program at VISITOR_SOLANA. So does a rehearsal's on a Solana of this machine. On no other cluster. */
export async function fundByKey(net, address, env = process.env, run = promisify(execFile)) {
  if (!env.VISITOR_FUNDER_KEY) return false;
  const genesis = await getJson(net.rpc, { method: "POST", redirect: "error", headers: { "content-type": "application/json" },
    body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "getGenesisHash" }) });
  assert.ok(genesis === DEVNET || /^http:\/\/127\.0\.0\.1:\d+\/?$/.test(net.rpc), "VISITOR_FUNDER_KEY pays on Devnet, or on a Solana of this machine");
  await run(env.VISITOR_SOLANA || "solana", ["--url", net.rpc, "--keypair", env.VISITOR_FUNDER_KEY, "transfer", "--allow-unfunded-recipient", "--commitment", "confirmed", address, "0.2"], { timeout: 120_000 });
  return true;
}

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
  // A faucet may have given the address the little that an account on Solana needs.
  if (BigInt(await lamports(address)) <= deposit && (await fundVisit(site, net, address) || await fundByKey(net, address))) {
    await until("the visitor's own SOL is there", async () => await lamports(address) >= 200_000_000);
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
