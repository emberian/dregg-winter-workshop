#!/usr/bin/env node
// Offline comparison only. No wallet input, network access or settlement authority.
import { closeSync, openSync, readSync, fstatSync, constants } from "node:fs";
import "../dreggference/market-bill/service-receipt.js";
const { parseReceipt, validateServiceBill, maxBytes } = globalThis.DreggServiceBill;
const usage = `Usage: node scripts/service-receipt.mjs BILL.json --budget N --tier Everyday80|Standard128 --model synthetic|registered [--max-unit-price N] [--purchase-id HEX64] [--order APPROVED.json]
Use - to read JSON from stdin. Supply the maximum reservation in quote units,
not just the amount spent. Use an independent purchase reference when available.
The order file can include workers with lease, unit_price, reserved and independently observed paid amounts, plus fees.
Only local fixture arithmetic and intended terms are compared. No proof or signature is verified.`;

function options(args) {
  const [file, ...rest] = args;
  if (!file || file.startsWith("--") || rest.length % 2) throw new Error(usage);
  let expected = {};
  const flags = new Map([["--budget", "budget"], ["--tier", "tier"], ["--model", "model"],
    ["--max-unit-price", "maxUnitPrice"], ["--purchase-id", "purchaseId"], ["--order", "order"]]);
  for (let i = 0; i < rest.length; i += 2) {
    const key = flags.get(rest[i]);
    const value = rest[i + 1];
    if (!key || Object.hasOwn(expected, key)) throw new Error(usage);
    if (key === "order") {
      const approved = parseReceipt(readBill(value));
      if (!approved || typeof approved !== "object" || Array.isArray(approved)) throw new Error("Invalid approved order.");
      for (const [k,v] of Object.entries(approved)) {
        if (Object.hasOwn(expected,k)) throw new Error("Repeated order term.");
        expected[k]=v;
      }
    } else if (key === "budget" || key === "maxUnitPrice") {
      if (!/^(0|[1-9]\d*)$/.test(value) || !Number.isSafeInteger(Number(value))) throw new Error(usage);
      expected[key] = Number(value);
    } else expected[key] = value;
  }
  if (expected.budget === undefined || !expected.tier || !expected.model) throw new Error(usage);
  return { file, expected };
}

function readBill(file) {
  let fd;
  try {
    fd = file === "-" ? 0 : openSync(file, constants.O_RDONLY | constants.O_NONBLOCK);
    if (file !== "-" && !fstatSync(fd).isFile()) throw new Error();
    const data = Buffer.alloc(maxBytes + 1);
    let length = 0;
    while (length < data.length) {
      const got = readSync(fd, data, length, data.length - length);
      if (!got) break;
      length += got;
    }
    if (length > maxBytes) throw new Error();
    return new TextDecoder("utf-8", { fatal: true }).decode(data.subarray(0, length));
  } catch {
    throw new Error("Cannot read a UTF-8 bill of at most 8 KiB.");
  } finally {
    if (fd !== undefined && file !== "-") closeSync(fd);
  }
}

const args = process.argv.slice(2);
if (args.length === 1 && args[0] === "--help") {
  console.log(usage);
} else {
  try {
    const { file, expected } = options(args);
    const bill = validateServiceBill(parseReceipt(readBill(file)), expected);
    console.log(JSON.stringify({
      comparison: "matched", scope: "local_fixture_accounting", proof_verified: false,
      purchase_reference_compared: Object.hasOwn(expected, "purchaseId"),
      tier: bill.tier, model: bill.model, unit: bill.unit, budget: expected.budget,
      unreserved_budget: expected.budget - bill.buyer.reserved - bill.buyer.fees,
      verified_steps_reported: bill.verified_steps, buyer: bill.buyer,
      workers: bill.workers, seller: bill.seller,
    }));
  } catch (error) {
    console.error(JSON.stringify({ comparison: "refused", reason: error.message }));
    process.exitCode = 1;
  }
}
