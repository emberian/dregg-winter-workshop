// Offline. Pass only an exported receipt and (optionally) an independent issuer pin.
// node scripts/r1-receipt-check.mjs RECEIPT.json [ISSUER_HEX] [--retained]
import assert from "node:assert/strict";
import { readFile, stat } from "node:fs/promises";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";

const args = process.argv.slice(2);
const retained = args.at(-1) === "--retained";
if (retained) args.pop();
const [file, pin] = args;
assert(file && args.length <= 2 && (pin === undefined || /^[0-9a-f]{64}$/.test(pin)),
  "expected RECEIPT.json [ISSUER_HEX] [--retained]");

// Run the same verifier as Inference and the receipt reader without loading a web build.
const { outputFiles } = await build({
  entryPoints: [fileURLToPath(new URL("../src/flows/native-r1-receipt.ts", import.meta.url))],
  platform: "browser", bundle: true, write: false, format: "esm",
});
const { verifyReceipt, settlementSummary } = await import(
  "data:text/javascript;base64," + Buffer.from(outputFiles[0].contents).toString("base64"));

try {
  assert((await stat(file)).size <= 8192, "Receipt exceeds 8 KiB.");
  const envelope = JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(await readFile(file)));
  const report = await verifyReceipt(envelope, pin);
  if (retained) {
    assert.equal(report.settlement, "local_worker_retained", "Expected retained worker earnings.");
    assert.equal(report.after, 250);
    assert.equal(report.remaining, 132);
  }
  console.log(pin ? "Issuer key matched." : "Signer unconfirmed.", "Signature and payment schedule checked.");
  console.log("Reported buyer balance at close:", report.remaining, "units.", settlementSummary(report));
} catch (error) {
  // Avoid logging input fragments or the bundled module's data URL.
  console.error(error instanceof SyntaxError ? "Invalid receipt JSON." : error.message);
  process.exitCode = 1;
}
