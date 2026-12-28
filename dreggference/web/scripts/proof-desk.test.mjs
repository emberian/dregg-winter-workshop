// SPDX-License-Identifier: AGPL-3.0-or-later
import test from "node:test";
import assert from "node:assert/strict";
import { blake3 } from "@noble/hashes/blake3.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { activeKernel, buildSubmission, floorDigest, limbExample, measure, rewardPool } from "../src/lib/praod.ts";
import { firstCode, prepare } from "../wallet-ext/src/praod.ts";
import { pqtr16 } from "../src/lib/pqtr16.ts";
import { registrations } from "../src/lib/naming_status.ts";

const le = n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n)); return b; };
const u32 = (...nums) => Buffer.concat(nums.map(n => { const b = Buffer.alloc(4); b.writeUInt32LE(n); return b; }));
const join = (...parts) => Buffer.concat(parts.map(p => Buffer.from(p)));
const hex = b => Buffer.from(b).toString("hex");
const id = n => Buffer.alloc(32, n);
const frame = p => join(u32(p.length), p);
const words = join(Buffer.alloc(50, 0x19), Buffer.alloc(6), Buffer.alloc(50, 0x3c), Buffer.alloc(6), le(7));
const framed = (...parts) => join(...parts.flatMap(p => [le(p.length), p]));

test("Treasury funding opens exactly one payment size, releases keep their circuit selector", async () => {
  const address = hex(id(1)), owner = hex(id(2)), shapes = [hex(id(3)), hex(id(4))];
  const first = firstCode({ unit: 150001n, share: 7n, rows: 4n, reward: 1000n, number: 9n });
  const statement = { root: Array(6).fill("1"), depth: "4" }, cap = 4200028n;
  const circuit = framed(Buffer.from(first, "hex"));
  const fields = hex(join(id(2), ...[1000, 9, ...statement.root, statement.depth].map(le), circuit, ...[0, 0, 0].map(le), circuit));
  const c = { address, owner, shapes, statement, first, circuit: first, number: "9", reward: "1000", nonce: "0",
    principal: "0", released: "0", bounty: "0", opening: shapes.join("") + fields, treasury: { cap: String(cap) } };
  const funding = { principal: 2n * cap, bounty: 9000n };
  const ask = (fund, ...move) => prepare({ preparePayment: async () => ({
    address, owner, nonce: "0", slot: "8", lamports: String(fund ? funding.principal + funding.bounty : -cap),
    salt: hex(id(8)), commitment: hex(id(9)), proof: "0102",
    opening: hex(join("SSQCON01", Buffer.from(fields, "hex"), ...move.map(le))),
  }) }, c, fund ? funding : undefined, !fund, "8");
  const fund = [0, funding.principal, funding.bounty];
  await ask(true, ...fund, cap);
  for (const tail of [[], [cap + 1n], [0], [cap, cap]])
    await assert.rejects(ask(true, ...fund, ...tail), /another payment/);
  await ask(false, 1, cap, 1);
  await assert.rejects(ask(false, 1, cap, 0), /another payment/);
  await assert.rejects(ask(false, 1, cap, 1, cap), /another payment/);
});

// The empty substitution pass removes the duplicate row. A single definition
// suffices for both kernels because it defines the same public output.
const term = n => join(le(0), u32(1, n), [0, 0]);
const row = join(term(0), term(1), term(2));
const code = n => join("SLBC", u32(1, 3, 3, n, 0, 0, 0, 0, 1, 2), ...Array(n).fill(row));
const order = join("SLRN", u32(1, 2, 0, 0, 1, 1, 1, 0, 2, 0));
const passes = u32(1, 0, 0);
const contract = { kind: "kernel", slbc: hex(code(2)), slrn: hex(order), address: hex(id(1)), owner: hex(id(2)),
  sponsor: hex(id(3)), maxSteps: "4", maxNodes: "20", number: "9007199254740993", given: "2",
  weights: { mul: "8", and: "4", shifted: "1", shout: "2" }, weight: "8", reward: "3", principal: "50", bounty: "10" };

test("KernelTerms floor and capped SSQPLD01 offer agree with the receiver's field order", () => {
  const preimage = framed("solana-squared.kernel-bounty-floor/v1", id(2), id(3),
    join(...[3, 2, 8, 4, 1, 2, 4, 20, 9007199254740993n].map(le)));
  const floor = hex(turboshake256(preimage, { D: 0x1f, dkLen: 50 }));
  assert.equal(activeKernel(contract).floorDigest, floor);
  assert.equal(floorDigest({ ...contract, bounty: "99" }), floor);
  assert.notEqual(floorDigest({ ...contract, number: "9007199254740992" }), floor);
  const digest = c => blake3(framed(c, order), { context: Buffer.from("solana-squared.brain-upgrade/v1") });
  const cert = join("SLPASS01", id(9), digest(code(2)), digest(code(1)), passes);
  const built = buildSubmission(contract, hex(id(9)), code(1), order, passes);
  assert.equal(hex(built.certificate), hex(cert));
  assert.equal(hex(built.payload), hex(join("SSQPLD01", [2], id(1), id(9), le(4), frame(code(1)), frame(order), frame(cert))));
  assert.deepEqual([built.delta, built.prize, built.remaining], [4n, 10n, 0n]);
  assert.notEqual(hex(buildSubmission(contract, hex(id(8)), code(1), order, passes).certificate), hex(cert));
  assert.deepEqual(rewardPool(3n, 50n, 8n, 4n), { delta: 4n, prize: 12n, remaining: 38n });
  assert.equal(rewardPool(1n << 61n, 25n, 1n << 90n, 1n).prize, 25n);
  for (const cost of [8n, 9n]) assert.throws(() => rewardPool(1n, 12n, 8n, cost), /strictly/);
  assert.throws(() => rewardPool(1n, 12n, 8n, -1n), /natural/);
  assert.throws(() => activeKernel({ ...contract, weight: "7" }), /weight/);
  assert.throws(() => activeKernel({ ...contract, maxNodes: "14" }), /budget/);
  assert.throws(() => buildSubmission(contract, hex(id(0)), code(1), order, passes), /nonzero/);
  assert.throws(() => buildSubmission(contract, hex(id(9)), code(2), order, passes), /strictly/);
  for (const invalid of [u32(1, 6), u32(0), passes.subarray(0, 11), join(passes, [0])])
    assert.throws(() => buildSubmission(contract, hex(id(9)), code(1), order, invalid));
});

test("SkewRatchetBounty limb schedules reach every word only in dependency order", () => {
  const a = limbExample(false), b = limbExample(true);
  assert.deepEqual(measure(a.slbc, a.slrn, 6n).cost, { mulRows: 0, andRows: 6, shiftedTerms: 0, lookups: 0 });
  assert.equal(measure(b.slbc, b.slrn, 6n).steps, 3);
  assert.throws(() => measure(a.slbc, a.slrn, 5n), /given/);
  const swapped = join(a.slrn.slice(0, 64), a.slrn.slice(76, 88), a.slrn.slice(64, 76), a.slrn.slice(88));
  assert.throws(() => measure(a.slbc, swapped, 6n), /cyclic\/unassigned word 9/);
  const extra = a.slbc.slice(); extra[8]++;
  assert.throws(() => measure(extra, a.slrn, 6n), /unassigned word 12/);
  assert.throws(() => measure(join(a.slbc, [0]), a.slrn, 6n), /Trailing/);
  assert.throws(() => measure(a.slbc, a.slrn.slice(0, 50), 6n), /Truncated/);
});

test("SLRN products derive their outputs from the row even when the hints differ", () => {
  const c = (lo, hi) => join("SLBC", u32(1, 4, 2, 0, 1, 0, 0, 0, 1), term(0), term(1), term(lo), term(hi));
  const o = (lo, hi) => join("SLRN", u32(1, 2, 0, 0, 1, 1, 1, 5, lo, hi, 0));
  const good = measure(c(2, 3), o(2, 3), 2n);
  assert.deepEqual(measure(c(2, 3), o(0, 99), 2n), good);
  assert.throws(() => measure(c(2, 2), o(2, 3), 2n), /outputs/);
  assert.throws(() => measure(c(0, 3), o(2, 3), 2n), /operand/);
});

test("division needs its product, all nine constraint rows and both inputs", () => {
  const f = (k, ...terms) => join(le(k), u32(terms.length), ...terms.map(([w, tag = 0, shift = 0]) => join(u32(w), [tag, shift])));
  const max = (1n << 64n) - 1n, zero = f(0);
  const first = f(0, [7, 2, 63]);
  const rows = join(
    f(max, [0, 3, 63]), zero,
    f(1, [3], [7, 1, 1]), f(max - 1n, [9], [7, 1, 1]), f(1, [7], [7, 1, 1]),
    zero, zero, f(0, [6, 2, 63]),
    zero, zero, f(0, [4], [3], [6, 1, 1], [1]),
    f(0, [4], [6, 1, 1]), f(0, [3], [6, 1, 1]), f(0, [6], [6, 1, 1]),
    zero, zero, term(5),
    term(2), f(0, [0, 3, 63]), zero,
    term(8), f(max, [0, 3, 63]), term(1),
    f(max - 1n, [9], [0, 1, 1]), f(1, [0, 1, 1]), f(1, [0], [0, 1, 1]));
  const inputs = [0, 1, 4, 5, 6, 7, 8, 9];
  const head = join("SLBC", u32(1, 10, 8, 9, 1, 0, 0, ...inputs));
  const c = (row = first, quotient = term(2)) => join(head, row, rows, quotient, term(9), term(4), term(5));
  const o = join("SLRN", u32(1, 8, ...inputs.flatMap((w, i) => [w, i]), 1, 6, 2, 3, 8, 9));
  assert.equal(measure(c(), o, 8n).cost.mulRows, 1);
  // Another constant in the first constraint row, or in the product's quotient, is another gadget.
  assert.throws(() => measure(c(f(2, [7, 2, 63])), o, 8n), /division/);
  assert.throws(() => measure(c(first, f(2, [2])), o, 8n), /division/);
});

test("PQTR16 receives exactly two padded digests and the lane, without a guardian list", () => {
  assert.deepEqual(pqtr16(words), { guardianPolicyRoot: "19".repeat(50), charterDigest: "3c".repeat(50), lane: 7n });
  for (const bad of [words.subarray(0, 112), join(words, le(1), id(7))])
    assert.throws(() => pqtr16(bad), /width != 15/);
  for (const i of [50, 55, 106, 111]) {
    const padded = Buffer.from(words);
    padded[i] = 1;
    assert.throws(() => pqtr16(padded), /padding at word (6|13)/);
  }
});

/** What `names::Book::published` writes: what came of the uploads, the operations, the pieces, and what changed at the doors. */
function directoryBatch(outcome = 0, operations = join(u32(1), frame([1, 2, 3])), tail = join(u32(1), frame([1]), u32(0))) {
  const body = join(u32(1), id(6), [outcome], operations, tail);
  const aligned = join(body, Buffer.alloc((32 - (body.length + 16) % 32) % 32));
  return hex(join(Buffer.alloc(160), le(3), Buffer.alloc(24), aligned, "ssq-dir3", le(aligned.length / 8)));
}

test("L1 inbox outcomes come from the checked directory trailer before optional account bytes", () => {
  const data = directoryBatch();
  assert.deepEqual(registrations(data), [{ id: hex(id(6)), status: "Registered or updated" }]);
  assert.deepEqual(registrations(data.toUpperCase()), registrations(data));
  assert.throws(() => registrations(directoryBatch(0, u32(1, (1 << 20) + 1))), /Oversized/);
  assert.throws(() => registrations(directoryBatch(0, u32(0), join(u32(0, 0), Buffer.alloc(31), [1]))), /Unexpected bytes/);
  assert.deepEqual([1, 2, 3, 4].map(n => registrations(directoryBatch(n))[0].status), ["Incomplete at expiry", "Already taken", "Fee spent", "Refused"]);
  assert.throws(() => registrations(directoryBatch(5)), /Unknown/);
  const account = join(le(13), Buffer.alloc(19 * 8)); // an account that came from Solana
  const withAccount = data.slice(0, 320) + hex(account) + data.slice(320) + hex(join(Buffer.alloc(24), le(3)));
  assert.deepEqual(registrations(withAccount), registrations(data));
  assert.throws(() => registrations(data.slice(0, -16) + "ff".repeat(8)), /directory size/);
  assert.deepEqual(registrations(data.slice(0, 384)), []);
});

// Compile the same components the application mounts. Stub the unrelated network reader and wallet worker.
// No secrets, site, wallet, native binaries or live node needed.
async function components(ssr) {
  const { build } = await import("vite"), solid = (await import("vite-plugin-solid")).default;
  const entry = process.cwd() + "/proof-test.tsx";
  const output = await build({
    configFile: false, logLevel: "error",
    plugins: [{ name: "proof-test", enforce: "pre",
      resolveId(id) { if (id === entry) return id; if (id === "../lib/naming_client" || id === "./naming_client.ts") return "\0test-worker"; if (id === "./chain") return "\0test-chain"; },
      load(id) {
        if (id === "\0test-worker") return "export class ShadowError extends Error {} export function openDirectory(){ throw Error('unexpected directory read') }";
        if (id === "\0test-chain") return "export function asked(){throw Error('unexpected request')}";
        if (id === entry) return `
          import { ${ssr ? "renderToString" : "render"} } from "solid-js/web";
          import { GuardianReview } from "./src/views/keys";
          import { DirectoryProofs } from "./src/views/names";
          import { KernelDesk, KernelPreview } from "./src/views/optimize";
          import "./src/style.css";
          const chain = {state: () => ({batches:"7"}), url: () => "local", network: () => ({anchor:"test"}),
            batch: async seq => ({seq, raw: {data_hex: "${directoryBatch()}"}})};
          const view = () => <main><KernelDesk contract={${JSON.stringify(contract)}} floor="${floorDigest(contract).slice(0, 64)}" />
            <DirectoryProofs chain={chain} /><GuardianReview /><KernelPreview /></main>;
          ${ssr ? "export default renderToString(view)" : "render(view, document.body)"}
        `;
      },
    }, solid({ ssr, hot: false })],
    ssr: { noExternal: true },
    build: { write: false, ssr, target: "es2022", minify: false, cssCodeSplit: false,
      rollupOptions: { input: entry, output: { format: ssr ? "es" : "iife", inlineDynamicImports: true } } },
  });
  const js = output.output.find(x => x.type === "chunk").code;
  return { js, css: output.output.find(x => x.fileName.endsWith(".css"))?.source };
}

test("render the account panels under Use, with the other lenses and private controls closed", async t => {
  const { js } = await components(true);
  // The static render imports the explorer through names. Starting its clocks
  // here would keep Node alive after the last assertion.
  t.mock.method(globalThis, "setInterval", (_, ms) => assert.fail("SSR started an interval of " + ms + " ms"));
  const html = (await import("data:text/javascript;base64," + Buffer.from(js).toString("base64"))).default;
  for (const name of ["Proof-Authenticated Optimizing DAO", "Fixed floorDigest", "Matches verified opening", "SlabRun", "Mode E", "PQTR16",
    "0 per-guardian nullifiers", "Rank-12 TOPRF", "registration status"]) assert.ok(html.includes(name), name);
  assert.equal(html.split("Verify / Math").length, 5);
  assert.equal(html.split("Wire / Agent").length, 5);
  for (const closed of ["SkewRatchetBounty · limb example", "SSQPLD01 · variant 2", "DRGACT04", "Save private sealer input"])
    assert.ok(!html.includes(closed), closed);
});

// As for keys-check.mjs, PLAYWRIGHT points to the installed index.mjs.
// CHROMIUM optionally selects a local browser executable.
if (process.env.PLAYWRIGHT) test("each panel keeps its form while another lens is read, at phone and desktop widths", async t => {
  const { chromium } = await import(process.env.PLAYWRIGHT);
  const browser = await chromium.launch({ executablePath: process.env.CHROMIUM, args: ["--disable-gpu"] });
  t.after(() => browser.close());
  const { js, css } = await components(false);
  for (const width of [375, 1280]) {
    const page = await browser.newPage({ viewport: { width, height: 900 } });
    const errors = [];
    page.setDefaultTimeout(15000);
    page.on("pageerror", e => errors.push(e.message));
    page.on("request", req => errors.push(req.url()));
    await page.addStyleTag({ content: css });
    await page.addScriptTag({ content: js });
    const [desk, names, keys, preview] = await page.locator("section.panel").all();
    const button = (p, name) => p.getByRole("button", { name, exact: true });
    const fit = async () => assert.ok(await page.evaluate(() => document.body.scrollWidth <= innerWidth), "width " + width);
    assert.deepEqual(errors, []);
    await preview.getByLabel("Pool").fill("5");
    await preview.getByText("12 saved · 5 paid · 0 left").waitFor();
    await desk.getByText("Build a finder-bound offer").click();
    await desk.getByLabel(/Finder public key/).fill(hex(id(9)));
    await desk.locator("input[type=file]").setInputFiles([["slbc", code(1)], ["slrn", order], ["passes", passes]]
      .map(([ext, buffer]) => ({ name: "new." + ext, mimeType: "application/octet-stream", buffer })));
    await button(desk, "Build private payload").click();
    await desk.getByText(/Save private sealer input/).waitFor();
    await fit();
    await button(desk, "Verify / Math").click();
    await desk.getByText("SkewRatchetBounty · limb example").waitFor();
    assert.ok(await desk.getByText(/Save private sealer input/).isHidden());
    await fit();
    await button(desk, "Wire / Agent").click();
    await desk.getByText("SSQPLD01 · variant 2").waitFor();
    await fit();
    await button(desk, "Use").click();
    await desk.getByText(/Save private sealer input/).waitFor();
    await names.getByText(/registration status/).click();
    await button(names, "Check batch").click();
    await names.getByText("Registered or updated").waitFor();
    await button(names, "Wire / Agent").click();
    await names.getByText("DRGACT04").waitFor();
    await button(names, "Use").click();
    await names.getByText("Registered or updated").waitFor();
    await fit();
    await keys.getByText("Inspect an anonymous guardian request").click();
    await keys.locator("textarea").fill(hex(words));
    await button(keys, "Read statement").click();
    await keys.getByText("Lane", { exact: true }).waitFor();
    await keys.getByText("7", { exact: true }).waitFor();
    await button(keys, "Verify / Math").click();
    await keys.getByText("Words 7–13").waitFor();
    await button(keys, "Use").click();
    await keys.locator("textarea").fill(hex(words.subarray(0, 112)));
    await button(keys, "Read statement").click();
    await keys.getByText(/width != 15/).waitFor();
    await fit();
    assert.deepEqual(errors, []);
    await page.close();
  }
});
