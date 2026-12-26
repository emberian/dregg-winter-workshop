// SPDX-License-Identifier: AGPL-3.0-or-later
import test from "node:test";
import assert from "node:assert/strict";
import { blake3 } from "@noble/hashes/blake3.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { activeKernel, buildSubmission, floorDigest, limbExample, measure, rewardPool } from "../src/lib/praod.ts";
import { blindCheck, blindSpecimen, claimContext, example, flip, packets, pqtr16, shardHeader, slabSpecimen, zoleanHeaders } from "../src/lib/byte_flipper.ts";
import { registrations } from "../src/lib/naming_status.ts";

const le = n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n)); return b; };
const u32 = (...nums) => Buffer.concat(nums.map(n => { const b = Buffer.alloc(4); b.writeUInt32LE(n); return b; }));
const join = (...parts) => Buffer.concat(parts.map(p => Buffer.from(p)));
const hex = b => Buffer.from(b).toString("hex");
const id = n => Buffer.alloc(32, n);
const frame = p => join(u32(p.length), p);
const framed = (...parts) => join(...parts.flatMap(p => [le(p.length), p]));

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
  const rows = join(
    f(0, [7, 2, 63]), f(max, [0, 3, 63]), zero,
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
  const c = join(head, rows, term(2), term(9), term(4), term(5));
  const o = join("SLRN", u32(1, 8, ...inputs.flatMap((w, i) => [w, i]), 1, 6, 2, 3, 8, 9));
  assert.equal(measure(c, o, 8n).cost.mulRows, 1);
  for (const at of [head.length, head.length + rows.length]) assert.throws(() => measure(flip(c, at, 1), o, 8n), /division/);
});

test("every displayed region refutes a one-bit change and resets deterministically", () => {
  for (const kind of Object.keys(packets)) {
    const s = example(kind);
    assert.equal(s.check(s.bytes), undefined);
    assert.equal(hex(s.bytes), hex(example(kind).bytes));
    for (let i = 0; i < s.bytes.length; i += kind === "toprf" ? 509 : 1) {
      const bit = i % 8, edited = flip(s.bytes, i, bit);
      assert.ok(s.check(edited)?.reason, kind + " byte " + i);
      assert.equal(s.check(flip(edited, i, bit)), undefined);
    }
    for (const field of s.spans) assert.ok(s.check(flip(s.bytes, field.end - 1, 7)));
    assert.ok(s.check(s.bytes.slice(1)));
    assert.throws(() => flip(s.bytes, s.bytes.length, 0));
    assert.throws(() => flip(s.bytes, 0, 8));
  }
});

test("DAG pin, export direction and terminal goal have distinct failure paths", () => {
  const s = example("zolean"), h = s.bytes, pin = shardHeader(h).envRoot48;
  assert.equal(s.check(flip(h, 72, 3)).reason, "envRoot48 mismatch");
  assert.match(s.check(flip(h, 167, 7)).reason, /Goal/);
  const first = join(h.slice(0, 168), le(1), Buffer.alloc(64));
  const dag = (...parts) => join("ZOLDAG01", le(parts.length), framed(...parts));
  assert.equal(zoleanHeaders(dag(first, h), pin).length, 2);
  assert.throws(() => zoleanHeaders(dag(first, flip(h, 72, 0))), /envRoot48/);
  assert.throws(() => zoleanHeaders(dag(h, h)), /export/);
  assert.throws(() => zoleanHeaders(dag(h).subarray(0, -1)), /Truncated/);
  assert.throws(() => zoleanHeaders(join(dag(h), [0])), /Trailing/);
});

test("PQTR16 receives exactly two padded digests and the lane, without a guardian list", () => {
  const s = example("pqtr16");
  assert.deepEqual(pqtr16(s.bytes), { guardianPolicyRoot: "19".repeat(50), charterDigest: "3c".repeat(50), lane: 7n });
  for (const bad of [s.bytes.slice(0, 112), join(s.bytes, le(1), id(7))])
    assert.throws(() => pqtr16(bad), /width != 15/);
  for (const i of [50, 55, 106, 111]) assert.throws(() => pqtr16(flip(s.bytes, i, 1)), /padding/);
});

test("Mode E uses the Rust slot nullifier vector and binds the recipient separately", () => {
  const s = example("claim"), b = s.bytes;
  assert.equal(hex(b.slice(152, 184)), "8e88c78792a4e4caceb94aee0f26f10bef5046a6227f22916779aef10f8c1034");
  assert.throws(() => claimContext(flip(b, 56, 1)), /nullifier/);
  assert.match(s.check(flip(b, 88, 1)).reason, /authorization/);
  assert.match(s.check(flip(b, 184, 0)).reason, /authorization/);
});

test("SLP1 framing bounds both proof readers before comparing inner proof bytes", () => {
  const hidden = join(le(1), [7], Buffer.alloc(7), le(1), Buffer.alloc(120));
  const proof = join("SLP1", u32(0), hidden, le(0), le(0), le(0), hidden, le(8), le(17));
  const s = slabSpecimen(proof);
  assert.equal(s.check(proof), undefined);
  assert.match(s.check(flip(new Uint8Array(proof), 17, 0)).reason, /padding/);
  assert.throws(() => slabSpecimen(proof.subarray(0, -1)), /length/);
  assert.throws(() => slabSpecimen(join(proof, [1])), /Trailing/);
});

test("TOPRF checks the two signed response ranges and vPIR retires on each of three tables", () => {
  const t = example("toprf"), x = t.bytes.slice(), at = 16 + 7 * 2048;
  const v = new DataView(x.buffer);
  for (const [i, limit] of [[at, (1n << 26n) - 23n], [at + 9 * 2048, (1n << 43n) - 23n * ((1n << 20n) - 1n)]]) {
    for (const sign of [-1n, 1n]) {
      v.setBigInt64(i, sign * limit, true);
      assert.equal(blindCheck(x), undefined);
      v.setBigInt64(i, sign * (limit + 1n), true);
      assert.match(blindCheck(x).reason, /infinity-norm/);
    }
    v.setBigInt64(i, 0n, true);
  }
  assert.match(blindCheck(flip(x, 16 + 6 * 2048, 0)).reason, /weight/);
  assert.match(t.check(flip(t.bytes, 8, 1)).reason, /reference digest/);
  const local = blindSpecimen(join(t.bytes, id(3)));
  assert.equal(local.bytes.length, t.bytes.length);
  assert.throws(() => blindSpecimen(t.bytes.subarray(1)), /length/);
  assert.throws(() => blindSpecimen(flip(t.bytes, 0, 0)), /tag/);
  const s = example("vpir");
  const packed = Buffer.from(s.bytes);
  assert.equal(s.check(packed), undefined);
  flip(packed, 1, 7);
  assert.equal(hex(packed), hex(s.bytes));
  const bits = BigInt("0x" + hex(packed.subarray(0, 29).reverse()));
  assert.deepEqual([0n, 58n, 116n, 174n].map(i => (bits >> i) & ((1n << 58n) - 1n)), [3n, 5n, 7n, 11n]);
  for (const i of [0, 29, 58]) assert.match(s.check(flip(s.bytes, i, 0)).reason, /probe mismatch — session retired.*4\/4/);
});

function directoryBatch(outcome = 0, tail = []) {
  const body = join(u32(1), Buffer.alloc(2242), u32(1), Buffer.alloc(1648), u32(1), frame([1]), u32(0, 1), id(6), [outcome], tail);
  const aligned = join(body, Buffer.alloc((32 - (body.length + 16) % 32) % 32));
  return hex(join(Buffer.alloc(160), le(3), Buffer.alloc(24), aligned, "ssq-dir2", le(aligned.length / 8)));
}

test("L1 inbox outcomes come from the checked directory trailer before optional account bytes", () => {
  const data = directoryBatch();
  assert.deepEqual(registrations(data), [{ id: hex(id(6)), status: "Registered or updated" }]);
  const v2 = directoryBatch(0, join("DRGNAM02", u32(1), frame([1, 2, 3])));
  assert.deepEqual(registrations(v2.toUpperCase()), registrations(data));
  assert.throws(() => registrations(directoryBatch(0, join("DRGNAM02", u32(1, (1 << 20) + 1)))), /Oversized/);
  assert.match(registrations(directoryBatch(1))[0].status, /expiry/);
  assert.match(registrations(directoryBatch(3))[0].status, /Proof/);
  assert.throws(() => registrations(directoryBatch(9)), /Unknown/);
  const account = join(le(18), Buffer.alloc(19 * 8));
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
      resolveId(id) { if (id === entry) return id; if (id === "../lib/naming_client") return "\0test-worker"; if (id === "./chain") return "\0test-chain"; },
      load(id) {
        if (id === "\0test-worker") return "export class ShadowError extends Error {}";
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

test("render the three account panels with Use selected and private controls closed", async () => {
  const { js } = await components(true);
  const html = (await import("data:text/javascript;base64," + Buffer.from(js).toString("base64"))).default;
  for (const name of ["Proof-Authenticated Optimizing DAO", "Fixed floorDigest", "Matches verified opening", "SlabRun", "Mode E", "PQTR16",
    "0 per-guardian nullifiers", "Rank-3 TOPRF", "registration status"]) assert.ok(html.includes(name), name);
  assert.equal(html.split("Verify / Math").length, 5);
  assert.equal(html.split("Wire / Agent").length, 5);
  assert.ok(!html.includes("Flip byte"));
});

// As for keys-check.mjs, PLAYWRIGHT points to the installed index.mjs.
// CHROMIUM optionally selects a local browser executable.
if (process.env.PLAYWRIGHT) test("interact with all three lenses at phone and desktop widths", async t => {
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
    await desk.getByRole("combobox", { name: "Inspect", exact: true }).selectOption("zolean");
    await desk.getByLabel("Jump to field").selectOption("72");
    await desk.getByRole("button", { name: /^Flip byte 72 / }).click();
    await desk.getByText(/Refused · envRoot48 mismatch/).waitFor();
    await button(desk, "Flip bit 0").click();
    await desk.getByText("Local checks pass").waitFor();
    await fit();
    await desk.getByText("Compare with a trusted environment").click();
    const pin = desk.getByLabel(/Independent envRoot48/);
    await pin.fill("00".repeat(48));
    await desk.getByText(/Refused · envRoot48 mismatch/).waitFor();
    await pin.fill(shardHeader(example("zolean").bytes).envRoot48);
    await desk.getByText("Environment pin matches").waitFor();
    await desk.locator(".button.file input").setInputFiles({
      name: "inspect.zolean", mimeType: "application/octet-stream", buffer: Buffer.from(example("zolean").bytes),
    });
    await desk.getByText(/Local file/).waitFor();
    await desk.getByLabel("Jump to field").selectOption("72");
    await button(desk, "Wire / Agent").click();
    await desk.getByText("72–119").waitFor();
    await button(desk, "Use").click();
    await desk.getByText(/Save private sealer input/).waitFor();
    await names.getByText(/registration status/).click();
    await button(names, "Check batch").click();
    await names.getByText("Registered or updated").waitFor();
    await button(names, "Verify / Math").click();
    await names.locator(".byte-cell").first().click();
    await names.getByText(/session retired/).waitFor();
    assert.ok(await names.locator(".byte-cell").first().isDisabled());
    await button(names, "New example session").click();
    await names.getByText("Local checks pass").waitFor();
    const inspect = names.getByRole("combobox", { name: "Inspect", exact: true });
    await inspect.selectOption("claim");
    await names.getByLabel("Jump to field").selectOption("56");
    await names.getByRole("button", { name: /^Flip byte 56 / }).click();
    await names.getByText(/claim nullifier mismatch/).waitFor();
    await inspect.selectOption("toprf");
    await names.getByLabel("Jump to field").selectOption(String(16 + 7 * 2048));
    await button(names, "Flip bit 1").click();
    await names.getByText(/infinity-norm bound exceeded/).waitFor();
    await fit();
    await keys.getByText("Inspect an anonymous guardian request").click();
    await keys.locator("textarea").fill(hex(example("pqtr16").bytes));
    await button(keys, "Read statement").click();
    await button(keys, "Verify / Math").click();
    await keys.getByText(/Current input/).waitFor();
    await button(keys, "Drop lane word").click();
    await keys.getByText(/width != 15/).waitFor();
    await fit();
    assert.deepEqual(errors, []);
    await page.close();
  }
});
