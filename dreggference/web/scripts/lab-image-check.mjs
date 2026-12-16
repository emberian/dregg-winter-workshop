// Exercise the real lab in a browser. Use a disposable loopback instance of
// protocol_lab_serve. This test registers a synthetic global handle and a scoped name.
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { readFile } from "node:fs/promises";
import { createServer } from "vite";
const { chromium } = createRequire(import.meta.url)("playwright");

const api = new URL(process.argv[2] ?? "http://127.0.0.1:47921");
assert.equal(api.hostname, "127.0.0.1", "Use a disposable loopback lab.");
const server = await createServer({ server: { host: "127.0.0.1", port: 0, strictPort: false, hmr: false } });
const browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
try {
  await server.listen();
  const url = new URL(server.resolvedUrls.local[0]);
  url.searchParams.set("api", api.origin);
  url.hash = "lab/roles/tab";
  const page = await browser.newPage();
  page.setDefaultTimeout(8000);
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  await page.route("**/*", route => {
    const target = new URL(route.request().url());
    return target.origin === url.origin || target.origin === api.origin && target.pathname.startsWith("/v1/lab/")
      ? route.continue() : route.abort();
  });
  await page.goto(url.href);
  const panel = page.locator("#lab-view .lab-tool");
  const navigate = async label => {
    await page.locator("#lab-view").getByRole("link", { name: label, exact: true }).click();
    await page.locator("#lab-view a[aria-current=page]").filter({hasText:label}).waitFor();
  };
  const run = async (button, kind) => {
    const trigger = panel.getByRole("button", {name:button, exact:true});
    await trigger.click();
    await trigger.and(page.locator(":enabled")).waitFor({ timeout: 120_000 });
    await panel.locator(".lab-objects").first().waitFor({ timeout: 5000 });
    const result = await page.evaluate(async () => {
      const { objects, reachable, encodeObjects, readObjects } = await import("/src/image.ts");
      const root = [...objects.values()].at(-1);
      const graph = reachable(root.id);
      const dump = encodeObjects(graph);
      const copies = readObjects(dump);
      const controls = [];
      for (const item of graph) {
        if (item.layout && item.layout().at(-1).end !== item.bytes.length) throw Error("Layout missed part of " + item.kind);
        if (item.actions && item.bytes) {
          const outcomes = await Promise.all(item.actions.map(async action => (await action.run()).fields.matches));
          // Change one covered public value in an isolated copy. The browser
          // must reject it without changing the source graph.
          const copy = item.bytes.slice();
          const offset = item.kind === "SignedStreamReceipt" ? 160 : copy.length - 1;
          copy[offset] ^= 1;
          const { checkProjection, checkGap, checkCiphertext, checkAction, checkPayWord } = await import("/src/lab-checks.ts");
          const kind = k => graph.find(o => o.kind === k).bytes;
          const changed = {
            SignedStreamReceipt: () => checkProjection(copy, item.fields.query_root_hex),
            GapNonExistenceProof: () => checkGap(item.fields, copy),
            CuckooBleCiphertext: () => checkCiphertext(kind("OnChainBleAnchor"), kind("DaEscrowReceipt"), copy),
            ZeroRevealStatement: () => checkAction(copy, item.fields),
            ClaimPqTabTicks: () => checkPayWord(item.fields, copy),
          }[item.kind]();
          outcomes.push(changed.matches);
          controls.push(outcomes);
        }
      }
      if (root.kind === "DiscoveryRound") {
        const quote = await root.actions[0].run();
        if (quote.fields.covering !== 2 || quote.fields.lowest !== 4) throw Error("A partial worker was counted in full-layer prices.");
      }
      if (root.kind === "KeeperStep") {
        const budget = await root.actions[0].run();
        const amount = budget.fields.spendable;
        if (!Number.isSafeInteger(amount) || amount < 0) throw Error("Invalid agent treasury calculation.");
      }
      return {
        kind: root.kind,
        registration: graph.some(o => o.kind === "Registration" && root.refs.registration === o.id),
        lengths: Object.fromEntries(graph.filter(o => o.bytes).map(o => [o.kind, o.bytes.length])),
        archived: copies.length === graph.length && copies.every(c => c.state === "archived" && !c.actions),
        private: /scope_secret_hex|decrypted_message|recovered_k_note_hex|meet at the lighthouse/.test(dump),
        controls,
      };
    });
    assert.equal(result.kind, kind);
    assert.ok(result.archived && !result.private);
    for (const control of result.controls) assert.deepEqual(control, [true, false]);
    console.log(kind, result.lengths, result.controls.length, "local comparisons");
    return result;
  };
  const tab = await run("Run trace", "PayWordSettlement");
  assert.equal(tab.lengths.ClaimPqTabTicks, 37);
  await navigate("Encrypted projection");
  assert.equal((await run("Run trace", "EncryptedProjection")).controls.length, 2);
  await navigate("Operator selection");
  assert.equal((await run("Run trace", "DiscoveryRound")).lengths.Signature, 2420);
  await navigate("Authmesh & EpochPIR");
  await panel.locator("select").selectOption("global_handle");
  await panel.getByLabel(/^Name/).fill("lab-" + crypto.randomUUID().slice(0, 8));
  const missing = await run("Run EpochPIR query", "EpochPirLookup");
  assert.equal(missing.lengths.GapNonExistenceProof, 400);
  assert.equal(missing.controls.length, 1);
  const registered = await run("Register", "Registration");
  assert.ok(registered.lengths.MicroVoleithProof > 0);
  assert.equal(registered.lengths.ZeroRevealStatement, 264);
  const lookup = await run("Run EpochPIR query", "EpochPirLookup");
  assert.equal(lookup.lengths.MerklePath, 400);
  assert.equal(lookup.registration, true);
  const syntheticSecret = "ab".repeat(32);
  await panel.locator("select").selectOption("scoped_secret");
  await panel.getByLabel("Scope secret").fill(syntheticSecret);
  await run("Register", "Registration");
  assert.ok(!(await panel.locator(".lab-result").first().textContent()).includes(syntheticSecret));
  const secretPublished = await page.evaluate(async secret => {
    const { objects, encodeObjects } = await import("/src/image.ts");
    return encodeObjects([...objects.values()]).includes(secret);
  }, syntheticSecret);
  assert.equal(secretPublished, false);
  await navigate("Cuckoo encryption");
  await panel.getByLabel(/Try Bob/).check();
  const ble = await run("Run DRGBLE1 round", "CuckooBleRound");
  assert.ok(ble.lengths.DaEscrowReceipt > 0 && ble.controls.length === 1);
  assert.doesNotMatch(await panel.locator(".lab-result").textContent(), /meet at the lighthouse/);
  await navigate("Lair");
  assert.equal((await run("Write prefix", "LairStep")).lengths.Digest50, 50);
  await navigate("Operatorless agent");
  await run("Post mail", "KeeperStep");
  const keeper = await run("Seal inbox and reveal beacon", "KeeperStep");
  assert.equal(keeper.lengths.WorkerStreamReceiptBody, 289);
  assert.equal(keeper.lengths.Signature, 2420);
  await navigate("Reflective kernel");
  await panel.locator("select").first().selectOption("farkas_lia");
  await page.route("**/v1/lab/zolean/prove", route => route.fulfill({
    headers: { "Access-Control-Allow-Origin": "*" },
    json: { accepted: true, proof_bytes: 1234, tactic: "farkas_lia" },
  }), { times: 1 });
  const old = await run("Prove & verify", "SemVmRun");
  assert.equal(old.lengths.SemVmZkProof, undefined);
  await panel.getByText(/size only/).waitFor();
  const kernel = await run("Prove & verify", "SemVmRun");
  assert.ok(kernel.lengths.SemVmZkProof > 0);
  const drawer = panel.locator(".lab-drawer");
  await drawer.locator("summary").click();
  await drawer.locator("pre").waitFor();
  assert.equal(Buffer.from(JSON.parse(await drawer.locator("pre").textContent()).proof_b64, "base64").length, kernel.lengths.SemVmZkProof);
  await drawer.locator("summary").click();
  await panel.locator("select").nth(1).selectOption("sat");
  assert.equal((await run("Prove & verify", "SemVmRun")).lengths.SemVmZkProof, undefined);
  await panel.locator("select").first().selectOption("swar_custom_inductive");
  const cert = await run("Prove & verify", "SemVmRun");
  assert.ok(cert.lengths.ZoleanCert > cert.lengths.SemVmZkProof);
  await panel.locator(".lab-objects button").filter({hasText: "Certificate"}).click();
  await page.waitForURL(/#image\//);

  await page.goto(url.origin + "/?api=" + api.origin + "#lab/prover");
  await page.locator("#prover-bench-workload").selectOption("poi-2");
  await page.locator("#prover-bench-reps").fill("1");
  if (await page.locator("#prover-bench-threads").isEnabled()) await page.locator("#prover-bench-threads").fill("2");
  assert.ok((await run("Run benchmark", "ProverBenchmark")).lengths.ProverSample > 0);
  const report = JSON.parse(await page.locator("#prover-bench-json").textContent());
  const sizes = await page.evaluate(async () => {
    const { objects, reachable } = await import("/src/image.ts");
    const graph = reachable([...objects.keys()].at(-1));
    return graph.filter(o => o.kind === "ProverSample").map(o => o.bytes.length);
  });
  const [download] = await Promise.all([
    page.waitForEvent("download"),
    panel.getByRole("button", {name:"Download object JSON"}).click(),
  ]);
  const file = JSON.parse(await readFile(await download.path(), "utf8"));
  assert.equal(file.format, "dregg.image/1");
  const storedSizes = file.objects.filter(o => o.kind === "ProverSample").map(o => Buffer.from(o.bytes.base64, "base64").length);
  assert.deepEqual(storedSizes, sizes);
  assert.equal(sizes.length, report.runs.length * 2);
  report.runs.forEach((mode, i) => assert.equal(mode.proofBytes, sizes[2*i] + sizes[2*i+1]));
  assert.deepEqual(errors, []);
} finally {
  await browser.close();
  await server.close();
}
