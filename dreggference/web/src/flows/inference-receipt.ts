// Public totals in docs/notes/compute-log.md, "Full purchase" (final-full.log).
// The cold-exit, resident, replay and unfunded tab runs are separate records.
export const publishedInference = {
  kind: "DreggFi/Bonsai2B/Full/v1",
  receipts: 96,
  decryptions: 96,
  keyBytes: 118784,
  queryBytes: 2171424,
  replyBytes: 4146432,
  voucherBytes: 1296,
  replyCount: 12,
  acknowledged: 4,
  workerTick: 4,
  proofBytes: 266138,
  packageBytes: 270697,
  worker: 8,
  buyer: 132,
};

const packed = (count: number) => Math.ceil((count * 58) / 8);
const keyBytes = packed(2048 * 8); // Everyday80, one shared R1 key switch upload.

// BonsaiConfig::bonsai_2b, BonsaiLayerWeights and the DPW client counters.
// GDN fuses Q, K, V and gate, each with 16 heads of width 128. Every fourth layer uses GQA with a
// gated query (2 × 8 heads), two key and two value heads of width 256.
export function projectionPlan() {
  const plan: { name: string; queryBytes: number; replyBytes: number }[] = [];
  let queryBytes = 0,
    replyBytes = 0;
  for (let layer = 0; layer < 24; ++layer) {
    function matrix(parts: string[], inputs: number, outputs: number) {
      const name = parts.map((part) => `blk.${layer}.${part}.weight`).join("+");
      // Query envelope, inline QAUTH, packed query header and residues.
      queryBytes += 32 + 291 + 24 + packed(inputs);
      // PackedStreamResponse only. The surrounding signatures are counted separately on the wire.
      replyBytes += 8 + packed(outputs) + 32;
      plan.push({ name, queryBytes, replyBytes });
    }
    const gqa = layer % 4 === 3;
    if (gqa) matrix(["attn_q", "attn_k", "attn_v"], 2048, (16 + 2 + 2) * 256);
    else matrix(["attn_qkv", "attn_gate"], 2048, 4 * 16 * 128);
    matrix([gqa ? "attn_output" : "ssm_out"], 2048, 2048);
    matrix(["ffn_gate", "ffn_up"], 2048, 2 * 6144);
    matrix(["ffn_down"], 6144, 2048);
  }
  return plan;
}

function requireCheck(ok: boolean, reason: string): asserts ok {
  if (!ok) throw new Error(reason);
}

export function checkInferenceReport(value: unknown) {
  const r = value as typeof publishedInference;
  requireCheck(
    !!r &&
      r.kind === publishedInference.kind &&
      Object.keys(r).length === Object.keys(publishedInference).length &&
      Object.keys(publishedInference).every((k) => {
        const v = r[k as keyof typeof r];
        return (
          Object.hasOwn(r, k) && (k === "kind" || (typeof v === "number" && Number.isSafeInteger(v) && v >= 0))
        );
      }),
    "Use an aggregate JSON report from the full Bonsai run.",
  );
  const plan = projectionPlan();
  const last = plan.at(-1)!;
  requireCheck(
    r.receipts === plan.length && r.decryptions === r.receipts,
    "The full job needs 96 checked receipts and 96 decryptions.",
  );
  requireCheck(
    r.queryBytes === last.queryBytes && r.replyBytes === last.replyBytes && r.keyBytes === keyBytes,
    "The payload sizes disagree with the 96 Bonsai matrices and one shared key.",
  );
  const ticks = r.receipts / 24;
  requireCheck(
    r.workerTick === ticks && r.acknowledged === ticks,
    "The full run needs one saved and acknowledged voucher per 24 answers.",
  );
  requireCheck(
    r.replyCount === 3 * ticks && r.voucherBytes === 108 * r.replyCount,
    "Each voucher took three sends, with one reply byte per send.",
  );
  requireCheck(
    r.worker === ticks * 2 && r.buyer === 130 + (10 - r.worker),
    "Four vouchers earn 8 units. Retries earn zero. The buyer keeps 132.",
  );
  // cold.rs writes 26 statement words, two digests, count, tier and
  // three length-prefixed fields (slab and two discovery envelopes).
  const overhead = 26 * 8 + 64 + 2 + 1 + 3 * 4 + 2 * 2136;
  requireCheck(
    r.proofBytes > 44 + (2 + 26 * 10) && r.proofBytes <= 655360 && r.packageBytes === r.proofBytes + overhead,
    "The claim needs an Everyday80 proof plus 4,559 bytes of framing and delivery data.",
  );
  return { ticks, overhead, payload: r.keyBytes + r.queryBytes + r.replyBytes };
}

export function mountInferenceReceipt(root: HTMLElement): void {
  root.innerHTML = `<h3>Bonsai receipt accounting</h3>
    <p>The model dimensions determine the payload for 96 matrices. The worker acknowledged 4 vouchers across 12 sends.</p>
    <button type="button" data-record>Check recorded totals</button>
    <button type="button" data-retry>Count retries as payments</button>
    <button type="button" data-import>Open a summary</button>
    <input type="file" hidden accept=".json,application/json">
    <p aria-live="polite" data-result></p>
    <details><summary>Inspect the calculation</summary>
      <p>Each of 24 layers has four matrices. The browser packs each input and output into 58 bits, adds the request headers and response roots, and counts the shared key once. The claim adds two encrypted delivery messages and its public fields.</p>
      <code></code>
      <a download="bonsai-full-summary.json">Download recorded totals ↓</a>
      <a href="https://github.com/emberian/dregg-winter-workshop/blob/main/docs/notes/fi-inference-evidence.md" target="_blank" rel="noopener">Make a summary from a local run ↗</a>
    </details>
    <small>Open only the exported JSON summary. Files stay in your browser. The check covers sizes and accounting. It cannot authenticate the log, verify signatures or prove the inference or payment.</small>`;
  const input = root.querySelector("input")!;
  const result = root.querySelector<HTMLElement>("[data-result]")!;
  const info = root.querySelector("code")!;
  root.querySelector("a")!.href =
    "data:application/json;charset=utf-8," + encodeURIComponent(JSON.stringify(publishedInference, null, 2));
  const fmt = (n: number) => n.toLocaleString("en-US");
  let revision = 0;
  function show(value: unknown, source: string) {
    ++revision;
    info.textContent = "";
    try {
      const { ticks, overhead, payload } = checkInferenceReport(value);
      const r = value as typeof publishedInference;
      result.textContent = `${source} · Totals match. ${fmt(payload)} payload bytes and ${ticks} vouchers. The worker earns ${r.worker} units and the buyer keeps ${r.buyer}.`;
      info.textContent = `Key + queries + answers = ${fmt(r.keyBytes)} + ${fmt(r.queryBytes)} + ${fmt(r.replyBytes)} B. Claim = ${fmt(r.proofBytes)} + ${fmt(overhead)} = ${fmt(r.packageBytes)} B.`;
    } catch (error) {
      result.textContent = `${source} · Rejected. ${error instanceof Error ? error.message : "Invalid report."}`;
    }
  }
  root.querySelector<HTMLButtonElement>("[data-record]")!.onclick = () =>
    show(publishedInference, "Recorded run");
  root.querySelector<HTMLButtonElement>("[data-retry]")!.onclick = () =>
    show({ ...publishedInference, worker: 24, buyer: 116 }, "12 × 2 units");
  root.querySelector<HTMLButtonElement>("[data-import]")!.onclick = () => input.click();
  input.onchange = async () => {
    const file = input.files?.[0];
    if (!file) return;
    input.value = "";
    const current = ++revision;
    let value: unknown;
    try {
      if (file.size <= 2048) value = JSON.parse(await file.text());
    } catch {
      /* Never echo raw file contents or parser errors. */
    }
    if (current === revision) show(value, "Local summary");
  };
  show(publishedInference, "Recorded run");
  const panel = document.createElement("section");
  root.append(panel);
  mountLocalClaim(panel);
  const quotes = document.createElement("section");
  root.append(quotes);
  mountMarketQuotes(quotes);
}

function claimWorker(packed?: Record<string, string>) {
  if (!packed) return new Worker(new URL("./local-claim.worker.ts", import.meta.url), { type: "module" });
  const code = packed["local-claim.worker.js"];
  if (!code || !packed["dregg_explorer.wasm"]) throw Error();
  const bytes = Uint8Array.from(atob(code), c => c.charCodeAt(0));
  const url = URL.createObjectURL(new Blob([bytes], { type: "text/javascript" }));
  try {
    return new Worker(url);
  } finally {
    URL.revokeObjectURL(url);
  }
}

function mountLocalClaim(panel: HTMLElement) {
  panel.innerHTML = `<h3>Verify a local Pool5 claim</h3>
    <p>Choose a market-node claim.bin or timeout-claim.bin. Choose two together to compare channel nullifiers. Files stay in this browser.</p>
    <button type="button" data-open>Open claims</button>
    <input type="file" multiple hidden accept=".bin">
    <button type="button" data-clear hidden>Clear</button>
    <p aria-live="polite" data-proof></p>
    <details hidden><summary>Inspect verified claims</summary><code></code></details>
    <small>Checks the D12 Everyday80 proof and encrypted delivery binding. This cannot establish the model result, amounts, current slot or ledger acceptance.</small>`;
  const input = panel.querySelector("input")!;
  const status = panel.querySelector<HTMLElement>("[data-proof]")!;
  const details = panel.querySelector("details")!;
  const info = panel.querySelector("code")!;
  const clear = panel.querySelector<HTMLButtonElement>("[data-clear]")!;
  let worker: Worker | undefined;
  let idle: number | undefined;
  let busy = false;
  function stop() {
    window.clearTimeout(idle);
    worker?.terminate();
    worker = undefined;
    busy = false;
  }
  function finish(text: string) {
    busy = false;
    window.clearTimeout(idle);
    if (worker) idle = window.setTimeout(stop, 60_000);
    status.textContent = text;
    info.textContent = "";
    details.hidden = true;
    clear.hidden = !text;
  }
  clear.onclick = () => { stop(); finish(""); };
  panel.querySelector<HTMLButtonElement>("[data-open]")!.onclick = () => input.click();
  input.onchange = () => {
    const files = Array.from(input.files ?? []);
    input.value = "";
    if (!files.length) return;
    if (busy) stop();
    if (files.length > 2 || files.some(f => f.size < 279 || f.size > 655360 + 4559)) {
      finish("Choose one or two binary workshop claims within the D12 size limit.");
      return;
    }
    finish("Checking the proof and delivery messages…");
    window.clearTimeout(idle);
    busy = true;
    const failed = () => {
      stop();
      finish("Verifier unavailable. No claim was verified.");
    };
    try {
      const packed = worker ? undefined : window.DREGG_FILES;
      const active = worker ?? claimWorker(packed);
      worker = active;

      active.onerror = () => { if (worker === active) failed(); };
      active.onmessage = ({ data }) => {
        if (worker !== active) return;
        if (data.progress) {
          status.textContent = data.progress;
          return;
        }
        if (data.unavailable) stop();
        if (data.error) return finish(data.error);
        const claims: { kind: string; channel: string; statement: string }[] = data.claims;
        finish([claims.length === 1 ? "Proof verified." : "Both proofs verified.", ...claims.map(c => c.kind + "."), data.comparison].join(" ").trim());
        info.textContent = claims.map(c =>
          [c.kind, "Channel nullifier", c.channel, "Statement root", c.statement].join("\n")).join("\n\n");
        details.hidden = false;
      };
      active.postMessage({ files, wasm: packed?.["dregg_explorer.wasm"] });
    } catch {
      failed();
    }
  };
}

function mountMarketQuotes(panel: HTMLElement) {
  panel.innerHTML = `<h3>Compare signed operator quotes</h3>
    <p>Open the .bids file from market-node quotes. To confirm the file came from your buyer, get its SHA-256 pin separately from the buyer’s terminal.</p>
    <label>Buyer SHA-256 pin (optional)
      <input data-quote-pin type="text" placeholder="64 hex digits" autocomplete="off" spellcheck="false" autocapitalize="off">
    </label>
    <button type="button" data-quote-open>Open quotes</button>
    <input data-quote-file type="file" hidden accept=".bids">
    <button type="button" data-quote-clear hidden>Clear quotes</button>
    <p role="status" data-quote-status></p>
    <code hidden data-quote-digest></code>
    <pre hidden data-quote-output style="white-space:pre-wrap;overflow-wrap:anywhere"></pre>
    <small>Files stay in this browser. Signatures cover the recorded offers. No operator is contacted, capacity reserved or payment made.</small>`;
  const pin = panel.querySelector<HTMLInputElement>("[data-quote-pin]")!;
  const input = panel.querySelector<HTMLInputElement>("[data-quote-file]")!;
  const clear = panel.querySelector<HTMLButtonElement>("[data-quote-clear]")!;
  const status = panel.querySelector<HTMLElement>("[data-quote-status]")!;
  const digest = panel.querySelector<HTMLElement>("[data-quote-digest]")!;
  const output = panel.querySelector<HTMLElement>("[data-quote-output]")!;
  let worker: Worker | undefined;
  let idle: number | undefined;
  function stop() {
    window.clearTimeout(idle);
    worker?.terminate();
    worker = undefined;
  }
  function reset() {
    stop();
    status.textContent = digest.textContent = output.textContent = "";
    digest.hidden = output.hidden = true;
    clear.hidden = !pin.value;
  }
  pin.oninput = reset;
  clear.onclick = () => { pin.value = ""; reset(); };
  panel.querySelector<HTMLButtonElement>("[data-quote-open]")!.onclick = () => input.click();
  input.onchange = () => {
    const files = Array.from(input.files ?? []);
    input.value = "";
    // Only retain a worker after it has completed a successful check. Stop
    // in-flight jobs on replacement so a late result cannot take its place.
    if (output.hidden) stop();
    window.clearTimeout(idle);
    digest.textContent = output.textContent = "";
    digest.hidden = output.hidden = true;
    clear.hidden = false;
    const expected = pin.value.trim().toLowerCase();
    const reject = (message: string) => { stop(); status.textContent = message; };
    const file = files[0];
    if (files.length !== 1 || !file || !/\.bids$/i.test(file.name) || !file.size || file.size > 1_100_000)
      return reject("Rejected. Choose one .bids file up to 1.1 MB.");
    if (expected && !/^[0-9a-f]{64}$/.test(expected))
      return reject("Rejected. The buyer pin must contain 64 hexadecimal digits.");
    status.textContent = "Checking signed quotes…";
    const failed = () => reject("Verifier unavailable. No quotes were verified.");
    try {
      const packed = worker ? undefined : window.DREGG_FILES;
      const active = worker ?? claimWorker(packed);
      worker = active;
      active.onerror = () => { if (worker === active) failed(); };
      active.onmessage = ({ data }) => {
        if (worker !== active) return;
        if (data.error) return reject(data.error);
        status.textContent = expected
          ? "Signatures verified. Buyer pin matched."
          : "Signatures verified. Origin unconfirmed. The file supplied the operator keys.";
        digest.textContent = "SHA-256 " + data.digest;
        output.textContent = data.text;
        digest.hidden = output.hidden = false;
        idle = window.setTimeout(stop, 60_000);
      };
      active.postMessage({ quotes: file, pin: expected, wasm: packed?.["dregg_explorer.wasm"] });
    } catch {
      failed();
    }
  };
}
