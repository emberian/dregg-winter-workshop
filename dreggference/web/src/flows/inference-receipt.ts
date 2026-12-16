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
  root.innerHTML = `<h3>Check the full run’s numbers</h3>
    <p>Do the encrypted messages fit all 96 matrices? Compare the recorded sizes with the model’s dimensions and check how 12 sends became four payments.</p>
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
}
