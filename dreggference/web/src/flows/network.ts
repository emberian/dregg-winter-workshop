import { ApiError, DreggFiApi, type JsonObject } from "../api";
import { describe, modelStatus } from "../payword";

type Reading = {
  label: string;
  detail: string;
  tone?: "ok" | "warn";
  expires?: number;
};

function target(): string | undefined {
  if ("DREGG_FILES" in window) return; // Packed copies may themselves be served over HTTPS.
  if (location.protocol === "https:") return location.origin;
  if (location.protocol === "http:" && ["localhost", "127.0.0.1", "[::1]"].includes(location.hostname))
    return "http://127.0.0.1:47920";
}

function clock(ms: number) {
  return new Date(ms).toISOString().slice(11, 19) + " UTC";
}

function unavailable(error: unknown): Reading {
  const code = error instanceof ApiError && error.status;
  return {
    label: "Unavailable",
    detail: code
      ? `No usable response (HTTP ${code}). Try again shortly.`
      : "Check your connection and retry.",
    tone: "warn",
  };
}

function count(value: unknown) {
  if (typeof value === "number" && Number.isSafeInteger(value) && value >= 0) return String(value);
  if (typeof value === "string" && /^(0|[1-9]\d{0,19})$/.test(value) && BigInt(value) < 2n ** 64n)
    return value;
}

function relayReading(report: JsonObject): Reading {
  if (report.network !== "solana-devnet")
    return { label: "Unconfirmed", detail: "Expected a Solana Devnet response.", tone: "warn" };
  const slot = count(report.current_slot);
  if (!slot || report.slot_error != null)
    return {
      label: "Slot unavailable",
      detail: "The relay answered. Retry to check its chain connection.",
      tone: "warn",
    };
  const leaves = count(report.leaf_count);
  const tip = count(report.spine_tip_height);
  return {
    label: "Responded",
    detail: [`Slot ${slot}`, leaves && `${leaves} pool leaves`, tip && `Spine height ${tip}`]
      .filter(Boolean)
      .join(" · "),
    tone: "ok",
    expires: Date.now() + 60_000,
  };
}

// Validate once on receipt. A future-dated report must never become valid by waiting.
function inferenceReadings(report: JsonObject): [Reading, Reading] {
  const now = Math.floor(Date.now() / 1000);
  const model = modelStatus(report, now);
  const [phase, ticks] = describe(report, now);
  function dated(stamp: unknown, reading: Reading, fallback: string): Reading {
    if (typeof stamp !== "number" || !Number.isSafeInteger(stamp) || stamp > now || stamp <= 0)
      return { label: "Unavailable", detail: fallback, tone: "warn" };
    if (stamp < now - 60) return stale;
    return { ...reading, detail: reading.detail + " · " + clock(stamp * 1000), expires: (stamp + 61) * 1000 };
  }
  return [
    dated(
      report.checked_unix_s,
      {
        label: model,
        detail:
          model === "File matched" ? "Gateway reported the expected SHA-256" : "No matching file reported",
        tone: model === "File matched" ? "ok" : "warn",
      },
      "No current model check from the gateway.",
    ),
    dated(
      report.updated_unix_s,
      {
        label: phase,
        detail: ticks,
        tone: phase === "Ready" ? "ok" : "warn",
      },
      "No current client report. The client may keep its activity private.",
    ),
  ];
}

const stale: Reading = {
  label: "Stale",
  detail: "Over a minute old. Check again for an update.",
  tone: "warn",
};

export function mountNetwork(root: HTMLElement): void {
  const base = target();
  root.classList.add("network-work");
  root.innerHTML = `
    <div class="intro"><div class="label">Read only · Devnet</div>
      <h1>Network check</h1>
      <p>Check the relay and the inference service with two public requests. No wallet or payment required.</p>
    </div>
    <section aria-label="Service reports">
      <div class="record network-target">
        <div><div class="label">Service address</div><strong></strong><p role="status"></p></div>
        <button type="button">Check services</button>
      </div>
      <dl aria-live="polite">${[
        ["Solana Devnet relay", "/v1/status"],
        ["Bonsai 2B model file", "/v1/inference/status"],
        ["Inference client", "/v1/inference/status"],
      ]
        .map(
          ([name, path]) => `<div><dt>${name}<code>GET ${path}</code></dt>
        <dd><b>Not checked</b><p></p></dd></div>`,
        )
        .join("")}
      </dl>
    </section>
    <div class="network-notes">
      <div><h2>How to read this</h2>
        <p>A file match only checks the model on disk. A client report describes one session. Neither guarantees a worker can take your request.</p>
        <a href="#buy">Check the live Bonsai offer →</a>
      </div>
      <div><h2>Looking for payment evidence?</h2>
        <p>Service reports cannot establish who got paid. Inspect the saved vouchers and receipts from a recorded run.</p>
        <a href="#inference/full">Review a recorded purchase →</a>
      </div>
    </div>`;
  const button = root.querySelector("button")!;
  const message = root.querySelector<HTMLElement>('[role="status"]')!;
  const rows = root.querySelectorAll("dd");
  root.querySelector("strong")!.textContent = base ?? "Live checks disabled";
  if (!base) {
    button.remove();
    message.textContent = "Recorded runs are available here.";
    const link = document.createElement("a");
    link.href = "https://fi-demo.dregg.pro/#network";
    link.textContent = "Open hosted workbench ↗";
    link.target = "_blank";
    link.rel = "noopener noreferrer";
    message.parentElement!.after(link);
    return;
  }
  message.textContent = "No requests yet. Updates only when you check.";
  const timers = new Set<number>();
  function show(index: number, reading: Reading) {
    const row = rows[index]!;
    row.dataset.tone = reading.tone ?? "idle";
    row.querySelector("b")!.textContent = reading.label;
    row.querySelector("p")!.textContent = reading.detail;
    if (reading.expires)
      timers.add(window.setTimeout(() => show(index, stale), Math.max(0, reading.expires - Date.now())));
  }
  button.onclick = async () => {
    button.disabled = true;
    button.textContent = "Checking…";
    message.textContent = "Waiting for reports…";
    timers.forEach((id) => window.clearTimeout(id));
    timers.clear();
    rows.forEach((_, i) => show(i, { label: "Checking…", detail: "" }));
    const api = new DreggFiApi(base);
    await Promise.all([
      api.request("/v1/status", { timeoutMs: 5000 }).then(
        (data) => show(0, relayReading(data)),
        (error) => show(0, unavailable(error)),
      ),
      api.inferenceStatus().then(
        (data) => inferenceReadings(data).forEach((reading, i) => show(i + 1, reading)),
        (error) => {
          show(1, unavailable(error));
          show(2, unavailable(error));
        },
      ),
    ]);
    const now = Date.now();
    message.textContent = "Checked " + new Date(now).toISOString().slice(0, 10) + " · " + clock(now);
    button.textContent = "Check again";
    button.disabled = false;
  };
}
