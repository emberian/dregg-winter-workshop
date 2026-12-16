import { DreggFiApi, type JsonObject } from "./api";
import pins from "./flows/service-pins.json";
import type { EthPins } from "./buyer/eth-pins";

export const serviceSite = "https://fi-demo.dregg.pro";
export const tokenPrice = Number(pins.unit_price) * pins.ticks_per_token;
export const leaseTokens = pins.max_ticks / pins.ticks_per_token;
// The native buyer keeps the model state across sequential leases.
export const orderLimit = 64;
const pendingMs = 15_000;
const ttl = 60_000;

export type ServicePins = typeof pins | EthPins;
export function offerPath(service: ServicePins) {
  return "chain_id" in service ? "/v1/eth/inference/offer" : "/v1/inference/offer";
}

type ReadyOffer = ServicePins & {
  available: true;
  status: "ready";
  observed_unix_s: number;
  checked_unix_s: number;
};

export type WorkerReport = {
  state: "ready" | "busy" | "settlement_pending" | "sponsor_waiting" | "offline" |
    "unavailable" | "stale" | "mismatch" | "checking" | "reference";
  title: string;
  detail: string;
  observed?: number;
  expires?: number;
  offer?: ReadyOffer;
};

const stale: WorkerReport = {
  state: "stale", title: "Stale worker report",
  detail: "The last worker check expired or its clock differs from this device.",
};
const unavailable: WorkerReport = {
  state: "unavailable", title: "Status unavailable",
  detail: "The gateway did not return a usable worker status.",
};
const checking: WorkerReport = {
  state: "checking", title: "Checking worker", detail: "Checking availability and service terms…",
};
const pending = {
  busy: ["Worker busy", "The worker is serving another order."],
  settlement_pending: ["Settling previous order", "New orders reopen after the previous payment settles and sponsor capacity is confirmed."],
  sponsor_waiting: ["Waiting for sponsor", "The worker is waiting for the fee sponsor to confirm capacity."],
  offline: ["Worker offline", "The service reports that the worker is offline."],
} as const;

function fresh(stamp: unknown, now: number): stamp is number {
  return typeof stamp === "number" && Number.isSafeInteger(stamp) &&
    stamp > 0 && stamp * 1000 <= now && now < stamp * 1000 + ttl;
}

// A negative report conveys public availability only. It never describes
// someone's order, the number of tokens left or an estimated wait time.
export function report(data: JsonObject, service: ServicePins = pins): WorkerReport {
  const now = Date.now();
  const { status, available, observed_unix_s: observed, checked_unix_s: checked } = data;
  if (data.version !== service.version || typeof status !== "string") return unavailable;
  if (!fresh(observed, now)) return stale;
  if (available === false && Object.hasOwn(pending, status)) {
    const state = status as keyof typeof pending;
    const [title, detail] = pending[state];
    return { state, title, observed: observed * 1000, expires: observed * 1000 + ttl,
      detail: "chain_id" in service && state === "settlement_pending"
        ? "New orders reopen after the previous Ethereum payment settles." : detail };
  }
  if (available !== true || status !== "ready") return unavailable;
  if (!fresh(checked, now) || checked > observed) return stale;
  if (Object.entries(service).some(([name, value]) => data[name] !== value))
    return { state: "mismatch", title: "Offer mismatch",
      detail: "The worker, model, network or terms differ from the installed buyer. Funding is disabled." };
  // Only release pins and checked timestamps may enter the downloaded file.
  return {
    state: "ready", title: "Worker available", detail: "The buyer confirms availability again before funding.",
    observed: observed * 1000, expires: checked * 1000 + ttl,
    offer: { ...service, available: true, status: "ready", observed_unix_s: observed, checked_unix_s: checked },
  };
}

export function offerCurrent(offer: ReadyOffer) {
  const now = Date.now();
  return fresh(offer.observed_unix_s, now) && fresh(offer.checked_unix_s, now);
}

export function watchWorker(
  api: DreggFiApi,
  root: HTMLElement,
  render: (value: WorkerReport) => void,
  button?: HTMLButtonElement,
  service: ServicePins = pins,
) {
  let disposed = false;
  let inFlight = false;
  let timer: number | undefined;
  let next = 0;
  const active = () => !disposed && root.isConnected && !root.closest("[hidden]") && !document.hidden;

  async function refresh() {
    if (disposed || inFlight) return;
    window.clearTimeout(timer);
    inFlight = true;
    if (button) button.disabled = true;
    render(checking);
    let result: WorkerReport;
    try {
      result = report(await api.request(offerPath(service), { timeoutMs: 6000 }), service);
    } catch {
      result = unavailable;
    }
    inFlight = false;
    if (disposed) return;
    if (button) button.disabled = false;
    render(result);
    // A stalled tab must not keep authorizing copies against an expired
    // offer. Retry negative reports promptly, keeping the user's settings.
    const now = Date.now();
    next = result.offer ? result.expires! : Math.min(result.expires ?? Infinity, now + pendingMs);
    timer = window.setTimeout(resume, Math.max(0, next - now));
  }
  function resume() {
    if (active() && Date.now() >= next) void refresh();
  }
  function dispose() {
    disposed = true;
    window.clearTimeout(timer);
    document.removeEventListener("visibilitychange", resume);
    if (button) button.onclick = null;
  }
  if (button) button.onclick = () => void refresh();
  document.addEventListener("visibilitychange", resume);
  resume();
  return { refresh, resume, dispose };
}
