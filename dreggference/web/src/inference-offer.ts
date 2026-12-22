import { DreggFiApi, type JsonObject } from "./api";
import pins from "./flows/service-pins.json";
import type { EthPins } from "./buyer/eth-pins";
import { bytesToHex } from "./encoding";
import { poolId } from "./buyer/funding-chain";
import { verifyOffer, type VerifiedOffer } from "./buyer/registry-offer";

export const serviceSite = "https://fi-demo.dregg.pro";
export const tokenPrice = Number(pins.unit_price) * pins.ticks_per_token;
export const leaseTokens = pins.max_ticks / pins.ticks_per_token;
// The native buyer keeps the model state across sequential leases.
export const orderLimit = 64;
const pendingMs = 15_000;
const ttl = 60_000;

/** The terms this buyer build pays on: network, settlement, model and price. No operator. */
export type ServicePins = typeof pins | EthPins;
export function offerPath(service: ServicePins) {
  return "chain_id" in service ? "/v1/eth/inference/offer" : "/v1/inference/offer";
}

/** Who is paid, as the operator's signed offer says and the registry confirms. */
export type OperatorIdentity = Pick<VerifiedOffer,
  "operator" | "endpoint" | "worker_owner" | "worker_ed448_pk" | "worker_mldsa44_hash">;
/** An Ethereum operator's own escrow and the worker address that signs its vouchers. */
export type EthEscrow = { pool: string; worker: string };
/** A service as one verified offer describes it: the buyer's terms and the operator. */
export type Service = (typeof pins & OperatorIdentity) | (EthPins & EthEscrow & OperatorIdentity);

export type ReadyOffer = Service & {
  available: true;
  status: "ready";
  observed_unix_s: number;
  checked_unix_s: number;
  expires_unix_s: number;
  /** The `DRGOFFR1` bytes (hex) this offer was accepted from, for export to the native buyer. */
  signed_offer: string;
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

// The signed terms must be the ones this buyer pays on. The operator, its keys, endpoint and
// payee, and on Ethereum its escrow and voucher signer, come from the offer, which the registry
// has already confirmed; the payment checks that escrow's code and immutables before any deposit.
function acceptsTerms(o: VerifiedOffer, s: ServicePins) {
  const common = o.model_sha256 === s.model_sha256 && o.asset === s.asset && o.unit_price === s.unit_price &&
    o.max_ticks === s.max_ticks && o.ticks_per_token === s.ticks_per_token;
  // A buyer built for admission at inclusion needs a worker that signs it; any other buyer waits
  // for the safe head whatever the worker allows.
  if ("chain_id" in s)
    return common && o.settlement === "ethereum" && o.chain_id === s.chain_id && o.p12 === s.p12 &&
      (s.early_ticks === undefined || o.early_ticks === s.early_ticks);
  return common && o.settlement === "solana-pool5" && o.pool === bytesToHex(poolId());
}

// A negative report conveys public availability only. It never describes
// someone's order, the number of tokens left or an estimated wait time.
// A ready report is believed only through its signed offer, checked against the registry.
export async function report(data: JsonObject, service: ServicePins = pins, signal?: AbortSignal): Promise<WorkerReport> {
  const now = Date.now();
  const { status, available, observed_unix_s: observed } = data;
  if (data.version !== 2 || typeof status !== "string") return unavailable;
  if (!fresh(observed, now)) return stale;
  if (available === false && Object.hasOwn(pending, status)) {
    const state = status as keyof typeof pending;
    const [title, detail] = pending[state];
    return { state, title, observed: observed * 1000, expires: observed * 1000 + ttl,
      detail: "chain_id" in service && state === "settlement_pending"
        ? "New orders reopen after the previous Ethereum payment settles." : detail };
  }
  if (available !== true || status !== "ready" || typeof data.offer !== "string" || typeof data.serve_grant !== "string")
    return unavailable;
  let offer: VerifiedOffer;
  try {
    offer = await verifyOffer(data.offer, data.serve_grant, signal ?? AbortSignal.timeout(15_000));
  } catch (error) {
    return { state: "mismatch", title: "Offer refused",
      detail: `The Devnet registry or the serving root does not confirm this worker's signed offer (${(error as Error).message}). Funding is disabled.` };
  }
  if (!acceptsTerms(offer, service))
    return { state: "mismatch", title: "Offer mismatch",
      detail: "The worker's signed network, model or terms differ from the installed buyer. Funding is disabled." };
  const checked = offer.issued_unix_s;
  if (!fresh(checked, now) || checked > observed) return stale;
  const { operator, endpoint, worker_owner, worker_ed448_pk, worker_mldsa44_hash } = offer;
  const identity = { operator, endpoint, worker_owner, worker_ed448_pk, worker_mldsa44_hash };
  const paid: Service = "chain_id" in service
    ? { ...service, ...identity, pool: offer.pool, worker: offer.worker! }
    : { ...service, ...identity };
  return {
    state: "ready", title: "Worker available", detail: "The buyer confirms availability again before funding.",
    observed: observed * 1000, expires: Math.min(checked * 1000 + ttl, offer.expires_unix_s * 1000),
    offer: { ...paid,
      available: true, status: "ready", observed_unix_s: observed, checked_unix_s: checked,
      expires_unix_s: offer.expires_unix_s, signed_offer: data.offer },
  };
}

export function offerCurrent(offer: ReadyOffer) {
  const now = Date.now();
  return fresh(offer.observed_unix_s, now) && fresh(offer.checked_unix_s, now) && now < offer.expires_unix_s * 1000;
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
      result = await report(await api.request(offerPath(service), { timeoutMs: 6000 }), service);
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
