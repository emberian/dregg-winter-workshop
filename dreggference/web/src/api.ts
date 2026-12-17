import { base64ToBytes, bytesToHex } from "./encoding";
import { checkSwapMemos, pool5JoinSplitMemoHash } from "./pool5-discovery";

export type JsonObject = Record<string, unknown>;

export interface ApiRequestOptions {
  method?: "GET" | "POST";
  body?: JsonObject;
  timeoutMs?: number;
}

export class ApiError extends Error {
  constructor(
    message: string,
    readonly status: number | undefined,
    readonly details: unknown,
  ) {
    super(message);
    this.name = "ApiError";
  }
}

const DEFAULT_LOCAL_API = "http://127.0.0.1:47920";
const SWAP_ROUTE = "/v1/intent/swap";

// Also applies to the generic Cipherclerk bridge. Check the exact serialized
// body once, before fetch, so a getter or toJSON cannot change it afterwards.
function checkSwapBody(wire: string) {
  const body: JsonObject = JSON.parse(wire, (key, value) => {
    if (["change_note", "changeNote", "fee_note", "feeNote"].includes(key)) {
      throw new Error("Refusing to send a cleartext funding note.");
    }
    return value;
  });
  // Explicit dark orders and existing order leaves do not fund a new L1 order.
  if (body.settlement_mode === "dark_cow_queue" || body.settlement_mode === "dark_cow_netting" ||
      body.order_leaf_idx !== undefined) {
    if ("drgdisc3_memos" in body || "memo_hash" in body) throw new Error("This route has no new funding outputs.");
    return;
  }
  const fields = ["sell_asset", "buy_asset", "receive_descriptor", "terms_bytes", "fill_secret",
    "order_salt", "coreceipt_proof", "memo_hash", "drgdisc3_memos", "settlement_mode"];
  if (Object.keys(body).length !== fields.length || fields.some(k => !Object.hasOwn(body, k)) ||
      body.settlement_mode !== "atomic_flash_swap" || !Array.isArray(body.drgdisc3_memos) ||
      !body.drgdisc3_memos.every(m => typeof m === "string")) {
    throw new Error("Expected a swap order with encrypted change.");
  }
  const memos = body.drgdisc3_memos.map(base64ToBytes);
  checkSwapMemos(memos);
  if (body.memo_hash !== bytesToHex(pool5JoinSplitMemoHash(memos))) {
    throw new Error("Swap memo hash differs from the encrypted outputs.");
  }
}

function defaultApiBase(): string {
  if (typeof document !== "undefined" && document.querySelector('meta[name="fi-local-preview"]'))
    return window.location.origin;
  if (typeof window !== "undefined" && window.location.protocol === "https:") {
    return window.location.origin;
  }
  return DEFAULT_LOCAL_API;
}

export function configuredApiBase(): string {
  // Local harnesses can select a relay. Public wallet links cannot redirect
  // a wallet to a different relay, even if a deployment relaxes its CSP.
  if (!["localhost", "127.0.0.1", "[::1]"].includes(window.location.hostname)) return window.location.origin;
  const candidate = new URLSearchParams(window.location.search).get("api") ?? defaultApiBase();
  let parsed: URL;
  try {
    parsed = new URL(candidate);
  } catch {
    throw new Error("The ?api= setting must be a valid HTTP or HTTPS URL.");
  }
  if (!['http:', 'https:'].includes(parsed.protocol) || parsed.username || parsed.password) {
    throw new Error("The API URL must use HTTP or HTTPS without embedded credentials.");
  }
  parsed.search = "";
  parsed.hash = "";
  return parsed.toString().replace(/\/$/, "");
}

export class DreggFiApi {
  constructor(readonly baseUrl: string) {}

  async request(path: string, options: ApiRequestOptions = {}): Promise<JsonObject> {
    return this.transport(path, options);
  }

  private async transport(path: string, options: ApiRequestOptions, binary?: Uint8Array<ArrayBuffer>): Promise<JsonObject> {
    const controller = new AbortController();
    const timeout = window.setTimeout(() => controller.abort(), options.timeoutMs ?? 180_000);
    try {
      const body = binary ?? (options.body && JSON.stringify(options.body));
      const url = `${this.baseUrl}${path}`;
      if (typeof body === "string" && new URL(url).pathname.endsWith(SWAP_ROUTE)) checkSwapBody(body);
      const response = await fetch(url, {
        method: options.method ?? "GET",
        headers: {
          Accept: "application/json",
          ...(body ? { "Content-Type": binary ? "application/octet-stream" : "application/json" } : {}),
        },
        ...(body ? { body } : {}),
        credentials: "omit",
        cache: "no-store",
        redirect: "error",
        referrerPolicy: "no-referrer",
        signal: controller.signal,
      });
      const text = await response.text();
      let payload: unknown = null;
      if (text) {
        try {
          payload = JSON.parse(text);
        } catch {
          throw new ApiError(`The daemon returned non-JSON data (HTTP ${response.status}).`, response.status, text.slice(0, 300));
        }
      }
      if (!response.ok) {
        const message = objectString(payload, "error") ?? objectString(payload, "message") ?? `HTTP ${response.status}`;
        throw new ApiError(message, response.status, payload);
      }
      if (!payload || typeof payload !== "object" || Array.isArray(payload)) {
        throw new ApiError("The daemon response must be a JSON object.", response.status, payload);
      }
      return payload as JsonObject;
    } catch (error) {
      if (error instanceof ApiError) throw error;
      if (error instanceof DOMException && error.name === "AbortError") {
        throw new ApiError("The daemon request timed out.", undefined, null);
      }
      throw new ApiError(error instanceof Error ? error.message : "The daemon request failed.", undefined, error);
    } finally {
      window.clearTimeout(timeout);
    }
  }

  status(): Promise<JsonObject> {
    return this.request("/v1/status", { timeoutMs: 15_000 });
  }

  sync(afterLeaf = 0, limit?: number): Promise<JsonObject> {
    const query = new URLSearchParams({ after: String(afterLeaf) });
    if (limit !== undefined) query.set("limit", String(limit));
    return this.request(`/v1/sync?${query.toString()}`, { timeoutMs: 60_000 });
  }

  faucet(ownerRoot5: string, receive_descriptor: string, pool_scope: string, asset: string, amount: string,
         note_salt: string): Promise<JsonObject> {
    return this.request("/v1/devnet/faucet", {
      method: "POST",
      // The descriptor lets the relay seal a discovery memo. The wallet draws
      // the note salt, so it knows the deposit's opening before any reply.
      body: { ownerRoot5, receive_descriptor, pool_scope, asset, amount, note_salt },
      timeoutMs: 120_000,
    });
  }

  submitOnion(body: JsonObject): Promise<JsonObject> {
    return this.request("/v1/onion/submit", { method: "POST", body, timeoutMs: 180_000 });
  }

  /** Explicit direct retrieval. Never follow a path supplied by a relay. */
  async pickupReceipt(token: string): Promise<JsonObject> {
    if (typeof token !== "string" || !/^[0-9a-f]{64}$/.test(token)) {
      throw new ApiError("Expected the daemon's 64-character receipt token.", undefined, null);
    }
    return this.request(`/v1/receipt/${token}`);
  }

  async wibeCohort(): Promise<JsonObject> {
    const { wibe_cohort } = await this.status();
    if (objectValue(wibe_cohort, "format") !== "DRGWIBE1") {
      throw new ApiError("Missing or unsupported WIBE cohort metadata.", undefined, null);
    }
    return wibe_cohort as JsonObject;
  }

  wibeDeposit(body: JsonObject): Promise<JsonObject> {
    return this.request("/v1/wibe/deposit", { method: "POST", body, timeoutMs: 180_000 });
  }

  wibeClaim(body: JsonObject): Promise<JsonObject> {
    return this.request("/v1/wibe/claim", { method: "POST", body, timeoutMs: 180_000 });
  }

  async wibeSweepAndGraduate(body: JsonObject): Promise<JsonObject> {
    if (body.action !== undefined && body.action !== "sweep_and_graduate") {
      throw new ApiError("Conflicting WIBE claim action.", undefined, null);
    }
    return this.wibeClaim({ ...body, action: "sweep_and_graduate" });
  }

  rabeMemo(body: JsonObject): Promise<JsonObject> {
    return this.request("/v1/rabe/memo", { method: "POST", body, timeoutMs: 60_000 });
  }

  swap(body: JsonObject): Promise<JsonObject> {
    return this.request(SWAP_ROUTE, { method: "POST", body, timeoutMs: 900_000 });
  }

  relayJoinSplit(body: JsonObject | Uint8Array<ArrayBuffer>): Promise<JsonObject> {
    const path = "/v1/relay/joinsplit";
    if (body instanceof Uint8Array) return this.transport(path, { method:"POST", timeoutMs:900_000 }, body);
    return this.request(path, { method: "POST", body, timeoutMs: 900_000 });
  }

  inferenceStatus(): Promise<JsonObject> {
    return this.request("/v1/inference/status", { timeoutMs: 5000 });
  }
}

export function objectValue(value: unknown, key: string): unknown {
  return value && typeof value === "object" && !Array.isArray(value)
    ? (value as JsonObject)[key]
    : undefined;
}

export function objectString(value: unknown, ...keys: string[]): string | undefined {
  for (const key of keys) {
    const item = objectValue(value, key);
    if (typeof item === "string" && item) return item;
    if (typeof item === "number" && Number.isFinite(item)) return String(item);
  }
  return undefined;
}

export function objectNumber(value: unknown, ...keys: string[]): number | undefined {
  for (const key of keys) {
    const item = objectValue(value, key);
    if (typeof item === "number" && Number.isFinite(item)) return item;
    if (typeof item === "string" && /^\d+$/.test(item)) {
      const number = Number(item);
      if (Number.isFinite(number)) return number;
    }
  }
  return undefined;
}

export function objectBoolean(value: unknown, ...keys: string[]): boolean | undefined {
  for (const key of keys) {
    const item = objectValue(value, key);
    if (typeof item === "boolean") return item;
  }
  return undefined;
}

const EXPLORER_SIGNATURE = /^[1-9A-HJ-NP-Za-km-z]{32,128}$/;

export function responseSignature(response: unknown): string | undefined {
  const value = objectString(response, "tx_signature", "signature", "transaction_signature");
  return value && EXPLORER_SIGNATURE.test(value) ? value : undefined;
}

export function explorerTransactionUrl(signature: string): string {
  if (!EXPLORER_SIGNATURE.test(signature)) throw new Error("The daemon returned an invalid Solana transaction signature.");
  return `https://explorer.solana.com/tx/${encodeURIComponent(signature)}?cluster=devnet`;
}
