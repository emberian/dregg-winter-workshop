// Signed worker offers (DRGOFFR1) and the Solana registry accounts behind them, for the browser
// harnesses. Both come from the Rust example dreggference-node/examples/offer_fixture.rs (the
// supervisor's OfferSigner, the program's account layouts, the SDK's addresses), whose own test
// accepts its output through the verifier the vault module runs (`dw_verify_offer`). Set
// OFFER_FIXTURE to a built `offer_fixture` to skip the cargo build.
import "./pool5-network.mjs";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { descriptionPath } from "./site-deployment.ts";

const web = fileURLToPath(new URL("..", import.meta.url));
const repo = fileURLToPath(new URL("../../..", import.meta.url));

/** The Solana section of the network description the site is built from (`VITE_DREGG_NETWORK`). */
export function siteSolana(network = process.env.VITE_DREGG_NETWORK) {
  const solana = JSON.parse(readFileSync(descriptionPath(web, network), "utf8")).solana;
  if (!solana?.program || !solana.genesis || !solana.rpc || !solana.pool_id)
    throw Error("The network description " + network + " has no Solana deployment.");
  return solana;
}

let binary = process.env.OFFER_FIXTURE;
function fixtureBinary() {
  if (binary) return binary;
  const out = execFileSync("cargo", ["build", "--locked", "-q", "-p", "dreggference-node", "--example", "offer_fixture",
    "--message-format=json"], { cwd: repo, encoding: "utf8", maxBuffer: 1 << 28, stdio: ["ignore", "pipe", "inherit"] });
  for (const line of out.split("\n")) {
    if (!line.startsWith("{")) continue;
    const message = JSON.parse(line);
    if (message.reason === "compiler-artifact" && message.target?.name === "offer_fixture" && message.executable)
      binary = message.executable;
  }
  if (!binary) throw Error("cargo did not build the offer_fixture example.");
  return binary;
}

function run(mode, request) {
  return JSON.parse(execFileSync(fixtureBinary(), [mode], { input: JSON.stringify(request), encoding: "utf8" }));
}

/** The operator the fixtures enrol: worker seed, Solana key, model record and bond. */
export const OPERATOR = {
  seed: "5a".repeat(57),
  operator: "0f".repeat(32),
  model_id: 1,
  model_root: "4d".repeat(32),
  bond: 1_000_000,
  min_bond: 1_000_000,
};
/** A worker seed the registry holds nothing for. */
export const STRANGER_SEED = "11".repeat(57);
/** The Pool5 owner root (or Ethereum `workerOwner`) fixture offers pay. */
export const PAYEE = "1e".repeat(32);
const OFFER_URL = "https://fi-demo.dregg.pro/v1/inference/offer";

/**
 * The terms an installed buyer pays on, as one offer's fields: `pins` is service-pins.json or the
 * `service` of eth-service-pins.json; `target` the Pool5 pool id (64 hex digits) for Solana, or
 * the operator's own `{ escrow, worker }` (0x addresses) for Ethereum.
 */
export function offerTerms(pins, target, at, lifetime = 60) {
  const settlement = "chain_id" in pins
    ? { chain_id: pins.chain_id, escrow: target.escrow, worker: target.worker, p12: pins.p12,
        early_ticks: pins.early_ticks ?? 0, asset: pins.asset }
    : { pool: target, asset: pins.asset };
  return { issued_unix_s: at, expires_unix_s: at + lifetime, model_sha256: pins.model_sha256, settlement,
    payee_owner: PAYEE, unit_price: String(pins.unit_price), max_ticks: pins.max_ticks,
    ticks_per_token: pins.ticks_per_token };
}

/**
 * Sign `offers` (each a full set of offer fields, see `offerTerms`, plus any override the example
 * accepts) for the fixture operator, which lists an offer URL and `sessions` (wss URLs) on the
 * site's Solana deployment. Returns `{ addresses, accounts, offers }`: the five registry
 * addresses and accounts `registry-offer.ts` reads, and each offer's hex wire form.
 */
export function signOffers(offers, { solana = siteSolana(), sessions = ["wss://fi-demo.dregg.pro/bonsai"],
  operator = OPERATOR } = {}) {
  return run("sign", {
    ...operator, program_id: solana.program, cluster_genesis: solana.genesis,
    listed: [{ kind: "offer", url: OFFER_URL }, ...sessions.map(url => ({ kind: "session", url }))],
    offers,
  });
}

/**
 * The registry that enrols the signer of `offer` (hex), as a running worker served it, with the
 * offer's signed fields as `describe` (`SignedServiceOffer::describe_json`).
 */
export function enrolServedOffer(offer, { bond = OPERATOR.bond, minBond = OPERATOR.min_bond } = {}) {
  return run("enrol", { offer, offer_url: OFFER_URL, bond, min_bond: minBond });
}

/**
 * A running worker's ready report and the registry that enrols its signer. The offer must name
 * the site's program and genesis: the worker's offer.json is written for the network
 * description the site is built from.
 */
export function servedOffer(report, solana = siteSolana()) {
  if (report?.status !== "ready" || typeof report.offer !== "string") throw Error("The worker is not ready.");
  const registry = enrolServedOffer(report.offer);
  const { program_id, cluster_genesis } = registry.describe;
  if (program_id !== hex(base58Decode(solana.program)) || cluster_genesis !== hex(base58Decode(solana.genesis)))
    throw Error("The worker's offer.json names another registry than the site's program " + solana.program + ".");
  return registry;
}

/**
 * The installed Ethereum terms (eth-service-pins.json `service`) a verified offer describes: chain,
 * kernel, model and price. The escrow and worker stay the offer's.
 */
export function ethService(describe, model) {
  const { chain_id, p12, early_ticks, asset, model_sha256, unit_price, max_ticks, ticks_per_token } = describe;
  return { version: 2, network: chain_id === 31337 ? "ethereum-anvil" : "ethereum-sepolia", asset,
    model: model.model, model_sha256, unit_price, max_ticks, ticks_per_token, chain_id, p12,
    ...(early_ticks ? { early_ticks } : {}) };
}

/** A `ready` worker report carrying `offer` (hex), observed at `observed` (UNIX seconds). */
export function readyReport(offer, observed) {
  return { version: 2, status: "ready", available: true, observed_unix_s: observed, offer };
}

/**
 * The answer to the registry reads a buyer makes for an offer (`getGenesisHash`, and
 * `getMultipleAccounts` of exactly one registry's five addresses), or `undefined` for any other
 * request. `registries` is one registry or a list. Each account is owned by the site's program.
 */
export function registryReply(registries, method, params, { solana = siteSolana(), slot = 1_000_000 } = {}) {
  if (method === "getGenesisHash") return solana.genesis;
  const keys = JSON.stringify(params?.[0]);
  const registry = method === "getMultipleAccounts" &&
    [registries].flat().find(r => r && JSON.stringify(r.addresses) === keys);
  if (!registry) return undefined;
  return {
    context: { slot },
    value: registry.accounts.map(data => ({
      owner: solana.program, executable: false, lamports: 1_000_000, rentEpoch: 0,
      space: Buffer.from(data, "base64").length, data: [data, "base64"],
    })),
  };
}

/**
 * Fulfil one intercepted JSON-RPC request (its CORS preflight included) from the page at `origin`
 * with `answer(method, params)`.
 */
export async function fulfillRpc(route, answer, origin = "https://fi-demo.dregg.pro") {
  const headers = {
    "access-control-allow-origin": origin, "access-control-allow-methods": "POST",
    "access-control-allow-headers": "content-type",
  };
  const req = route.request();
  if (req.method() === "OPTIONS") return route.fulfill({ headers, status: 204 });
  const { id, method, params } = JSON.parse(req.postData() ?? "{}");
  return route.fulfill({ headers, json: { jsonrpc: "2.0", id, result: await answer(method, params) } });
}

/** The page's Solana RPC URL, as the browser requests it. */
export function rpcUrl(solana = siteSolana()) {
  return new URL(solana.rpc).href;
}

/**
 * Route the page's Solana RPC to `registry` (one or a list, or a function returning them) for the
 * registry reads; `other(method, params)` answers every other method or throws.
 */
export async function routeRegistry(page, registry, other = method => { throw Error("Unexpected RPC " + method); },
  solana = siteSolana()) {
  const rpc = rpcUrl(solana);
  await page.route(url => url.href === rpc, route => fulfillRpc(route, async (method, params) => {
    const current = typeof registry === "function" ? registry() : registry;
    const result = registryReply(current, method, params, { solana });
    return result === undefined ? other(method, params) : result;
  }));
}

function hex(bytes) {
  return Buffer.from(bytes).toString("hex");
}

function base58Decode(text) {
  const alphabet = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
  let n = 0n;
  for (const c of text) {
    const digit = alphabet.indexOf(c);
    if (digit < 0) throw Error("Not base58: " + text);
    n = n * 58n + BigInt(digit);
  }
  const out = [];
  for (; n; n >>= 8n) out.unshift(Number(n & 255n));
  for (const c of text) {
    if (c !== "1") break;
    out.unshift(0);
  }
  return Uint8Array.from(out);
}
