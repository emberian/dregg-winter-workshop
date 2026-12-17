// The deployment a site build talks to: the public sections of one network
// description (`ops/network/<name>.json`, the file the gateway, relay and
// market read), checked against the Ethereum records the wallet fetches.
// The Vite build (vite.config.ts) and the portable edition
// (scripts/pack-workbench.mjs) both bundle this module's output as
// `virtual:dregg-site`; src/site.ts types it.
import { ed25519 } from "@noble/curves/ed25519.js";
import { sha256 } from "@noble/hashes/sha2.js";
import { bytesToHex, concatBytes, hexToBytes, utf8ToBytes } from "@noble/hashes/utils.js";

export const SITE_MODULE = "virtual:dregg-site";
type Json = Record<string, unknown>;

function fail(path: string, why: string): never {
  throw new Error(path + ": " + why);
}

const ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
function base58(bytes: Uint8Array): string {
  let n = 0n, out = "";
  for (const b of bytes) n = (n << 8n) | BigInt(b);
  for (; n; n /= 58n) out = ALPHABET[Number(n % 58n)] + out;
  for (const b of bytes) { if (b) break; out = "1" + out; }
  return out;
}
function unbase58(text: string): Uint8Array {
  let n = 0n;
  for (const c of text) {
    const i = ALPHABET.indexOf(c);
    if (i < 0) fail(text, "not base58");
    n = n * 58n + BigInt(i);
  }
  const out = new Uint8Array(32);
  for (let i = 31; i >= 0; i--, n >>= 8n) out[i] = Number(n & 0xffn);
  return out;
}
// Solana's program address: the first off-curve SHA-256 of seeds, bump, program.
export function programAddress(program: string, ...seeds: Uint8Array[]): string {
  for (let bump = 255; bump >= 0; --bump) {
    const digest = sha256(concatBytes(...seeds, Uint8Array.of(bump), unbase58(program), utf8ToBytes("ProgramDerivedAddress")));
    try { ed25519.Point.fromBytes(digest); } catch { return base58(digest); }
  }
  return fail(program, "no program address");
}

/** The description path for `source`: a name under ops/network or a path to a `.json` file. */
export function descriptionPath(root: string, source: string): string {
  if (!/^[\w./-]+$/.test(source)) fail(source, "expected a network name or description path");
  return source.endsWith(".json") ? source : root + "/ops/network/" + source + ".json";
}

// The captures of one Solana deployment: public/captures/<network>/, written by
// scripts/rebuild-proof-history.mjs. Its captures.json is everything the site pins
// about them, recomputed here from the files at every build.
export const CAPTURES_SCHEMA = "dreggfi-captures/1";
/** The settlements a deployment's capture set may hold, by role. */
export const CAPTURE_ROLES = ["transfer", "payword", "swap", "inference"] as const;
/** Every key the Pool5 deployment registers, by proof kind, and the circuit it is built from. */
export const CAPTURE_KEYS = {
  transfer: "pool5_joinsplit_d12", funding: "pool5_spend_d12", fill: "coreceipt_fill_d12", payword: "pool5_payword_d12_s16",
} as const;
export const capturesDir = (publicDir: string, network: string) => publicDir + "/captures/" + network;

const digest = (bytes: Uint8Array) => bytesToHex(sha256(bytes));
const gunzip = async (bytes: Uint8Array) => new Uint8Array(await new Response(
  new Blob([bytes as Uint8Array<ArrayBuffer>]).stream().pipeThrough(new DecompressionStream("gzip"))).arrayBuffer());

/**
 * The manifest of the capture set in `dir`: the deployment it was recorded on (`solana`,
 * the description's section), each key file and each role's settlement with its proof
 * files, by size and SHA-256. Fails when a capture names another deployment, a proof
 * file differs from its stage archive or a key file is missing.
 */
export async function capturePins(dir: string, network: string, solana: Json, roles: readonly string[],
    read: (path: string) => Promise<Uint8Array>): Promise<Json> {
  const keys: Json = {};
  for (const kind of Object.keys(CAPTURE_KEYS)) {
    const file = kind + ".wprg.gz", bytes = await read(dir + "/" + file);
    const circuit = await gunzip(bytes).catch(() => fail(dir + "/" + file, "is not a gzip file"));
    keys[kind] = { file, bytes: bytes.length, sha256: digest(bytes), wprg_sha256: digest(circuit) };
  }
  const captures: Json = {};
  for (const role of roles) {
    if (!(CAPTURE_ROLES as readonly string[]).includes(role)) fail(dir, "unknown capture role " + role);
    const file = role + ".json", bytes = await read(dir + "/" + file);
    let capture;
    try { capture = JSON.parse(new TextDecoder().decode(bytes)); }
    catch { fail(dir + "/" + file, "is not JSON"); }
    const { status, transaction: t, stages } = capture;
    if (status?.pool_id !== solana.pool_id || status?.dreggfi_program_id !== solana.program ||
        status?.dsig_verifier_program_id !== solana.verifier)
      fail(dir + "/" + file, "was recorded on another deployment than " + network);
    const proofs = [];
    for (const stage of stages) {
      const name = role + "-" + stage.kind + ".bin", proof = await read(dir + "/" + name);
      if (digest(proof) !== stage.archive.sha256) fail(dir + "/" + name, "differs from its stage archive");
      proofs.push({ kind: stage.kind, file: name, bytes: proof.length, sha256: digest(proof), transactions: stage.history.length });
    }
    captures[role] = {
      signature: t.transaction.signatures[0], file, bytes: bytes.length, sha256: digest(bytes),
      slot: t.slot, block_time: t.blockTime, cu: t.meta.computeUnitsConsumed, fee: t.meta.fee, proofs,
    };
  }
  const deployment = Object.fromEntries(["genesis", "program", "verifier", "pool_id"].map(key => [key, solana[key]]));
  return { schema: CAPTURES_SCHEMA, network, solana: deployment, keys, captures };
}

/** The first path at which two JSON values differ, or undefined. */
function difference(a: unknown, b: unknown, at = ""): string | undefined {
  if (typeof a !== "object" || typeof b !== "object" || a === null || b === null) return a === b ? undefined : at || "/";
  const keys = new Set([...Object.keys(a), ...Object.keys(b)]);
  for (const key of keys) {
    const found = difference((a as Json)[key], (b as Json)[key], at + "/" + key);
    if (found) return found;
  }
  return undefined;
}

async function readCaptures(publicDir: string, network: string, solana: Json,
    read: (path: string) => Promise<Uint8Array>): Promise<Json | undefined> {
  const dir = capturesDir(publicDir, network), path = dir + "/captures.json";
  let bytes: Uint8Array;
  try { bytes = await read(path); }
  catch (error) {
    if ((error as { code?: string }).code === "ENOENT") return undefined;
    throw error;
  }
  const recorded = JSON.parse(new TextDecoder().decode(bytes)) as Json;
  if (recorded.schema !== CAPTURES_SCHEMA || recorded.network !== network) fail(path, "expected " + CAPTURES_SCHEMA + " for " + network);
  const pins = await capturePins(dir, network, solana, Object.keys(recorded.captures as Json), read);
  const differs = difference(recorded, pins);
  if (differs) fail(path, "differs at " + differs + " from the capture files and the description; rerun scripts/rebuild-proof-history.mjs");
  return recorded;
}

/** The Solana section of the description `d` read from `path`, as the site sees it. */
export function solanaSection(path: string, d: Json): Json {
  const sol = d.solana as Json | undefined;
  if (!sol) fail(path, "has no solana section");
  for (const key of ["rpc", "genesis", "program", "verifier", "pool_id"])
    if (typeof sol[key] !== "string") fail(path, "solana." + key + " is missing");
  return { cluster: "devnet", ...sol };
}

/**
 * Read the description at `path`, the records in `publicDir` and the service
 * pins in `pinsDir` (src/flows); check they describe one deployment and
 * return the module source. The deployment's captures, when it has any, must
 * be of this deployment and match their manifest byte for byte.
 */
export async function siteModule(path: string, publicDir: string, pinsDir: string,
    read: (path: string) => Promise<Uint8Array>): Promise<string> {
  const json = async (file: string) => {
    const bytes = await read(file);
    return { bytes, value: JSON.parse(new TextDecoder().decode(bytes)) as Json };
  };
  const { value: d } = await json(path);
  if (d.schema !== "dreggfi-network/1" || typeof d.network !== "string") fail(path, "expected a dreggfi-network/1 description");
  const site: Json = { network: d.network };
  if (d.deployment) site.deployment = d.deployment;
  // The serving root whose grant an operator's offer must carry; the vault checks it.
  const authority = d.authority as Json | undefined;
  if (authority) {
    // A description may take the root from its launcher (`${SERVE_ROOT}`), as local.json does.
    const named = typeof authority.serve_root === "string" ? /^\$\{([A-Z_]+)\}$/.exec(authority.serve_root) : null;
    const env = (globalThis as { process?: { env: Record<string, string | undefined> } }).process?.env;
    const root = named ? env?.[named[1] as string] : authority.serve_root;
    if (typeof root !== "string" || !/^[0-9a-f]{64}$/.test(root))
      fail(path, "authority.serve_root must be 64 lowercase hex digits" + (named ? " in $" + named[1] : ""));
    site.authority = { serve_root: root };
  }
  const sol = d.solana as Json | undefined;
  if (sol) {
    site.solana = solanaSection(path, d);
    const pins = pinsDir + "/service-pins.json", { value: service } = await json(pins);
    if (service.pool !== programAddress(sol.program as string, utf8ToBytes("drgpool5"), hexToBytes(sol.pool_id as string)))
      fail(pins, "pool is not the Pool5 address of " + path);
    const captures = await readCaptures(publicDir, d.network, sol, read);
    if (captures) site.captures = captures;
  }
  const eth = d.ethereum as Json | undefined;
  if (eth) {
    const payment = publicDir + "/ethereum-deployment.json", inference = publicDir + "/inference-deployment.json";
    const { bytes, value: record } = await json(payment);
    if (record.chainId !== eth.chain_id) fail(payment, "names another chain than " + path);
    if (record.vault !== eth.vault || record.verifier !== eth.verifier) fail(payment, "vault or verifier differs from " + path);
    // A description without an inference escrow has no Ethereum buyer.
    if (eth.inference_escrow !== undefined) {
      const { value: escrow } = await json(inference);
      if (escrow.chainId !== eth.chain_id || escrow.escrow !== eth.inference_escrow) fail(inference, "chain or escrow differs from " + path);
      // The browser buyer pays each operator's own escrow, named in its signed offer, after
      // checking that escrow against the kernel and escrow code its pins carry; on this chain those
      // must be the deployment's. Pins without escrow code install no Ethereum buyer.
      const pins = pinsDir + "/eth-service-pins.json", { value: buyer } = await json(pins);
      const service = buyer.service as Json, code = buyer.escrow_code as Json | undefined;
      const deployed = escrow.escrowCode as Json | undefined;
      if (service.chain_id === eth.chain_id && code !== undefined && (service.p12 !== escrow.p12 ||
          code.masked_hash !== deployed?.maskedRuntimeHash ||
          JSON.stringify(code.immutables) !== JSON.stringify(deployed?.immutables)))
        fail(pins, "kernel or escrow code differs from " + inference);
    }
    site.ethereum = { ...eth, record_sha256: bytesToHex(sha256(bytes)) };
  }
  return "export default " + JSON.stringify(site) + ";\n";
}

/**
 * The esbuild plugin that resolves `virtual:dregg-site` for a bundle built outside Vite (the
 * portable edition, the browser harnesses): the description `network` names under the web
 * directory `root`, read with `read`.
 */
export function esbuildSite(network: string, read: (path: string) => Promise<Uint8Array>, root = ".") {
  return {
    name: "dregg-site",
    setup(builder: {
      onResolve(options: { filter: RegExp }, run: () => { path: string; namespace: string }): void;
      onLoad(options: { filter: RegExp; namespace: string }, run: () => Promise<{ contents: string; loader: "js" }>): void;
    }) {
      builder.onResolve({ filter: /^virtual:dregg-site$/ }, () => ({ path: SITE_MODULE, namespace: "dregg-site" }));
      builder.onLoad({ filter: /.*/, namespace: "dregg-site" }, async () => ({
        contents: await siteModule(descriptionPath(root, network), root + "/public", root + "/src/flows", read),
        loader: "js",
      }));
    },
  };
}
