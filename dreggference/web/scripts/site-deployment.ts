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
function programAddress(program: string, ...seeds: Uint8Array[]): string {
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

/**
 * Read the description at `path`, the records in `publicDir` and the service
 * pins in `pinsDir` (src/flows); check they describe one deployment and
 * return the module source.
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
  const sol = d.solana as Json | undefined;
  if (sol) {
    for (const key of ["rpc", "genesis", "program", "verifier", "pool_id"])
      if (typeof sol[key] !== "string") fail(path, "solana." + key + " is missing");
    site.solana = { cluster: "devnet", ...sol };
    const pins = pinsDir + "/service-pins.json", { value: service } = await json(pins);
    if (service.pool !== programAddress(sol.program as string, utf8ToBytes("drgpool5"), hexToBytes(sol.pool_id as string)))
      fail(pins, "pool is not the Pool5 address of " + path);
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
