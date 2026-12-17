// The deployment a site build talks to: the public sections of one network
// description (`ops/network/<name>.json`, the file the gateway, relay and
// market read), checked against the Ethereum records the wallet fetches.
// The Vite build (vite.config.ts) and the portable edition
// (scripts/pack-workbench.mjs) both bundle this module's output as
// `virtual:dregg-site`; src/site.ts types it.
import { sha256 } from "@noble/hashes/sha2.js";
import { bytesToHex } from "@noble/hashes/utils.js";

export const SITE_MODULE = "virtual:dregg-site";
type Json = Record<string, unknown>;

function fail(path: string, why: string): never {
  throw new Error(path + ": " + why);
}

/** The description path for `source`: a name under ops/network or a path to a `.json` file. */
export function descriptionPath(root: string, source: string): string {
  if (!/^[\w./-]+$/.test(source)) fail(source, "expected a network name or description path");
  return source.endsWith(".json") ? source : root + "/ops/network/" + source + ".json";
}

/** Read the description at `path` and the records in `publicDir`; return the module source. */
export async function siteModule(path: string, publicDir: string, read: (path: string) => Promise<Uint8Array>): Promise<string> {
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
    }
    site.ethereum = { ...eth, record_sha256: bytesToHex(sha256(bytes)) };
  }
  return "export default " + JSON.stringify(site) + ";\n";
}
