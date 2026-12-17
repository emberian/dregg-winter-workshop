// The site's Ethereum deployment record. The build pins the exact file by its
// SHA-256 digest and checks it against the network description; its chain id
// and addresses are the ones every read, the routers and the activity feed
// are checked against.
import { sha256 } from "@noble/hashes/sha2.js";
import { bytesToHex } from "./encoding";
import { SITE } from "./site";

export type DeploymentRecord = {
  chainId: number; vault: string; verifier: string; [field: string]: unknown;
};

export async function fetchDeploymentRecord(): Promise<DeploymentRecord> {
  const pin = SITE.ethereum?.record_sha256;
  if (!pin) throw new Error("This build talks to no Ethereum deployment.");
  const response = await fetch("/ethereum-deployment.json", { cache: "no-store", redirect: "error" });
  if (!response.ok) throw new Error("No Ethereum vault is configured for this site.");
  const raw = new Uint8Array(await response.arrayBuffer());
  if (bytesToHex(sha256(raw)) !== pin)
    throw new Error("The deployment record does not match this wallet release.");
  let d: DeploymentRecord;
  try { d = JSON.parse(new TextDecoder().decode(raw)); }
  catch { throw new Error("No Ethereum deployment record is available."); }
  if (!Number.isSafeInteger(d.chainId) || d.chainId <= 0) throw new Error("The deployment record names no chain.");
  for (const a of [d.vault, d.verifier])
    if (typeof a !== "string" || !/^0x[0-9a-f]{40}$/.test(a)) throw new Error("The deployment record has invalid addresses.");
  return d;
}
