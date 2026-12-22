import { ed25519 } from "@noble/curves/ed25519.js";
import { sha256 } from "@noble/hashes/sha2.js";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { base58ToBytes, bytesToHex, concatBytes, parseBytes32, textBytes } from "./encoding";
import type { JsonObject } from "./api";
import type { VaultWasm } from "./vault";
import { lazy, solanaDeployment } from "./site";

// Read at use, so that a page which needs no Solana deployment opens in a build without one.
export const programId = () => solanaDeployment().program;
export const verifierId = () => solanaDeployment().verifier;
export const genesisHash = () => solanaDeployment().genesis;
const program = lazy(() => base58ToBytes(programId()));

export function poolScope(id: Uint8Array) {
  return keccak_256(concatBytes(textBytes("DRGPOOL5/SCOPE/v1"), program(), base58ToBytes(genesisHash()), id));
}

// Solana's canonical off-curve bump for the pool, markers and verifier stages.
export function programAddress(owner: string, ...seeds: Uint8Array[]): Uint8Array {
  const programId = base58ToBytes(owner);
  for (let bump = 255; bump >= 0; --bump) {
    const digest = sha256(concatBytes(
      ...seeds, Uint8Array.of(bump), programId, textBytes("ProgramDerivedAddress"),
    ));
    try { ed25519.Point.fromBytes(digest, true); }
    catch { return digest; }
  }
  throw new Error("Unable to derive the program address.");
}

// The relay must name the pool this site was built for, not merely some pool.
export function deployment(status: JsonObject) {
  const { cluster, pool_id } = solanaDeployment();
  if ((status.network !== cluster && status.network !== "solana-" + cluster) ||
      status.dreggfi_program_id !== programId() || status.dsig_verifier_program_id !== verifierId() ||
      status.pool_id !== pool_id || typeof status.pool5_pda !== "string" ||
      !/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(status.pool5_pda)) {
    throw new Error("The relay serves a different deployment from the one this page was built for.");
  }
  const id = parseBytes32(pool_id, "Pool ID");
  const scope = bytesToHex(poolScope(id));
  const address = programAddress(programId(), textBytes("drgpool5"), id);
  if (scope !== status.pool_scope || bytesToHex(address) !== bytesToHex(base58ToBytes(status.pool5_pda))) {
    throw new Error("The relay's pool address or scope differs from this deployment.");
  }
  return { id, scope, address: status.pool5_pda };
}

export type Deployment = ReturnType<typeof deployment>;
export type PoolKeys = Awaited<ReturnType<VaultWasm["pool5Keys"]>>;
export type Route = "direct_l1" | "atomic_flash_swap";

export function routeKey(status: JsonObject, keys: PoolKeys, route: Route) {
  switch (route) {
    case "direct_l1": return status.direct_joinsplit_vk_digest === keys.direct ? keys.direct : undefined;
    case "atomic_flash_swap": return status.atomic_swap_available === true && status.atomic_swap_change === "DRGJSM03" &&
      status.coreceipt_funding_vk_digest === keys.funding ? keys.funding : undefined;
  }
}

// Opcode 98 binds the relayer, zero token account, zero decimals and
// the digest of the ordered change and fee envelopes.
export function fundingBinding(pool: Deployment, relayer: Uint8Array, memoHash: Uint8Array) {
  if (relayer.length !== 32 || memoHash.length !== 32) throw new Error("Invalid relayer or memo hash.");
  return keccak_256(concatBytes(textBytes("DRGPOOL5/SPEND/v1"), program(), pool.id, relayer, new Uint8Array(33), memoHash));
}

// The public owner root alone cannot prevent substitution of the KEM key
// used by the relay to seal proceeds. Commit the whole descriptor in terms.
export function swapDescriptorNonce(orderSalt: Uint8Array, descriptor: Uint8Array) {
  if (orderSalt.length !== 24 || descriptor.length !== 1728) throw new Error("Invalid order salt or swap descriptor.");
  return keccak_256(concatBytes(textBytes("DRGPOOL5/SWAP-DESCRIPTOR/v1"), orderSalt, descriptor));
}
