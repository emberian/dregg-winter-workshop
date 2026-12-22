// A worker's signed offer (DRGOFFR1), checked against the program's registry on Solana.
// The page knows the deployment (program and genesis) and nothing about any operator: the
// operator's keys, bond, model root and endpoints are read from the chain, and the offer is
// accepted only if it is signed by the registered ML-DSA-44 key and agrees with all of them.
// The gateway that relays the offer cannot change one that passes, and the operator's authority
// to serve the model is its serving grant from the deployment's serving root, checked here too.
import { base64ToBytes, base58ToBytes, hexToBytes, textBytes, u64le } from "../encoding";
import { genesisHash, programId, programAddress } from "../pool5-deployment";
import { serveRoot } from "../site";
import { VaultWasm } from "../vault";
import { base58, checkGenesis, rpc, type Context } from "./funding-chain";

/** The fields of an accepted offer (`SignedServiceOffer::describe_json`). */
export type VerifiedOffer = {
  format: "DRGOFFR1";
  program_id: string;
  cluster_genesis: string;
  operator: string;
  model_id: number;
  model_root: string;
  model_sha256: string;
  endpoint: string;
  endpoints: { kind: number; url?: string; hex?: string }[];
  settlement: "solana-pool5" | "ethereum";
  pool: string;
  asset: string;
  chain_id?: number;
  worker?: string;
  p12?: string;
  early_ticks?: number;
  worker_owner: string;
  unit_price: string;
  max_ticks: number;
  ticks_per_token: number;
  worker_ed448_pk: string;
  worker_mldsa44_hash: string;
  issued_unix_s: number;
  expires_unix_s: number;
};

type Account = { owner: string; executable: boolean; data: [string, string] } | null;

let vault: Promise<VaultWasm> | undefined;

/** The vault module the offer checks run in, loaded once per page. */
export function offerVault(): Promise<VaultWasm> {
  return (vault ??= VaultWasm.load());
}

function registryData(account: Account | undefined): Uint8Array {
  if (!account || account.owner !== programId() || account.executable !== false || account.data?.[1] !== "base64")
    return new Uint8Array(0);
  return base64ToBytes(account.data[0]);
}

/** Accept the hex offer and serving grant of a `ready` worker report, or throw the reason it is refused. */
export async function verifyOffer(offerHex: string, grantHex: string, signal: AbortSignal): Promise<VerifiedOffer> {
  const wire = hexToBytes(offerHex);
  const serving = { grant: hexToBytes(grantHex), root: hexToBytes(serveRoot()) };
  const wasm = await offerVault();
  const { operator, modelId } = await wasm.offerSubject(wire);
  await checkGenesis(signal);
  const addresses = [
    programAddress(programId(), textBytes("config")),
    programAddress(programId(), textBytes("nodeid"), operator),
    programAddress(programId(), textBytes("operator"), operator),
    programAddress(programId(), textBytes("model"), u64le(modelId)),
    programAddress(programId(), textBytes("endpoint"), operator),
  ].map(base58);
  const read = await rpc<Context<Account[]>>("getMultipleAccounts",
    [addresses, { commitment: "confirmed", encoding: "base64" }], signal);
  if (read?.value?.length !== addresses.length) throw Error("Incomplete Devnet response.");
  const [config, identity, bond, model, endpoint] = read.value.map(registryData) as
    [Uint8Array, Uint8Array, Uint8Array, Uint8Array, Uint8Array];
  const json = await wasm.verifyOffer(wire, base58ToBytes(programId()), base58ToBytes(genesisHash()),
    { config, identity, bond, model, endpoint }, serving, Math.floor(Date.now() / 1000));
  return JSON.parse(json) as VerifiedOffer;
}
