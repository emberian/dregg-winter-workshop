import deployment from "../flows/eth-service-pins.json";
import model from "../flows/service-pins.json";
import { formatUnits } from "../encoding";

/**
 * The Ethereum terms an installed buyer pays on: chain, voucher kernel, model and price. Each
 * operator has its own escrow; the escrow, the worker address that signs its vouchers and the
 * payee come from the operator's signed offer, which the registry confirms.
 */
export type EthPins = Omit<typeof model, "pool" | "network"> & {
  network: "ethereum-anvil" | "ethereum-sepolia";
  chain_id: number;
  p12: string;
  early_ticks?: 4;
};
/**
 * The code every operator's escrow must have (the deployment's `escrowCode`): keccak256 of its
 * runtime with each immutable `[start, length]` range zeroed.
 */
export type EscrowCode = { masked_hash: string; immutables: readonly (readonly [number, number])[] };
export type EthDeployment = { service: EthPins; escrow_code: EscrowCode };
const address = /^0x[0-9a-f]{40}$/;

// A deployment is installed with the site. Neither the URL nor a worker offer can supply the
// network, kernel, price or escrow code. A build whose pins carry no escrow code (no Ethereum
// deployment has written one) has no Ethereum buyer.
type PinFile = {
  service?: Omit<EthPins, "early_ticks" | "network"> & { network: string; early_ticks?: number };
  escrow_code?: { masked_hash: string; immutables: number[][] };
};
function installed(config: PinFile): EthDeployment | undefined {
  const { service: s, escrow_code: code } = config;
  if (!s || !code || !/^0x[0-9a-f]{64}$/.test(code.masked_hash) || !BigInt(code.masked_hash) ||
      !Array.isArray(code.immutables) || code.immutables.length > 16 ||
      !code.immutables.every(r => r.length === 2 && r.every(n => Number.isSafeInteger(n) && n >= 0) && r[1]! > 0) ||
      !((s.network === "ethereum-anvil" && s.chain_id === 31337) ||
        (s.network === "ethereum-sepolia" && s.chain_id === 11155111)) ||
      (s.early_ticks !== undefined && (s.early_ticks !== 4 || s.chain_id !== 11155111)) ||
      s.version !== 2 ||
      s.ticks_per_token !== 4 || s.max_ticks !== 16 || s.model !== model.model ||
      s.model_sha256 !== model.model_sha256 || s.asset !== "0".repeat(64) ||
      !/^[1-9][0-9]{0,74}$/.test(s.unit_price) || !address.test(s.p12) || !BigInt(s.p12)) return;
  const immutables = Object.freeze(code.immutables.map(([start, length]) => Object.freeze([start!, length!] as const)));
  return {
    service: Object.freeze(s) as EthPins,
    escrow_code: Object.freeze({ masked_hash: code.masked_hash, immutables }),
  };
}

export const ethDeployment = installed(deployment as PinFile);

// A one-token order only. A tail lease of a larger order remains subject
// to the normal safe-head check, even if its last deposit covers four ticks.
export function allowsInclusion(service: EthPins, tokens: number, offset = 0) {
  return service.chain_id === 11155111 && service.early_ticks === 4 && tokens === 1 && offset === 0;
}

export function ethNetwork(s: EthPins) {
  return s.chain_id === 31337 ? "Ethereum · Anvil" : "Ethereum Sepolia";
}

export function ethAmount(wei: bigint) {
  return wei < 1_000_000_000n ? wei.toLocaleString("en-US") + " wei" : formatUnits(wei, 18) + " ETH";
}
