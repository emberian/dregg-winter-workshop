import deployment from "../flows/eth-service-pins.json";
import model from "../flows/service-pins.json";
import { formatUnits } from "../encoding";

export type EthPins = typeof model & {
  chain_id: number;
  worker: string;
  p12: string;
  early_ticks?: 4;
};
export type EthDeployment = { service: EthPins; code_hash: string };
const address = /^0x[0-9a-f]{40}$/;
const digest = /^[0-9a-f]{64}$/;

// A deployment is installed with the site. Neither the URL nor a worker
// offer can supply a contract address, network, price or verification key.
type PinFile = { service?: Omit<EthPins, "early_ticks"> & { early_ticks?: number }; code_hash?: string };
function installed(config: PinFile): EthDeployment | undefined {
  const { service: s, code_hash } = config;
  if (!s || !code_hash || !/^0x[0-9a-f]{64}$/.test(code_hash) || !BigInt(code_hash) ||
      !((s.network === "ethereum-anvil" && s.chain_id === 31337) ||
        (s.network === "ethereum-sepolia" && s.chain_id === 11155111)) ||
      (s.early_ticks !== undefined && (s.early_ticks !== 4 || s.chain_id !== 11155111)) ||
      s.version !== 1 || s.endpoint !== "wss://fi-demo.dregg.pro/eth/bonsai" ||
      s.ticks_per_token !== 4 || s.max_ticks !== 16 || s.model !== model.model ||
      s.model_sha256 !== model.model_sha256 || s.asset !== "0".repeat(64) ||
      !/^[1-9][0-9]{0,74}$/.test(s.unit_price) ||
      ![s.worker, s.pool, s.p12].every(a => address.test(a) && BigInt(a)) ||
      ![s.worker_owner, s.worker_mldsa44_hash].every(v => digest.test(v) && BigInt("0x" + v)) ||
      !/^[0-9a-f]{114}$/.test(s.worker_ed448_pk) || !BigInt("0x" + s.worker_ed448_pk)) return;
  return { service: Object.freeze(s) as EthPins, code_hash };
}

export const ethDeployment = installed(deployment);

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
