// The deployment this page talks to, fixed when the site is built from one
// network description (see `siteDeployment` in vite.config.ts). A build
// without a Solana or Ethereum section has no wallet, buyer or activity for
// that chain, and the page says so instead of reaching a default.
import site from "virtual:dregg-site";

export type SolanaDeployment = {
  cluster: string; rpc: string; genesis: string; program: string; verifier: string; pool_id: string;
  deployed_slot?: number; program_sha256?: string; verifier_sha256?: string; payword_vk?: string;
};
export type EthereumDeployment = {
  chain_id: number; name?: string; rpc?: string; vault: string; verifier: string; inference_escrow?: string;
  deployment_block?: number;
  /** SHA-256 of the served `ethereum-deployment.json`, computed by the build. */
  record_sha256: string;
};
export type Site = {
  network: string;
  deployment?: { id?: string; created?: string; ethereum_created?: string };
  solana?: SolanaDeployment;
  ethereum?: EthereumDeployment;
};

export const SITE: Site = site;
/** A build for one machine: its services listen on loopback, not on the public demo. */
export const LOCAL = site.network === "local";

export function solanaDeployment(): SolanaDeployment {
  if (!site.solana) throw new Error("This build talks to no Solana deployment.");
  return site.solana;
}

export function ethereumDeployment(): EthereumDeployment {
  if (!site.ethereum) throw new Error("This build talks to no Ethereum deployment.");
  return site.ethereum;
}

const clusterNames: Record<string, string> = { devnet: "Solana Devnet", testnet: "Solana Testnet", "mainnet-beta": "Solana" };
const chainNames: Record<number, string> = { 1: "Ethereum", 11155111: "Ethereum Sepolia", 31337: "Local Anvil" };

export function solanaName(): string {
  const cluster = site.solana?.cluster;
  return cluster ? clusterNames[cluster] ?? "Solana (" + cluster + ")" : "No Solana deployment";
}

export function ethereumName(chainId = site.ethereum?.chain_id): string {
  return chainId === undefined ? "No Ethereum deployment" : chainNames[chainId] ?? "Ethereum chain " + chainId;
}

function cluster(): string {
  const { cluster, rpc } = solanaDeployment();
  if (cluster === "mainnet-beta") return "";
  if (cluster === "devnet" || cluster === "testnet") return "?cluster=" + cluster;
  return "?cluster=custom&customUrl=" + encodeURIComponent(rpc);
}

export function solanaTransactionUrl(signature: string): string {
  return "https://explorer.solana.com/tx/" + encodeURIComponent(signature) + cluster();
}

export function solanaAddressUrl(address: string): string {
  return "https://explorer.solana.com/address/" + encodeURIComponent(address) + cluster();
}

const scanners: Record<number, string> = { 1: "https://etherscan.io/", 11155111: "https://sepolia.etherscan.io/" };

/** A block explorer link for a transaction or address, or undefined on a chain without one. */
export function ethereumScanUrl(kind: "tx" | "address", id: string, chainId = site.ethereum?.chain_id): string | undefined {
  const base = chainId === undefined ? undefined : scanners[chainId];
  return base && base + kind + "/" + encodeURIComponent(id);
}
