// Produced by scripts/rebuild-sepolia.mjs from public Sepolia transactions.
export type SepoliaSpan = {
  /** Absolute byte offset in the calldata, counting from the first selector byte. */
  offset: number;
  bytes: number;
  url: string;
  keccak256: string;
};

export type SepoliaStep = {
  kind: "deposit" | "transfer" | "publish" | "exit";
  tx: string;
  block: number;
  blockHash: string;
  timestamp: number;
  from: string;
  to: string;
  method: string;
  valueWei: string;
  gasUsed: number;
  effectiveGasPriceWei: string;
  feeWei: string;
  receiptUrl: string;
  calldataUrl: string;
  calldataBytes: number;
  calldataKeccak256: string;
  /** Root committed by the vault or used by the spend. */
  root: string;
  nullifiers: string[];
  /** Commitments actually appended, excluding empty cash-out slots. */
  commitments: string[];
  /** Exact proof input. The cash-out Delivery log zeros its three output slots. */
  statement?: SepoliaSpan;
  proof?: SepoliaSpan;
  memos: SepoliaSpan[];
  memoHash?: string;
  deliveryDigest?: string;
  recipient?: string;
  exitWei?: string;
};

export type SepoliaTrace = {
  chainId: number;
  profile: string;
  vault: string;
  verifier: string;
  scope: string;
  spendVkDigest: string;
  steps: SepoliaStep[];
};
