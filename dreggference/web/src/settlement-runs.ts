// Adapters for public, measured captures only. No verifier or wallet dependency.
import staged from "./evm-capital.json";
import direct from "../../../docs/notes/direct-p3-payment.json";

export const phases = ["Transfer", "Publish root", "Withdrawal"] as const;
export type Phase = typeof phases[number];
type StorageRow = typeof staged.rows[number];
export type Call = {
  phase: Phase;
  action: string;
  gas: number;
  bytes: number;
  storage?: StorageRow;
};
export interface Run {
  id: string;
  name: string;
  profile: string;
  calls: Call[];
  proofs: number[];
  times?: [number, number];
  setup?: number;
  capture: string;
  data: unknown;
}

export const limit = 2 ** 24;
if (direct.chain !== "local Osaka Anvil (31337)" || direct.scheme !== "DWWP3N01" ||
    staged.tier !== "Everyday80" || staged.proofBytes.length !== 2 ||
    staged.rows.length !== 19 || staged.rows.some((r, i) =>
      r.phase !== phases[i < 9 ? 0 : i === 9 ? 1 : 2])) {
  throw new Error("Unexpected settlement capture or staged call order");
}
export function sum(calls: Call[], key: "bytes" | "gas" = "gas") {
  return calls.reduce((total, c) => total + c[key], 0);
}

const suffix = ["Bind proof", "Build basis", "Check projection", "Verify opening and spend"];
const baseline: Run = {
  id: "staged", name: "Staged", profile: staged.tier, proofs: staged.proofBytes,
  calls: phases.flatMap(phase => staged.rows.filter(r => r.phase === phase).map((r, i, group) => ({
    phase, gas: r.gas, bytes: r.bytes, storage: r,
    action: phase === "Publish root" ? "commitRoot" : i === 0 ? "Prepare" :
      suffix[i - group.length + suffix.length] ?? "Arithmetic page " + (i + 1),
  }))),
  data: staged, capture: "evm-capital.json",
};

type DirectRecord = typeof direct.runs[keyof typeof direct.runs];
export function directRun(id: string, record: DirectRecord): Run {
  const { rate, folded, receipt: r, verifier_setup: setup } = record;
  const pub = r.publicationWire;
  if (!r.settled || r.conditional || r.paidWei !== 150 || r.tier !== "DirectP3Lab" ||
      pub.method !== "commitRoot()" || pub.gas !== r.publication || pub.bytes !== 4) {
    throw new Error("Expected a complete direct 150 wei payment and exit");
  }
  function spend(phase: "Transfer" | "Withdrawal", s: DirectRecord["receipt"]["transfer"]): Call[] {
    const group = s.wire.map((w, i) => ({
      phase, gas: w.gas, bytes: w.bytes,
      action: folded ? "Verify and spend" : i === 0 ? "Start verification" : "Finish and spend",
    }));
    if (!s.directP3 || s.folded !== folded || s.rate !== rate || group.length !== (folded ? 1 : 2) ||
        group.length !== s.transactions || sum(group) !== s.gas || sum(group, "bytes") !== s.bytes ||
        !Number.isFinite(s.proofMs) || s.proofMs <= 0) throw new Error("Inconsistent direct spend");
    return group;
  }
  const calls: Call[] = [
    ...spend("Transfer", r.transfer),
    { phase: "Publish root", action: "commitRoot", gas: pub.gas, bytes: pub.bytes },
    ...spend("Withdrawal", r.withdrawal),
  ];
  if (sum(calls) !== r.gas || r.proofBytes.length !== 2 || r.proofBytes[0] !== r.transfer.proofBytes ||
      r.proofBytes[1] !== r.withdrawal.proofBytes ||
      r.proofBytes.some(n => !Number.isSafeInteger(n) || n <= 0) ||
      calls.some(c => !Number.isSafeInteger(c.gas) || c.gas <= 0 || c.gas > limit ||
        !Number.isSafeInteger(c.bytes) || c.bytes <= 0)) {
    throw new Error("Inconsistent settlement totals");
  }
  return {
    id, name: folded ? "Folded · rate " + rate : "Unfolded · rate " + rate,
    profile: r.tier, calls, proofs: r.proofBytes, times: [r.transfer.proofMs, r.withdrawal.proofMs],
    ...(setup && {setup: setup.gas}), data: direct, capture: "direct-p3-payment.json",
  };
}

export const fast = directRun("browser", direct.runs.browser);
export const compact = directRun("higher-redundancy", direct.runs["higher-redundancy"]);
export const runs = [fast, compact, directRun("unfolded", direct.runs.unfolded), baseline];
