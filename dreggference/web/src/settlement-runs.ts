// Public measurements only. Keep full payments and standalone exits in
// different comparisons. They exercise different vaults and statements.
import staged from "./evm-capital.json";
import direct from "../../../docs/notes/direct-p3-payment.json";
import jaune from "../../../docs/notes/direct-p3-jaune.json";
import exits from "../../../docs/notes/p3-exit.json";

export const phases = ["Transfer", "Publish root", "Withdrawal"] as const;
export type Phase = typeof phases[number];
type StorageRow = typeof staged.rows[number];
type Exit = typeof exits.runs[number];
export type Call = {
  phase: Phase;
  action: string;
  gas: number;
  bytes: number;
  storage?: StorageRow;
  floor?: number;
  zeros?: number;
  hash?: string;
  selector?: string;
};
export interface Run {
  id: string;
  name: string;
  profile: string;
  calls: Call[];
  proofs: number[];
  times?: number[];
  setup?: number;
  exit?: Exit;
  capture: string;
  data: unknown;
}

export const limit = 2 ** 24;
const positive = (n: number) => Number.isSafeInteger(n) && n > 0;
if ([direct, jaune].some(d => d.chain !== "local Osaka Anvil (31337)" || d.scheme !== "DWWP3N01") ||
    jaune.plan_sha256 !== direct.plan_sha256 || jaune.plonky3 !== direct.plonky3 ||
    exits.chain !== "Local Osaka Anvil 31337" || exits.runs.length !== 4 ||
    staged.tier !== "Everyday80" || staged.proofBytes.length !== 2 ||
    staged.rows.length !== 19 || staged.rows.some((r, i) =>
      r.phase !== phases[i < 9 ? 0 : i === 9 ? 1 : 2] || !positive(r.gas) || r.gas > limit || !positive(r.bytes))) {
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
function validWire(w: {gas: number; bytes: number; zeros: number; floor: number}) {
  return positive(w.gas) && w.gas <= limit && positive(w.bytes) &&
    Number.isSafeInteger(w.zeros) && w.zeros >= 0 && w.zeros <= w.bytes &&
    w.floor === 21_000 + 10 * (4 * w.bytes - 3 * w.zeros) && w.gas >= w.floor;
}

export function directRun(id: string, record: DirectRecord, source: typeof jaune | typeof direct = direct): Run {
  const { rate, folded, receipt: r, verifier_setup: setup } = record;
  const pub = r.publicationWire;
  if (!r.settled || r.conditional || r.paidWei !== 150 || r.tier !== "DirectP3Lab" ||
      pub.method !== "commitRoot()" || pub.input !== "0xd34353c9" || pub.gas !== r.publication ||
      pub.bytes !== 4 || !validWire(pub) ||
      (setup && setup.directSetup.reduce((a,b) => a+b, 0) !== setup.gas)) {
    throw new Error("Expected a complete direct 150 wei payment and exit");
  }
  function spend(phase: "Transfer" | "Withdrawal", s: DirectRecord["receipt"]["transfer"]): Call[] {
    const group = s.wire.map((w, i) => ({
      phase, ...w,
      // Only the final call of each spend has a hash in the capture.
      ...(i === s.wire.length - 1 && {hash: s.hash}),
      action: folded ? "Verify and spend" : i === 0 ? "Start verification" : "Finish and spend",
    }));
    if (!s.directP3 || s.folded !== folded || s.rate !== rate || group.length !== (folded ? 1 : 2) ||
        !s.wire.every(validWire) || !/^0x[0-9a-f]{64}$/.test(s.hash) ||
        group.length !== s.transactions || sum(group) !== s.gas || sum(group, "bytes") !== s.bytes ||
        !Number.isFinite(s.proofMs) || s.proofMs <= 0) throw new Error("Inconsistent direct spend");
    return group;
  }
  const calls: Call[] = [
    ...spend("Transfer", r.transfer),
    { phase: "Publish root", action: "commitRoot", ...pub, selector: pub.input },
    ...spend("Withdrawal", r.withdrawal),
  ];
  if (sum(calls) !== r.gas || r.proofBytes.length !== 2 || r.proofBytes[0] !== r.transfer.proofBytes ||
      r.proofBytes[1] !== r.withdrawal.proofBytes || !r.proofBytes.every(positive)) {
    throw new Error("Inconsistent settlement totals");
  }
  const mode = "rank_check" in record && record.rank_check ? "Rank check" : folded ? "Folded" : "Unfolded";
  return {
    id, name: mode + ", rate " + rate, profile: r.tier, calls, proofs: r.proofBytes,
    times: [r.transfer.proofMs, r.withdrawal.proofMs],
    ...(setup && {setup: setup.gas}), data: source,
    capture: source === jaune ? "direct-p3-jaune.json" : "direct-p3-payment.json",
  };
}

export function exitRun(exit: Exit, index: number): Run {
  const { profile, browser, setup, gas, bytes, zeros, floor, inclusiveCallGas } = exit;
  const residual = gas - exit.intrinsic - inclusiveCallGas.air - inclusiveCallGas.pcs;
  if (profile !== (index < 2 ? "Exit1" : "Exit2") || exit.paidWei !== 739 ||
      !exit.historicalRoot || !validWire(exit) || !positive(browser.proofBytes) ||
      !positive(residual) || (exit.vaultAndCallGas !== undefined && residual !== exit.vaultAndCallGas) ||
      !Number.isFinite(browser.browserMs) || browser.browserMs <= 0) {
    throw new Error("Inconsistent standalone withdrawal");
  }
  const {vault, ...programs} = setup;
  return {
    id: profile.toLowerCase() + "-" + (index % 2 + 1),
    name: profile + ", run " + (index % 2 + 1), profile, exit,
    calls: [{phase:"Withdrawal", action:"Withdraw full note", gas, bytes, zeros, floor}],
    proofs: [browser.proofBytes], times: [browser.browserMs],
    setup: Object.values(programs).reduce((a,b) => a+b, 0),
    data: exits, capture: "p3-exit.json",
  };
}

const current = Object.entries(jaune.runs).map(([id, record]) => directRun(id, record, jaune));
export const fast = directRun("browser", direct.runs.browser);
const historical = [fast, directRun("higher-redundancy", direct.runs["higher-redundancy"]),
  directRun("unfolded", direct.runs.unfolded), baseline];
export const collections = [
  {name: "Payment + exit", scope: "150 wei payment, verifier compiled from Lean EvmDsl by Jaune", runs: current},
  {name: "Single exit", scope: "739 wei standalone withdrawal", runs: exits.runs.map(exitRun)},
  {name: "Archive", scope: "150 wei payment", runs: historical},
];
