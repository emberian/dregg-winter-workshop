// A report belongs to ONE captured experiment. Never join a mainnet
// signing root and a local settlement, even when shown on the same page.
export const captures = {
  paid: {
    title: "SOL escrow · Private test",
    name: "paid.bin",
    mode: 1,
    chain: "Private Fulu → Osaka → Solana",
    summary: "Follow a signed checkpoint through a vault receipt, a published note and a solver payment.",
    scope: "Separate 90-wei minimum order. The committee is a test fixture. Solana balances are recorded VM reads.",
    steps: ["Test committee", "Vault receipt", "Escrow payout"],
  },
  mainnet: {
    title: "Ethereum mainnet · Historical",
    name: "mainnet.json",
    mode: 0,
    chain: "Ethereum · Fulu",
    summary: "Start at the retained beacon root, change committees and open a transaction in the finalized history.",
    scope: "This historical transfer is separate from the workshop orders. It assumes the initial beacon root, registered keys and Ethereum consensus.",
    steps: ["Committee handoff", "Finalized block", "Transfer receipt"],
  },
  bank: {
    title: "Solana banks · Private test",
    name: "run10.bin",
    mode: 2,
    chain: "Agave 4.5 · Run 10",
    summary: "Rebuild two frozen banks and recover the three account records used by the Ethereum settlement test.",
    scope: "Separate one-validator ledger. Assumes its enrolled voter, program and account-hash binding. The EVM results are archived observations.",
    steps: ["Votor certificates", "Bank changes", "Settlement records"],
  },
} as const;
export type Capture = keyof typeof captures;

type Ethereum = {
  checkpoint: { slot: number; beaconRoot: string; observedSlot: number };
  updates: { finalizedSlot: number; participants: number; memberCount: number; beaconRoot: string; attestedSlot: number }[];
  execution: { blockNumber: number; blockHash: string };
  transfer: { blockNumber: number; transactionHash: string; recipient: string; valueWei: string; index: number };
};
type Escrow = {
  prior_slot: number; finalized_slot: number; prior_beacon: string; finalized_beacon: string;
  participants: number; block_hash: string; minimum_wei: number; delivered_wei: number;
  timestamp: number; expiry: number; solver: string; intent: string; escrow_before: number;
  escrow_after: number; paid_lamports: number;
};
type Banks = {
  genesis: string; key: string; version: number; program: string; elf: string;
  banks: { slot: number; bank: string; changes: number; elfBytes: number }[];
  records: { slot: number; outcome: string; marker: string; intent: string; record: string; root: string; wei: string }[];
};
export type Check = { report: Ethereum | Escrow | Banks; digest: string; signatures: number; bytes: number };
type Pair = [string, string];
type Reading = { verdict: string; steps: string[]; anchors: Pair[]; details: Pair[] };
const n = (value: number) => value.toLocaleString("en-US");
function units(amount: string | number, places: number) {
  const s = String(amount).padStart(places + 1, "0");
  return s.slice(0, -places) + ("." + s.slice(-places)).replace(/0+$/, "").replace(/\.$/, "");
}

export function reading({ report: r }: Check): Reading {
  if ("transfer" in r) {
    const [first, last] = r.updates;
    if (!first || !last) throw Error("Missing committee transition");
    return {
      verdict: units(r.transfer.valueWei, 18) + " ETH in finalized history",
      steps: [
        n(first.participants) + " / 512 signed. The next committee opened at slot " + n(first.finalizedSlot) + ".",
        n(last.participants) + " / 512 signed. Slot " + n(last.attestedSlot) + " attests to finalized slot " + n(last.finalizedSlot) + ".",
        "Block " + n(r.execution.blockNumber) + " links to block " + n(r.transfer.blockNumber) +
          ". Transaction " + r.transfer.index + " succeeded there.",
      ],
      anchors: [["Initial slot", n(r.checkpoint.slot)], ["Initial beacon root", r.checkpoint.beaconRoot],
        ["Observation ceiling", n(r.checkpoint.observedSlot)]],
      details: [["Finalized beacon", last.beaconRoot], ["Execution hash", r.execution.blockHash],
        ["Transaction", "0x" + r.transfer.transactionHash], ["Recipient", "0x" + r.transfer.recipient]],
    };
  }
  if ("solver" in r) return {
    verdict: units(r.paid_lamports, 9) + " SOL payout matches the recorded escrow",
    steps: [
      n(r.participants) + " / 512 signed. The head advanced from slot " + n(r.prior_slot) + " to " + n(r.finalized_slot) + ".",
      n(r.delivered_wei) + " wei delivered against a " + n(r.minimum_wei) + " wei minimum, " +
        n(r.expiry - r.timestamp) + " seconds before expiry.",
      n(r.escrow_before) + " → " + n(r.escrow_after) + " lamports. The solver’s balance rose by " + n(r.paid_lamports) + ".",
    ],
    anchors: [["Prior beacon", r.prior_beacon], ["Order intent", r.intent]],
    details: [["Finalized beacon", r.finalized_beacon], ["Execution hash", r.block_hash], ["Solver", r.solver]],
  };
  const [credit, expire] = r.banks;
  if (!credit || !expire) throw Error("Missing bank");
  const details: Pair[] = [["Program", r.program], ["ELF · SHA-256", r.elf]];
  for (const bank of r.banks) details.push(["Bank · slot " + bank.slot, bank.bank]);
  const outcomes = r.records.map((record, i) => {
    const label = record.outcome === "fill" ? "Fill" : "Expiry " + i;
    details.push([label + " · marker", record.marker], [label + " · root", record.root],
      [label + " · " + record.record.length / 2 + " bytes", record.record]);
    return label;
  });
  return {
    verdict: n(r.records.length) + " records match the archived EVM inputs",
    steps: [
      "One enrolled voter signed both targets. Slot " + expire.slot + " includes slot " + credit.slot + " in its history.",
      n(credit.changes) + " and " + n(expire.changes) + " changed accounts. Both banks open the same " +
        n(credit.elfBytes) + "-byte program.",
      outcomes.join(" · ") + ". Each opening binds a separate funded order and its own marker.",
    ],
    anchors: [["Genesis", r.genesis], ["Enrolled voter", r.key], ["Shred version", String(r.version)]],
    details,
  };
}
