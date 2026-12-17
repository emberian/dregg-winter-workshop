// A report belongs to ONE captured experiment. Never join a mainnet
// signing root and a local settlement, even when shown on the same page.
export const captures = {
  paid: {
    title: "SOL escrow · Private test",
    name: "paid.bin",
    mode: 1,
    chain: "Private Fulu → Osaka → Solana",
    summary: "Follow a signed checkpoint through a vault receipt, a published note and a solver payment.",
    scope: "The verifier pins a private committee and this order’s opening account. The Solana balances come from the recorded test VM, without an independent bank proof.",
    steps: ["Test committee", "Vault receipt", "Recorded VM balances"],
  },
  mainnet: {
    title: "Ethereum mainnet · Historical",
    name: "mainnet.json",
    mode: 0,
    chain: "Ethereum · Fulu",
    summary: "Start at the retained beacon root, change committees and open a transaction in the finalized history.",
    scope: "The verifier starts at a built-in beacon root and assumes registered keys and Ethereum consensus. This transfer is historical and unrelated to a workshop payout.",
    steps: ["Committee handoff", "Finalized block", "Transfer receipt"],
  },
  bank: {
    title: "Solana banks · Private test",
    name: "run10.bin",
    mode: 2,
    chain: "Agave 4.5 · Run 10",
    summary: "Rebuild two frozen banks and recover the three account records used by the Ethereum settlement test.",
    scope: "The verifier pins one local voter, the funded orders and the approved program. This assumes account-hash binding. EVM payments are compared with archived results.",
    steps: ["Votor certificates", "Bank changes", "Settlement records"],
  },
} as const;
export type Capture = keyof typeof captures;

type Ethereum = {
  checkpoint: { slot: number; beaconRoot: string; observedSlot: number };
  updates: { finalizedSlot: number; participants: number; memberCount: number; beaconRoot: string; attestedSlot: number; bitmap: string }[];
  execution: { blockNumber: number; blockHash: string };
  transfer: { blockNumber: number; transactionHash: string; recipient: string; valueWei: string; index: number };
};
type Escrow = {
  vault: string; code_hash: string; opening_hash: string; record: string;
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
export type Check = { report: Ethereum | Escrow | Banks; digest: string; wasmDigest: string; signatures: number; bytes: number };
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
        n(first.participants) + " / 512 signed. The attested state at slot " + n(first.attestedSlot) + " commits to the next committee.",
        n(last.participants) + " / 512 signed. Slot " + n(last.attestedSlot) + " attests to finalized slot " + n(last.finalizedSlot) + ".",
        "Block " + n(r.execution.blockNumber) + " links to block " + n(r.transfer.blockNumber) +
          ". The transaction at index " + r.transfer.index + " succeeded there.",
      ],
      anchors: [["Initial slot", n(r.checkpoint.slot)], ["Initial beacon root · built into verifier", r.checkpoint.beaconRoot],
        ["Observation ceiling", n(r.checkpoint.observedSlot)]],
      details: [["Handoff · finalized slot", n(first.finalizedSlot)], ["Finalized beacon", last.beaconRoot], ["Execution hash", r.execution.blockHash],
        ["Transaction", "0x" + r.transfer.transactionHash], ["Recipient", "0x" + r.transfer.recipient]],
    };
  }
  if ("solver" in r) return {
    verdict: n(r.delivered_wei) + " wei verified · " + units(r.paid_lamports, 9) + " SOL in test VM records",
    steps: [
      n(r.participants) + " / 512 signed. The head advanced from slot " + n(r.prior_slot) + " to " + n(r.finalized_slot) + ".",
      n(r.delivered_wei) + " wei delivered against a " + n(r.minimum_wei) + " wei minimum, " +
        n(r.expiry - r.timestamp) + " seconds before expiry.",
      n(r.escrow_before) + " → " + n(r.escrow_after) + " lamports. The VM recorded a solver credit of " + n(r.paid_lamports) + ".",
    ],
    anchors: [["Prior beacon · built into verifier", r.prior_beacon], ["Opening account · SHA-256", r.opening_hash], ["Order intent", r.intent], ["Vault", r.vault], ["Vault code", r.code_hash]],
    details: [["Finalized beacon", r.finalized_beacon], ["Execution hash", r.block_hash], ["Solver", r.solver], ["Adapter record", r.record]],
  };
  const [credit, expire] = r.banks;
  if (!credit || !expire) throw Error("Missing bank");
  const details: Pair[] = [];
  for (const bank of r.banks) details.push(["Bank · slot " + bank.slot, bank.bank]);
  const outcomes = r.records.map((record, i) => {
    const label = record.outcome === "fill" ? "Fill" : "Expiry " + i;
    details.push([label + " · escrow", units(record.wei, 18) + " test ETH"], [label + " · marker", record.marker], [label + " · root", record.root],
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
    anchors: [["Genesis · built into verifier", r.genesis], ["Enrolled voter", r.key], ["Shred version", String(r.version)], ["Program", r.program], ["ELF · SHA-256", r.elf]],
    details,
  };
}
