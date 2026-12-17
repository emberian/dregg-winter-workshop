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
  sepolia: {
    title: "Ethereum Sepolia · Captured 2026-12-17",
    name: "sepolia-2026-12-17.json",
    mode: 0,
    chain: "Ethereum Sepolia · Gloas",
    summary: "Start at the beacon root you trust and follow the sync committee to a finalized execution block.",
    scope: "You supply the starting beacon root, its slot and the time of the check. The verifier assumes the sync committee and Ethereum consensus. Paste a newer bootstrap and finality update from any beacon node to check today's head.",
    steps: ["Starting committee", "Signed finality", "Finalized block"],
    anchor: { network: "sepolia", beaconRoot: "a2949c336ef7afdec35c5856885977562dfc569fd57184915bb1c72c1fef15f9", slot: 11812896, observedAt: 1797497691 },
  },
  mainnet: {
    title: "Ethereum mainnet · Historical",
    name: "mainnet.json",
    mode: 0,
    chain: "Ethereum · Fulu",
    summary: "Start at the beacon root you trust, change committees and reach a finalized execution block.",
    scope: "You supply the starting beacon root, its slot and the time of the check. The values filled in are those of this historical capture. The verifier assumes registered keys and Ethereum consensus.",
    steps: ["Committee handoff", "Signed finality", "Finalized block"],
    anchor: { network: "mainnet", beaconRoot: "173df03aed0a96410ca4008cfd5b571d7ec951c0fe5ebbf6bd1fc63f8e0b4e44", slot: 15867904, observedAt: 1797376583 },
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

export type Anchor = { network: "sepolia" | "mainnet"; beaconRoot: string; slot: number; observedAt: number };
type Ethereum = {
  profile: string;
  checkpoint: { slot: number; beaconRoot: string; observedSlot: number; window: number; forkSlot: number; version: string; genesis: string };
  updates: { finalizedSlot: number; participants: number; memberCount: number; beaconRoot: string; attestedSlot: number; bitmap: string }[];
  execution: { blockNumber: number | null; blockHash: string };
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
  if ("updates" in r) {
    const last = r.updates[r.updates.length - 1];
    if (!last) throw Error("Missing finality update");
    const first = r.updates.length > 1 ? r.updates[0]! : undefined;
    const block = r.execution.blockNumber === null ? "the execution block" : "block " + n(r.execution.blockNumber);
    return {
      verdict: "Finalized slot " + n(last.finalizedSlot) + " · " + n(last.participants) + " / 512 signed",
      steps: [
        first ? n(first.participants) + " / 512 signed. The attested state at slot " + n(first.attestedSlot) + " commits to the next committee."
          : "The starting state at slot " + n(r.checkpoint.slot) + " opens the committee that signed.",
        n(last.participants) + " / 512 signed. Slot " + n(last.attestedSlot) + " attests to finalized slot " + n(last.finalizedSlot) + ".",
        "The finalized beacon block commits to " + block + " " + r.execution.blockHash.slice(0, 16) + "…",
      ],
      anchors: [["Network · fork", r.profile + " · version " + r.checkpoint.version], ["Starting slot · you supplied", n(r.checkpoint.slot)],
        ["Starting beacon root · you supplied", r.checkpoint.beaconRoot], ["Observation slot · from your date", n(r.checkpoint.observedSlot)],
        ["Trust window · slots", n(r.checkpoint.window)], ["Signing fork from slot", n(r.checkpoint.forkSlot)], ["Genesis validators root", r.checkpoint.genesis]],
      details: [...(first ? [["Handoff · finalized slot", n(first.finalizedSlot)] as Pair] : []), ["Finalized beacon", last.beaconRoot], ["Execution hash", r.execution.blockHash]],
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
