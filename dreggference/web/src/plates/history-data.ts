import { createSignal } from "solid-js";
import { bytesToHex, concatBytes } from "../encoding";
import { paymentHistory } from "../flows/history-check";
import { frames } from "../flows/records";
import { offerObject, type Inspectable } from "../image";
import type { ProofPart } from "../proof-layout";

export const frameId = "history/32";
export const callId = (i: number) => frameId + "/call/" + (i + 1);
export const blockId = (i: number) => frameId + "/block/" + (i + 1);
export const treeId = (tree: number, level: number) => frameId + "/tree/" + tree + "/" + level;
export const groups = [
  { start: 0, count: 47, label: "Product", detail: "Coefficient of the packed χ product polynomial" },
  { start: 47, count: 20, label: "Packs", detail: "Ten rounds over 1,024 packs, two coefficients per round" },
  { start: 67, count: 33, label: "Positions", detail: "Eleven rounds over 2,048 positions, three coefficients per round" },
  { start: 100, count: 3, label: "Triple", detail: "Adjacent columns combined as T₀ + βT₁ + β²T₂" },
];
export const columns = 103, rows = 12, fieldBytes = 40;
const source = "Sheetpan · payment-32.ssp1 · 5817ee797";
const replay = "Local replay · payment.sembook";
const part = (start: number, end: number, label: string, detail: string, children?: ProofPart[]): ProofPart =>
  ({ start, end, label, detail, ...(children && { children }) });
const times = <T,>(n: number, f: (i: number) => T) => Array.from({ length: n }, (_, i) => f(i));
const digests = (start: number, count: number) => times(count, i =>
  part(start + i * 48, start + (i + 1) * 48, "Node " + i, "48-byte TurboSHAKE digest"));

// Only the SHA-pinned payment frame accepted by history-check.ts has these
// offsets. See dsig-binfield::BinPcsProof::to_bytes and GkrProof::all.
export const firstField = 404112;
export const fieldAt = (n: number) => firstField + fieldBytes * n;
export const roots = [168, 5376] as const;
function frameLayout(layout: ProofPart[]): ProofPart[] {
  const opening = [
    part(152, 168, "Opening length and tag", "400,456 bytes · SPO2"),
    part(168, 216, "Tree 0 root", "Commitment to the base-field stage"),
    part(216, 224, "Claim batch", "No separate claim batch"),
    part(224, 2792, "Ring switch", "One claim · 64 lane evaluations"),
    part(2792, 4560, "Sumcheck", "22 pairs of field coefficients"),
    part(4560, 5368, "Fold terms", "Ten pairs of inner products"),
    part(5368, 5424, "Tree 1 root", "One inner root · extension-field stage"),
    part(5424, 169312, "Final polynomial", "4,096 low coefficients and one high coefficient"),
    part(169312, 169320, "Stage count", "Two opened trees"),
    part(169320, 228720, "Tree 0 fibers", "116 groups of 64 base-field words"),
    part(228720, 228728, "Tree 0 extensions", "Empty"),
    part(228728, 290992, "Tree 0 siblings", "1,297 Merkle digests"),
    part(290992, 291000, "Tree 1 base words", "Empty"),
    part(291000, 360608, "Tree 1 fibers", "1,740 symbols plus 116 recovered by folding stage zero"),
    part(360608, 400600, "Tree 1 siblings", "833 Merkle digests"),
    part(400600, 400616, "Nonce and canopy count", "Grinding nonce · the two canopy vectors follow the coprocessor proofs"),
  ];
  const layers = times(rows, row => {
    const i = row * columns;
    return part(fieldAt(i), fieldAt(i + columns), "Round " + (23 - row), "Keccak-p · output claim to input claim",
      groups.map(group => {
        const base = i + group.start;
        return part(fieldAt(base), fieldAt(base + group.count), group.label, group.detail,
          times(group.count, j => part(fieldAt(base + j), fieldAt(base + j + 1),
            group.label + " " + j, group.detail + " · GF(2³²⁰)")));
      }));
  });
  const gkr = [
    part(404048, 404072, "Length and shape", "50,736-byte TurboSHAKE12 proof · 2¹⁴ instance slots"),
    part(404072, firstField, "Output claim", "One field value at the top of the reduction"),
    ...layers,
    part(fieldAt(columns * rows), 454752, "Input reduction", "15 rounds, two coefficients each"),
    part(454752, 454792, "Input claim", "Permutation input table evaluated at the final point"),
  ];
  return layout.map(p => {
    if (p.start === 152) return { ...p, children: opening };
    if (p.start === 404048) return { ...p, children: gkr };
    if (p.label.startsWith("Merkle canopy")) return { ...p, children: [
      part(p.start, p.start + 8, "Node count", "256 nodes eight levels below the root"),
      ...digests(p.start + 8, 256),
    ] };
    return p;
  });
}

function project({ book, frame, statement, check }: Awaited<ReturnType<typeof paymentHistory>>) {
  const result = check("original"), swapped = check("swap");
  const { blocks, steps, registration, initialAccount, initialHistory } = result;
  const { tip, genesis, key, size, canopies } = statement;
  const layout = frameLayout(statement.layout);
  const program = frameId + "/book", register = frameId + "/registration", comparison = frameId + "/order";
  const items: Inspectable[] = [{
    id: program, kind: "PaymentBook", title: "Two payment entries", bytes: book, source: "SemVM · payment.sembook",
    fields: { single: "pay_once · entry 0", pair: "pay_twice · entry 1", fee: 1, fuel: 2,
      effectiveHash: "TurboSHAKE12", lanes: "4 live calls per block" }, refs: { register },
  }, {
    id: register, kind: "Registration", title: "Pin the program and starting state", bytes: registration, source: replay,
    fields: { key, payer: 1_000_000, account: bytesToHex(initialAccount), history: bytesToHex(initialHistory), genesis },
    refs: { program, firstCall: callId(0), frame: frameId },
    layout: () => [
      part(0, 30, "Protocol", "PanZK/endpoint/registration/v1"),
      part(30, 98, "Application context", "Domain and fixed registration fields"),
      part(98, 130, "Initial account", "The starting balance and account parameters"),
      part(130, 131, "Mode", "Inductive registration"),
      part(131, 181, "Transition key", key),
      part(181, 229, "Program digest", "Digest of the original payment book"),
      part(229, 238, "Effective hash", "Domain 31 · 12 rounds"),
    ],
  }, {
    id: comparison, kind: "StatementReplay", title: "Exchange the first two calls", source: replay,
    fields: { original: tip, exchanged: swapped.tip, sameAccount: bytesToHex(result.frontier.slice(0,32)) === bytesToHex(swapped.frontier.slice(0,32)),
      sameEndpoint: swapped.match, payer: swapped.payer, received: swapped.received, fees: swapped.fees },
    bytes: swapped.frontier, refs: { frame: frameId, first: callId(0), second: callId(1) },
  }];
  for (const [i, step] of steps.entries()) {
    const { a, b, payer, received, fees, command, input, account, history, output } = step;
    items.push({
      id: callId(i), title: "Call " + (i + 1) + " · " + (b ? "pay_twice" : "pay_once"), kind: "PaymentCall", source: replay,
      fields: { entry: b ? 1 : 0, a, b, debit: a + b + (b ? 2 : 1), payer, received, fees, input,
        account: bytesToHex(account), history: bytesToHex(history), output },
      refs: { prior: i === 0 ? register : callId(i-1), block: blockId(i >> 2), program,
        ...(i < 31 ? { next: callId(i + 1) } : { frame: frameId }) },
      bytes: command, layout: () => ["Entry", "First amount", "Second amount", "Fuel"].map((label, j) =>
        part(8*j, 8*(j+1), label, [b ? "pay_twice" : "pay_once", String(a), String(b), "2"][j]!)),
    });
  }
  for (const [i, totals] of blocks.entries()) {
    const last = steps[4*i + 3]!;
    items.push({
      id: blockId(i), kind: "PublicFrontier", title: "Issuer " + (i + 1) + " · after " + (4*i+4) + " calls", source: replay,
      fields: { ...totals, endpoint: last.output, proofBytes: frames[i]!, frameCapacity: frame.length, physicalSlots: 64 * (i + 1) },
      bytes: concatBytes(last.account, last.history),
      layout: () => [part(0,32,"Account",bytesToHex(last.account)), part(32,64,"Ordered history",bytesToHex(last.history))],
      refs: { prior: i === 0 ? register : blockId(i - 1),
        ...Object.fromEntries(times(4, j => ["Call " + (4*i+j+1), callId(4*i+j)])),
        ...(i < 7 ? { next: blockId(i + 1) } : { frame: frameId }) },
    });
  }
  for (const [tree, canopy] of canopies.entries()) {
    for (const [level, bytes] of canopy.levels.entries()) {
      items.push({
        id: treeId(tree, level), kind: "MerkleLevel", title: "Tree " + tree + " · " + (level === 8 ? "root" : (bytes.length / 48) + " nodes"),
        source: level === 0 ? source : "Local canopy reconstruction · TurboSHAKE, domain 0x1b",
        bytes, fields: { level: canopy.height - 8 + level, nodes: bytes.length / 48, root: canopy.root },
        refs: { ...(level > 0 && { children: treeId(tree, level-1) }),
          ...(level < 8 && { parents: treeId(tree, level+1) }), frame: frameId },
        layout: () => digests(0, bytes.length / 48),
      });
    }
  }
  const report = (verified:typeof result):Inspectable => ({
    id: frameId + "/replay", kind: "StatementReplay", title: "Both endpoints match", source: replay,
    fields: { genesis: verified.genesis, tip: verified.tip, ...verified.blocks.at(-1)! }, refs: { frame: frameId },
  });
  items.push(report(result));
  const root: Inspectable = {
    id: frameId, kind: "SheetpanFrame", title: "32 calls · final payment proof", source, state: "archived",
    bytes: frame, layout: () => layout,
    fields: { protocol: "SSP1 · transparent recursion", proofBytes: size, transfers: result.fees, payment: result.received,
      fees: result.fees, payer: result.payer, genesis, tip, key, "frame SHA-256": statement.frameHash,
      browser: "Statement replay, frame fingerprint and two Merkle roots",
      native: "Recursive verification · 20 ms after key setup in the recorded run" },
    refs: { program, registration: register, first: blockId(0), frontier: blockId(7), comparison,
      replay: frameId + "/replay", tree0: treeId(0,0), tree1: treeId(1,0) },
    actions: [{ name: "Replay 32 calls", run: () => report(check("original")) }],
  };
  for (const item of items) offerObject(item);
  offerObject(root);
  return { root, result, swapped, frame, statement, layout };
}

export type History = ReturnType<typeof project>;
const [historyData, setHistory] = createSignal<History>();
export { historyData };
let loading: Promise<Inspectable> | undefined;
export async function counter(): Promise<Inspectable> {
  if (!loading) loading = paymentHistory().then(data => setHistory(project(data)).root)
    .catch(error => { loading = undefined; throw error; });
  return loading;
}
