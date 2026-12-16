import { keccak_256 } from "@noble/hashes/sha3.js";
import { bytesToHex, concatBytes, hexToBytes, textBytes, u32le, u64le } from "./encoding";

/** Half-open byte ranges, absolute within the object passed to the decoder. */
export type ProofPart = {
  start: number;
  end: number;
  label: string;
  detail: string;
  children?: ProofPart[];
  /** Sorted leaf indices at this BaseFold stage, including fully reused leaves. */
  queries?: readonly number[];
  /** Tree coordinate of a leaf, path level or sibling node. */
  index?: number;
};

function group(label: string, detail: string, children: ProofPart[]): ProofPart {
  return { label, detail, start: children[0]!.start, end: children.at(-1)!.end, children };
}

// dreggference-wire::{pool5_payword,pool5,pool5_joinsplit,coreceipt_flash}::public_words.
// Each commitment, address or digest occupies four consecutive 64-bit words.
type Field = [label: string, words: 1 | 4, meanings?: string[]];
const common: Field[] = [["Pool root", 4], ["Pool scope", 4]];
const pair: Field[] = [...common, ["Nullifier 1", 4], ["Nullifier 2", 4],
  ["Output commitment 1", 4], ["Output commitment 2", 4]];
const schemas: Record<number, Field[]> = {
  26: [...common, ["Channel nullifier", 4], ["Payee proceeds", 4], ["Payer refund", 4],
    ["Expiry slot", 1], ["Settlement mode", 1, ["Earned ticks", "Refund"]], ["Binding", 4]],
  37: [...pair, ["Output commitment 3", 4], ["Public asset", 4], ["Public output", 1], ["Binding", 4]],
  42: [...pair, ["Public asset", 4], ["Public withdrawal", 1], ["Relay fee", 1],
    ["Relayer and recipient binding", 4], ["POI link 1", 4], ["POI link 2", 4]],
  50: [...common, ["Order nullifier", 4], ["Application tag", 4], ["Sell mint", 4],
    ["Action", 1, ["Fill", "Cancel", "Reclaim"]], ["Remaining before action", 1], ["Output amount", 1],
    ["Remainder or refund", 4], ["Bus schema", 1], ["Buy mint", 4], ["Minimum buy", 1],
    ["Delivered", 1], ["Receive precommitment", 4], ["Proceeds commitment", 4],
    ["Bus port commitment", 4], ["Binding", 4]],
};

const view = (bytes: Uint8Array) => new DataView(bytes.buffer, bytes.byteOffset, bytes.length);
const hash = (...parts: Uint8Array[]) => keccak_256(concatBytes(...parts));
const startsWith = (bytes: Uint8Array, magic: string) => textBytes(magic).every((b, i) => bytes[i] === b);

/** Pool5 public words, either packed values or the exact indexed public_io block. */
export function statementLayout(bytes: Uint8Array, base = 0): ProofPart[] {
  const data = view(bytes);
  const indexed = !schemas[bytes.length / 8];
  const count = indexed && bytes.length >= 2 ? data.getUint16(0, true) : bytes.length / 8;
  const fields = schemas[count];
  if (!fields || (indexed && bytes.length !== 2 + 10 * count)) throw Error("Unknown Pool5 statement layout");
  const parts: ProofPart[] = [];
  if (indexed) parts.push({ start: base, end: base + 2, label: "Word count", detail: `${count} indexed words` });
  let i = 0;
  for (const [label, width, meanings] of fields) {
    const values = [];
    const words = [];
    for (let j = 0; j < width; j++, i++) {
      const at = indexed ? 2 + 10 * i : 8 * i;
      if (indexed && data.getUint16(at, true) !== i) throw Error(`Expected Pool5 word index ${i}`);
      const pos = indexed ? at + 2 : at;
      const value = data.getBigUint64(pos, true);
      values.push(bytes.subarray(pos, pos + 8));
      const meaning = meanings?.[Number(value)];
      words.push({ start: base + at, end: base + pos + 8, label: `Word ${i}`,
        detail: `${meaning ? meaning + " · " : ""}${value} · ${indexed ? "16-bit index and " : ""}64-bit value, little endian` });
    }
    if (width === 1) parts.push({ ...words[0]!, label, detail: `Word ${i - 1} · ${words[0]!.detail}` });
    else parts.push(group(label, bytesToHex(concatBytes(...values)), words));
  }
  return parts;
}

const FIELD = 24; // Ext3 over GF(2^64)
const DRAWS = 195;

// dsig-solana-wire/src/transcript.rs. Squeezing challenges increments a
// counter, leaving the state unchanged. Every absorb resets that counter.
function queryIndices(state: Uint8Array, height: number) {
  const indices = new Set<number>();
  for (let counter = 0, n = 0; n < DRAWS; counter++) {
    const block = view(hash(state, Uint8Array.of(0xff), u32le(counter)));
    for (let i = 0; i < 32 && n < DRAWS; i += 4, n++) {
      indices.add(block.getUint32(i, true) & ((1 << height) - 1));
    }
  }
  return [...indices].sort((a, b) => a - b);
}

/**
 * D12 Pool5 · SLAB v2 · Everyday80 · one statement · no ShoutRead.
 * Mirror prove_solana_slab_batch_tier in dsig-solana-wire/src/prover.rs.
 * Check framing, statement digest and transcript work to recover the query
 * schedule. Only verifier replay with the frozen key checks the proof.
 */
export function proofLayout(proof: Uint8Array, receipt: string | Uint8Array): ProofPart[] {
  const r = typeof receipt === "string" ? hexToBytes(receipt, 80) : receipt;
  if (r.length !== 80 || !startsWith(r, "PQVERF02") ||
      view(r).getUint16(72, true) !== 1 || r[74] !== 1 || r[75] !== 0) {
    throw Error("Expected a single Everyday80 PQVERF02 receipt");
  }
  if (view(r).getUint32(76, true) !== proof.length) throw Error("Receipt and SLAB proof lengths differ");
  const data = view(proof);
  if (proof.length < 46 || !startsWith(proof, "SLAB") || proof[4] !== 2 || proof[5] !== 1 ||
      proof[8] !== 0 || proof[9] !== 0) throw Error("Expected a single Everyday80 SLAB v2 proof");
  const w = proof[6]!, rows = proof[7]!, size = data.getUint16(10, true);
  const count = data.getUint16(44, true);
  if (size !== 2 + 10 * count || !schemas[count] || 44 + size > proof.length) throw Error("Invalid public input size");
  if (w !== (count === 50 ? 13 : 14) || rows !== w) throw Error("Unexpected D12 circuit dimensions");
  const block = proof.subarray(44, 44 + size);
  const fields = statementLayout(block, 44);
  const root = hash(Uint8Array.of(1, 0), keccak_256(block));
  if (bytesToHex(root) !== bytesToHex(r.subarray(40, 72))) throw Error("SLAB public inputs differ from the receipt");

  let offset = 0;
  function take(length: number, label: string, detail: string): ProofPart {
    const start = offset;
    offset += length;
    if (offset > proof.length) throw Error(`Truncated ${label} at byte ${start}`);
    return { start, end: offset, label, detail };
  }
  const header = group("SLAB header", "Version 2 · one Everyday80 proof", [
    take(4, "Format", "SLAB"), take(1, "Version", "2"), take(1, "Profile", "Everyday80"),
    take(1, "Word variables", `${w} bits address ${2 ** w} padded circuit words`),
    take(1, "Row variables", `${rows} bits address ${2 ** rows} padded circuit rows`),
    take(1, "Batch exponent", "0 · one statement"), take(1, "Reserved", "Must be zero"),
    take(2, "Public input length", `${size} bytes, little endian`),
    take(32, "Tree 0 root", "Keccak commitment to the salted data and mask codewords"),
  ]);
  const parts = [header, group("Public inputs", `${count} indexed words match the statement root in the receipt`, fields)];
  offset += size;

  let state = hash(textBytes("DSIG.SOLANA.KECCAK.SLAB.v2"), textBytes("solana-keccak-slab"));
  function absorb(tag: number, bytes: Uint8Array) {
    state = hash(state, Uint8Array.of(tag), u32le(bytes.length), bytes);
  }
  function message(tag: number, part: ProofPart) {
    absorb(tag, proof.subarray(part.start, part.end));
    return part;
  }
  // pcs.rs::BaseFoldParams::everyday80 and descriptor for w = 13 or 14.
  const m = w + 2, finalVars = m - 13, height = m + 3 - 1;
  absorb(0x01, r.subarray(8, 40));
  absorb(0x02, root);
  absorb(0x05, u64le(1));
  absorb(0x03, Uint8Array.of(1, w, m, 9, 3, finalVars, 7, 1, 2, 2, 2, 2, 2, DRAWS, 0, 16));
  absorb(0x04, proof.subarray(12, 44));

  function round(tag: number, label: string) {
    // field.rs::deg3_next_claim_f interpolates evaluations, whereas
    // quad_next_claim_f takes the constant and quadratic coefficients.
    const values = tag === 0x10
      ? ["g(0)", "g(X₀)", "g(X₀ + 1)"].map(name => take(FIELD, name, "Cubic evaluation · the claim fixes g(1)"))
      : ["c₀", "c₂"].map(name => take(FIELD, name, "Quadratic coefficient · the claim fixes c₁"));
    const result = message(tag, group(label, "", values));
    const challenge = hash(state, Uint8Array.of(0xff), u32le(0)).subarray(0, FIELD);
    result.detail = `Fiat–Shamir challenge · ${bytesToHex(challenge)}`;
    return result;
  }
  const rounds = (tag: number, axis: string, n: number) => Array.from({ length: n }, (_, i) =>
    round(tag, i < 6 ? `Bit ${i}` : i === n - 1 ? "Blinding selector" : `${axis} ${i - 6}`));
  const elements = (n: number, name: string) => Array.from({ length: n }, (_, i) =>
    take(FIELD, `${name} ${i}`, "Ext3 · three 64-bit field limbs"));
  parts.push(group("Outer sumcheck", `${7 + rows} cubic rounds reduce all gate rows to one point`, [
    ...rounds(0x10, "Row", 7 + rows),
    message(0x11, group("Gate evaluations", "The verifier checks the weighted residual A × B + C at the final point",
      ["A", "B", "C"].map(name => take(FIELD, name, "Masked gate evaluation")))),
  ]));
  parts.push(group("Inner sumcheck", `${7 + w} quadratic rounds link the gate evaluations and public inputs to circuit words`, [
    message(0x32, take(FIELD, "Mask sum", "Sum of the hiding polynomial on the Boolean cube")),
    ...rounds(0x30, "Word", 7 + w),
    message(0x31, take(FIELD, "Segment evaluation", "Evaluation over data and blinding words")),
    message(0x33, take(FIELD, "Mask evaluation", "Hiding polynomial at the final point")),
  ]));
  parts.push(message(0x40, group("Ring switch", "One evaluation per bit position links the bit claim to packed 64-bit words",
    elements(64, "Bit"))));
  const folds = [message(0x50, take(FIELD, "Mask claim", "Inner product of the mask with the ring-switch weights"))];
  for (let i = 1; i <= 13; i++) {
    folds.push(round(0x51, `Fold ${i}`));
    if (i % 2 === 1 && i < 13) {
      folds.push(message(0x52, take(32, `Tree ${(i + 1) / 2} root`, `Keccak commitment after fold ${i}`)));
    }
  }
  folds.push(message(0x53, group("Final coefficients", "Coefficients of the remaining polynomial",
    elements(1 << finalVars, "Coefficient"))));
  parts.push(group("BaseFold", "13 folds and six further commitments reduce the masked codeword", folds));
  const nonce = take(8, "Proof of work", "");
  const work = hash(state, textBytes("POW1"), proof.subarray(nonce.start, nonce.end));
  if (view(work).getUint16(0, true) !== 0) {
    throw Error("SLAB transcript failed the proof-of-work check");
  }
  nonce.detail = `Nonce ${data.getBigUint64(nonce.start, true)} · 16 low zero bits in POW1 digest ${bytesToHex(work)}`;
  parts.push(message(0xf0, nonce));

  // No query IDs, lengths or presence flags are serialized. Tree 0 opens
  // sorted distinct draws. Each inner tree sends only missing slots of a
  // four-element fiber, then the Octopus siblings needed at each level.
  let active = queryIndices(state, height);
  for (let tree = 0; tree < 7; tree++) {
    const opened: ProofPart[] = [];
    const destination = (i: number) => tree === 6 ? `Final codeword at index ${i}` :
      `Tree ${tree + 1}, leaf ${i >>> 2}, slot ${i & 3}`;
    if (tree === 0) {
      for (const index of active) {
        opened.push({index, ...group(`Leaf ${index}`, `Fold the data and mask pairs → ${destination(index)}`, [
          take(16, "Data pair", `Two GF(2⁶⁴) evaluations at indices ${2 * index} and ${2 * index + 1}`),
          take(48, "Mask pair", "Two Ext3 evaluations at the same indices"),
          take(16, "Salt", "Random leaf salt"),
        ])});
      }
    } else {
      const present = new Set(active);
      active = [...new Set(active.map(i => i >>> 2))];
      for (const index of active) {
        const missing = [];
        for (let j = 0; j < 4; j++) {
          if (!present.has(4 * index + j)) missing.push(take(FIELD, `Slot ${j}`, "Supplied Ext3 evaluation"));
        }
        if (missing.length) opened.push({index, ...group(`Leaf ${index}`,
          `Reuse ${4 - missing.length} of 4 slots and fold twice → ${destination(index)}`, missing)});
      }
    }
    const layers = [];
    if (opened.length) layers.push(group("Leaf openings", `${opened.length} leaves require supplied values`, opened));
    let nodes = new Set(active);
    for (let level = 0; level < height - 2 * tree; level++) {
      const siblings = [];
      for (const index of nodes) {
        if (!nodes.has(index ^ 1)) siblings.push({index: index ^ 1,
          ...take(32, `Node ${index ^ 1}`, `Keccak sibling of node ${index}`)});
      }
      if (siblings.length) layers.push({index: level, ...group(`Merkle level ${level}`, `${siblings.length} shared path hashes`, siblings)});
      nodes = new Set([...nodes].map(i => i >>> 1));
    }
    if (layers.length) parts.push({ ...group(`Tree ${tree} openings`,
      `${active.length} distinct leaves from ${DRAWS} transcript queries · ${1 << (height - 2 * tree)} possible leaves`, layers),
      queries: active });
  }
  if (offset !== proof.length) throw Error(`Unexpected trailing proof bytes at ${offset}`);
  return parts;
}
