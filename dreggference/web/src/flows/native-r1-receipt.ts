import { ed25519 } from "@noble/curves/ed25519.js";
import { asArrayBuffer, bytesToHex, hexToBytes } from "../encoding";
import { r1Rows } from "./native-r1-plan";

const model = "36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa";
const domain = "DreggFi/R1/receipt/v1\0";

export type Envelope = { payload: string; public_key: string; signature: string };
type Leg = { worker: 43 | 45; capacity: number; ticks: number; paid: number; refund: number };
export type Receipt = {
  kind: "dregg.r1.local.v1";
  model_sha256: typeof model;
  commitment: string;
  profile: "Everyday80";
  status: "settled" | "refunded";
  transport: "local" | "peer";
  settlement?: "local_worker_retained";
  legs: Leg[];
  before: 250;
  after: number;
  remaining: number;
};

function fields(value: unknown, names: string[]): boolean {
  return value !== null && typeof value === "object" && !Array.isArray(value) &&
    Object.keys(value).length === names.length && names.every(name => Object.hasOwn(value, name));
}

function checkSchedule(value: unknown): asserts value is Receipt {
  const r = value as Receipt;
  const retained = r?.settlement === "local_worker_retained";
  const names = ["kind", "model_sha256", "commitment", "profile", "status", "transport", "legs", "before", "after", "remaining"];
  if (retained) names.push("settlement");
  if (!fields(r, names) ||
      (retained && (r.transport !== "local" || r.status !== "settled")) ||
      typeof r.commitment !== "string" || !/^[0-9a-f]{64}$/.test(r.commitment) ||
      r.kind !== "dregg.r1.local.v1" || r.model_sha256 !== model || r.profile !== "Everyday80" ||
      (r.transport !== "local" && r.transport !== "peer") ||
      (r.status !== "settled" && r.status !== "refunded") ||
      !Array.isArray(r.legs) || r.legs.length < 1 || r.legs.length > (r.transport === "peer" ? 1 : 2)) {
    throw Error("Expected a local R1 Bonsai receipt with one or two channels.");
  }
  let base = 0;
  let paid = 0;
  for (const [index, leg] of r.legs.entries()) {
    if (!fields(leg, ["worker", "capacity", "ticks", "paid", "refund"]) ||
        (leg.worker !== 43 && !(index === 1 && leg.worker === 45)) ||
        leg.capacity !== (index === 0 ? 5 : 4 - base)) {
      throw Error("Channel worker or capacity disagrees with the R1 handoff.");
    }
    if (r.status === "refunded") {
      // R1Session.timeout is a zero-tick close, outside the paid schedule.
      if (r.legs.length !== 1 || leg.ticks !== 0 || leg.paid !== 0 || leg.refund !== 10) {
        throw Error("Idle expiry must return the whole primary deposit.");
      }
    } else {
      // One cumulative payment per leaf. Local ticks restart at handoff
      // while absolute matrix positions continue across the two channels.
      const row = r1Rows.find(p => p.ticks === leg.capacity && p.price === 2 && p.expiry === 500 && p.tick === leg.ticks);
      if (!row || row.first !== 24 * (base + leg.ticks - 1) || row.terminal !== (index === r.legs.length - 1) ||
          leg.paid !== row.earned || leg.refund !== row.refund) {
        throw Error("Payment or refund disagrees with the R1 schedule.");
      }
    }
    if (leg.paid + leg.refund !== 2 * leg.capacity) throw Error("The channel deposit does not reconcile.");
    base += leg.ticks;
    paid += leg.paid;
  }
  const withdrawn = retained ? 0 : paid;
  if (base !== (r.status === "settled" ? 4 : 0) || paid !== 2 * base ||
      r.before !== 250 || r.after !== r.before - withdrawn || r.remaining !== 140 - paid) {
    throw Error("The job, vault and buyer balances do not reconcile.");
  }
}

export function settlementSummary(receipt: Receipt): string {
  if (receipt.settlement === "local_worker_retained") {
    return `At close, workers held their earnings as shielded notes. No units left the local vault (${receipt.after} units). This receipt cannot spend the notes or show later transfers.`;
  }
  return receipt.status === "settled"
    ? `Workers withdrew ${receipt.before - receipt.after} units from the local vault (${receipt.before} → ${receipt.after}).`
    : `The local vault stayed at ${receipt.after} units.`;
}

export type Delivery = { tokens: number[]; text: string | null; bytes: number[] };

// The opening is local only. The exported envelope contains no dictionary
// oracle for guessing short answers. Check exact bytes even for partial UTF-8.
export async function checkDelivery(receipt: Receipt, opening?: string, result?: Delivery) {
  if (!opening || !/^[0-9a-f]{64}$/.test(opening) || !!result !== (receipt.status === "settled")) {
    throw Error("Missing order opening or inconsistent delivery.");
  }
  const prefix = new TextEncoder().encode("DreggFi/R1/delivery/v1\0");
  const header = prefix.length + 32;
  const valid = (a: number[], max: number) => Array.isArray(a) &&
    a.every(n => Number.isInteger(n) && n >= 0 && n <= max);
  if (result && (!valid(result.tokens, 0xffffffff) || result.tokens.length !== 2 ||
      !valid(result.bytes, 255) || result.bytes.length > 65536)) throw Error("Invalid delivery bytes.");
  const input = new Uint8Array(header + (result ? 8 + result.bytes.length : 0));
  input.set(prefix);
  input.set(hexToBytes(opening), prefix.length);
  if (result) {
    const view = new DataView(input.buffer);
    result.tokens.forEach((token, i) => view.setUint32(header + 4 * i, token, true));
    input.set(result.bytes, header + 8);
    let text = null;
    try { text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(input.subarray(header + 8)); }
    catch { /* A generation may end mid-character. */ }
    if (text !== result.text) throw Error("Text does not match the exact delivery bytes.");
  }
  const digest = await crypto.subtle.digest("SHA-256", input);
  if (bytesToHex(new Uint8Array(digest)) !== receipt.commitment) throw Error("Receipt and local delivery disagree.");
}

// An unpinned key only identifies the signer of this file. Even a pinned
// signature attests to a report, not the inference or a ledger proof.
export async function verifyReceipt(value: unknown, expectedKey?: string): Promise<Receipt> {
  if (!fields(value, ["payload", "public_key", "signature"])) throw Error("Expected a signed R1 envelope.");
  const { payload, public_key, signature } = value as Envelope;
  if (typeof payload !== "string" || payload.length > 4096 ||
      typeof public_key !== "string" || !/^[0-9a-f]{64}$/.test(public_key) ||
      typeof signature !== "string" || !/^[0-9a-f]{128}$/.test(signature)) {
    throw Error("Malformed R1 payload, public key or signature.");
  }
  if (expectedKey !== undefined && expectedKey !== public_key) throw Error("The signer key does not match the pin.");
  const message = new TextEncoder().encode(domain + payload);
  if (message.length > domain.length + 4096) throw Error("R1 payload exceeds 4 KiB.");
  const bytes = hexToBytes(public_key);
  try {
    // WebCrypto raw key import alone need not reject a weak point.
    const point = ed25519.Point.fromBytes(bytes, false);
    if (point.is0() || !point.isTorsionFree()) throw Error();
  } catch {
    throw Error("Invalid Ed25519 signer key.");
  }
  let valid: boolean;
  try {
    const key = await crypto.subtle.importKey("raw", asArrayBuffer(bytes), "Ed25519", false, ["verify"]);
    valid = await crypto.subtle.verify("Ed25519", key, asArrayBuffer(hexToBytes(signature)), message);
  } catch {
    throw Error("Ed25519 verification unavailable in this browser.");
  }
  if (!valid) throw Error("Invalid R1 receipt signature.");

  let receipt: unknown;
  try {
    receipt = JSON.parse(payload);
  } catch {
    throw Error("Invalid R1 receipt JSON.");
  }
  checkSchedule(receipt);
  // All v1 strings are fixed ASCII without whitespace. Permit indentation
  // but reject duplicate names and decimals rounded to integers by JSON.parse.
  if (JSON.stringify(receipt) !== payload.replace(/[ \t\r\n]/g, "")) {
    throw Error("Expected unambiguous R1 fields and decimal integers.");
  }
  return receipt;
}
