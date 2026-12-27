// SPDX-License-Identifier: AGPL-3.0-or-later
// MempoolAction (wire.rs), below::Settle and front.rs. The node checks proof
// contents and signatures. Keep all 64 bits through review, download and POST.
import { U64, actionJson, words } from "../../wallet-ext/src/node.ts";
import { contractPair } from "./contract_pair.ts";
import { address32 } from "../../wallet-ext/src/wire.ts";

export const titles = {
  agent_create: "Create an agent", agile_create: "Create a replaceable verifier", bounty_create: "Create a circuit bounty",
  bounty_pay: "Release principal", treasury_open: "Create a treasury", treasury_create: "Create a treasury", treasury_pay: "Pay from treasury",
  treasury_upgrade: "Upgrade treasury", across_instances: "Transfer across instances",
  settle_child: "Settle a child batch", settle_below: "Settle a nested ledger", private_l3_settle: "Settle a private ledger",
} as const;
export type Action = keyof typeof titles;
export type Draft = Record<string, string>;
type Row = Record<string, unknown>;
const fail = (reason: string): never => { throw new Error(reason); };

export function bytes(x: unknown, field: string, length?: number, empty = false): string {
  const v = typeof x === "string" ? x.trim().toLowerCase() : "";
  if (typeof x !== "string" || (!empty && !v) || v.length % 2 || /[^a-f0-9]/.test(v) || (length !== undefined && v.length !== length * 2))
    fail(field + " needs " + (length === undefined ? "whole bytes" : length + " bytes") + " in hex.");
  return v;
}
export function address(x: unknown, field = "Address"): string {
  if (typeof x === "string") {
    const v = x.trim();
    if (/^[a-fA-F0-9]{64}$/.test(v)) return v.toLowerCase();
    if (v.length >= 32 && v.length <= 44) { try { return address32(v); } catch { /* explain both formats below */ } }
  }
  return fail(field + " needs a Solana address or 32 bytes in hex.");
}
function integer(x: unknown, field: string, signed = false) {
  if (typeof x === "number" && !Number.isSafeInteger(x)) fail("Quote the decimal digits of " + field + " to keep them exact.");
  const v = String(x).trim();
  if (!(typeof x === "string" || typeof x === "number") || !/^-?\d{1,20}$/.test(v)) fail("Enter a whole number for " + field + ".");
  const n = BigInt(v);
  if ((signed ? BigInt.asIntN(64, n) : BigInt.asUintN(64, n)) !== n) fail(field + " is outside its " + (signed ? "signed" : "unsigned") + " 64-bit range.");
  return new U64(n);
}
function positive(x: unknown) {
  const n = integer(x, "Lamports");
  if (!n.n || n.n >= 1n << 62n) fail("Enter a positive payment below 2⁶² lamports.");
  return n;
}
function root(x: unknown, field: string) {
  if (Array.isArray(x) && x.length === 4) return x.map(w => integer(w, field));
  return words(address(x, field));
}
function array(x: unknown, field: string): unknown[] {
  if (typeof x === "string") {
    try { x = JSON.parse(x); } catch { fail(field + " needs a JSON array."); }
  }
  return Array.isArray(x) ? x : fail(field + " needs a list.");
}
function row(x: unknown, fields: string): Row {
  if (!x || typeof x !== "object" || Array.isArray(x)) return fail("Expected an object with " + fields + ".");
  const extra = Object.keys(x).find(k => !fields.split(" ").includes(k));
  if (extra) fail("Unexpected field " + extra + ". Expected " + fields + ".");
  return x as Row;
}
function numbers(x: string | undefined, field: string) {
  const v = x?.trim() ?? "";
  return (v.startsWith("[") ? array(v, field) : v ? v.split(/[\s,]+/) : []).map(n => integer(n, field));
}
const optional = (v: unknown, field: string, len?: number) => v == null || v === "" ? null : bytes(v, field, len);

// Skip opaque proof bodies without allocating a second copy. Match BinReader's
// little-endian counts, union tags and bounds before passing them to the node.
class Wire {
  at = 0;
  readonly data: string; readonly field: string;
  constructor(data: string, field: string) { this.data = data; this.field = field; }
  check(ok: boolean) { if (!ok) fail("Invalid " + this.field + " at byte " + this.at + "."); }
  take(n: number) { const i = this.at; this.check(i + n <= this.data.length / 2); this.at += n; return this.data.slice(i * 2, this.at * 2); }
  read(n: number) { return BigInt("0x" + this.take(n).match(/../g)!.reverse().join("")); }
  tag(max: number) { const n = Number(this.read(1)); this.check(n <= max); return n; }
  count(max: number) { const n = Number(this.read(4)); this.check(n <= max); return n; }
  blob(max: number) { const n = this.count(max); this.check(n > 0); this.take(n); }
  end() { this.check(this.at * 2 === this.data.length); }
}
function batchProof(x: unknown) {
  const b = new Wire(bytes(x, "Child batch"), "child batch");
  b.take(40); // post, acts
  for (let i = b.count(65536); i; i--) {
    const tag = b.tag(4);
    if (tag !== 3) { b.take([200, 104, 64, 0, 112][tag]!); continue; }
    b.take(48); // Evidence
    for (let j = b.count(4096); j; j--) {
      switch (b.tag(3)) {
        case 0: b.take(32); if (b.tag(1)) b.blob(1 << 20); b.blob(1 << 20); break;
        case 1: b.take(88); break;
        case 2: b.take(80); break;
      }
    }
  }
  b.take(16); b.blob(32 << 20); b.end();
  return b.data;
}
function privateLeg(x: unknown) {
  const b = new Wire(bytes(x, "Private leg"), "private leg");
  b.check(b.tag(6) === 6);
  b.take(50 + 1 + 64); b.blob(32 << 20);
  for (let i = b.count(256) + 2; i; i--) { b.take(32); b.blob(32 << 20); } // runs, runtime, host
  const deposits = b.count(1024);
  b.take(80 * deposits);
  for (let i = b.count(1024); i; i--) b.take(b.tag(1) ? 40 : 178);
  b.take(8); b.take(80 * b.count(1024)); b.take(32 * b.count(1024)); b.end();
  return { data: b.data, deposits };
}
function authority(x: unknown, signer: string | null) {
  if (signer) return bytes(x, "Ed25519 signature", 64);
  const b = new Wire(bytes(x, "One-time signature"), "one-time signature");
  b.take(16); b.check(b.read(4) === 128n); b.take(32 * 128); b.check(b.read(4) === 10n); b.take(320); b.end();
  return b.data;
}
function signedMessage(x: unknown) {
  const m = row(x, "message_hex signatures_hex");
  return { message_hex: bytes(m.message_hex, "Message"), signatures_hex: array(m.signatures_hex, "Signatures").map(s => bytes(s, "Signature", 64)) };
}
function word(x: unknown, inside: boolean) {
  const w = row(x, "account new_commitment lamports auth_hex signer_pubkey_hex");
  const signer = optional(w.signer_pubkey_hex, "Signer", 32);
  if (inside && signer) fail("Accounts inside a ledger require one-time signatures.");
  return { account: root(w.account, "Account"), new_commitment: root(w.new_commitment, "New commitment"),
    lamports: integer(w.lamports, "Lamport change", true), auth_hex: authority(w.auth_hex, signer), signer_pubkey_hex: signer };
}

const settlementFields = "account number entries acts with at fee proof_hex";
function act(x: unknown, depth: number): Row {
  const act = (x as Row | null)?.act;
  switch (act) {
    case "open": {
      const o = row(x, "act vk commitment number");
      return { act, vk: root(o.vk, "Verifier"), commitment: root(o.commitment, "Commitment"), number: integer(o.number === undefined ? 0 : o.number, "Number") };
    }
    case "change_key": {
      const o = row(x, "act account next auth_hex");
      return { act, account: root(o.account, "Account"), next: root(o.next, "Next key"), auth_hex: authority(o.auth_hex, null) };
    }
    case "move": {
      const o = row(x, "act salt legs exits fee");
      const exits = array(o.exits, "Exits").map(v => {
        const e = row(v, "to lamports lands");
        if (typeof e.lands !== "boolean") fail("Set lands to true or false.");
        return { to: root(e.to, "Exit recipient"), lamports: integer(e.lamports, "Exit amount"), lands: e.lands };
      });
      return { act, salt: root(o.salt, "Salt"), legs: array(o.legs, "Legs").map(v => word(v, true)), exits, fee: integer(o.fee, "Fee") };
    }
    case "settle": return { act, ...settlement(row(x, "act " + settlementFields), depth + 1) };
    default: return fail("Each act must be open, move, change_key or settle.");
  }
}
function settlement(s: Row, depth = 1): Row {
  if (depth > 3) fail("The deepest ledger can be three levels down.");
  const entries = array(s.entries, "Entries").map(v => {
    const e = row(v, "to lamports back");
    return { to: root(e.to, "Recipient"), lamports: integer(e.lamports, "Deposit"), back: root(e.back, "Return address") };
  });
  const acts = array(s.acts, "Acts").map(v => act(v, depth));
  if (acts.filter(a => a.act === "settle").length > 4) fail("At most four nested settlements fit in one batch.");
  const other = array(s.with, "Parent legs").map(v => word(v, depth > 1));
  const at = integer(s.at, "Ledger leg position"), fee = integer(s.fee, "Fee");
  if (at.n > other.length) fail("The ledger position exceeds the number of parent legs.");
  if (depth === 1 && fee.n < 200000n) fail("The proof fee is at least 200,000 lamports.");
  const proof_hex = bytes(s.proof_hex, "Settlement proof", undefined, depth > 1);
  if (proof_hex && (proof_hex.length <= 34 || proof_hex.startsWith("02"))) fail("Use the folded child proof, including the key and run header.");
  return { account: root(s.account, "Ledger account"), number: integer(s.number, "Batch number"), entries, acts,
    with: other, at, fee, proof_hex };
}
function acrossLeg(x: unknown) {
  const l = row(x, "account commitment lamports asset amount shown"), proof = row(l.shown, "Signed Lane Panel Book Proven Contract OneTime");
  const [tag] = Object.keys(proof);
  if (!tag || Object.keys(proof).length !== 1) return fail("Each leg needs exactly one proof.");
  let shown: Row;
  if (tag === "Signed") {
    const signature = row(proof.Signed, "signer_pubkey_hex signature_hex");
    shown = { Signed: { signer_pubkey_hex: bytes(signature.signer_pubkey_hex, "Signer", 32), signature_hex: bytes(signature.signature_hex, "Signature", 64) } };
  } else if (tag === "Contract") {
    const contract = row(proof.Contract, "opening_hex proof_hex");
    shown = { Contract: { opening_hex: bytes(contract.opening_hex, "Contract opening"), proof_hex: bytes(contract.proof_hex, "Contract proof") } };
  } else {
    shown = { [tag]: bytes(proof[tag], tag + " leg") };
  }
  return { account: root(l.account, "Account"), commitment: root(l.commitment, "Commitment"), lamports: integer(l.lamports, "Lamport change", true),
    asset: integer(l.asset, "Asset"), amount: integer(l.amount, "Asset change", true), shown };
}
function agent(d: Draft) {
  const b = new Wire(bytes(d.terms_hex, "Agent terms"), "agent terms");
  const least = b.read(8), reserve = b.read(8), cap = b.read(8), epoch = b.read(8), bounty = b.read(8);
  const room = b.read(8), limit = b.read(8), lapse = b.read(8), delay = b.read(8);
  b.check([least, reserve, cap, bounty].every(n => n < 1n << 62n) && epoch > 0n && room <= 48n && limit <= 64n && lapse <= 1n << 32n && delay <= 1n << 32n);
  const assets = b.read(8);
  b.check(assets <= 8n);
  for (let n = assets; n; n--) { b.check(b.read(8) !== 0n); b.take(16); }
  const keys = b.read(8); b.check(keys <= 8n); b.take(50 * Number(keys)); b.end();
  const mind = new Wire(bytes(d.mind_hex, "Mind"), "mind");
  const tag = mind.read(8);
  mind.check(mind.data.length <= 8192 && tag <= 1n);
  if (tag) { mind.take(50); mind.end(); mind.check(room <= 8n && limit <= 16n && lapse >= 16n); }
  else { const rules = mind.read(8); mind.check(rules <= limit && (!rules ? mind.data.length === 32 : mind.data.length > 32)); }
  const slbc_hex = optional(d.slbc_hex, "Brain circuit"), slrn_hex = optional(d.slrn_hex, "Brain program");
  if (!!slbc_hex !== !!slrn_hex || slbc_hex && !tag) fail("Only a brain mind takes a circuit and program. Supply both together.");
  return { terms_hex: b.data, mind_hex: mind.data, number: integer(d.number ?? "0", "Agent number"), brain: slbc_hex ? { slbc_hex, slrn_hex } : null };
}
export type Target = { address: string; descriptor?: string; available?: string | undefined };
function fields(kind: Action, d: Draft, target?: Target): Row {
  const at = () => address(target?.address ?? d.address_hex);
  const admission = () => ({ circuit_code_hex: bytes(d.circuit_code_hex, "Circuit code"),
    statement_words: numbers(d.statement_words, "Statement words"), zolean_cert_hex: bytes(d.zolean_cert_hex, "Admission certificate") });
  switch (kind) {
    case "agent_create": return agent(d);
    case "agile_create": {
      const first_hex = bytes(d.first_hex, "First state and admission");
      // Terms alone include the two digests, exit, store, reward and number.
      if (first_hex.length < 2 * 125) fail("The initial verifier terms are incomplete.");
      return { first_hex };
    }
    case "bounty_create": {
      const a = admission();
      if (a.circuit_code_hex.length > 32768) fail("The circuit exceeds 16 KiB.");
      return { terms_hex: bytes(d.terms_hex, "Bounty terms", 214), ...a };
    }
    case "bounty_pay": {
      const lamports = positive(d.lamports);
      if (target?.available && lamports.n > BigInt(target.available)) fail("Payment exceeds the remaining principal.");
      const wires_hex = optional(d.wires_hex, "Circuit wires");
      if (wires_hex && wires_hex.length > 2 << 20) fail("Circuit wires exceed 1 MiB.");
      return { address_hex: at(), to_hex: address(d.to_hex, "Recipient"), lamports, wires_hex, signature_hex: bytes(d.signature_hex, "Owner signature", 64) };
    }
    case "treasury_open": {
      const unit = positive(d.unit), share = positive(d.share), rows = positive(d.rows);
      const flexible = d.flexible === "yes";
      if (rows.n > 64n || (flexible && rows.n !== 1n)) fail("Use one flexible row or up to 64 exact rows.");
      if (unit.n * share.n * rows.n >= 1n << 62n) fail("The payment cap must be below 2⁶² lamports.");
      return { owner: address(d.owner, "Owner account"), unit, share, rows, flexible,
        reward: integer(d.reward, "Reward per row"), number: integer(d.number, "Treasury number") };
    }
    case "treasury_create": return { owner_pubkey_hex: bytes(d.owner_pubkey_hex, "Owner key", 32), floor_hex: bytes(d.floor_hex, "Floor", 50), ...admission() };
    case "treasury_pay": {
      const payouts = array(d.payouts, "Payouts").map(p => {
        if (!Array.isArray(p) || p.length !== 2) return fail("Each payout needs a recipient and lamports.");
        return [address(p[0], "Recipient"), positive(p[1])] as const;
      });
      const total = payouts.reduce((sum, [, n]) => sum + n.n, 0n);
      if (!total || total >= 1n << 62n || target?.available && total > BigInt(target.available)) fail("Check the total against the current treasury balance.");
      const b = new Wire(bytes(d.vault_proof_wire_hex, "Vault proof"), "vault proof");
      b.check(b.tag(1) === 1);
      const descriptor = "02" + b.take(132);
      if (target?.descriptor && descriptor !== target.descriptor) fail("The proof names another treasury policy.");
      const before = b.read(8), after = b.read(8);
      if (after - before !== total) fail("The proof releases a different total.");
      b.blob(16 << 20); b.take(64); b.end();
      return { address_hex: at(), payouts, vault_proof_wire_hex: b.data, wires: numbers(d.wires, "Wires") };
    }
    case "treasury_upgrade": {
      const current = bytes(target?.descriptor ?? d.current_desc_wire_hex, "Current descriptor", 133);
      if (!current.startsWith("02")) fail("Use a Vault descriptor.");
      const next_floor_hex = bytes(d.next_floor_hex, "Next floor", 50);
      if (next_floor_hex !== current.slice(2, 102)) fail("An upgrade must preserve the treasury floor.");
      const cert = optional(d.zolean_cert_hex, "Certificate"), statement = d.statement_words?.trim();
      if (!!cert !== !!statement) fail("Supply the admission statement and certificate together.");
      return { address_hex: at(), current_desc_wire_hex: current, next_floor_hex,
        next_circuit_code_hex: bytes(d.next_circuit_code_hex, "Next circuit"), owner_pubkey_hex: bytes(d.owner_pubkey_hex, "Next owner key", 32),
        consent_signature_hex: bytes(d.consent_signature_hex, "Consent signature", 64), statement_words: statement ? numbers(statement, "Statement") : null, zolean_cert_hex: cert };
    }
    case "across_instances": {
      const legs = array(d.legs, "Legs").map(acrossLeg);
      if (!legs.length) fail("Add a leg to this transfer.");
      return { salt: root(d.salt, "Salt"), legs, fee: integer(d.fee, "Fee") };
    }
    case "settle_child": {
      const child = integer(d.child, "Child number");
      if (child.n >= 4n) fail("The node supports child numbers 0 to 3.");
      const above = signedMessage({ message_hex: d.message_hex, signatures_hex: d.signatures_hex });
      const arrivals = array(d.arrivals, "Arrivals").map(a => {
        if (!Array.isArray(a) || a.length !== 2) return fail("Each arrival needs its program and data.");
        return [bytes(a[0], "Program", 32), bytes(a[1], "Data", undefined, true)];
      });
      return { child, ...above, arrivals, calls: array(d.calls, "Calls").map(signedMessage), batch_hex: batchProof(d.batch_hex) };
    }
    case "settle_below": return settlement(row(d, settlementFields));
    case "private_l3_settle": {
      const leg = privateLeg(d.private_leg_wire_hex), signer = optional(d.funder_signer_pubkey_hex, "Funder key", 32);
      const funder = d.funder_account?.trim();
      if (!!funder !== !!d.funder_auth_hex?.trim() || signer && !funder || leg.deposits && !funder) fail("Supply the funder account and its authorization together for deposits.");
      return { child_account: root(d.child_account, "Private child"), funder_account: funder ? root(funder, "Funder") : null,
        funder_auth_hex: funder ? authority(d.funder_auth_hex, signer) : null, funder_signer_pubkey_hex: signer, private_leg_wire_hex: leg.data };
    }
  }
}

export function prepare(kind: Action, draft: Draft, target?: Target) {
  const payload = fields(kind, draft, target);
  const body = actionJson({ kind, ...payload });
  const length = new TextEncoder().encode(body).length;
  if (length > 16 << 20) fail("The request exceeds the node’s 16 MiB limit.");
  const contract = kind === "across_instances" && contractPair({ ...payload, kind });
  const path: "/improve" | "/submit" = contract || ["agile_create", "settle_child", "settle_below"].includes(kind) ? "/improve" : "/submit";
  const forwarded = kind === "treasury_open" || (kind === "agent_create" && !payload.brain);
  return { kind, path, body, direct: path === "/submit" && (!forwarded || length > 2 << 20) };
}
