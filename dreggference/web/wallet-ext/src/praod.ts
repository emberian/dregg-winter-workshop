// SPDX-License-Identifier: AGPL-3.0-or-later
import { U64, words, type Node, type ProvenContract } from "./node.ts";

export type Floor = { unit: bigint; share: bigint; rows: bigint; reward: bigint; number: bigint };
export type Funding = { principal: bigint; bounty: bigint };
export type Prepared = {
  address: string; owner: string; nonce: string; slot: string; lamports: string;
  salt: string; commitment: string; opening: string; proof: string;
};

const limit = 1n << 62n;
const root = /^[0-9a-f]{64}$/;
function le(n: bigint | string): string {
  const v = BigInt(n);
  if (v < 0n || v >= 1n << 64n) throw new Error("Expected a 64-bit value.");
  return v.toString(16).padStart(16, "0").match(/../g)!.reverse().join("");
}

/** CircuitDesc::code of `rows` passes of `w0 = unit × share; out = in + w0`. The fixed wires are w0, input, output. */
export function payCode(unit: bigint, share: bigint, rows: bigint): string {
  const wire = (tag: string) => tag + le(0n);
  return le(rows) + "0103" + le(unit) + "03" + le(share) + wire("02") + "00" + wire("00") + wire("02") + wire("01");
}

// CircuitDesc::code. The fixed wires are w0, input, output.
export function firstCode(p: Floor): string {
  const cap = p.unit * p.share * p.rows;
  if (![2n, 4n, 8n].includes(p.rows) || p.unit <= 0n || p.share <= 0n || cap >= limit || p.reward <= 0n || p.reward >= limit)
    throw new Error("Use a positive payment and reward below the ledger limit and 2, 4 or 8 passes.");
  return payCode(p.unit, p.share, p.rows);
}

/** Constraint rows of a circuit's code, as `ratchet_floor::Measure` counts them: one for a product, two for a sum, in every pass. */
export function codeCost(code: string): bigint {
  if (!/^([0-9a-f]{2})+$/.test(code) || code.length < 16 || (code.length - 16) % 56) throw new Error("Not the code of a circuit.");
  const rows = BigInt("0x" + code.slice(0, 16).match(/../g)!.reverse().join(""));
  let each = 0n;
  for (let at = 16; at < code.length; at += 56) each += code.slice(at, at + 2) === "01" ? 1n : 2n;
  return rows * each;
}

/** Lean `prize`: the reward for each row saved, at most what the bounty has. */
export function prizeFor(c: ProvenContract, next: string): bigint {
  const saved = codeCost(c.circuit) - codeCost(next), whole = saved > 0n ? saved * BigInt(c.reward) : 0n;
  return whole < BigInt(c.bounty) ? whole : BigInt(c.bounty);
}

export function checkFunding(p: Floor, f: Funding): void {
  firstCode(p);
  if (f.principal <= 0n || f.principal % (p.unit * p.share * p.rows) || f.bounty <= 0n || f.principal + f.bounty >= limit)
    throw new Error("Fund whole payments and a positive bounty below the ledger limit.");
  if (f.bounty > 3n * (p.rows - 1n) * p.reward) throw new Error("The bounty exceeds the full reward for a one-pass solution.");
}

export function matches(c: ProvenContract, owner: string, p: Floor): boolean {
  return c.proofMode === "l1_proof" && c.owner === owner && c.number === String(p.number) && c.reward === String(p.reward) &&
    c.first === firstCode(p) && c.treasury?.flexible === false && c.treasury.cap === String(p.unit * p.share * p.rows);
}

/** Reconstruct the public opening independently of the proof service. */
function opening(c: ProvenContract): string {
  if (!root.test(c.address) || !root.test(c.owner) || c.shapes.length !== 2 || !c.shapes.every(s => root.test(s)) ||
      c.statement.root.length !== 6 || !/^[0-9a-f]+$/.test(c.circuit)) throw new Error("Incomplete contract opening.");
  const code = (s: string) => le(BigInt(s.length / 2)) + s;
  const fields = c.owner + [c.reward, c.number, ...c.statement.root, c.statement.depth].map(le).join("") +
    code(c.first) + [c.released, c.principal, c.bounty].map(le).join("") + code(c.circuit);
  if (c.opening !== c.shapes.join("") + fields) throw new Error("The public contract and its opening disagree.");
  return fields;
}

export async function prepare(node: Node, c: ProvenContract, fund: Funding | undefined, first: boolean, slot: string) {
  const fields = opening(c);
  const [tag, a, b] = fund ? [0n, fund.principal, fund.bounty] as const : [1n, BigInt(c.treasury!.cap), BigInt(first)] as const;
  // Fund also opens a witness for one whole payment. Use the cap
  // checked against the first circuit by matches(), never a server quote.
  const move = fund ? [tag, a, b, BigInt(c.treasury!.cap)] : [tag, a, b];
  const gain = fund ? a + b : -a;
  const job = { opening: c.opening, address: c.address, owner: c.owner, nonce: new U64(c.nonce), slot: new U64(slot),
    principal: new U64(fund?.principal ?? 0n), bounty: new U64(fund?.bounty ?? 0n), pay: new U64(fund ? 0n : a), first };
  return proved(node, c, job, slot, c.owner, fields + move.map(le).join(""), gain, !!fund, "payment");
}

/** The proof that `finder` folded the treasury's circuit to `next`, which the node makes with the derivation of `Ratchets` that names `finder`: the treasury
 * pays the prize into `finder`'s account. The node refuses a circuit whose payments differ, with the kernel's reason. */
export async function prepareImprove(node: Node, c: ProvenContract, next: string, finder: string, slot: string) {
  if (!root.test(finder)) throw new Error("Expected the finder's account.");
  const prize = prizeFor(c, next);
  if (!prize) throw new Error("This circuit earns nothing here: it saves no rows, or the bounty is gone.");
  const job = { opening: c.opening, address: c.address, owner: finder, nonce: new U64(c.nonce), slot: new U64(slot),
    principal: new U64(0n), bounty: new U64(0n), pay: new U64(0n), first: false, next };
  return proved(node, c, job, slot, finder, opening(c) + le(2n) + le(BigInt(next.length / 2)) + next, -prize, false, "improvement");
}

/** Ask the node for the proof of a move whose public opening is `move` after the tag, and check that it is of that move before anybody signs. */
async function proved(node: Node, c: ProvenContract, job: Record<string, unknown>, slot: string, other: string, move: string, gain: bigint, walletFirst: boolean, what: string) {
  const got = await node.preparePayment(job);
  if (got.address !== c.address || got.owner !== other || got.nonce !== c.nonce || got.slot !== slot || got.lamports !== String(gain)
    || !root.test(got.salt) || !root.test(got.commitment) || got.proof.length % 2 || !/^[0-9a-f]+$/.test(got.proof)
    || got.opening !== "535351434f4e3031" + move)
    throw new Error("The returned proof describes another " + what + ".");
  return {
    salt: got.salt,
    pair(from: string, auth: string) {
      if (from !== other) throw new Error("The signing account changed.");
      const debit = { account: words(c.address), commitment: words(got.commitment), lamports: new U64(gain), asset: 0, amount: 0,
        shown: { Contract: { opening_hex: got.opening, proof_hex: got.proof } } };
      const wallet = { account: words(from), commitment: [1, 0, 0, 0], lamports: new U64(-gain), asset: 0, amount: 0, shown: { OneTime: auth } };
      return { kind: "across_instances", salt: words(got.salt), legs: walletFirst ? [wallet, debit] : [debit, wallet], fee: 0 };
    },
  };
}

/** The salt authorizes the movement. The program proof also names a slot.
 * Only at() supplies a proof for submission, after wallet approval. */
export async function schedulePayment<T extends { salt: string }>(
  next: () => Promise<bigint>, build: (slot: string) => Promise<T>,
  pause = () => new Promise<void>(resolve => setTimeout(resolve, 350)),
) {
  const initial = await next(), quote = await build(String(initial));
  const margin = (elapsed: bigint) => elapsed > 0n ? elapsed + (elapsed + 3n) / 4n + 1n : 0n;
  let lead = margin((await next()) - initial);
  let cached = { slot: initial, proof: quote };
  return {
    salt: quote.salt,
    async at(slot: string) {
      let now = BigInt(slot);
      if (cached.slot === now) return cached.proof;
      for (let attempt = 0; attempt < 3; attempt++) {
        const start = now, target = start + lead;
        const proof = await build(String(target));
        if (proof.salt !== quote.salt) throw new Error("The payment changed. Review it again.");
        now = await next();
        lead = margin(now - start);
        let progress = Date.now();
        while (now < target && Date.now() - progress < 60_000) {
          await pause();
          const later = await next();
          if (later > now) progress = Date.now();
          now = later;
        }
        if (now === target) {
          cached = { slot: target, proof };
          return proof;
        }
        if (now < target) lead = 0n;
      }
      throw new Error("The batch moved during proving. Check the floor before retrying.");
    },
  };
}
