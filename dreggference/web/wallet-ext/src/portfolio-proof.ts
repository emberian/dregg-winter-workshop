// SPDX-License-Identifier: AGPL-3.0-or-later
// The two single-observation binary issuers admitted by markets/margin.rs.
// Rebuild the commitment locally, including the collateral system. No proof
// or transaction digest supplied by the quote is an input to signing.
import { compressStep as h, stepHomeOf } from "./polytope.ts";
import { hex, unhex } from "./wire.ts";
import { isKey, type PortfolioPlan } from "./portfolio.ts";

const word = (...values: (bigint | number)[]) => {
  const b = new Uint8Array(32), view = new DataView(b.buffer);
  values.forEach((v, i) => view.setBigUint64(i * 8, BigInt(v), true));
  return b;
};
const zero = word();
const chain = (...xs: Uint8Array[]) => xs.reduce<Uint8Array>(h, zero);
function root(s: string) {
  if (!isKey(s)) throw new Error("A portfolio account or commitment is missing.");
  return unhex(s);
}
function gcd(a: bigint, b: bigint) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a < 0n ? -a : a;
}

// Book::solve / PolytopeMarginCert::rows. A binary feed has at most two
// nonzero threshold changes. Only a shared feed can introduce a link.
function system(p: PortfolioPlan) {
  const bases: bigint[] = [], steps: bigint[] = [];
  for (const group of p.shared ? [[0, 1]] : [[0], [1]]) {
    const cells = [...new Set([0n, ...group.map(i => p.markets[i]!.cuts[0]!)])].sort((x, y) => x < y ? -1 : 1);
    let prev: bigint | undefined;
    for (const at of cells) {
      let sum = 0n;
      for (const i of group) {
        const market = p.markets[i]!, c = p.coef[i]!;
        const pay = market.q * c[at < market.cuts[0]! ? 0 : 1]!;
        const fail = p.failure[i]!.reduce((s, x, j) => s + c[j]! * x, 0n);
        sum += pay < fail ? pay : fail;
      }
      if (prev === undefined) bases.push(sum);
      else if (prev !== sum) steps.push(sum - prev);
      prev = sum;
    }
  }
  const unit = [...steps, ...bases].reduce(gcd, 0n) || 1n;
  const n = steps.length;
  const rows = [[...steps.map(v => v / unit), -(p.posted + bases.reduce((a, b) => a + b)) / unit - 1n]];
  for (const sign of [1n, -1n]) {
    for (let i = 0; i < n; i++) rows.push([...steps.map((_, j) => i === j ? sign : 0n), sign > 0n ? 1n : 0n]);
  }
  if (p.shared && n === 2) rows.push([-1n, 1n, 0n]);
  if (unit >= 1n << 64n || rows.flat().some(v => v < -2147483647n || v > 2147483647n))
    throw new Error("These quantities exceed the margin proof’s coefficient limit.");
  let digest = h(word(0x4641524b415331n), word(rows.length, n, p.posted, unit));
  for (let j = 0; j <= n; j++) {
    rows.forEach((row, i) => { digest = h(digest, word(j, i, row[j]!)); });
  }
  return digest;
}

export function opening(p: PortfolioPlan, payer: string, claimant: string, positionSalt: string, shapeHex: string) {
  if (!p.markets.every(m => m.issuer && m.legs.length === 2)) throw new Error("Use two public binary issuers.");
  const markets = p.markets.map(m => m.address);
  if (new Set([...markets, payer, claimant]).size !== 4) throw new Error("Choose a distinct claimant and refund account.");
  const s = system(p);
  let scope = h(word(0x4d5247504f533031n, 2, p.posted, 0), root(positionSalt));
  scope = h(h(scope, root(claimant)), root(payer));
  markets.forEach((address, i) => {
    scope = h(h(scope, root(address)), word(2));
    p.coef[i]!.forEach((v, j) => { scope = h(scope, word(j, v)); });
  });
  const terms = h(s, scope);
  let vk = h(h(word(23), chain(root(shapeHex))), terms);
  for (let i = 0; i < 10; i++) vk = h(vk, word(19));
  const address = hex(stepHomeOf(vk, h(terms, zero)));
  return { address, payer, claimant, markets, coef: p.coef.map(row => row.map(String)), positionSalt, shapeHex,
    systemHex: hex(s), termsHex: hex(terms), vkHex: hex(vk),
    posted: String(p.posted), separableCollateral: String(p.separate), savings: String(p.savings) };
}

export type BoundPosition = ReturnType<typeof opening>;
export type Share = "claim" | "refund";

// A first receipt observes both issuers. Pickup spends exactly the other
// share from the partial state, with no new observation or signature by its peer.
export function releaseSalt(p: BoundPosition, side: Share, prices: bigint[][], amount: bigint, left: bigint, pickup: boolean) {
  const terms = root(p.termsHex), home = root(p.address), tag = 0x4d524752454c3031n;
  const claimant = side === "claim", to = root(claimant ? p.claimant : p.payer);
  const closed = h(terms, word(BigInt(p.posted), 2));
  if (pickup) return hex(chain(word(tag, 0, 1, 2), home, closed, to, word(amount)));
  const after = left ? h(h(terms, word(BigInt(p.posted), 2, claimant ? 1 : 2, left)), root(claimant ? p.payer : p.claimant)) : closed;
  const observed = p.markets.flatMap((address, i) => [root(address), chain(...prices[i]!.map((n, j) => word(j, n)))]);
  return hex(chain(word(tag, 2, 1, 1), home, after, ...observed, to, word(amount)));
}

// Claim::Leg on the unchanged ordinary account. The slot in the signature
// is the last valid slot, not the batch where the node produced the quote.
export function paymentMessage(keys: string[], salt: string, amount: bigint, key: string, instance: string, nonce: string, until: bigint) {
  const tx = chain(h(root(salt), zero), ...keys.map(root));
  const plain = word(1);
  const digest = chain(tx, root(keys.at(-1)!), plain, word(amount), plain, root(key), root(instance), word(1, BigInt(nonce), until));
  return { tx: hex(tx), message_hex: hex(digest) };
}
