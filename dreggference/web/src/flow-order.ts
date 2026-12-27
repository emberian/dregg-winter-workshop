// SPDX-License-Identifier: AGPL-3.0-or-later
import type { Network } from "../wallet-ext/src/wallet";

type Ladder = NonNullable<Network["flow"]>;
const GRAINS = 256n, LIMIT = 1n << 62n;
export const lotSize = (flow: Ladder) => BigInt(flow.size) * GRAINS;

/** Match wallet-wasm/spend.rs. A sell needs a minimum tick, a buy needs a maximum. */
export function flowLimit(flow: Ladder, sell: boolean, amount: bigint, least: bigint, buyLotFee = 0n) {
  const lot = lotSize(flow);
  if (amount <= 0n || least <= 0n || amount >= LIMIT || least >= LIMIT || lot <= 0n || lot >= 1n << 64n) return;
  if (sell && amount % lot !== 0n) return;
  const lots = sell ? amount / lot : (least + lot - 1n) / lot;
  if (lots === 0n || lots > 1n << 30n) return;
  const base = BigInt(flow.base), step = BigInt(flow.step), fee = sell ? 0n : buyLotFee * lots;
  for (let i = 0; i < 128; i++) {
    const tick = sell ? i : 127 - i;
    const unit = (base + step * BigInt(tick)) * GRAINS;
    if (unit <= 0n || unit >= 1n << 64n) continue;
    if (sell ? unit * lots >= least : unit * lots + fee <= amount) return { tick, lots, unit, fee };
  }
}

/** Cost of one whole lot at the pool's current tick, including the buyer's fee. */
export function flowLot(flow: Ladder, sell: boolean, buyLotFee: bigint, lamports: bigint, tokens: bigint) {
  const goods = lotSize(flow), spot = lamports * BigInt(flow.size);
  if (goods <= 0n || tokens <= 0n || spot <= 0n || buyLotFee < 0n) return;
  for (let i = 0; i < 128; i++) {
    const tick = sell ? 127 - i : i;
    const price = BigInt(flow.base) + BigInt(flow.step) * BigInt(tick);
    if (sell ? price * tokens > spot : price * tokens < spot) continue;
    const money = price * GRAINS;
    if (money <= 0n || money >= 1n << 64n || goods >= 1n << 64n) return;
    return { tick, cost: sell ? goods : money + buyLotFee, pays: sell ? money : goods };
  }
}

/** The same whole-lot estimate as PoolEnv::quote_flow, without sending the amount to a node. */
export function flowQuote(flow: Ladder, sell: boolean, amount: bigint, buyLotFee: bigint, lamports: bigint, tokens: bigint) {
  if (amount <= 0n || amount >= LIMIT) return;
  const lot = flowLot(flow, sell, buyLotFee, lamports, tokens);
  if (!lot || (sell && amount % lot.cost)) return;
  const lots = amount / lot.cost, pays = lots * lot.pays;
  if (!lots || lots > 1n << 30n || pays >= LIMIT) return;
  return { tick: lot.tick, lots, pays, fee: sell ? 0n : lots * buyLotFee };
}

/** Split whole units (lots on a sell, lamports on a buy), breaking equal remainders in tick order. */
export function split(total: bigint, percentages: readonly number[]): bigint[] {
  const numerators = percentages.map(p => total * BigInt(p));
  const amounts = numerators.map(n => n / 100n);
  const priority = numerators.map((n, i) => ({ i, remainder: n % 100n }));
  let left = priority.reduce((sum, p) => sum + p.remainder, 0n) / 100n;
  priority.sort((a, b) => Number(b.remainder - a.remainder) || a.i - b.i);
  for (const { i } of priority) {
    if (!left) break;
    amounts[i] = amounts[i]! + 1n;
    left--;
  }
  return amounts;
}
