// SPDX-License-Identifier: AGPL-3.0-or-later
import type { Network } from "../wallet-ext/src/wallet";

type Ladder = NonNullable<Network["flow"]>;
const GRAINS = 256n, LIMIT = 1n << 62n;
export const lotSize = (flow: Ladder) => BigInt(flow.size) * GRAINS;

/** Match wallet-wasm/spend.rs. A sell needs a minimum tick, a buy needs a maximum. */
export function flowLimit(flow: Ladder, sell: boolean, amount: bigint, least: bigint) {
  const lot = lotSize(flow);
  if (amount <= 0n || least <= 0n || amount >= LIMIT || least >= LIMIT || lot <= 0n || lot >= 1n << 64n) return;
  if (sell && amount % lot !== 0n) return;
  const lots = sell ? amount / lot : (least + lot - 1n) / lot;
  if (lots === 0n || lots > 1n << 30n) return;
  const base = BigInt(flow.base), step = BigInt(flow.step);
  for (let i = 0; i < 128; i++) {
    const tick = sell ? i : 127 - i;
    const unit = (base + step * BigInt(tick)) * GRAINS;
    if (unit <= 0n || unit >= 1n << 64n) continue;
    if (sell ? unit * lots >= least : unit * lots <= amount) return { tick, lots, unit };
  }
}

/** Split whole units (lots on a sell, lamports on a buy). Give rounding dust to the largest step. */
export function split(total: bigint, percentages: readonly number[]): bigint[] {
  const amounts = percentages.map(p => total * BigInt(p) / 100n);
  if (!amounts.length) return amounts;
  const target = total * BigInt(percentages.reduce((a, b) => a + b, 0)) / 100n;
  const largest = percentages.indexOf(Math.max(...percentages));
  amounts[largest] = amounts[largest]! + target - amounts.reduce((a, b) => a + b, 0n);
  return amounts;
}
