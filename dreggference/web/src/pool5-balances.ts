import type { LeafTree } from "./sync";

type Position = { tree: LeafTree; amount: bigint };

// Distinct settlement authorities. Neither a proof nor a withdrawal can
// combine Pool5 and Spine positions under a single membership root.
export function balancesByTree(positions: readonly Position[]) {
  const totals = {
    pool5_l1: { amount: 0n, count: 0 },
    layerless_spine: { amount: 0n, count: 0 },
  };
  for (const p of positions) {
    const balance = totals[p.tree];
    balance.amount += p.amount;
    balance.count++;
  }
  return totals;
}
