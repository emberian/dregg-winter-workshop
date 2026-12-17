type Position = { amount: bigint };

/** Total amount and note count of `positions`. */
export function poolBalance(positions: readonly Position[]) {
  const total = { amount: 0n, count: 0 };
  for (const p of positions) {
    total.amount += p.amount;
    total.count++;
  }
  return total;
}
