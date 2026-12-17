// Local policy for a private transfer from a single verified pool snapshot.
// Prefer one input unless combining is requested. Among choices of the same size, minimize change.
// Leaf numbers break amount ties. Never identify a note by amount or hash.
type Candidate = {note: {amount: bigint}; snapshot: {indices: readonly number[]}};

export function selectEvmPayment<T extends Candidate>(available: readonly T[], amount: bigint, exact = false, preferPair = false): [T] | [T,T] {
  const limit = 1n << 128n;
  if (amount <= 0n || amount >= limit) throw new Error("Invalid payment amount.");
  const seen = new Set<number>();
  let balance = 0n;
  for (const {note,snapshot} of available) {
    const i = snapshot.indices[0];
    if (i === undefined || !Number.isInteger(i) || i < 0 || i >= 2**32 || seen.has(i) ||
        note.amount <= 0n || note.amount >= limit) throw new Error("Refresh to check the available notes.");
    seen.add(i);
    balance += note.amount;
  }
  if (balance < amount) throw new Error("The amount exceeds your spendable balance.");
  const sorted = available.slice().sort((a,b) => a.note.amount === b.note.amount
    ? a.snapshot.indices[0]! - b.snapshot.indices[0]! : a.note.amount < b.note.amount ? -1 : 1);
  const single = sorted.find(p => exact ? p.note.amount === amount : p.note.amount >= amount);
  if (single && !preferPair) return [single];

  // When too small, no partner can rescue the smaller note. When large
  // enough, no other partner can improve the larger note's total.
  let best: [T,T] | undefined, ceiling = limit;
  let lo = 0, hi = sorted.length - 1;
  while (lo < hi) {
    const a = sorted[lo]!, b = sorted[hi]!;
    const total = a.note.amount + b.note.amount;
    if (total < amount) { lo++; continue; }
    if (total < ceiling) {
      best = [a,b];
      ceiling = total;
      if (total === amount) break;
    }
    hi--;
  }
  if (single && (!best || (exact && ceiling !== amount))) return [single];
  if (exact && ceiling !== amount) throw new Error("Three recipients need an exact total from one or two notes. Leave a slot for change or adjust the amounts.");
  if (!best) throw new Error("No pair fits this amount within the vault limit. One payment can spend at most two notes.");
  return best;
}
