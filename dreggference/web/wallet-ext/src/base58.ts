// SPDX-License-Identifier: AGPL-3.0-or-later
const ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
export function base58(b: Uint8Array): string {
  let n = 0n, out = "";
  for (const x of b) n = (n << 8n) | BigInt(x);
  for (; n; n /= 58n) out = ALPHABET[Number(n % 58n)] + out;
  for (const x of b) { if (x) break; out = "1" + out; }
  return out;
}
