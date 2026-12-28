// SPDX-License-Identifier: AGPL-3.0-or-later
// The verifier is played. The wallet parses real tape words, including the order
// of the holder, issuer and rights legs and signed changes in base units.
export function venueBatch(seq, { tx, venue, owner, cash, asset, tokens, issue = false, nonce = 0n, fee = 5000n }) {
  const word = n => {
    const b = Buffer.alloc(8);
    b.writeBigUInt64LE(BigInt.asUintN(64, BigInt(n)));
    return b.toString("hex");
  };
  const zeros = n => word(0).repeat(n);
  const item = (tag, data = "") => word(tag) + zeros(3) + data;
  const leg = (at, payment, units, signed = false, id = asset, count = 0n) =>
    item(8, at + zeros(5) + word(count) + zeros(18) + word(payment) + word(id) + word(units) + word(Number(signed)) + zeros(4));
  const holder = leg(owner, cash, tokens, !issue, asset, nonce), market = leg(venue, -cash - fee, -tokens);
  const rights = ["a1", "a2", "a3"].map(b => leg(b.repeat(32), 0, 0, false, 0)).join("");
  return { seq: String(seq), handoffs_hex: "", header_hex: Number(seq).toString(16).padStart(2, "0"),
    cert_hex: "00".repeat(12), availability_hex: "00".repeat(55), exits: [],
    data_hex: zeros(20) + item(6, tx + zeros(8)) + (issue ? market + holder + rights : holder + market) +
      item(10, word(fee) + zeros(3)) + item(3) };
}
