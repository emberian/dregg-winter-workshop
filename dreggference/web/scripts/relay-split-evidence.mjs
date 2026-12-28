// SPDX-License-Identifier: AGPL-3.0-or-later
// Only the SOL-only agents in relay-split.mjs. See agent/digest.rs,
// Move::asks and wallet-wasm/src/update.rs. All addresses here are hex.
import assert from "node:assert/strict";
import { compressStep, digest50Framed, stepHomeOf } from "../wallet-ext/src/polytope.ts";
import { hex, unhex } from "../wallet-ext/src/wire.ts";

function word(n) {
  const bytes = Buffer.alloc(8);
  bytes.writeBigUInt64LE(BigInt(n));
  return bytes;
}
const block = (a = 0, b = 0, c = 0, d = 0) => Buffer.concat([a, b, c, d].map(word));
const zero = block(), tag = 0x2f5447412f515353n;
const wide = key => Buffer.concat([unhex(key), Buffer.alloc(18)]);
const chain = (...blocks) => blocks.reduce(compressStep, zero);
const words = ws => chain(...ws.map(w => block(w)));
const letter = l => chain(unhex(l.from), block(0, 0, 0, l.fee), words(l.words));
const letters = ls => chain(...ls.map(letter));

// Reconstruct the commitment from the displayed fields. Both agents cut
// exactly once with full room, no earlier dues, no other assets or timer.
export function commitment(a, pin) {
  if (pin === undefined) assert.equal(a.mind.is, "reflex");
  else {
    assert.match(pin, /^(?!0{64}$)[a-f0-9]{64}$/);
    assert.equal(a.mind.is, "brain");
    assert.equal(a.mind.key, pin + "00".repeat(18));
    assert.equal(a.mind.digest, hex(chain(block(tag, 2), unhex(pin), zero)) + "00".repeat(18));
  }
  assert.match(a.mind.digest, /^[0-9a-f]{64}0{36}$/);
  assert.deepEqual([a.wake_at, a.next_mind, a.asset_treasury, a.asset_dues], [null, null, [], []]);
  const fees = a.inbox.reduce((n, l) => n + BigInt(l.fee), 0n);
  const c = a.cut;
  const cut = c ? chain(block(c.slot, 0, c.reward, a.treasury), block(a.room, a.room), letters(c.letters), zero) : zero;
  const dues = a.dues.map(d => {
    assert.ok(d.way === "letter" || d.way === "here");
    return chain(block(d.way === "letter" ? 2 : 0, d.lamports, d.last_slot), unhex(d.to), zero,
      d.way === "letter" ? words(d.words) : zero);
  });
  return hex(chain(block(tag, 3), block(a.treasury, a.spent_epoch, a.spent, a.episodes),
    block(a.inbox.length, fees, dues.length), zero, unhex(a.mind.digest.slice(0, 64)),
    words(a.memory), letters(a.inbox), cut, chain(...dues), zero, zero));
}

// Bind the independently predicted home to the actual verifier and first
// commitment in the account opening. No floor or key change is expected.
export function checkHome(address, shown, number) {
  assert.equal(shown.nonce, "0");
  assert.equal(hex(stepHomeOf(unhex(shown.under), unhex(shown.commitment.slice(0, 64)), number)), address);
}

// The number is from the actual HTTP body. A delivered letter has the salt
// of Mail at the destination, even though the browser requested Collect.
export function deedSalt({ address, number, what, owner, due }) {
  const mail = (to, from, l) => hex(chain(block(tag, 8, number), unhex(to), letter({ ...l, from })));
  let bytes;
  switch (what.move) {
    case "mail": return mail(address, owner, what);
    case "fund": bytes = [word(1), wide(owner), word(what.lamports)]; break;
    case "cut": bytes = [word(2)]; break;
    case "crank": bytes = [word(3), wide(owner), word(0), word(0)]; break;
    case "collect":
      if (due.way === "letter") return mail(due.to, address, { words: due.words, fee: due.lamports });
      assert.equal(due.way, "here");
      assert.equal(due.to, owner);
      bytes = [word(4), word(what.place), wide(owner), word(due.lamports), word(0), word(due.last_slot)];
      break;
    default: assert.fail("Unexpected agent deed");
  }
  return hex(digest50Framed("solana-squared.agent-asks/v1", [wide(address), Buffer.concat(bytes), word(number)]).slice(0, 32));
}

// Each row is a previously verified opening and the change in its balance.
// A successful delivery is ONE transaction with both unsigned agent legs.
export function checkDeed(tape, deed, rows) {
  const salt = deedSalt(deed), matching = tape.filter(t => t.salt === salt);
  assert.equal(matching.length, 1, "expected one settled transaction for the submitted deed");
  const [{ digest, items }] = matching;
  assert.match(digest, /^(?!0{64}$)[a-f0-9]{64}$/);
  assert.equal(items.length, rows.length + 1);
  assert.deepEqual(items.at(-1), { is: "fee", lamports: 0n });
  for (const [i, [before, delta]] of rows.entries()) {
    const leg = items[i];
    assert.equal(leg.is, "leg");
    assert.deepEqual([leg.account, leg.key, leg.floor, leg.signed, leg.lamports, leg.asset, leg.amount],
      [before.address, before.under, null, before.address === deed.owner, delta, "0", 0n]);
    assert.equal(leg.nonce, BigInt(before.nonce));
  }
  return digest;
}
