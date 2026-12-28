// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { reflexHome } from "../src/lib/reflex_home.ts";

// Shared with solana-squared-runtime/tests/reflex_home.rs. Shape, Terms, then
// one row per Mind. Spaces separate wire fields, including each key's high 18 bytes.
const [shape, termsRow, ...rows] = readFileSync(new URL("./reflex-home.txt", import.meta.url), "utf8").trim().split("\n");
const terms = termsRow.replaceAll(" ", "");
const cases = rows.map(row => {
  const [name, number, expected, ...fields] = row.split(" ");
  return { name, number: BigInt(number), expected, mind: fields.join("") };
});

for (const { name, number, expected, mind } of cases) {
  test(`agent::home with a bound shape — ${name}`, () => {
    assert.match(expected, /^[0-9a-f]{64}$/);
    assert.equal(reflexHome(terms, mind, number, shape), expected);
    assert.equal(reflexHome(terms.toUpperCase(), mind.toUpperCase(), number, shape.toUpperCase()), expected);
  });
}

test("the address binds the shape, beacon order, number and all 50 recipient bytes", () => {
  assert.deepEqual(cases.map(c => c.name), ["grant", "request-send-wake-pay", "write", "write-wide"]);
  const { mind, number, expected } = cases[2];
  const swapped = terms.slice(0, -128) + terms.slice(-64) + terms.slice(-128, -64);
  assert.notEqual(reflexHome(terms, mind, number, "78".repeat(32)), expected);
  assert.notEqual(reflexHome(swapped, mind, number, shape), expected);
  assert.notEqual(reflexHome(terms, mind, number - 1n, shape), expected);
  assert.notEqual(reflexHome(terms, cases[3].mind, number, shape), expected);
});

test("the address requires exact wire bytes, a u64 number and a 32-byte proof shape", () => {
  const { mind } = cases[2];
  for (const n of [-1n, 1n << 64n, 1, undefined]) assert.throws(() => reflexHome(terms, mind, n, shape));
  for (const pin of ["", shape.slice(2), shape + "00", "xx".repeat(32)]) assert.throws(() => reflexHome(terms, mind, 1n, pin));
  const replace = (hex, index, word) => hex.slice(0, 16 * index) + word + hex.slice(16 * (index + 1));
  for (const bad of [terms + "00", terms.slice(2), replace(terms, 9, "0100000000000000"), replace(terms, 13, "ffffffffffffffff")]) {
    assert.throws(() => reflexHome(bad, mind, 1n, shape));
  }
  for (const bad of [
    mind + "00", mind.slice(0, -2), mind.slice(1), "0100000000000000" + "11".repeat(50),
    replace(mind, 1, "ffffffffffffffff"), replace(mind, 2, "0200000000000000"),
    replace(mind, 7, "0400000000000000"), replace(mind, 8, "0200000000000000"),
  ]) assert.throws(() => reflexHome(terms, bad, 1n, shape));
});
