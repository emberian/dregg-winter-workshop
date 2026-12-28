// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { checkExitReplay, readExitFile } from "../src/lib/exit_file.ts";

// solana-squared-runtime/src/exit_file.rs frames a snapshot and, for a pool, a notes history.
// Decoding the ledger and proving its openings is exercised by the browser journey.
function frame(seq, notes = '{"seq":7}') {
  const u64 = n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n)); return b; };
  const ledger = Buffer.concat([Buffer.from("SSQLED02"), Buffer.alloc(84)]);
  return Buffer.concat([Buffer.from("SSQEND01"), u64(seq), u64(ledger.length), ledger, u64(notes.length), Buffer.from(notes)]);
}
const response = bytes => new Response(bytes, { headers: { "Content-Type": "application/octet-stream" } });

test("only the requested settled state can replace a browser's exit file", async () => {
  const file = frame(7);
  assert.deepEqual(await readExitFile(response(file), 7, true), new Uint8Array(file));
  for (const seq of [6, 8, 2n ** 63n]) await assert.rejects(readExitFile(response(frame(seq)), 7, true));
  await assert.rejects(readExitFile(new Response(null, { status: 503 }), 7, true));
  await assert.rejects(readExitFile(new Response("<!doctype html>"), 7, true));
});

test("a truncated frame, trailing bytes or missing notes cannot displace a working file", async () => {
  const file = frame(7);
  for (const cut of [0, 8, 21, 32, file.length - 1]) await assert.rejects(readExitFile(response(file.subarray(0, cut)), 7, true));
  await assert.rejects(readExitFile(response(Buffer.concat([file, Buffer.of(0)])), 7, true));
  file[1] = 0;
  await assert.rejects(readExitFile(response(file), 7, true));
  const noNotes = frame(7, "");
  await assert.rejects(readExitFile(response(noNotes), 7, true));
  assert.deepEqual(await readExitFile(response(noNotes), 7, false), new Uint8Array(noNotes));
});

test("a file with a valid wrapper but no ledger is refused before writing it", async () => {
  const file = frame(7);
  file[24] = 0;
  await assert.rejects(readExitFile(response(file), 7, true));
});

test("an unsigned exit.ssq count cannot be converted to a custody proof count", async () => {
  const file = frame(9, '{"seq":9}');
  assert.deepEqual(await readExitFile(response(file), 9, true), new Uint8Array(file));
  await assert.rejects(readExitFile(response(file), 2, true), /count/);
  await assert.rejects(readExitFile(response(frame(2n ** 53n)), 2 ** 53, true));

  const state = { stateRootHex: "ab".repeat(32), inbox: 9 };
  const vault = { ...state, seq: 2 }, replay = { ...state, seq: 9 };
  assert.throws(() => checkExitReplay(vault, replay, false, true), /9 batches.*2 settlement proofs/);
  checkExitReplay(vault, vault, false, true);
  for (const change of [{ inbox: 8 }, { stateRootHex: "ba".repeat(32) }]) {
    assert.throws(() => checkExitReplay(vault, { ...vault, ...change }, false, true));
  }
  // The direct bridge records one logical count.
  checkExitReplay(replay, replay, true, true);
  assert.throws(() => checkExitReplay(vault, replay, true, true));
  assert.throws(() => checkExitReplay(vault, replay, true, false));
});

test("coded stripes can recover the exact custody state without claiming its history", () => {
  for (const inbox of [8, 9]) {
    const vault = { stateRootHex: "cd".repeat(32), seq: 2, inbox };
    const replay = { ...vault, seq: 9 };
    checkExitReplay(vault, replay, false, false);
    for (const change of [{ inbox: inbox - 1 }, { stateRootHex: "bb".repeat(32) }, { seq: 1 }, { seq: 2 ** 53 }]) {
      assert.throws(() => checkExitReplay(vault, { ...replay, ...change }, false, false));
    }
    assert.throws(() => checkExitReplay({ ...vault, seq: 0 }, replay, false, false));
    const unsafe = { ...vault, inbox: 2 ** 53 };
    assert.throws(() => checkExitReplay(unsafe, unsafe, false, true));
  }
});
