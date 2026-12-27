// SPDX-License-Identifier: AGPL-3.0-or-later
// Public nullifier buckets for each certified pool. The current epoch can grow. Closed epochs are
// immutable. On reopening, the wallet replays the saved prefix into WASM and verifies the complete
// ladder against the current certified account before it returns holdings.
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { concat, hex, unhex } from "./wire.ts";

/** Fixed-width `SSQBK001` vPIR bucket row geometry matching `oblivious_naming::remote::notes`. */
export const BUCKET_PAGE_NULLIFIERS = 16;
export const BUCKET_ROW_HEADER = 26;
export const BUCKET_ROW_BYTES = BUCKET_ROW_HEADER + BUCKET_PAGE_NULLIFIERS * 32;
const BUCKET_MAGIC = new TextEncoder().encode("SSQBK001");
const TAG_PIN = new TextEncoder().encode("SSQBKPIN");
const TAG_ROW = new TextEncoder().encode("SSQBKROW");

function le64(n: bigint): Uint8Array {
  const b = new Uint8Array(8);
  new DataView(b.buffer).setBigUint64(0, n, true);
  return b;
}

function tshake32(parts: Uint8Array[]): Uint8Array {
  return turboshake256(concat(parts), { D: 0x1f, dkLen: 32 });
}

/** Verify a fixed-width `538 B` nullifier-bucket vPIR table against its canonical `SSQBKPIN` digest
 * (matching `oblivious_naming::remote::notes::bucket_snapshot` bit-for-bit, adding 0 B to WASM). */
export function verifyBucketTable(
  params: { vault: string; firstEpoch: string; epoch: string; seq: string; notes: string; pin: string },
  table: Uint8Array,
): { rowWidth: number; rows: number } {
  if (!table.length || table.length % BUCKET_ROW_BYTES !== 0 || table.length > (64 << 20)) {
    throw new Error("Invalid nullifier bucket table.");
  }
  const rows = table.length / BUCKET_ROW_BYTES;
  let root = tshake32([
    TAG_PIN,
    unhex(params.vault),
    le64(BigInt(params.firstEpoch)),
    le64(BigInt(params.epoch)),
    le64(BigInt(params.seq)),
    unhex(params.notes),
    le64(BigInt(rows)),
  ]);
  for (let i = 0; i < rows; i++) {
    root = tshake32([TAG_ROW, root, table.subarray(i * BUCKET_ROW_BYTES, (i + 1) * BUCKET_ROW_BYTES)]);
  }
  if (hex(root) !== params.pin.toLowerCase()) {
    throw new Error("The nullifier bucket table does not match its snapshot pin.");
  }
  return { rowWidth: BUCKET_ROW_BYTES, rows };
}

/** Strictly decode verified `SSQBK001` vPIR bucket rows for `fromEpoch..=toEpoch` into hex nullifier lists. */
export function decodeBucketsFromRows(fromEpoch: string, toEpoch: string, bytes: Uint8Array): string[][] {
  if (!bytes.length || bytes.length % BUCKET_ROW_BYTES !== 0) {
    throw new Error("Invalid nullifier bucket rows.");
  }
  const first = BigInt(fromEpoch), last = BigInt(toEpoch);
  if (last < first) throw new Error("Invalid nullifier bucket epoch range.");
  const span = Number(last - first + 1n);
  const out: string[][] = Array.from({ length: span }, () => []);
  const totals: (number | undefined)[] = Array(span).fill(undefined);
  const pages: number[] = Array(span).fill(0);
  const count = bytes.length / BUCKET_ROW_BYTES;
  for (let i = 0; i < count; i++) {
    const row = bytes.subarray(i * BUCKET_ROW_BYTES, (i + 1) * BUCKET_ROW_BYTES);
    for (let k = 0; k < 8; k++) if (row[k] !== BUCKET_MAGIC[k]) throw new Error("Bad bucket row magic.");
    const view = new DataView(row.buffer, row.byteOffset, row.byteLength);
    const epoch = view.getBigUint64(8, true);
    const total = view.getUint32(16, true);
    const page = view.getUint32(20, true);
    const items = view.getUint16(24, true);
    if (items > BUCKET_PAGE_NULLIFIERS || epoch < first || epoch > last) {
      throw new Error("Invalid nullifier bucket row header.");
    }
    const idx = Number(epoch - first);
    if (pages[idx] !== page) throw new Error("Out-of-order nullifier bucket page.");
    if (totals[idx] !== undefined && totals[idx] !== total) throw new Error("Conflicting nullifier bucket count.");
    totals[idx] = total;
    const end = BUCKET_ROW_HEADER + items * 32;
    for (let j = end; j < BUCKET_ROW_BYTES; j++) {
      if (row[j] !== 0) throw new Error("Non-zero padding in nullifier bucket row.");
    }
    for (let j = 0; j < items; j++) {
      out[idx]!.push(hex(row.subarray(BUCKET_ROW_HEADER + j * 32, BUCKET_ROW_HEADER + (j + 1) * 32)));
    }
    pages[idx]! += 1;
  }
  for (let idx = 0; idx < span; idx++) {
    if (totals[idx] === undefined || out[idx]!.length !== totals[idx]) {
      throw new Error("Incomplete nullifier bucket reply.");
    }
  }
  return out;
}

type Head = { first: string; epoch: string; open: string[] };
type Reply = { first_epoch: string; from: string; epoch: string; buckets: string[][] };
type Resume = { from: string; memory: bigint; closed: string[][]; hasHead: boolean };
const request = <T>(r: IDBRequest<T>) => new Promise<T>((ok, no) => {
  r.onsuccess = () => ok(r.result); r.onerror = () => no(r.error);
});
let opening: Promise<IDBDatabase> | undefined;
function database() {
  return opening ??= new Promise<IDBDatabase>((ok, no) => {
    const r = indexedDB.open("solana2-public-nullifier-history", 1);
    r.onupgradeneeded = () => { r.result.createObjectStore("heads"); r.result.createObjectStore("epochs"); };
    r.onblocked = () => no(new Error("Another wallet is blocking the note history database."));
    r.onerror = () => no(r.error);
    r.onsuccess = () => {
      const db = r.result;
      db.onversionchange = () => { db.close(); opening = undefined; };
      ok(db);
    };
  }).catch(e => { opening = undefined; throw e; });
}
const epochKey = (n: bigint) => n.toString().padStart(20, "0");

export async function resumeBuckets(pool: string, cursor: string): Promise<Resume> {
  const tx = (await database()).transaction(["heads", "epochs"]);
  const head = await request(tx.objectStore("heads").get(pool)) as Head | undefined;
  const memory = BigInt(cursor);
  if (!head) return { from: "0", memory, closed: [], hasHead: false };
  const end = BigInt(head.epoch);
  if (memory > 0n) return { from: (memory < end ? memory : end).toString(), memory, closed: [], hasHead: true };
  const first = BigInt(head.first);
  if (first === end) return { from: head.epoch, memory, closed: [], hasHead: true };
  const range = IDBKeyRange.bound([pool, epochKey(first)], [pool, epochKey(end)], false, true);
  const closed = await request(tx.objectStore("epochs").getAll(range)) as string[][];
  if (BigInt(closed.length) !== end - BigInt(head.first)) throw new Error("The saved note history is incomplete.");
  return { from: head.epoch, memory, closed, hasHead: true };
}

/** The slice (and any locally saved prefix) the in-memory verifier has yet to absorb. */
export function verificationBuckets(resume: Resume, reply: Reply) {
  const first = BigInt(reply.first_epoch), from = BigInt(reply.from), epoch = BigInt(reply.epoch);
  const asked = BigInt(resume.from) || first;
  if (from !== asked || from < first || epoch < from || BigInt(reply.buckets.length) !== epoch - from + 1n) {
    throw new Error("The node returned a different range of nullifier epochs.");
  }
  if (resume.memory === 0n) {
    if (BigInt(resume.closed.length) !== from - first) throw new Error("The saved note history has a different first epoch.");
    return { from: reply.first_epoch, buckets: resume.closed.concat(reply.buckets) };
  }
  if (resume.memory < from || resume.memory > epoch) throw new Error("The node returned an older nullifier checkpoint.");
  return { from: resume.memory.toString(), buckets: reply.buckets.slice(Number(resume.memory - from)) };
}

/** Append an already verified response. The transaction compares the previous open epoch, even if
 * another tab advanced it while this response was being verified. */
export async function rememberBuckets(pool: string, b: Reply): Promise<void> {
  const db = await database();
  return new Promise((ok, no) => {
    const tx = db.transaction(["heads", "epochs"], "readwrite");
    let failure: Error | undefined;
    tx.oncomplete = () => ok();
    tx.onabort = () => no(failure ?? tx.error ?? new Error("Could not save the verified note history."));
    const heads = tx.objectStore("heads"), get = heads.get(pool);
    get.onsuccess = () => {
      try {
        const old = get.result as Head | undefined;
        const from = BigInt(b.from), end = BigInt(b.epoch), next = BigInt(old?.epoch ?? b.first_epoch);
        if ((old && old.first !== b.first_epoch) || next < from || next > end) throw new Error("The verified note history changed while syncing.");
        const offset = Number(next - from), open = b.buckets[offset]!;
        if (old && !old.open.every((nf, i) => open[i] === nf)) throw new Error("The certified account rolled back a recorded nullifier.");
        if (old?.epoch === b.epoch && old.open.length === open.length) return;
        const epochs = tx.objectStore("epochs");
        for (let i = offset; i < b.buckets.length - 1; i++) epochs.add(b.buckets[i], [pool, epochKey(from + BigInt(i))]);
        heads.put({ first: b.first_epoch, epoch: b.epoch, open: b.buckets.at(-1)! } satisfies Head, pool);
      } catch (e) { failure = e instanceof Error ? e : new Error(String(e)); tx.abort(); }
    };
  });
}
