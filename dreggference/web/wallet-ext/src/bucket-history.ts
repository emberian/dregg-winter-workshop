// SPDX-License-Identifier: AGPL-3.0-or-later
// Public nullifier buckets for each certified pool. The current epoch can grow. Closed epochs are
// immutable. On reopening, the wallet replays the saved prefix into WASM and verifies the complete
// ladder against the current certified account before it returns holdings.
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
