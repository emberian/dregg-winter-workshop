import { base64ToBytes, bytesToHex, concatBytes, textBytes, u32le } from "../encoding";
import osaka from "./osaka.json";

const tip = 74;
const upload = 3200;
const fmt = (n: number) => n.toLocaleString("en-US");

// The Rust query verifies the exact archive bytes used below, including the
// final edge into the evidence and the order. The bank reads are a drill.
async function preflight(paid: boolean) {
  const packed = (window as Window & { DREGG_FILES?: Record<string, string> }).DREGG_FILES?.["dregg_history.wasm"];
  const wasm = packed
    ? base64ToBytes(packed).slice().buffer
    : await (await fetch("/dregg_history.wasm")).arrayBuffer();
  const data = osaka.map((s) => (s ? base64ToBytes(s) : undefined));
  const headers: Uint8Array[] = [];
  let report = "";
  const { instance } = await WebAssembly.instantiate(wasm, {
    desk: {
      read(key: number, ptr: number, capacity: number) {
        const b = data[key];
        if (!b || b.length > capacity) return 0;
        new Uint8Array(api.memory.buffer, ptr, b.length).set(b);
        if (key > 4) headers.push(b);
        return b.length;
      },
      report(ptr: number, n: number) {
        report = new TextDecoder().decode(new Uint8Array(api.memory.buffer, ptr, n));
      },
    },
  });
  const api = instance.exports as unknown as {
    memory: WebAssembly.Memory;
    query: (mask: number, limit: number, execute: boolean) => number;
  };
  if (!api.query(paid ? 1 : 2, 64, true)) throw Error(report || "Archive verification failed");
  const proof = data[paid ? 3 : 4]!;
  if (
    headers.length !== (paid ? 64 : 48) ||
    (paid ? proof.length <= upload || proof.length > 2 * upload : proof.length > 3500)
  )
    throw Error("Unexpected archive or witness size");
  return { headers, proof, pin: data[0]!, scope: data[1]!.slice(156, 188) };
}

// SDK origin/adapter/history.rs::delta. Each patch costs four bytes plus
// its span. Bridge a gap of up to four unchanged bytes in the same patch.
function deltaSize(next: Uint8Array, previous?: Uint8Array) {
  let size = 3,
    last = -5;
  for (const [i, byte] of next.entries()) {
    if (byte === (previous?.[i] ?? 0)) continue;
    size += Math.min(5, i - last);
    last = i;
  }
  return size;
}

type Capture = Awaited<ReturnType<typeof preflight>>;
function plan({ headers, pin, scope }: Capture) {
  const pages = [];
  let used = 0;
  while (used < headers.length) {
    const room = used ? 3815 : 3693; // signed v1 space after opcode
    const start = used;
    let size = 1; // delta marker
    while (used < headers.length && used - start < 32) {
      const h = headers[used]!;
      if (h.length > 1024) throw Error("Header exceeds delta limit");
      const bytes = deltaSize(h, used === start ? undefined : headers[used - 1]);
      if (size + bytes > room) break;
      size += bytes;
      used++;
    }
    // Cursor::encode for this Osaka capture only. WASM already validated
    // these RLP lists. Here the parent is field 0, height 8 and time 11.
    const h = headers[used - 1]!;
    if (h[3] !== 0xa0 || h[449] !== tip - used + 1 || h[456] !== 0x84) throw Error("Unexpected Osaka layout");
    const cursor = concatBytes(
      textBytes("DRGXHS01"),
      scope,
      h.slice(4, 36),
      pin.slice(32, 92),
      new Uint8Array(7),
      Uint8Array.of(tip - used),
      new Uint8Array(4),
      h.slice(457, 461),
      Uint8Array.of(used),
    );
    pages.push({ first: tip - start, last: tip - used + 1, used, size, room, cursor });
  }
  return pages;
}

export function mountHandoff(root: HTMLElement, run: string): void {
  const paid = run === "sol-eth-paid";
  if (!paid && run !== "sol-eth-refund") throw Error("Expected a SOL → ETH order");
  root.dataset.handoff = run;
  root.innerHTML = `<h3>Take over a stalled relay</h3>
    <p>The relay sent a page and disappeared before getting a reply. You can pay the next fee. Which work can you keep?</p>
    <fieldset disabled>
      <label>Reply lost after<select data-step></select></label>
      <label>Fresh bank read<select data-bank>
        <option value="landed">Page committed</option>
        <option value="prior">Page still pending</option>
        <option value="changed">One byte differs</option>
        <option value="settled">Already settled</option>
      </select></label>
      <label>Available to you<select data-access>
        <option value="suffix">Signers + remaining headers</option>
        <option value="full">All headers, no old keys</option>
        <option value="pruned">Remaining headers, no keys</option>
        <option value="gap">Signers, next header missing</option>
        ${paid ? '<option value="cursor">Cursor key only + headers</option><option value="result">Result key only + headers</option>' : ""}
      </select></label>
    </fieldset>
    <output aria-live="polite">Checking the Osaka archive…</output>
    <p data-calls></p>
    <small>Simulated bank reads. You have the order, target evidence and relay journal. This separate archive uses a supplied checkpoint. The browser signs and sends nothing.</small>
    <details><summary>Inspect the relay journal and packet limits</summary>
      <p>The relay keeps the 596-byte order, chain and deployment pins, target, budget, last confirmed state and predicted next state. Before signing, check the reservation, account address, adapter owner and full cursor against the journal.</p>
      <pre></pre><p data-fact></p><code></code>
      <p>A replacement can pay the fee. Only the cursor signer can advance or close history. The separate result signer controls the witness upload. Check who receives the rent before co-signing a close.</p>
    </details>`;
  const out = root.querySelector("output")!;
  const calls = root.querySelector<HTMLElement>("[data-calls]")!;
  const journal = root.querySelector("code")!;
  const fields = root.querySelector("fieldset")!;
  const step = root.querySelector<HTMLSelectElement>("[data-step]")!;
  const bank = root.querySelector<HTMLSelectElement>("[data-bank]")!;
  const access = root.querySelector<HTMLSelectElement>("[data-access]")!;
  void preflight(paid)
    .then((capture) => {
      if (!root.contains(fields)) return;
      const { headers, proof } = capture;
      const pages = plan(capture);
      const stage = paid
        ? concatBytes(
            textBytes("DRGXUP01"),
            u32le(upload),
            proof.slice(0, upload),
            new Uint8Array(proof.length - upload),
          )
        : null;
      const records = pages.map((p) => p.cursor);
      if (stage) records.push(stage);
      pages.forEach((p, i) => step.add(new Option(`History page ${i + 1} · ${p.first}–${p.last}`)));
      if (stage) step.add(new Option("Payment witness · 3,200 B"));
      step.selectedIndex = 1;
      root.querySelector("pre")!.textContent = [
        "Delta bytes used / available",
        ...pages.map((p, i) => `Page ${i + 1} · ${p.first}–${p.last} · ${fmt(p.size)} / ${fmt(p.room)} B`),
        "32 headers per page · 64 links total",
        "Signed packet limit · 4,096 B",
      ].join("\n");
      const witness = paid
        ? `Upload ${fmt(upload)} B, then send ${fmt(proof.length - upload)} B with the claim.`
        : `Send all ${fmt(proof.length)} B of absence evidence inline with the refund.`;
      root.querySelector("[data-fact]")!.textContent = `Block ${tip - headers.length} · ${witness}`;
      function update() {
        const i = step.selectedIndex;
        const predicted = records[i]!;
        calls.textContent = "";
        journal.textContent =
          i < pages.length
            ? "Sent page · predicted 149-byte cursor · " + bytesToHex(predicted)
            : "Sent upload · expected tag and byte count · " + bytesToHex(predicted.slice(0, 12));
        const show = (message: string, ok = true) => {
          out.dataset.status = ok ? "ok" : "refused";
          out.textContent = message;
        };
        if (bank.value === "settled")
          return show(
            `Stop · The reservation already records the ${paid ? "payout" : "refund"}. No more payment calls. Check any remaining rent separately.`,
          );
        // Simulate losing the acknowledgement on either side of a commit.
        // Before the first witness upload, history is complete but there is
        // no separate witness account yet.
        const prior = predicted === stage ? undefined : records[i - 1];
        const observed = (bank.value === "prior" ? prior : predicted)?.slice();
        if (observed && bank.value === "changed") observed[40] = observed[40]! ^ 1;
        // Match either journal entry, without trusting the sender's page count.
        // A witness stage has a 12-byte prefix and only the written bytes count.
        const matches = (expected?: Uint8Array) => {
          if (!observed || !expected) return observed === expected;
          const size = expected === stage ? upload + 12 : expected.length;
          return (
            observed.length === expected.length && expected.subarray(0, size).every((v, k) => observed[k] === v)
          );
        };
        const committed = matches(predicted) ? i + 1 : matches(prior) ? i : -1;
        if (committed < 0)
          return show(
            "Stop · The account differs from the journal. Recheck the bank and order before sending anything.",
            false,
          );
        const count = Math.min(committed, pages.length);
        const used = pages[count - 1]?.used ?? 0;
        const left = headers.length - used;
        const cursorSigner = ["suffix", "gap", "cursor"].includes(access.value);
        const resultSigner = ["suffix", "gap", "result"].includes(access.value);
        const state = `${count} of ${pages.length} history pages committed · ${used} of 64 links used. `;
        if (left && access.value === "gap")
          return show(
            state + `Blocked · Fetch block ${tip - used} before continuing. A missing header cannot be skipped.`,
            false,
          );
        const restart = left > 0 && used > 0 && !cursorSigner;
        const history = pages.length - (restart ? 0 : count);
        const uploads = paid && (committed <= pages.length || !resultSigner) ? 1 : 0;
        const packets = history + uploads + 1;
        if (restart && access.value === "pruned")
          return show(
            state +
              "Blocked · Recover the cursor signer or obtain the missing prefix for a fresh walk. The current cursor cannot start another walk.",
            false,
          );
        calls.textContent = `${packets} ${packets === 1 ? "packet" : "packets"} through settlement · ${history} history + ${uploads} upload + 1 ${paid ? "claim" : "refund"}. Separate rent cleanup excluded.`;
        if (restart) {
          return show(
            state +
              `Restart at block ${tip} with a new cursor. Read all ${headers.length} headers and send ${pages.length} history pages. Old cursor rent stays locked. ` +
              witness,
          );
        }
        if (left)
          return show(
            state +
              `${used ? "Resume" : "Start"} at page ${count + 1}. Read ${left} headers and send ${pages.length - count} more history ${pages.length - count === 1 ? "page" : "pages"}. ` +
              witness,
          );
        const complete =
          state +
          "No header reads. " +
          (cursorSigner ? "" : "Use the finished cursor read-only. Its rent stays locked. ");
        if (committed > pages.length) {
          if (!resultSigner)
            return show(
              complete +
                "The staged 3,200 B need the old result signer. Start a new upload with a fresh signer. Old stage rent stays locked. " +
                witness,
            );
          return show(
            complete +
              `The staged 3,200 B match. Send only the last ${fmt(proof.length - upload)} B with the claim.`,
          );
        }
        show(complete + "Use a fresh result signer. " + witness);
      }
      fields.disabled = false;
      step.onchange = bank.onchange = access.onchange = update;
      update();
    })
    .catch((error: unknown) => {
      out.dataset.status = "error";
      out.textContent =
        "Cannot plan a handoff · " + (error instanceof Error ? error.message : "Archive unavailable");
    });
}
