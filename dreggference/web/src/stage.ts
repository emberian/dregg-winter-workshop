import type { Event as StageEvent } from "./coreceipt";

type Cost = { stage?: number; phase: string; cu: number; fee: number; end: number };
export type Archive = { rows: Cost[]; sha256: string };
const num = (n: number) => n.toLocaleString("en-US");
export function stage(
  events: StageEvent[],
  archive: Archive | undefined,
  fee: number,
  cu: number,
) {
  const el = (id: string) => document.getElementById(id)!;
  const rail = el("rail"),
    cursor = el("cursor") as HTMLInputElement,
    cost = el("cost");
  const rows = archive?.rows ?? [];
  cost.replaceChildren();
  rail.replaceChildren();
  const first = events[0]!,
    last = events.at(-1)!;
  el("span").textContent =
    num(events.length) + " transactions · " + num(last.blockTime - first.blockTime) + " seconds";
  el("caption").textContent = archive
    ? "Every bar is a transaction. Height shows compute units on a logarithmic scale. Select a phase or drag to inspect the work behind one swap."
    : "Successful transactions touching this proof stage through the fill. Bar height shows elapsed time since the preceding transaction.";
  const sum = (group: Cost[], key: "cu" | "fee") => group.reduce((s, r) => s + r[key], 0);
  const select = (i: number) => {
    cursor.value = String(i);
    cursor.dispatchEvent(new Event("input"));
  };
  const labels: Record<string, string> = {
    init: "Allocate",
    upload: "Upload",
    freeze: "Freeze",
    verify: "Verify",
    settle: "Settle",
  };
  for (const k of Object.keys(labels)) {
    const group = rows.filter((r) => r.phase === k);
    if (!group.length) continue;
    const b = document.createElement("button"),
      head = document.createElement("b");
    head.textContent = labels[k] + " × " + group.length;
    b.append(head, num(sum(group, "cu")) + " CU");
    b.onclick = () => select(rows.indexOf(group[0]!));
    cost.append(b);
  }
  events.forEach((e, i) => {
    const bar = document.createElement("span"),
      row = rows[i];
    bar.className = row?.phase ?? "";
    bar.style.height =
      Math.min(
        54,
        row ? 9 * Math.log10(1 + row.cu) : 8 + 4 * (e.blockTime - (events[i - 1]?.blockTime ?? e.blockTime)),
      ) + "px";
    bar.onclick = () => select(i);
    rail.append(bar);
  });
  cursor.max = String(events.length - 1);
  cursor.oninput = () => {
    const i = Number(cursor.value),
      e = events[i]!,
      row = rows[i];
    const previous = rows[i - 1];
    const bytes = row?.phase !== "upload" ? "" :
      previous && Number.isSafeInteger(previous.end) && previous.end >= 0 &&
        Number.isSafeInteger(row.end) && row.end > previous.end
        ? " · bytes " + num(previous.end) + "–" + num(row.end - 1)
        : " · byte range unavailable";
    el("position").textContent =
      "#" +
      (i + 1) +
      " · +" +
      (e.blockTime - first.blockTime) +
      " s · slot " +
      num(e.slot) +
      (row ? " · " + labels[row.phase] + " · " + num(row.cu) + " CU" + bytes : "");
    el("running").textContent = row?.stage === undefined ? "" :
      "After #" + num(i + 1) + " · " + num(row.stage) + " lamports in stage · " +
      num(sum(rows.slice(0, i + 1), "fee")) + " lamports paid so far";
    const a = el("event") as HTMLAnchorElement;
    a.href = "https://explorer.solana.com/tx/" + encodeURIComponent(e.signature) + "?cluster=devnet";
    a.textContent = e.signature.slice(0, 9) + "…" + e.signature.slice(-8) + " ↗";
    Array.from(rail.children).forEach((x, j) => x.classList.toggle("on", j === i));
  };
  select(events.length - 1);
  el("resources").textContent =
    (archive
      ? "Whole operation · " + num(sum(rows, "cu")) + " CU and " + num(sum(rows, "fee"))
      : "Final transaction · " + num(cu) + " CU and " + num(fee)) +
    " lamports in fees.";
}

let worker: Worker | undefined;
export function attachReplay(receipt: string, archive?: Archive) {
  worker?.terminate();
  document.getElementById("verify")!.hidden = !archive;
  if (!archive) return;
  const result = document.getElementById("verdict")!;
  const run = document.getElementById("run") as HTMLButtonElement;
  const flip = document.getElementById("flip") as HTMLButtonElement;
  result.textContent = "";
  run.disabled = flip.disabled = false;
  function start(changed: boolean) {
    worker?.terminate();
    const start = performance.now();
    run.disabled = flip.disabled = true;
    result.textContent = "Loading proof, key and verifier…";
    function done(text: string, error: boolean) {
      result.textContent = text;
      result.classList.toggle("bad", error);
      run.disabled = flip.disabled = false;
      worker?.terminate();
    }
    worker = new Worker(new URL("./explorer-worker.ts", import.meta.url), { type: "module" });
    worker.onerror = () => done("Could not run the verifier.", true);
    worker.onmessage = ({ data }) => {
      if (data.error) return done(data.error, true);
      const label = changed ? "One-bit edit" : "Original proof";
      done(
        label +
          (data.code === 0 ? " accepted" : " rejected (code " + data.code + ")") +
          " · " +
          Math.round(performance.now() - start) +
          " ms including load",
        data.code !== 0,
      );
    };
    worker.postMessage({ receipt, flip: changed, sha256: archive!.sha256 });
  }
  run.onclick = () => start(false);
  flip.onclick = () => start(true);
}
