import { sha256 } from "@noble/hashes/sha2.js";
import { bytesToHex, base64ToBytes } from "./encoding";
import type { Event as StageEvent } from "./coreceipt";

declare global {
  interface Window {
    transferPack?: { files: Record<string, string>; worker: string };
  }
}

type Cost = { stage?: number; phase: string; cu: number; fee: number; end: number };
export type Archive = { rows: Cost[]; sha256: string };
const num = (n: number) => n.toLocaleString("en-US");
// The stage archive records exclusive upload end offsets. Bind the proof
// viewer to the same bytes as the worker, without loading it on every visit.
function proofBuffer(el: (id: string) => HTMLElement, archive: Archive | undefined, transfer: boolean) {
  const details = el("buffer") as HTMLDetailsElement;
  details.hidden = !archive;
  details.open = false;
  details.ontoggle = null;
  if (!archive) return;
  const dump = el("dump"), range = el("byte-range");
  const offset = el("offset") as HTMLInputElement;
  const previous = el("previous") as HTMLButtonElement, next = el("next") as HTMLButtonElement;
  const path = transfer ? "transfer-proof.bin" : "coreceipt-proof.bin";
  const page = 128;
  let proof: Uint8Array | undefined;
  let start = 0;
  el("proof-hash").textContent = archive.sha256;
  dump.replaceChildren();
  previous.disabled = next.disabled = offset.disabled = true;
  function display(at: number) {
    start = Math.max(0, Math.floor(at));
    offset.value = String(start);
    if (!proof) return;
    const stop = Math.min(start + page, proof.length);
    range.textContent = "Bytes " + num(start) + "–" + num(stop - 1) + " of " + num(proof.length);
    previous.disabled = start === 0;
    next.disabled = stop === proof.length;
    dump.replaceChildren();
    for (let pos = start; pos < stop; pos += 8) {
      const address = document.createElement("span"), bytes = document.createElement("code");
      address.textContent = String(pos).padStart(6, "0");
      bytes.textContent = bytesToHex(proof.subarray(pos, Math.min(pos + 8, stop))).match(/../g)!.join(" ");
      dump.append(address, bytes);
    }
  }
  offset.onchange = () => display(Math.min(Number(offset.value), Number(offset.max)));
  offset.onkeydown = event => { if (event.key === "Enter") offset.blur(); };
  previous.onclick = () => display(start - page);
  next.onclick = () => display(start + page);
  let loading = false;
  const load = async () => {
    if (!details.open || proof || loading) return;
    loading = true;
    range.textContent = "Reading proof…";
    try {
      const file = window.transferPack
        ? base64ToBytes(window.transferPack.files[path]!)
        : new Uint8Array(await (await fetch("/" + path)).arrayBuffer());
      if (!details.isConnected || details.ontoggle !== load) return;
      if (bytesToHex(sha256(file)) !== archive.sha256 || file.length !== archive.rows.at(-1)?.end) {
        throw Error("Proof length or checksum mismatch");
      }
      proof = file;
      offset.disabled = false;
      offset.max = String(file.length - 1);
      display(start);
    } catch (error) {
      if (details.ontoggle === load) range.textContent = String(error);
    } finally {
      loading = false;
    }
  };
  details.ontoggle = load;
  return display;
}

export function stage(
  el: (id: string) => HTMLElement,
  events: StageEvent[],
  archive: Archive | undefined,
  fee: number,
  cu: number,
  transfer = false,
) {
  const rail = el("rail"),
    cursor = el("cursor") as HTMLInputElement,
    cost = el("cost");
  const rows = archive?.rows ?? [];
  const showBytes = proofBuffer(el, archive, transfer);
  cost.replaceChildren();
  rail.replaceChildren();
  const first = events[0]!,
    last = events.at(-1)!;
  el("span").textContent =
    num(events.length) + " transactions · " + num(last.blockTime - first.blockTime) + " seconds";
  el("caption").textContent = archive
    ? "Compute units per transaction · Log scale" + (transfer ? " · Verification includes the freeze step" : "")
    : "Seconds since the previous successful transaction on this stage";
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
    head.textContent = labels[k] + " · " + group.length;
    b.className = k;
    b.append(head, num(sum(group, "cu")) + " CU");
    b.onclick = () => select(rows.indexOf(group[0]!));
    cost.append(b);
  }
  events.forEach((e, i) => {
    const bar = document.createElement("span"),
      row = rows[i];
    bar.className = row?.phase ?? "";
    bar.style.height = Math.min(100, row ? 16 * Math.log10(1 + row.cu) :
      4 + 6 * (e.blockTime - (events[i - 1]?.blockTime ?? e.blockTime))) + "%";
    bar.title = "#" + (i+1) + (row ? " · " + labels[row.phase] + " · " + num(row.cu) + " CU" : "");
    bar.onclick = () => select(i);
    rail.append(bar);
  });
  cursor.max = String(events.length - 1);
  cursor.oninput = () => {
    const i = Number(cursor.value),
      e = events[i]!,
      row = rows[i];
    const previous = rows[i - 1];
    const begin = previous?.end ?? 0;
    const bytes = row && Number.isSafeInteger(begin) && begin >= 0 &&
        Number.isSafeInteger(row.end) && row.end > begin
        ? " · bytes " + num(begin) + "–" + num(row.end - 1) : "";
    if (bytes) showBytes?.(begin);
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
    cursor.setAttribute("aria-valuetext", el("position").textContent!);
    for (const button of cost.children) {
      button.setAttribute("aria-pressed", String(button.className === row?.phase));
    }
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

export function attachReplay(el: (id: string) => HTMLElement, receipt: string, archive?: Archive, transfer = false) {
  let worker: Worker | undefined;
  el("verify")!.hidden = !archive;
  if (!archive) return;
  const name = transfer ? "transfer" : "coreceipt";
  for (const [id, suffix] of [["proof-link", "-proof.bin"], ["key-link", "-vk.bin"]] as const) {
    const link = el(id) as HTMLAnchorElement;
    const path = name + suffix;
    link.download = path;
    link.href = window.transferPack ? "data:application/octet-stream;base64," + window.transferPack.files[path] : "/" + path;
  }
  const result = el("verdict")!;
  const run = el("run") as HTMLButtonElement;
  const flip = el("flip") as HTMLButtonElement;
  result.classList.remove("bad", "ok");
  result.textContent = "Archived proof · WebAssembly verifier idle";
  run.disabled = flip.disabled = false;
  function start(changed: boolean) {
    worker?.terminate();
    const start = performance.now();
    run.disabled = flip.disabled = true;
    result.classList.remove("bad", "ok");
    result.textContent = "Loading proof, key and verifier…";
    function done(text: string, error: boolean) {
      result.textContent = text;
      result.classList.toggle("bad", error);
      result.classList.toggle("ok", !error);
      run.disabled = flip.disabled = false;
      worker?.terminate();
    }
    if (window.transferPack) {
      const url = URL.createObjectURL(new Blob([window.transferPack.worker], { type: "text/javascript" }));
      worker = new Worker(url);
      URL.revokeObjectURL(url);
    } else {
      worker = new Worker(new URL("./explorer-worker.ts", import.meta.url), { type: "module" });
    }
    worker.onerror = () => done("Could not run the verifier.", true);
    worker.onmessage = ({ data }) => {
      if (data.error) return done(data.error, true);
      // Negative codes are input errors, not rejections by the proof verifier.
      if (data.code < 0) return done("Invalid verifier input (code " + data.code + ")", true);
      const label = changed ? "One-bit edit" : "Original proof";
      done(
        label +
          (data.code === 0 ? " accepted" : " rejected (code " + data.code + ")") +
          " · " +
          Math.round(performance.now() - start) +
          " ms including load",
        changed ? data.code === 0 : data.code !== 0,
      );
    };
    worker.postMessage({ receipt, flip: changed, sha256: archive!.sha256, transfer, files: window.transferPack?.files });
  }
  run.onclick = () => start(false);
  flip.onclick = () => start(true);
  return () => worker?.terminate();
}
