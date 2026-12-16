import { bytesToHex } from "./encoding";
import { verifyProof, type ProofEvidence } from "./evidence";
import type { Event as StageEvent } from "./coreceipt";

declare global {
  interface Window {
    transferPack?: { files: Record<string, string>; worker: string };
  }
}

type Cost = { stage?: number; phase: string; cu: number; fee: number; end: number };
export type Archive = { rows: Cost[]; sha256: string };
const num = (n: number) => n.toLocaleString("en-US");
// The viewer, binary downloads, replay and JSON use the same checked bytes.
function proofBuffer(el: (id: string) => HTMLElement, p: ProofEvidence) {
  const {archive, proof} = p;
  const details = el("buffer") as HTMLDetailsElement;
  details.hidden = !archive || !proof;
  details.open = false;
  details.ontoggle = null;
  if (!archive || !proof) return;
  const dump = el("dump"), range = el("byte-range");
  const offset = el("offset") as HTMLInputElement;
  const previous = el("previous") as HTMLButtonElement, next = el("next") as HTMLButtonElement;
  const page = 128;
  let start = 0;
  el("proof-hash").textContent = archive.sha256;
  dump.replaceChildren();
  offset.max = String(proof.length - 1);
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
  display(0);
  return display;
}

export function stage(
  el: (id: string) => HTMLElement,
  events: StageEvent[],
  p: ProofEvidence,
  fee: number,
  cu: number,
) {
  const {archive} = p;
  const rail = el("rail"),
    cursor = el("cursor") as HTMLInputElement,
    cost = el("cost");
  const rows = archive?.rows ?? [];
  const showBytes = proofBuffer(el, p);
  const overlap = rows.some((r,i) => r.phase === "verify" && r.end > (rows[i-1]?.end ?? 0));
  cost.replaceChildren();
  rail.replaceChildren();
  const first = events[0]!,
    last = events.at(-1)!;
  el("span").textContent =
    num(events.length) + " transactions · " + num(last.blockTime - first.blockTime) + " seconds";
  el("caption").textContent = archive
    ? "Compute units per transaction · Log scale" + (overlap ? " · Verification and uploads share transactions" : "")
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
      ? "Selected stage · " + num(sum(rows, "cu")) + " CU and " + num(sum(rows, "fee"))
      : "Final transaction · " + num(cu) + " CU and " + num(fee)) +
    " lamports in fees.";
}

export function attachReplay(el: (id: string) => HTMLElement, p: ProofEvidence, imported = false) {
  el("verify").hidden = !p.proof || !p.vk;
  if (!p.proof || !p.vk) return;
  const controller = new AbortController();
  const name = p.kind === "fill" ? "coreceipt" : p.kind;
  const urls: string[] = [];
  for (const [id, suffix, bytes] of [["proof-link", "-proof.bin", p.proof],
      ["key-link", "-vk.bin", p.vk]] as const) {
    const link = el(id) as HTMLAnchorElement;
    link.download = name + suffix;
    link.href = URL.createObjectURL(new Blob([bytes.slice()], {type:"application/octet-stream"}));
    urls.push(link.href);
  }
  const result = el("verdict");
  const run = el("run") as HTMLButtonElement;
  result.classList.remove("bad");
  result.classList.toggle("ok", imported);
  result.textContent = imported ? "Original proof accepted on import" : "Ready for local verification";
  run.disabled = false;
  run.onclick = async () => {
    const start = performance.now();
    run.disabled = true;
    result.classList.remove("bad", "ok");
    result.textContent = "Checking the proof and key…";
    function done(text: string, error: boolean) {
      if (controller.signal.aborted) return;
      result.textContent = text;
      result.classList.toggle("bad", error);
      result.classList.toggle("ok", !error);
      run.disabled = false;
    }
    try {
      const code = await verifyProof(p, controller.signal);
      if (code < 0) return done("Invalid verifier input (code " + code + ")", true);
      done("Original proof " + (code === 0 ? "accepted" : "rejected (code " + code + ")") +
        " · " + Math.round(performance.now() - start) + " ms", code !== 0);
    } catch (e) {
      done(String(e), true);
    }
  };
  return () => {
    controller.abort();
    for (const url of urls) URL.revokeObjectURL(url);
  };
}
