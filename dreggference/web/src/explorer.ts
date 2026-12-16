import markup from "./explorer.html?raw";
import { sha256 } from "@noble/hashes/sha2.js";
import { bytesToHex, base64ToBytes } from "./encoding";
import { deployment, type Deployment } from "./pool5-deployment";
import { stage, attachReplay, type Archive } from "./stage";
import { DreggFiApi, explorerTransactionUrl } from "./api";
import {
  capturedCosts,
  inspect,
  inspectTransfer,
  TRANSFER,
  pathRoot,
  SAMPLE,
  POOL,
  PROGRAM,
  type Tx,
  type Event,
  type Account,
  type Capture,
} from "./coreceipt";
const short = (s: string) => s.slice(0, 9) + "…" + s.slice(-8);
const num = (v: number) => v.toLocaleString("en-US");
const tier = (v: number | undefined) => (v === 1 ? "Everyday80" : v === 2 ? "Standard128" : "Unknown");
const api = new DreggFiApi(location.origin);
function money(v: bigint, dec: number, mint: string) {
  const asset =
    mint === "So11111111111111111111111111111111111111112"
      ? "wSOL"
      : mint === "3YYSHmESb13UkRMZyUncP3o3PqcTHHk69mYpYSkdorw6"
        ? "USDC"
        : short(mint);
  const digits = v.toString().padStart(dec + 1, "0");
  return (
    (dec ? (digits.slice(0, -dec) + "." + digits.slice(-dec)).replace(/\.?0+$/, "") : digits) + " " + asset
  );
}
async function rpc<T>(method: string, ...params: unknown[]): Promise<T> {
  const response = await fetch("https://api.devnet.solana.com", {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
    signal: AbortSignal.timeout(13000),
    credentials: "omit",
  });
  if (!response.ok) throw Error("Devnet RPC HTTP " + response.status);
  const body = await response.json();
  if (!body.result) throw Error("No finalized " + method + " result available");
  return body.result as T;
}
type Evidence = { active?: Deployment; paths?: Capture["path"][] } & Pick<Capture, "transaction" | "pool"> & Partial<Pick<Capture, "path" | "leaf" | "history">>;
function readStatement(tx: Tx, p: Account, sig: string, active?: Deployment) {
  return (active && inspectTransfer(tx, p, sig, active)) ?? inspect(tx, p, sig, active);
}

const transferCapture = "836cc9af24877cdfb2fdaafc7d13b1bc8ccf922d80c19203b619ee0e6768df69";
async function capturedTransfer() {
  const bytes = window.transferPack
    ? base64ToBytes(window.transferPack.files["transfer-devnet.json"]!)
    : new Uint8Array(await (await fetch("/transfer-devnet.json")).arrayBuffer());
  if (bytesToHex(sha256(bytes)) !== transferCapture) throw Error("Transfer evidence checksum mismatch.");
  const {status, transaction, pool, history, paths, archive} = JSON.parse(new TextDecoder().decode(bytes));
  const active = deployment(status);
  const data: Evidence = {transaction, pool, history, paths, active};
  return { data, archive: archive as Archive };
}

async function live(sig: string): Promise<Evidence> {
  const active = sig === SAMPLE ? undefined : deployment(await api.status());
  const [transaction, pool] = await Promise.all([
    rpc<Tx>("getTransaction", sig, {
      encoding: "json",
      maxSupportedTransactionVersion: 1,
      commitment: "finalized",
    }),
    rpc<Account>("getAccountInfo", active?.address ?? POOL, { encoding: "base64", commitment: "finalized" }),
  ]);
  const f = readStatement(transaction, pool, sig, active),
    data: Evidence = { transaction, pool, ...(active ? { active } : {}) };
  await Promise.allSettled([
    rpc<(Event & { err: unknown })[]>("getSignaturesForAddress", f.stage, {
      limit: 1000,
      commitment: "finalized",
    }).then((events) => {
      data.history = events.filter((x) => x.err === null && x.slot <= transaction.slot).reverse();
    }),
    api.sync("outputs" in f ? f.first : Math.max(0, f.pool.count - 64), 64).then((s) => {
      if (s.pool_root !== f.pool.root) return;
      if ("outputs" in f) {
        const paths = s.paths as Record<number, Capture["path"]>;
        const pair = [paths[f.first], paths[f.first + 1]];
        if (pair.every(Boolean)) data.paths = pair as Capture["path"][];
        return;
      }
      const items = s.association_witnesses as { note_cm: string; deposit_leaf_idx: string }[];
      const row = items.find((x) => x.note_cm === f.proceeds);
      if (row) {
        const idx = Number(row.deposit_leaf_idx);
        const path = (s.paths as Record<number, Capture["path"]>)[idx];
        if (path) {
          data.path = path;
          data.leaf = idx;
        }
      }
    }),
  ]);
  return data;
}
/** Inline explorer. The embedding application owns navigation and URLs. */
export function mountExplorer(root: HTMLElement, signature = TRANSFER) {
  const el = (id: string) => root.querySelector<HTMLElement>("#" + id)!;
  const input = (id: string) => el(id) as HTMLInputElement;
  const write = (id: string, s: string) => {
    el(id).textContent = s;
  };
  const link = (id: string, sig: string, label: string) => {
    (el(id) as HTMLAnchorElement).href = explorerTransactionUrl(sig);
    write(id, label);
  };
  root.classList.add("receipt-explorer");
  root.innerHTML = markup;
  let stopWorker: (() => void) | undefined;
  let blob = "";
  function render(data: Evidence, sig: string, archive?: Archive) {
    const { transaction: t, history: events = [], leaf, path } = data;
    const f = readStatement(t, data.pool, sig, sig === SAMPLE ? undefined : data.active);
    const transfer = "outputs" in f;
    const title = transfer ? "JoinSplit" : "CoReceipt";
    link("tx", sig, "Slot " + num(t.slot) + " ↗");
    el("rpc").onclick = () => void load(sig, true);
    const endpoint = (label: string, value: string) => {
      const row = document.createElement("div");
      const name = document.createElement("span"), code = document.createElement("code");
      name.textContent = label;
      code.textContent = short(value);
      code.title = value;
      row.append(name, code);
      return row;
    };
    root.querySelector(".flow")!.classList.toggle("paired", transfer);
    el("nf").replaceChildren(...(transfer
      ? [endpoint("Nullifier 1", f.nf), endpoint("Nullifier 2", f.nf1)]
      : [endpoint("Order nullifier", f.nf)]));
    write("compress", num(f.proofBytes) + " B → 80 B");
    write("operation", title + " · " + tier(f.tier));
    const verifyPath = (cm: string, index: number, steps?: Capture["path"]) => {
      if (!steps || index >= f.pool.count) return false;
      try { return pathRoot(cm,index,steps) === f.pool.root; } catch { return false; }
    };
    const pathStatus = (found: boolean, provided: boolean) => {
      el("path").classList.toggle("bad", !found);
      write("path", found
        ? (transfer ? "Both 12-level paths match" : "12-level path matches") +
          " the Pool5 root at slot " + num(f.pool.slot)
        : provided ? "Output path mismatch" : "No output path available. Inclusion unchecked.");
    };
    if (transfer) {
      write("sold", "Private send");
      write("bought", "2 outputs");
      write("terms", "Recipient and amounts shielded · Public withdrawal " +
        f.withdrawal + " base units · Relay fee " + f.relayerFee + " base units");
      write("exchange", "Proof stage closed");
      const included = f.outputs.every((cm,i) => verifyPath(cm, f.first+i, data.paths?.[i]));
      pathStatus(included, !!data.paths);
      el("cm").replaceChildren(...f.outputs.map((cm,i) => endpoint("Leaf " + (f.first+i), cm)));
      write("leaf", "Leaves " + f.first + " and " + (f.first + 1));
    } else {
      const buy = (v: bigint) => money(v, f.buyDecimals, f.buyMint);
      write("sold", money(f.sold, f.sellDecimals, f.sellMint));
      write("bought", buy(f.buy));
      write("terms", "Atomic swap · Minimum " + buy(f.minimum) + " · Surplus " + buy(f.buy - f.minimum));
      write("exchange", f.fundingRoot
        ? "Funding and fill stages closed · Vault deltas match"
        : "Proof stage closed · Vault deltas match");
      const found = leaf !== undefined && verifyPath(f.proceeds,leaf,path);
      pathStatus(found, !!path);
      write("leaf", found ? "Leaf " + leaf : "Proceeds");
      el("cm").replaceChildren(endpoint("Proceeds", f.proceeds));
    }
    el("bytes").replaceChildren();
    const parts: [number, number, string, string][] = [
      [0, 8, "Format", "PQVERF02 · verifier return data"],
      [8, 40, "Verification key", title + " key matches the Pool5 registry"],
      [40, 72, "Statement root", "Keccak-256 root of the indexed public inputs"],
      [72, 74, "Batch size", "1 statement"],
      [74, 75, "Proof profile", tier(f.tier) + " · Pool minimum " + tier(f.pool.tier)],
      [75, 76, "Reserved", "Reserved byte · zero"],
      [76, 80, "Proof length", num(f.proofBytes) + " bytes · little endian"],
    ];
    for (const [a, b, field, detail] of parts) {
      const btn = document.createElement("button");
      const label = document.createElement("span"), hex = document.createElement("code");
      label.textContent = field;
      const value = f.receipt.slice(2 * a, 2 * b);
      for (const word of value.match(/.{1,8}/g)!) {
        const group = document.createElement("span");
        group.textContent = word;
        hex.append(group);
      }
      btn.append(label, hex);
      btn.onclick = () => {
        for (const node of el("bytes").children) node.setAttribute("aria-pressed", String(node === btn));
        write("meaning", (b === a + 1 ? "Byte " + a : "Bytes " + a + "–" + (b - 1)) + " · " + detail);
      };
      el("bytes").append(btn);
      if (a === 40) btn.click();
    }
    write("words", transfer ? "42 words" : "50 words");
    el("minus").title = transfer
      ? "Invert bit 0 of the first output commitment in a local copy"
      : "Reduce delivery by one base unit in a local copy";
    write("minus", transfer ? "Invert output bit 0" : "Delivery −1 unit");
    function replay(changed: boolean) {
      const digest = "outputs" in f ? f.rootForEdit(changed) : f.rootFor(f.buy - BigInt(changed));
      const ok = digest === f.expected;
      (el("minus") as HTMLButtonElement).disabled = changed;
      (el("reset") as HTMLButtonElement).disabled = !changed;
      write("amount", "outputs" in f ? (changed ? "Altered" : "Original") : money(f.buy - BigInt(changed), f.buyDecimals, f.buyMint));
      write("digest", digest);
      el("match").classList.toggle("bad", !ok);
      write("match", ok ? "Matches the verifier receipt" :
        ("outputs" in f ? "Output changed. " : f.buy - 1n >= f.minimum ? "Still clears the floor. " : "Below the floor. ") + "Receipt mismatch.");
    }
    replay(false);
    el("minus").onclick = () => replay(true);
    el("reset").onclick = () => replay(false);
    stopWorker = attachReplay(el, f.receipt, archive, transfer);
    el("journey").hidden = events.at(-1)?.signature !== sig;
    if (!el("journey").hidden) stage(el, events, archive, t.meta.fee, t.meta.computeUnitsConsumed, transfer);
    const lamports = (v: bigint) => v.toLocaleString("en-US") + " lamports";
    const asSol = (v: bigint) => {
      const digits = v.toString().padStart(10, "0");
      return (digits.slice(0, -9) + "." + digits.slice(-9)).replace(/\.?0+$/, "") + " SOL";
    };
    const fees = archive ? archive.rows.reduce((sum, r) => sum + BigInt(r.fee), 0n) : BigInt(t.meta.fee);
    write("feeScope", archive ? "All " + num(archive.rows.length) + " transactions" : "Final transaction only");
    for (const [id, value] of [["retained", BigInt(f.retained)], ["released", BigInt(f.released)],
      ["fees", fees]] as const) {
      write(id, asSol(value));
      el(id).title = lamports(value);
    }
    (el("marker") as HTMLAnchorElement).href =
      "https://explorer.solana.com/address/" + encodeURIComponent(f.marker) + "?cluster=devnet";
    const unit = transfer ? "send" : "fill";
    write("capital-unit", "Retained per " + unit);
    write("marker", transfer ? "First marker ↗" : "Spent-order marker ↗");
    el("marker2").hidden = !transfer;
    if (transfer) (el("marker2") as HTMLAnchorElement).href =
      "https://explorer.solana.com/address/" + encodeURIComponent(f.marker1) + "?cluster=devnet";
    write("marker-description", transfer
      ? "Both nullifier accounts retain their balances on Devnet. The proof stage is temporary."
      : "The order’s nullifier account remains on Devnet after settlement.");
    write("forecast-title", "Settled " + unit + "s");
    write("projection", "Projection assumes " + (transfer ? "two new markers per send" : "one new marker per fill") +
      " at the observed funding level. Pool setup, shared verifier accounts and other instructions are excluded.");
    const fills = input("fills");
    const project = () => {
      const count = BigInt(fills.value);
      write("growth", count.toLocaleString("en-US") + " " + unit + (count === 1n ? "" : "s") +
        " · " + asSol(count * BigInt(f.retained)) + " retained");
    };
    fills.oninput = project;
    project();
    write("limits", "Execution and finality rely on Devnet RPC. Local checks cover the " +
      (transfer ? "transfer statement, verifier close" : "swap statement, verifier close, vault balances") +
      " and available output paths." +
      (archive ? " Proof verification runs separately in WebAssembly." : " No archived proof available.") +
      " Output ownership requires wallet data.");
    el("ids").replaceChildren();
    for (const [label, v] of Object.entries({
      Transaction: sig,
      "Proof staging account": f.stage,
      ...(transfer ? { "First marker": f.marker, "Second marker": f.marker1 } : { "Spent-order marker": f.marker }),
      ...(!transfer ? { "Exchange program": f.exchange } : {}),
      Program: PROGRAM,
      Verifier: f.pool.verifier,
      Pool5: f.pool.address,
      ...(!transfer && f.fundingRoot ? { "Funding statement root": f.fundingRoot } : {}),
      "Pool minimum": tier(f.pool.tier),
      "Proof profile": tier(f.tier),
      [transfer ? "Relayer" : "Solver"]: f.solver,
      [transfer ? "Input root" : "Order root"]: f.inputRoot,
      Nullifier: f.nf,
      ...(transfer ? { "Second nullifier": f.nf1, "First output": f.outputs[0], "Second output": f.outputs[1] } : { "Proceeds commitment": f.proceeds }),
      "Snapshot root": f.pool.root,
      "Statement root": f.expected,
      "Verification key": f.pool.vk,
    })) {
      const dt = document.createElement("dt"),
        dd = document.createElement("dd");
      dt.textContent = label;
      dd.textContent = v;
      el("ids").append(dt, dd);
    }
    (el("download") as HTMLAnchorElement).download = transfer ? "transfer.json" : "coreceipt.json";
    if (blob) URL.revokeObjectURL(blob);
    blob = URL.createObjectURL(new Blob([JSON.stringify(data)], { type: "application/json" }));
    (el("download") as HTMLAnchorElement).href = blob;
  }
  let generation = 0;
  let disposed = false;
  async function load(sig = TRANSFER, refresh = false) {
    if (disposed) return;
    stopWorker?.();
    const id = ++generation,
      saved = (sig === SAMPLE || sig === TRANSFER) && !refresh;
    input("sig").value = sig;
    el("transfer-example").setAttribute("aria-pressed", String(saved && sig === TRANSFER));
    el("swap-example").setAttribute("aria-pressed", String(saved && sig === SAMPLE));
    el("notice").className = "";
    root.querySelector("article")!.hidden = true;
    write("notice", saved ? "Reading captured Devnet evidence…" : "Reading finalized Solana records…");
    try {
      if (!/^[1-9A-HJ-NP-Za-km-z]{86,88}$/.test(sig)) throw Error("Enter a Devnet swap or direct transfer signature.");
      const captured = saved && sig === TRANSFER ? await capturedTransfer() : undefined;
      const data: Evidence = captured?.data ?? (saved ? await (await fetch("/coreceipt-devnet.json")).json() : await live(sig));
      let archive: Archive | undefined = captured?.archive;
      if (sig === TRANSFER && !saved) {
        // Refresh can show newer inclusion paths without losing the proof.
        // Never pair the archive with a different statement or history.
        const savedTransfer = await capturedTransfer();
        const fresh = readStatement(data.transaction,data.pool,sig,data.active);
        const original = readStatement(savedTransfer.data.transaction,savedTransfer.data.pool,sig,savedTransfer.data.active);
        if (fresh.receipt !== original.receipt || fresh.stage !== original.stage) {
          throw Error("This receipt differs from the archived transfer.");
        }
        data.history = savedTransfer.data.history!;
        archive = savedTransfer.archive;
      }
      if (sig === SAMPLE && data.history) {
        try {
          const costs = await fetch("/coreceipt-cost.json");
          if (costs.ok && costs.headers.get("content-type")?.includes("json")) {
            archive = capturedCosts(data.history, await costs.json(), data.transaction.meta.fee);
          }
        } catch {
          // Optional archive unavailable. Keep the final transaction and its own RPC fee.
        }
      }
      if (id !== generation) return;
      render(data, sig, archive);
      root.querySelector("article")!.hidden = false;
      const source =
        (saved ? "Captured Devnet records" : "Finalized Devnet RPC") +
        " · " +
        new Date(data.transaction.blockTime * 1000).toISOString().slice(0, 19).replace("T", " ") + " UTC";
      write("notice", source);
      if (window.transferPack || saved) return;
      void api
        .status()
        .then((s) => {
          if (id === generation) write("notice", source + " · Relay policy now " + String(s.min_security_tier));
        })
        .catch(() => {});
    } catch (e) {
      if (id === generation) {
        el("notice").className = "bad";
        write("notice", e instanceof Error ? e.message : String(e));
      }
    }
  }
  el("transfer-example").onclick = () => void load(TRANSFER);
  el("swap-example").onclick = () => void load(SAMPLE);
  const form = root.querySelector("form")!;
  if (window.transferPack) {
    form.hidden = true;
    el("rpc").hidden = true;
  }
  form.onsubmit = event => {
    event.preventDefault();
    void load(input("sig").value.trim());
  };
  const ready = load(signature);
  return {
    ready,
    inspect: (next = TRANSFER) => load(next),
    dispose() {
      disposed = true;
      generation++;
      stopWorker?.();
      if (blob) URL.revokeObjectURL(blob);
      root.replaceChildren();
      root.classList.remove("receipt-explorer");
    },
  };
}
