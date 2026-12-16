import { deployment, type Deployment } from "./pool5-deployment";
import { stage, attachReplay, type Archive } from "./stage";
import { DreggFiApi, explorerTransactionUrl } from "./api";
import {
  capturedCosts,
  inspect,
  pathRoot,
  SAMPLE,
  POOL,
  PROGRAM,
  type Tx,
  type Event,
  type Account,
  type Capture,
} from "./coreceipt";
const el = (id: string) => document.getElementById(id)!;
const input = (id: string) => el(id) as HTMLInputElement;
const write = (id: string, s: string) => {
  el(id).textContent = s;
};
const link = (id: string, sig: string, label: string) => {
  (el(id) as HTMLAnchorElement).href = explorerTransactionUrl(sig);
  write(id, label);
};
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
type Evidence = { active?: Deployment } & Pick<Capture, "transaction" | "pool"> & Partial<Pick<Capture, "path" | "leaf" | "history">>;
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
  const f = inspect(transaction, pool, sig, active),
    data: Evidence = { transaction, pool, ...(active ? { active } : {}) };
  await Promise.allSettled([
    rpc<(Event & { err: unknown })[]>("getSignaturesForAddress", f.stage, {
      limit: 1000,
      commitment: "finalized",
    }).then((events) => {
      data.history = events.filter((x) => x.err === null && x.slot <= transaction.slot).reverse();
    }),
    api.sync(Math.max(0, f.pool.count - 64), 64).then((s) => {
      if (s.pool_root !== f.pool.root) return;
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
let blob = "";
function render(data: Evidence, sig: string, archive?: Archive) {
  const { transaction: t, history: events = [], leaf, path } = data;
  const f = inspect(t, data.pool, sig, sig === SAMPLE ? undefined : data.active);
  const buy = (v: bigint) => money(v, f.buyDecimals, f.buyMint);
  write("sold", money(f.sold, f.sellDecimals, f.sellMint));
  write("bought", buy(f.buy));
  write(
    "terms",
    "The order required at least " +
      buy(f.minimum) +
      ". The vault received " +
      buy(f.buy - f.minimum) +
      " above that floor.",
  );
  link("tx", sig, "Slot " + num(t.slot) + " ↗");
  write("nf", short(f.nf));
  write("compress", num(f.proofBytes) + " B → 80 B");
  write(
    "tier",
    tier(f.tier) +
      " proof · " +
      tier(f.pool.tier) +
      " pool minimum. The receipt matches the registered CoReceipt key.",
  );
  write("vk", "VK " + short(f.pool.vk));
  write(
    "exchange",
    f.fundingRoot
      ? "Funding and fill statements match their receipts. Both proof stages closed. Both vault balance changes match the fill."
      : "Both vault balance changes match the amounts in the fill. The staging account closed in this transaction.",
  );
  write("venue", short(f.exchange));
  let found = false;
  if (path && leaf !== undefined && leaf < f.pool.count) {
    try {
      found = pathRoot(f.proceeds, leaf, path) === f.pool.root;
    } catch {
      found = false;
    }
  }
  write("leaf", found ? "Note at leaf " + leaf : "Proceeds committed");
  write(
    "path",
    found
      ? "All 12 levels recompute to the Pool5 root at slot " + num(f.pool.slot) + "."
      : path
        ? "Path does not match the account root."
        : "No matching path in the recent sync page. Inclusion unchecked.",
  );
  write("cm", short(f.proceeds));
  el("bytes").replaceChildren();
  const parts: [number, number, string][] = [
    [0, 8, "PQVERF02 · Dregg verifier receipt format"],
    [8, 40, "Verification key · must match the CoReceipt key registered in Pool5"],
    [40, 72, "Statement root · compare these 32 bytes with your local calculation"],
    [72, 74, "Batch count · one statement"],
    [74, 75, "Proof profile · " + tier(f.tier)],
    [75, 76, "Reserved · zero"],
    [76, 80, "Proof length · " + num(f.proofBytes) + " bytes, little endian"],
  ];
  for (const [a, b, title] of parts) {
    const btn = document.createElement("button");
    btn.textContent = f.receipt.slice(2 * a, 2 * b);
    btn.title = title;
    btn.onclick = () => {
      for (const node of el("bytes").children) node.setAttribute("aria-pressed", String(node === btn));
      write("meaning", "[" + a + "…" + (b - 1) + "] " + title);
    };
    el("bytes").append(btn);
    if (a === 40) btn.click();
  }
  function replay(value: bigint) {
    const digest = f.rootFor(value),
      ok = digest === f.expected;
    write("amount", buy(value));
    write("digest", digest);
    el("match").classList.toggle("bad", !ok);
    write(
      "match",
      ok
        ? "✓ Matches the returned statement"
        : (value >= f.minimum ? "Still clears the floor. " : "Below the floor. ") + "Receipt mismatch.",
    );
  }
  replay(f.buy);
  el("minus").onclick = () => replay(f.buy - 1n);
  el("reset").onclick = () => replay(f.buy);
  attachReplay(f.receipt, archive);
  el("journey").hidden = events.at(-1)?.signature !== sig;
  if (!el("journey").hidden) stage(events, archive, t.meta.fee, t.meta.computeUnitsConsumed);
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
  const fills = input("fills");
  const project = () => {
    const count = BigInt(fills.value);
    write("growth", count.toLocaleString("en-US") + (count === 1n ? " fill" : " fills") +
      " · " + asSol(count * BigInt(f.retained)) + " retained");
  };
  fills.oninput = project;
  project();
  write(
    "limits",
    "The browser checks the receipt’s public statement, token deltas and any available proceeds path against the supplied records. It trusts the RPC for execution and finality. Proof replay is a separate local check for the featured swap. Output ownership is private.",
  );
  el("ids").replaceChildren();
  for (const [label, v] of Object.entries({
    Transaction: sig,
    "Proof staging account": f.stage,
    "Spent-order marker": f.marker,
    Program: PROGRAM,
    Verifier: f.pool.verifier,
    Pool5: f.pool.address,
    ...(f.fundingRoot ? { "Funding statement root": f.fundingRoot } : {}),
    "Pool minimum": tier(f.pool.tier),
    "Proof profile": tier(f.tier),
    Solver: f.solver,
    "Order root": f.inputRoot,
    Nullifier: f.nf,
    "Proceeds commitment": f.proceeds,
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
  if (blob) URL.revokeObjectURL(blob);
  blob = URL.createObjectURL(new Blob([JSON.stringify(data)], { type: "application/json" }));
  (el("download") as HTMLAnchorElement).href = blob;
}
let generation = 0;
async function load(refresh = false) {
  const id = ++generation,
    sig = location.hash.slice(1) || SAMPLE,
    saved = sig === SAMPLE && !refresh;
  input("sig").value = sig;
  el("notice").className = "";
  document.querySelector("article")!.hidden = true;
  write("notice", saved ? "Reading captured Devnet evidence…" : "Reading finalized Solana records…");
  try {
    if (!/^[1-9A-HJ-NP-Za-km-z]{87,88}$/.test(sig)) throw Error("Enter a Devnet CoReceipt swap signature.");
    const data: Evidence = saved ? await (await fetch("/coreceipt-devnet.json")).json() : await live(sig);
    let archive: Archive | undefined;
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
    document.querySelector("article")!.hidden = false;
    const source =
      (saved ? "Captured Devnet records" : "Finalized Devnet RPC") +
      " · " +
      new Date(data.transaction.blockTime * 1000).toUTCString();
    write("notice", source);
    void api
      .status()
      .then((s) => {
        if (id === generation) write("notice", source + " · Relay policy now " + String(s.min_security_tier));
      })
      .catch(() => {});
  } catch (e) {
    if (id === generation) {
      el("notice").className = "bad";
      write("notice", String(e) + " · Choose Example for the saved trace.");
    }
  }
}
document.querySelector("form")!.onsubmit = (e) => {
  e.preventDefault();
  history.pushState(null, "", "#" + input("sig").value.trim());
  void load(true);
};
el("rpc").onclick = () => void load(true);
window.onhashchange = () => void load();
void load();
