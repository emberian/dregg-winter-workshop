// SPDX-License-Identifier: AGPL-3.0-or-later
// Wallet › Solana². A SolanaSquared ledger with a shielded account and a public pool, used through the Solana² Cipherclerk: the
// extension where it is installed, and otherwise the same wallet in this page. The page knows no key. It shows the wallet the whole
// shielded account, and gets back which notes are the wallet's, or a proof.
import type { WalletAccount } from "@wallet-standard/core";
import walletStyle from "../../wallet-ext/style.css?raw";
import { installEmbedded } from "../../wallet-ext/src/embedded";
import { inWorker } from "../../wallet-ext/src/prover";
import type { SolanaSquaredWallet } from "../../wallet-ext/src/provider";
import type { Holding, Network, ShieldedAccount } from "../../wallet-ext/src/wallet";
import { encode, unhex } from "../../wallet-ext/src/wire";
import { badge, busy, claims, every, facts, h, key, plate, segmented, setBadge, short, turnLog } from "../bench";
import { walletModule } from "../vault-urls";

const LEDGER = (import.meta.env.VITE_SOLANA2_LEDGER as string | undefined ?? "http://127.0.0.1:8752").replace(/\/$/, "");
const START = "cargo run --profile measure -p panzk-zkvm --bin solana-squared-desk";

type State = { batches: string; slot: string; commitment: string; light: string; of: ShieldedAccount & { asset: string }; pool: { lamports: string; tokens: string } };

async function ledger<T>(path: string, body?: unknown): Promise<T> {
  const r = await fetch(LEDGER + path, body === undefined ? { cache: "no-store" } : { method: "POST", body: JSON.stringify(encode(body)) });
  const answer = await r.json() as { ok: T } | { error: string };
  if ("error" in answer) throw new Error(answer.error);
  return answer.ok;
}

/** `text` in units of 10^-places, or nothing when it is no such number. */
function units(text: string, places: number): bigint | undefined {
  const m = text.trim().match(/^(\d{1,12})(?:\.(\d+))?$/);
  if (!m || (m[2]?.length ?? 0) > places) return;
  return BigInt(m[1]!) * 10n ** BigInt(places) + BigInt((m[2] ?? "").padEnd(places, "0") || "0");
}
function decimal(n: bigint, places: number): string {
  const s = String(n).padStart(places + 1, "0"), whole = BigInt(s.slice(0, -places)).toLocaleString("en-US");
  return whole + ("." + s.slice(-places)).replace(/\.?0+$/, "");
}
const money = (asset: string, n: bigint) => asset === "0" ? decimal(n, 9) + " SOL" : decimal(n, 6) + " test USD";
const ms = (n: number) => (n < 10 ? n.toFixed(1) : Math.round(n).toLocaleString("en-US")) + " ms";
const count = (n: number) => n + (n === 1 ? " note" : " notes");
const said = (e: unknown) => e instanceof Error ? e.message : String(e);

let shared: SolanaSquaredWallet | undefined;

export function mountSolana2(root: HTMLElement): () => void {
  let state: State | undefined, network: Network | undefined, account: WalletAccount | undefined, held: readonly Holding[] = [], over = false;
  const log = turnLog(20), mark = badge("local", "Not running");
  const attempt = (title: string, run: () => Promise<void>) => async () => {
    try { await run(); } catch (e) { if (!over) log.add({ kind: "refused", title, detail: [said(e)] }); }
  };

  const batch = plate("Batch"), lamports = plate("Your shielded SOL"), tokens = plate("Your shielded test USD"), rate = plate("Pool price");
  const missing = h("section", { class: "bn-panel", hidden: true }, h("header", {}, h("h2", {}, "No ledger here"), badge("down")), h("div", { class: "bn-body" },
    h("p", {}, "The ledger is a program of the workshop that runs on your machine. Start it, and this page finds it:"), h("pre", {}, h("code", {}, START))));

  // --- The wallet ---
  const wallet = () => shared ??= installEmbedded({ wasm: walletModule, style: walletStyle, ...(network && { network }),
    prover: inWorker(() => new Worker(new URL("../solana2-prover.worker.ts", import.meta.url), { type: "module" })) });
  const who = h("div", {}), pin = h("div", {}), notes = h("ul", { class: "s2-notes" });
  const connect = busy(key("Connect the wallet", "primary"), attempt("Not connected", async () => {
    if (!network) throw new Error("The ledger does not answer.");
    const w = wallet();
    account = (await w.features["standard:connect"].connect()).accounts[0];
    const pinned = w.features["solanasquared:verifyZodaLight"].network();
    if (!account) throw new Error("The wallet gave no account.");
    who.replaceChildren(facts([["Account", short(account.address, 10, 8)], ["Pinned network", pinned?.name ?? "none", true]]));
    const ours = pinned?.vault === network.vault;
    pin.replaceChildren(...ours ? [] : [h("p", { class: "bn-note" }, "Your wallet is pinned to another network. Open it, choose Network, and paste this to use the ledger here:"),
      h("textarea", { readonly: true, rows: 6, "aria-label": "Network description" }, JSON.stringify(network, null, 1))]);
    for (const k of [receive, look, offer]) k.disabled = !ours;
    check.disabled = !ours;
    connect.hidden = true;
  }));

  const show = () => {
    const live = held.filter(n => !n.spent), sum = (native: boolean) => live.filter(n => (n.asset === "0") === native).reduce((s, n) => s + BigInt(n.amount), 0n);
    lamports.set(money("0", sum(true)), count(live.filter(n => n.asset === "0").length));
    tokens.set(money("1", sum(false)), count(live.filter(n => n.asset !== "0").length));
    notes.replaceChildren(...held.map(n => h("li", { "data-spent": n.spent }, h("strong", {}, money(n.asset, BigInt(n.amount))), h("code", {}, short(n.commitment, 10, 6)),
      h("span", {}, "note " + n.leafIndex + (n.spent ? ", spent" : "")))));
  };
  const scan = async () => {
    await refresh();
    const t = performance.now();
    held = await wallet().features["solanasquared:shielded"].notes(state!.of);
    show();
    return performance.now() - t;
  };
  const look = busy(key("Find my notes", "quiet", { disabled: true }), attempt("Notes not read", async () => {
    const took = await scan();
    log.add({ kind: "ok", title: held.length + " of " + (state!.of.records as unknown[]).length + " payments are yours", tag: ms(took), detail: ["The wallet tried each published payment with its key. This page learned which ones opened."] });
  }));
  const receive = busy(key("Get test notes", undefined, { disabled: true }), attempt("No test notes", async () => {
    const { address } = await wallet().features["solanasquared:receive"].address(BigInt(Date.now()));
    const paid = await ledger<{ lamports: string; tokens: string }>("/faucet", { address });
    await scan();
    log.add({ kind: "ok", title: "Received " + money("0", BigInt(paid.lamports)) + " and " + money("1", BigInt(paid.tokens)), detail: ["Paid to a new " + address.length.toLocaleString("en-US") + "-byte address. The ledger published two commitments and their ciphertexts."] });
  }));

  // --- The light client ---
  const seen = h("div", {});
  const check = busy(key("Check the last batch", "primary", { disabled: true }), attempt("Batch refused", async () => {
    await refresh();
    const bytes = unhex(state!.light), t = performance.now();
    const c = await wallet().features["solanasquared:verifyZodaLight"].verifyZodaLight({ package: bytes });
    const took = performance.now() - t;
    seen.replaceChildren(facts([["State after", short(c.postState, 12, 8)], ["Signed by", c.signers + " of the pinned committee", true], ["Data sampled", `${c.sampled[0]} rows and ${c.sampled[1]} columns, ${c.soundnessBits} bits`, true]]));
    log.add({ kind: "ok", title: "Batch " + c.seq + " is certified and its data was published", tag: ms(took), detail: [bytes.length.toLocaleString("en-US") + " bytes checked by the wallet on this device."] });
  }));

  // --- A swap ---
  let sell = false;
  const amount = h("input", { type: "text", inputmode: "decimal", value: "1", autocomplete: "off", "aria-label": "Amount to give" }), unit = h("span", {}, "SOL");
  const slip = h("input", { type: "text", inputmode: "decimal", value: "1", autocomplete: "off", "aria-label": "Percent below the quote you would still take" }), quoted = h("p", { class: "bn-note", role: "status" });
  const way = segmented("Direction", [["buy", "SOL for test USD"], ["sell", "Test USD for SOL"]], ["buy"], () => { sell = way.get() === "sell"; unit.textContent = sell ? "test USD" : "SOL"; void quote(); });
  const terms = async () => {
    const give = units(amount.value, sell ? 6 : 9), below = units(slip.value, 2);
    if (!give || below === undefined || below >= 10_000n) throw new Error("Enter an amount, and a percentage below 100.");
    const pays = BigInt((await ledger<{ pays: string }>("/quote", { sell, amount: give })).pays);
    return { give, pays, least: pays * (10_000n - below) / 10_000n };
  };
  let asked = 0;
  const quote = async () => {
    const n = ++asked, of = sell ? "0" : "1";
    let text: string;
    try { const q = await terms(); text = `The pool pays ${money(of, q.pays)} now. Your limit: ${money(of, q.least)}.`; } catch (e) { text = said(e); }
    if (n === asked) quoted.textContent = text;
  };
  for (const i of [amount, slip]) i.addEventListener("input", () => void quote());
  const offer = busy(key("Offer the swap", "primary", { disabled: true }), attempt("Swap not made", async () => {
    await refresh();
    const { give, least } = await terms();
    if (!least) throw new Error("The limit is zero. Offer more.");
    const w = wallet(), until = BigInt(state!.slot) + 20n;
    const { spend, offer, payout, change } = await w.features["solanasquared:shielded"].swap({ account: account!, of: state!.of, sell, amount: give, least, until });
    log.add({ kind: "note", title: "Your wallet proved the spend here", detail: [spend.length.toLocaleString("en-US") + "-byte proof. This page sends it on with the offer."] });
    const done = await ledger<{ paid: string; commitment: string }>("/swap", { offer, until, spend, payout, change });
    await scan();
    log.add({ kind: "ok", title: `Swapped ${money(sell ? "1" : "0", give)} for ${money(sell ? "0" : "1", BigInt(done.paid))}`, detail: ["Paid as note ", h("code", {}, short(done.commitment, 10, 6)), ", which only your wallet can spend."] });
    void quote();
  }));

  async function refresh() {
    try {
      const [s, n] = await Promise.all([ledger<State>("/state"), network ?? ledger<Network>("/network")]);
      if (over) return;
      state = s; network = n;
      missing.hidden = true; bench.hidden = false;
      setBadge(mark, "local", "On this machine");
      batch.set(s.batches, "slot " + s.slot);
      rate.set((Number(s.pool.tokens) / 1e6 / (Number(s.pool.lamports) / 1e9)).toFixed(2), "test USD a SOL");
    } catch (e) {
      if (over) return;
      setBadge(mark, "down");
      missing.hidden = !!state;
      bench.hidden = !state;
      throw e;
    }
  }

  const panel = (title: string, line: string, ...rest: (Node | null)[]) => h("section", { class: "bn-panel" }, h("header", {}, h("h2", {}, title)), h("div", { class: "bn-body" }, h("p", {}, line), ...rest));
  const bench = h("div", { class: "s2-panels", hidden: true },
    panel("Wallet", "Your notes are held by the Solana² Cipherclerk. It asks you before this page learns or spends anything.", who, pin, h("div", { class: "bn-row" }, connect, receive, look), notes),
    panel("Swap a shielded note", "Your wallet makes the proof on this device. The ledger sees the pool's trade, not which note paid for it.", way.el,
      h("div", { class: "bn-row" }, h("label", { class: "bn-field" }, h("span", {}, "Give, in ", unit), amount), h("label", { class: "bn-field" }, h("span", {}, "Take up to % less"), slip)), quoted, h("div", { class: "bn-row" }, offer)),
    panel("Light client", "Check a batch without running it: the committee's signatures, and a sample of its published data.", seen, h("div", { class: "bn-row" }, check)));
  root.replaceChildren(h("div", { class: "bn s2" },
    h("header", { class: "bn-head" }, h("div", {}, h("h1", {}, "Solana²"), h("p", {}, "Trade shielded notes with a public pool, on a ledger whose batches are proofs. Test values only.")), mark),
    h("div", { class: "bn-plates" }, batch.el, rate.el, lamports.el, tokens.el), missing, bench, h("section", { class: "bn-panel", "data-until-turn": true, "aria-label": "What happened on this page" }, log.el),
    claims(["A spend is of an unspent note its owner holds, and makes notes of the same value.", "The pool paid by its rule, and every payout meets its limit."],
      ["The committee's signatures on the batch, and a sample of its data."],
      ["The committee, that a batch is right: a light client does not run it.", "Whoever clears a batch with the offer's terms. An owner alone in a batch trades the amount everybody sees the pool trade, as here.",
        "Without the extension the wallet shares this page's memory. Use it for test values."])));
  const stop = every(5000, () => refresh().then(() => { if (!quoted.textContent) void quote(); }, () => {}));
  return () => { over = true; stop(); root.replaceChildren(); };
}
