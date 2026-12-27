// SPDX-License-Identifier: AGPL-3.0-or-later
import { Show, createEffect, createSignal, onCleanup } from "solid-js";
import { type Chain, asked } from "../chain";
import { said } from "../format";
import { Copy, Facts, Panel } from "../ui";
import { unhex } from "../../wallet-ext/src/wire";

type Envelope = { vault_hex: string; path: string; signer_pubkey_hex: string; signature_hex: string; request: string };
type Review = { envelope: Envelope; address: string; key: string; post: string; nonce: bigint; action: string; gains: string; tx: string };
type State = { address: string; vk_hex: string; commitment_hex: string; nonce: string; batch: string;
  ledger_root_hex: string; proofMode: string; transaction_hex: string | null; port: { asset: string; amount: string }[] };

const paths = new Map([["/programs/deploy", "Deploy program"], ["/programs/call", "Call program"],
  ["/evm/create", "Deploy EVM circuit"], ["/evm/step", "Call EVM circuit"]]);
function digest(v: unknown) {
  if (typeof v !== "string" || !/^[0-9a-f]{64}$/.test(v)) throw new Error("Expected a 32-byte lowercase hex value.");
  return v;
}
function integer(n: unknown) {
  if (typeof n !== "number" || !Number.isSafeInteger(n)) throw new Error("Use the CLI for values outside the browser’s exact integer range.");
  return BigInt(n);
}

async function read(file: File, vault: string): Promise<Review> {
  if (file.size > 16 * 1024 * 1024) throw new Error("This file exceeds the node’s 16 MiB request limit.");
  const e = JSON.parse(await file.text()) as Envelope;
  const action = paths.get(e.path);
  if (!action || e.vault_hex !== vault || typeof e.request !== "string")
    throw new Error("Choose a signed program request for this vault.");
  const signer = await crypto.subtle.importKey("raw", new Uint8Array(unhex(digest(e.signer_pubkey_hex))), "Ed25519", false, ["verify"]);
  const bytes = new TextEncoder().encode(`SolanaSquared/program/v1\n${vault}\n${e.path}\n${e.request}`);
  if (!await crypto.subtle.verify("Ed25519", signer, new Uint8Array(unhex(e.signature_hex)), bytes))
    throw new Error("The request signature does not match the author.");
  // Preserve the exact request string. Parsing it serves the review only.
  const p = JSON.parse(e.request) as Record<string, unknown>;
  const call = e.path === "/programs/call" || e.path === "/evm/step";
  const gains = call ? `${integer(p.lamports)} lamports · ${integer(p.amount)} units of asset ${integer(p.asset)} · fee ${integer(p.fee)} lamports` : "Starts with the registered state";
  return { envelope: e, address: digest(p.account_hex), key: digest(p.vk_hex), post: digest(p.commitment_hex),
    nonce: call ? integer(p.nonce) + 1n : 0n, action, gains, tx: call ? digest(p.tx_hex) : "" };
}

const word = (s: string) => <Copy text={s} what="hex value" />;

export default function Programs(p: { chain: Chain }) {
  const chain = p.chain;
  const [review, setReview] = createSignal<Review>(), [receipt, setReceipt] = createSignal<State>();
  const [error, setError] = createSignal(""), [status, setStatus] = createSignal(""), [busy, setBusy] = createSignal(false);
  const [sent, setSent] = createSignal(false);
  let generation = 0;
  function clear() {
    ++generation;
    setReview(); setReceipt(); setBusy(false); setSent(false); setError(""); setStatus("");
  }
  createEffect(() => { chain.url(); chain.network()?.vault; clear(); });
  onCleanup(() => { ++generation; });
  async function choose(file?: File) {
    clear();
    if (!file) return;
    const current = generation;
    try {
      const r = await read(file, chain.network()!.vault);
      if (generation === current) setReview(r);
    } catch (e) { if (generation === current) setError(said(e)); }
  }
  async function send(r: Review) {
    if (busy() || r !== review() || r.envelope.vault_hex !== chain.network()?.vault || !chain.runs().programCalls) return;
    const current = generation, node = chain.node();
    setBusy(true); setError("");
    try {
      if (!sent()) {
        setStatus("Submitting the signed request…");
        setSent(true);
        const response = await fetch(node.url + r.envelope.path, { method: "POST", headers: { "Content-Type": "application/json" },
          body: JSON.stringify(r.envelope), credentials: "omit", redirect: "error", signal: AbortSignal.timeout(120_000) });
        const reply = await response.json() as { ok?: unknown; error?: string };
        if (!response.ok || reply.ok === undefined) {
          if (current === generation && response.status === 400) setSent(false);
          throw new Error(reply.error ?? "The node did not return a receipt.");
        }
      }
      if (current !== generation) return;
      setStatus("Waiting for the vault to settle this state by proof…");
      for (let i = 0; current === generation && i < 120; i++) {
        if (i) await new Promise(resolve => setTimeout(resolve, 3000));
        if (current !== generation) return;
        const s = await asked<State | null>(node, "/programs/" + r.address + (r.tx ? "?tx=" + r.tx : ""));
        if (current !== generation) return;
        if (!s || BigInt(s.nonce) < r.nonce) continue;
        if ((r.tx && r.tx !== s.transaction_hex) || s.address !== r.address || s.vk_hex !== r.key || s.proofMode !== "l1_proof"
            || s.commitment_hex !== r.post || BigInt(s.nonce) !== r.nonce)
          throw new Error("The settled account differs from this request or has advanced. Check its history before sending another call.");
        const seq = Number(s.batch);
        if (!Number.isSafeInteger(seq) || seq < 0) throw new Error("Invalid settlement sequence.");
        if (!chain.settles(seq).done) continue;
        const batch = await chain.batch(seq);
        if (current !== generation) return;
        if (batch.header.postState !== s.ledger_root_hex) throw new Error("The checked batch and the node’s account snapshot have different roots.");
        setReceipt(s); setStatus(""); return;
      }
      if (current === generation) setStatus("Settlement is still unconfirmed. You can check again without resubmitting.");
    } catch (e) {
      if (current === generation) { setStatus(""); setError(said(e)); }
    } finally { if (current === generation) setBusy(false); }
  }
  return <>
    <nav class="crumbs"><a href="#/apps">Apps</a></nav>
    <h1>Deploy or call a program</h1>
    <Show when={chain.runs().programCalls && chain.runs().proved} fallback={<p role="status">This network does not accept recursive program proofs.</p>}>
      <div class="columns">
        <Panel title="Signed request" note="Use a JSON file from the program CLI. Keep your signing key on your computer.">
          <label class="field">Deploy or call file
            <input type="file" accept=".json,application/json" disabled={busy()} onChange={e => void choose(e.currentTarget.files?.[0])} />
          </label>
          <Show when={review()}>{r => <>
            <Facts of={[["Action", r().action], ["Author", word(r().envelope.signer_pubkey_hex)], ["Account", word(r().address)],
              ["Program key", word(r().key)], ["Proposed state", word(r().post)], ["Program balance change", r().gains]]} />
            <Show when={!receipt()}><button type="button" disabled={busy()} onClick={() => void send(r())}>
              {sent() ? "Check settlement" : r().action}</button></Show>
          </>}</Show>
          <Show when={status()}><p role="status">{status()}</p></Show>
          <Show when={error()}><p role="alert">{error()}</p></Show>
          <Show when={receipt()}>{s => <div class="answer" role="status">
            <h2>Settled by proof</h2>
            <Facts of={[["L1 batch", <a href={"#/network/batch/" + s().batch}>{s().batch}</a>],
              ["Transaction", s().transaction_hex ? word(s().transaction_hex!) : "Account creation"], ["State commitment", word(s().commitment_hex)], ["Account nonce", s().nonce],
              ["Balances", s().port.map(x => x.asset === "0" ? x.amount + " lamports" : x.amount + " of asset " + x.asset).join(", ") || "Empty"]]} />
          </div>}</Show>
        </Panel>
        <Panel title="Prepare a request">
          <p>Build the SLBC, SLRN and MOSVK files with the same stem. Run the CLI with the verifier emitter on your path.</p>
          <pre class="snippet">solana-squared program deploy --help{"\n"}solana-squared program call --help</pre>
          <p>Use <code>--out request.json</code> to review it here. Include <code>--asset</code> for custody changes and <code>--evm-terms</code> for an EVM circuit.</p>
          <p>The author chooses the verifier. Before paying, run <code>solana-squared program verify</code> with your local bundle and the account address to compare keys.</p>
          <p>Anyone making the batch can read the transparent proof. Only submit public inputs.</p>
        </Panel>
      </div>
    </Show>
  </>;
}
