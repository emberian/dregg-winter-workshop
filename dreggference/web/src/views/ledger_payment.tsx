// SPDX-License-Identifier: AGPL-3.0-or-later
import { Show, createSignal } from "solid-js";
import { Solana, Unconfirmed, baseUrl } from "../../wallet-ext/src/node";
import { address32, base58 } from "../../wallet-ext/src/wire";
import { type Chain, asked } from "../chain";
import { Copy, CopyButton, Facts, Field, Go, Panel, doing } from "../ui";
import { download } from "./protocol_actions";

type Inputs = {
  pin: File | undefined;
  request: File | undefined;
  answer: File | undefined;
  rpc: string;
};
type Checked = {
  state: "request" | "authorized" | "settled";
  terms: { ledger: string; payer: string; payee: string; lamports: string; fee: string; reference: string };
  total: string;
  parentSequence: string;
  transaction: string;
  body: string | null;
  envelope: string;
};
type Vault = { owner: string; executable: boolean; data: [string, string] };
type Snapshot = { address: string; instance: string; code: string; commitment: string; state_hex: string };

function filename(v: Checked) {
  return (v.state === "request" ? "invoice-" : "payment-") + v.transaction + ".json";
}

// Only the verified hex digest enters the command. Even a signed reference
// is arbitrary input. Leave the choice of all approval values to the payer.
function terminal(v: Checked) {
  const local = ' --network network.toml --in "$CHILD"';
  if (v.state !== "request") return "solana-squared ledger receipt" + local + " --payment " + filename(v);
  return [
    "(set -uC",
    "solana-squared ledger pay" + local + ' --key "$KEY_FILE" --request ' + filename(v) +
      ' --payee "$PAYEE" --lamports "$LAMPORTS" --reference "$REFERENCE" --max-fee "$MAX_FEE" > payment-' + v.transaction + ".json",
    ")",
  ].join("\n");
}

async function read(file: File) {
  if (file.size > 65536) throw new Error("Use a ledger payment file up to 64 KiB.");
  return new TextDecoder("utf-8", { fatal: true }).decode(await file.arrayBuffer());
}

async function verify(chain: Chain, inputs: Inputs) {
  const network = chain.network(), node = chain.node();
  if (!network || !inputs.pin || !inputs.request) throw new Error("Connect to the parent network and choose your own pin and a payment file.");
  const pin = await read(inputs.pin);
  const settings = JSON.parse(pin) as { vault: string; bridge: string; parent: string; ledger: string };
  if (network.vault !== settings.vault || network.bridge !== settings.bridge || network.instance !== settings.parent ||
    typeof settings.ledger !== "string" || !/^[0-9a-f]{64}(\/[0-9a-f]{64}){0,2}$/.test(settings.ledger))
    throw new Error("Your pin must name this network and a child ledger.");
  const path = settings.ledger.split("/");
  const request = await read(inputs.request), answer = inputs.answer ? await read(inputs.answer) : null;
  // The pinned path alone chooses the public queries. Never take a URL
  // from a request, or fall back to a node proxy for the finalized root.
  const rpc = new Solana(inputs.rpc);
  const [account, snapshots, { escapeCall }] = await Promise.all([
    node.account(path[0]!),
    Promise.all(path.map(async (_, i) => {
      const { address, code, instance, commitment, state_hex } = await asked<Snapshot>(node, "/ledger/" + path.slice(0, i + 1).join("/"));
      return { address, code, instance, commitment, state_hex };
    })),
    import("../escape"),
  ]);
  const opening = account?.escape.one_time;
  if (!opening) throw new Error("The node did not open the first child under its parent.");
  const { value } = await rpc.ask<{ value: Vault | null }>("getAccountInfo", base58(network.vault), { commitment: "finalized", encoding: "base64" });
  if (!value || value.data[1] !== "base64" || value.executable !== false || value.owner !== base58(network.bridge))
    throw new Error("This RPC did not return your program’s finalized vault.");
  const result = await escapeCall<Checked>({ ledgerPayment: {
    pin, request, answer, vault: network.vault, owner: address32(value.owner), executable: value.executable, opening, snapshots,
  } }, Uint8Array.from(atob(value.data[0]), c => c.charCodeAt(0)));
  if (typeof result.envelope !== "string" || !/^[0-9a-f]{64}$/.test(result.transaction)) throw new Error("Reload the updated payment reader or use the CLI.");
  if (network !== chain.network() || node.url !== chain.node().url) throw new Error("The network changed. Check again.");
  return { result, network, url: node.url, inputs };
}

export function LedgerPayment(p: { chain: Chain }) {
  const [inputs, change] = createSignal<Inputs>({ pin: undefined, request: undefined, answer: undefined, rpc: "" });
  const [checked, set] = createSignal<Awaited<ReturnType<typeof verify>>>();
  const [operator, to] = createSignal("");
  const [separate, split] = createSignal(false);
  function current() {
    const v = checked();
    return v && v.inputs === inputs() && v.network === p.chain.network() && v.url === p.chain.node().url ? v.result : undefined;
  }
  const review = doing(async () => {
    set(undefined);
    submit.clear();
    const v = await verify(p.chain, inputs());
    if (v.inputs === inputs()) set(v);
  });
  const submit = doing(async () => {
    const previous = current(), target = baseUrl(operator(), "child operator");
    if (!previous?.body || previous.state !== "authorized" || new URL(target).search || new URL(target).hash)
      throw new Error("Check both signatures and enter the operator’s base URL.");
    // Recheck at submission. A different ledger state, another file, or
    // an edited operator must never send a previously reviewed form.
    const fresh = await verify(p.chain, inputs());
    if (current() !== previous || target !== baseUrl(operator(), "child operator") || fresh.result.body !== previous.body ||
      fresh.result.state !== "authorized" || fresh.result.transaction !== previous.transaction)
      throw new Error("The payment or ledger changed. Check again before submitting.");
    try {
      const r = await fetch(target + "/act", { method: "POST", body: previous.body, headers: { "Content-Type": "application/json" },
        credentials: "omit", redirect: "error", referrerPolicy: "no-referrer", signal: AbortSignal.timeout(20_000) });
      if (!r.ok || (await r.json() as { ok?: unknown }).ok === undefined) throw new Error();
    } catch {
      throw new Unconfirmed("Reopen the same payment to check settlement before retrying.");
    }
    return "Submitted to the operator. Check again after the parent settles.";
  });
  function update(fields: Partial<Inputs>) {
    set(undefined);
    review.clear();
    submit.clear();
    to("");
    change({ ...inputs(), ...fields });
  }
  const busy = () => review.state().is === "busy" || submit.state().is === "busy";
  const pick = (name: string, field: "pin" | "request" | "answer") => <label class="field"><span>{name}</span>
    <input type="file" accept=".json,application/json" disabled={busy()} onChange={e => update({ [field]: e.currentTarget.files?.[0] })} />
  </label>;
  return <Panel title="Check a child payment" note="Open an invoice or a signed payment. Reopen the same file after settlement to check your receipt.">
    <div class="form">
      <p>Make your own pin with <code>solana-squared ledger pin --network network.toml --in &lt;ledger&gt; &gt; pin.json</code>.
        {" "}Never use a pin or RPC supplied with an invoice. Keep your secret key and signing journal out of this form.</p>
      {pick("Your ledger pin", "pin")}
      <Field name="Your trusted Solana RPC" value={inputs().rpc} set={rpc => update({ rpc })} placeholder="https://…"
        help="This RPC supplies the finalized vault directly. The connected node supplies public account openings." />
      {pick("Invoice or payment file", "request")}
      <div><button type="button" class="text" aria-expanded={separate()} disabled={busy()} onClick={() => {
        split(!separate());
        update({ answer: undefined });
      }}>{separate() ? "Use one file" : "Add a separate answer"}</button></div>
      <Show when={separate()}>
        <p class="note">Choose your original invoice above. Add the payer’s answer or the complete returned payment below to check for an exact match.</p>
        {pick("Payer’s answer", "answer")}
      </Show>
      <Go of={review} name="Check payment" busy="Checking the parent and child…"
        disabled={busy() || !inputs().pin || !inputs().rpc.trim() || !inputs().request || (separate() && !inputs().answer)} />
    </div>
    <Show when={current()} keyed>{v => <>
      <h3>{v.state === "settled" ? "Settled through the parent" : v.state === "authorized" ? "Both parties signed · awaiting settlement" : "Signed by the payee"}</h3>
      <Facts of={[
        ["Reference", <bdi>{v.terms.reference}</bdi>], ["Payee receives", v.terms.lamports + " lamports"],
        ["Fee", v.terms.fee + " lamports"], ["Payer spends", v.total + " lamports"],
        ["From", <Copy text={v.terms.payer} what="payer" />], ["To", <Copy text={v.terms.payee} what="payee" />],
        ["Ledger", <Copy text={v.terms.ledger} what="ledger path" />], ["Transaction", <Copy text={v.transaction} what="transaction" />],
        ["Finalized parent sequence", v.parentSequence],
      ]} />
      <button type="button" disabled={busy()} onClick={() => download(filename(v), v.envelope)}>
        {v.state === "request" ? "Download invoice" : "Download signed payment"}
      </button>
      <details class="chapter">
        <summary>{v.state === "request" ? "Sign locally with the CLI" : "Check the receipt with the CLI"}</summary>
        <p>Use your own <code>network.toml</code> and set <code>CHILD</code> to your trusted ledger path.
          {" "}Run this from the directory with the downloaded file. <a href="#/docs/ledgers">Child ledger guide</a></p>
        <Show when={v.state === "request"}>
          <p>Set <code>KEY_FILE</code> to the local key file with its signing journal beside it.
            {" "}Set <code>PAYEE</code>, <code>LAMPORTS</code>, <code>REFERENCE</code> and <code>MAX_FEE</code> from your agreement.
            {" "}The command refuses to overwrite an existing payment.</p>
        </Show>
        <div class="snippet"><pre>{terminal(v)}</pre><CopyButton text={terminal(v)} name="Copy command" /></div>
      </details>
      <Show when={v.state === "request"}>
        <p>Send the invoice to the payer. The payer signs locally and returns the resulting payment file.</p>
      </Show>
      <Show when={v.state === "settled"}>
        <p>Both signatures, balances and nonces match the finalized payment. The file holds the signatures.
          {" "}Later account activity can prevent another check of these exact balances.</p>
      </Show>
      <Show when={v.state === "authorized"}>
        <p>Anyone with this public file can submit the payment. Compare the transaction with the original invoice.
          {" "}Reopen the file with your own pin and RPC to check the receipt before either account moves again.</p>
        <div class="form">
          <Field name="Child operator" value={operator()} set={s => { to(s); submit.clear(); }} placeholder="https://…"
            help="The operator receives the two signed legs. Either signer can submit. Only the finalized parent confirms settlement." />
          <Go of={submit} name="Submit signed payment" busy="Rechecking and submitting…" disabled={busy() || !operator().trim()} />
        </div>
      </Show>
    </>}</Show>
  </Panel>;
}
