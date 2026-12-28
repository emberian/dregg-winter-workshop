// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, Show, createEffect, createSignal, onCleanup } from "solid-js";
import { type Deployment, type Deployments, Solana, isLoopbackUrl } from "../../wallet-ext/src/node";
import { type Preview, instruction, position, preflight, queuedCalls, submit, supported } from "../../wallet-ext/src/program_queue";
import type { Chain } from "../chain";
import { base58, count, said } from "../format";
import type { Session } from "../session";
import { Copy, Facts, Field, Panel } from "../ui";

type Here = { chain: Chain; session: Session };
export function localQueue(p: Here, view: Deployments) {
  return queuedCalls(p.chain.network(), view) && p.chain.status()?.vault?.frozen === false &&
    isLoopbackUrl(location.href) && !p.session.hasExtension();
}

const key = (s: string) => <code style={{ "overflow-wrap": "anywhere" }}>{base58(s)}</code>;
type Review = { i: ReturnType<typeof instruction>; q: Preview; send: () => Promise<void> };

export function QueuedProgram(p: Here & { address: string; deployed: Deployment; view: Deployments }) {
  const { chain, session } = p;
  const available = () => localQueue(p, p.view) && p.address === p.deployed.address_hex && supported(p.deployed.version);
  const [assign, setAssign] = createSignal(false), [amount, setAmount] = createSignal("");
  const [accounts, setAccounts] = createSignal(""), [data, setData] = createSignal("");
  const [review, setReview] = createSignal<Review>(), [busy, setBusy] = createSignal(false);
  const [error, setError] = createSignal(""), [progress, setProgress] = createSignal("");
  const [sent, setSent] = createSignal<{ signature: string; entry: string; payer: string }>();
  const [finished, setFinished] = createSignal(false);
  let generation = 0, timer: ReturnType<typeof setTimeout> | undefined;
  function clear() {
    generation++;
    clearTimeout(timer);
    setReview(); setError(""); setProgress(""); setSent(); setFinished(false); setBusy(false);
  }
  createEffect(() => { chain.network(); session.me(); clear(); });
  onCleanup(clear);

  async function check() {
    const network = chain.network(), payer = session.me()?.publicKey;
    if (!network || !payer || !available() || busy() || sent()) return;
    clear();
    const id = generation, deployed = p.deployed, node = chain.node();
    setBusy(true);
    try {
      const ledger = session.ledger();
      const current = () => {
        if (generation !== id || chain.network() !== network || !available() || session.me()?.publicKey !== payer ||
            session.ledger() !== ledger || p.deployed.name_hex !== deployed.name_hex || chain.url() !== node.url)
          throw new Error("The program, wallet or network changed. Check again.");
      };
      const i = instruction(network, p.view, deployed, payer, { assign: assign(), lamports: amount().trim(), accounts: accounts(), data: data() });
      const vault = await ledger.custody(), context = { network, ledger, node, vault, deployed };
      current();
      const q = await preflight(context, i);
      current();
      const entry = BigInt(q.inboxSeq);
      // A lost RPC answer is ambiguous. Never attach a competing deposit at
      // this index to our instruction. Require confirmation of our signature.
      async function follow(signature: string, confirmed: boolean) {
        if (id !== generation) return;
        try {
          if (!confirmed) {
            const rpc = new Solana(network!.rpc, network!.sequencer);
            const { value: [status] } = await rpc.ask<{ value: ({ err: unknown; confirmationStatus: string } | null)[] }>("getSignatureStatuses", [signature]);
            if (status?.err) throw new Error("Solana refused the transaction: " + JSON.stringify(status.err));
            confirmed = !!status && status.err === null && ["confirmed", "finalized"].includes(status.confirmationStatus);
          }
          if (confirmed) {
            const [head, status] = await Promise.all([vault.head(), node.messageStatus(entry).catch(() => undefined)]);
            if (id !== generation) return;
            const state = position(entry, head, status);
            if (state === "settled") {
              setProgress("Entry settled. The vault consumed it. A refund also settles an entry. Read the account below to check the result.");
              setFinished(true); return;
            }
            if (state === "frozen") {
              setProgress("The vault froze before settlement. This entry is still unconsumed.");
              return;
            }
            setProgress(state === "in a batch" ? "Pending settlement. The node included the entry in a batch." : "Pending settlement. Waiting in the vault queue.");
          }
        } catch (e) {
          if (id !== generation) return;
          if (said(e).startsWith("Solana refused")) { setError("Rejected. " + said(e)); setProgress(""); setFinished(true); return; }
          setProgress("Pending confirmation. Checking again. " + said(e));
        }
        if (id === generation) timer = setTimeout(() => void follow(signature, confirmed), 3000);
      }
      const send = async () => {
        if (busy() || review()?.i !== i) return;
        setBusy(true); setReview(); setError("");
        let signature = "";
        try {
          await submit(context, i, q, current, s => {
            signature = s;
            setSent({ signature, entry: q.inboxSeq, payer });
            setProgress("Pending confirmation on local Solana.");
          });
          void follow(signature, true);
        } catch (e) {
          if (id !== generation) return;
          if (!signature || /^Solana(:| refused)/.test(said(e))) {
            setError("Rejected. " + said(e)); setFinished(true); setProgress("");
          } else {
            setProgress("Pending confirmation. Keep this page open and do not resend.");
            void follow(signature, false);
          }
        } finally { if (id === generation) setBusy(false); }
      };
      setReview({ i, q, send });
    } catch (e) {
      if (id === generation) setError("Check failed. Nothing was signed. " + said(e));
    } finally { if (id === generation) setBusy(false); }
  }

  return <Panel title="Call it">
    <Show when={sent()} fallback={
      <Show when={available()} fallback={<p>The proof of this network’s batches does not take calls of programs yet. Until it does nobody can call this one.</p>}>
        <Show when={session.me()} fallback={<p><a href="#/you">Open your wallet</a> to review an instruction.</p>}>{me => <>
          <p>Local Solana only. The wallet at {key(me().publicKey)} signs and pays from its local Solana balance.</p>
          <form class="form" onInput={clear} onSubmit={e => e.preventDefault()}>
            <fieldset class="form" style={{ "min-width": "0", padding: 0, border: 0 }} disabled={busy()}>
              <label><input type="checkbox" checked={assign()} onChange={e => setAssign(e.currentTarget.checked)} /> Assign my fresh ledger account to this program</label>
              <Show when={assign()} fallback={<>
                <Field name="Accounts" area value={accounts()} set={setAccounts} placeholder={"address:w\npayer:s"}
                  help="One per line in instruction order. Use :w for writable, payer:s for your signing address, or system. The payer is always writable." />
                <Field name="Data" value={data()} set={setData} placeholder={'09 or "text"'} help="Instruction bytes in hex or text between double quotes." />
              </>}>
                <p>System Assign gives the program control of this wallet’s address on this ledger, including the remaining balance. Use a separate wallet for later calls.</p>
              </Show>
              <Field name="Send with instruction" numeric unit="lamports" value={amount()} set={setAmount}
                help="The ledger deducts 5,000 lamports from the payer. Local Solana also charges a fee and refundable rent." />
              <button type="button" onClick={() => void check()} disabled={busy() || !amount().trim()}>Check instruction</button>
            </fieldset>
          </form>
          <Show when={review()}>{r => <>
            <h3>{r().i.assign ? "Review System Assign" : "Review program call"}</h3>
            <Facts of={[
              ["Signer, payer and refund address", key(r().i.payer)],
              ["Vault program", key(chain.network()!.bridge)], ["Vault", key(chain.network()!.vault)], ["Queue entry " + r().q.inboxSeq, key(r().q.inbox)],
              ["System program", key("00".repeat(32))],
              [r().i.assign ? "New owner" : "Program invoked", key(r().i.program)],
              ["Amount posted", count(r().i.amount) + " lamports"], ["Ledger fee", count(r().q.result.fee) + " lamports"],
              ["Queue fee", count(r().q.fee) + " lamports"], ["Refundable rent", count(r().q.rent) + " lamports"],
              ["Local Solana fee", "5,000 lamports"], ["Total from local Solana", count(r().q.total) + " lamports"],
            ]} />
            <ol><For each={r().i.accounts}>{a => <li>{key(a.address)} · {a.writable ? "writable" : "read only"}{a.signer ? " · signer" : ""}</li>}</For></ol>
            <p>Instruction data in hex</p><pre class="snippet">{r().i.data || "Empty"}</pre>
            <p>The node predicts {count(r().q.result.units)} compute units. Other entries may change the result.</p>
            <For each={r().q.result.accounts}>{a => <details><summary>{key(a.address)} · {count(a.lamports)} lamports</summary>
              <p>Owner {key(a.owner)}</p><pre class="snippet">{a.data_hex || "Empty data"}</pre></details>}</For>
            <details><summary>Message bytes</summary><pre class="snippet">{r().i.message}</pre></details>
            <p class="banner">{r().i.assign ? "You give up control of this ledger account." : "The program may spend everything at your address on this ledger."} The instruction is public.</p>
            <button class="primary" type="button" disabled={busy()} onClick={() => void r().send()}>Sign and enqueue</button>
          </>}</Show>
        </>}</Show>
      </Show>
    }>{s => <>
      <p>Vault entry {s().entry} for {key(s().payer)}</p>
      <Copy text={s().signature} what="the local Solana transaction signature" />
      <Show when={finished()}><button type="button" onClick={clear}>Start another instruction</button></Show>
    </>}</Show>
    <Show when={busy() && !sent()}><p role="status">Checking the instruction and the vault…</p></Show>
    <Show when={progress()}><p role="status">{progress()}</p></Show>
    <Show when={error()}><p role="alert">{error()}</p></Show>
  </Panel>;
}
