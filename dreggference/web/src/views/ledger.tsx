// SPDX-License-Identifier: AGPL-3.0-or-later
// One search across the explorer. Object names come from the current ledger directory.
import { For, Match, Show, Switch, createEffect, createSignal, on, onCleanup } from "solid-js";
import type { Chain } from "../chain";
import { type Act, type Found, explore } from "../explorer";
import { base58, count, said, short } from "../format";
import { lens } from "../lens";
import { KINDS, type Thing, directory, label } from "../objects";
import type { Session } from "../session";
import {
  AgentIntentHook,
  Badge,
  ByteFlipperVerifier,
  Facts,
  Go,
  Panel,
  Plate,
  Plates,
  TheoremChip,
  doing,
} from "../ui";
import { Account } from "./explorer/account";
import { Batch, Transaction } from "./explorer/batch";
import { Batches } from "./explorer/batches";
import { Moves } from "./explorer/moves";
import { Sent, acted } from "./explorer/parts";
import { Named, Things } from "./explorer/things";
import { Vault } from "./explorer/vault";
import { SealedOrders } from "./producers";

const PAGES = [["", "Batches"], ["objects", "Objects"], ["moves", "Transfers"], ["vault", "Vault"]] as const;

export function Ledger(p: { chain: Chain; session: Session; at: string; embedded?: boolean }) {
  const { chain } = p;
  const objects = () => p.at === "objects" || p.at.startsWith("objects/");
  const page = () => objects() ? "objects" : PAGES.find(x => x[0] === p.at)?.[0];
  // Every page of the explorer names accounts by what they are.
  directory(chain);
  const latestBatch = () => {
    const b = chain.state()?.batches;
    return b && b !== "0" ? count(BigInt(b) - 1n) : "";
  };
  const latestSettled = () => {
    const seq = chain.status()?.vault?.seq;
    return seq == null ? "Unknown" : seq === 0 ? "None yet" : `#${count(seq - 1)}`;
  };
  const vaultRoot = () => chain.network()?.vault ?? "";
  /** By whose stake the last batch is final, where producers vote on it, and otherwise what Solana takes a batch on. */
  const finality = () => {
    const s = chain.status(), f = s?.producers?.final;
    if (s?.certified_seq == null) return { value: "No batch yet", sub: "" };
    const seq = s.certified_seq, settled = chain.settles(seq).done;
    const stage = settled ? (s.settled_by ? `Settled by ${s.settled_by}` : "Settled") : "Certified · awaiting settlement";
    const stake = f?.seq === seq && f.signed && f.total ? ` · final by ${f.signed} of ${f.total} stake` : "";
    return { value: `batch ${seq}`, sub: stage + stake };
  };
  return <div class="explorer">
    <div class="explorer-head">
      <Show when={!p.embedded && page() !== undefined} fallback={<a href="#/ledger">Explorer</a>}><h1>Explorer</h1></Show>
      <Search chain={chain} at={p.at} />
    </div>
    <Show when={page() !== undefined}>
      <nav class="tabs" aria-label="Explorer">
        <For each={PAGES}>{([at, name]) => <a href={"#/ledger" + (at && "/" + at)} aria-current={page() === at ? "page" : undefined}>{name}</a>}</For>
      </nav>
      <Plates label="What the network last made final">
        <Plate
          label="Finality"
          value={finality().value}
          sub={finality().sub}
          state={chain.link().is === "up" ? "ok" : "wait"}
        />
        <Plate
          label="Latest settled batch"
          value={latestSettled()}
          sub={latestBatch() ? `Latest known batch #${latestBatch()}` : "No known batch yet"}
        />
      </Plates>

      <Show when={lens() === "verify"}>
        <Panel
          title="Test the proof header"
          note="Change one bit in a sample header to see which check fails. Open a batch to check its actual data."
          side={<Badge kind="browser">Checked in this browser</Badge>}
        >
          <ByteFlipperVerifier initialKind="mosaic_gbf2" />
        </Panel>
        <Panel title="Proof inputs and theorems" side={<Badge kind="browser">Verify / Math</Badge>}>
          <div class="theorem-chips">
            <TheoremChip name="SolanaSquaredBook.ClosedSound" path="panzk/lean/PanZk/Zkvm/SolanaSquaredBook/ClosedSound.lean" />
            <TheoremChip name="Samasika.Theorem2" path="panzk/lean/PanZk/Zkvm/Samasika/Theorem2.lean" />
            <TheoremChip name="SolanaLift.LastProof.Wired" path="solana-lift/lean/SolanaLift/LastProof/Wired.lean" />
            <TheoremChip name="SolanaLift.Vault.ProgramLife" path="solana-lift/lean/SolanaLift/Vault/ProgramLife.lean" />
          </div>
          <Facts
            of={[
              ["Public frame tuple", "(pre_root, post_root, inputs_chain, exits_root, roster_or_qax_root)"],
              ["Vault identity", short(vaultRoot(), 12, 8)],
              ["Withdrawal rules", <a href="#/ledger/vault">View vault conditions</a>],
            ]}
          />
        </Panel>
      </Show>

      <Show when={lens() === "wire" && latestBatch()}>
        <AgentIntentHook
          intent="solana2.explorer.verify_batch_proof"
          schema={{
            type: "object",
            required: ["batchSeq", "vaultHex"],
            properties: {
              batchSeq: { type: "string", const: latestBatch().replaceAll(",", "") },
              vaultHex: { type: "string", const: vaultRoot() },
            },
          }}
          cli={`solana-squared ledger verify --batch ${latestBatch().replaceAll(",", "")}`}
          sdk={`await chain.batch(${latestBatch().replaceAll(",", "")});`}
        />
      </Show>
    </Show>

    <Switch fallback={<p class="empty">The explorer has no page {p.at}.</p>}>
      <Match when={p.at === ""}><Batches chain={chain} /><Show when={chain.status()?.sealed}>{s => <SealedOrders of={s()} now={chain.round()} many={!!chain.producers()} />}</Show></Match>
      <Match when={objects()}><Things chain={chain} kind={p.at.slice("objects/".length)} /></Match>
      <Match when={p.at === "moves"}><Moves chain={chain} /></Match>
      <Match when={p.at === "vault"}><Vault chain={chain} /></Match>
      <Match when={/^\d+$/.test(p.at) && p.at}>{at => <Batch chain={chain} seq={Number(at())} />}</Match>
      <Match when={p.at.startsWith("tx/") && p.at.slice(3)}>{at => <Transaction chain={chain} digest={at()} />}</Match>
      <Match when={p.at.startsWith("account/") && p.at.slice(8)}>{at => <Account chain={chain} session={p.session} address={at()} />}</Match>
    </Switch>
  </div>;
}

/** Finds a batch by its number, an account by its address, and a transaction by its digest here or its signature on Solana. */
function Search(p: { chain: Chain; at: string }) {
  const [query, setQuery] = createSignal(""), [above, setAbove] = createSignal<Found & { is: "solana" }>(), [called, setCalled] = createSignal<Thing[]>([]);
  // A slow reply must not take someone away from a different page or a newer search.
  let revision = 0;
  const clear = (text: string) => { revision++; setQuery(text); setAbove(undefined); setCalled([]); find.clear(); };
  onCleanup(() => revision++);
  createEffect(on(() => p.at, () => clear(""), { defer: true }));
  const go = (to: string) => { clear(""); location.hash = "#/ledger/" + to; };
  const find = doing(async () => {
    const q = query().trim().replace(/,(?=\d{3})/g, ""), start = revision;
    setAbove(undefined); setCalled([]);
    if (!q) return;
    const dir = directory(p.chain);
    if (!/^\d+$/.test(q) && !/^[0-9A-Za-z]{32,}$/.test(q)) {
      if (!dir.read()) throw new Error("Object names are still loading. Try again in a moment.");
      const matches = dir.all().filter(t => [label(t), KINDS[t.kind].one, KINDS[t.kind].many].some(n => n.toLowerCase().includes(q.toLowerCase())));
      if (matches.length === 1) return go("account/" + base58(matches[0]!.address));
      if (matches.length) { setCalled(matches); return; }
      if (dir.silent().length) throw new Error("No match in the available objects. Some object data is missing.");
      throw new Error("No matching object. Enter a batch number, an address, or a transaction to search the ledger.");
    }
    if (!/^[0-9A-Za-z]{1,100}$/.test(q)) throw new Error("Check the length of the address or transaction.");
    const response = await explore<{ found: Found | null }>(p.chain, "/find/" + q).catch(e => {
      if (start === revision) throw new Error("Search failed. " + said(e));
    });
    if (start !== revision || !response) return;
    const f = response.found;
    if (f?.is === "batch") go(String(f.seq)); else if (f?.is === "transaction") go("tx/" + f.digest); else if (f?.is === "account") go("account/" + f.address);
    else if (f?.is === "solana") setAbove(f);
    else throw new Error(/^\d+$/.test(q) ? `There is no batch ${q} yet.` : "No match. Check the address or transaction. Recent transactions may take a few seconds to appear.");
  });
  return <form class="search" role="search" onSubmit={e => { e.preventDefault(); void find.start(); }}>
    <label class="field"><span class="unseen">Batch, address, transaction or object name</span>
      <span class="box"><input type="text" value={query()} placeholder="Batch, address, transaction or name" autocomplete="off" autocapitalize="off" spellcheck={false} onInput={e => clear(e.currentTarget.value)} /></span>
    </label>
    <Go of={find} name="Search" busy="Searching…" disabled={!query().trim()} />
    <Show when={called().length}><div class="search-results">
      <p role="status">{count(called().length)} matching objects</p>
      <ul><For each={called()}>{t => <li><Named of={t} /></li>}</For></ul>
    </div></Show>
    <Show when={above()}>{f => <p class="outcome" role="status">That is a transaction on Solana. <For each={f().acts as Act[]}>{a => <Show when={acted(a)}>{t => <>{t()}. </>}</Show>}</For><Show when={f().seq !== null}><a href={"#/ledger/" + f().seq}>Batch {f().seq}</a>, </Show><Sent chain={p.chain} of={f().signature}>see it on Solana</Sent></p>}</Show>
  </form>;
}
