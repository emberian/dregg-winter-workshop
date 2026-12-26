// SPDX-License-Identifier: AGPL-3.0-or-later
// Alpenglow Unified-Log Proof Explorer & Interactive Byte-Flipper Verifier:
// search, batches, L1 crossings, vault root frame, and live 1-bit proof/cert refuter.
import { For, Match, Show, Switch, createEffect, createSignal, on } from "solid-js";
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

const PAGES = [["", "Batches"], ["objects", "Objects"], ["moves", "Deposits and withdrawals"], ["vault", "Vault"]] as const;

export function Ledger(p: { chain: Chain; session: Session; at: string; embedded?: boolean }) {
  const { chain } = p, page = () => PAGES.find(x => x[0] === p.at)?.[0];
  // Every page of the explorer names accounts by what they are.
  directory(chain);
  const latestBatch = () => {
    const b = chain.state()?.batches;
    return b && b !== "0" ? count(BigInt(b) - 1n) : "0";
  };
  const vaultRoot = () => chain.network()?.vault ?? "";
  /** By whose stake the last batch is final, where producers vote on it, and otherwise what Solana takes a batch on. */
  const finality = () => {
    const s = chain.status(), f = s?.producers?.final;
    if (f?.signed && f.total) return { value: `batch ${f.seq}`, sub: `final by ${f.signed} of ${f.total} stake` };
    return { value: s?.certified_seq == null ? "no batch yet" : `batch ${s.certified_seq}`, sub: s?.settled_by === "proof" ? "certified, settled by proof" : s?.settled_by === "committee" ? "certified, settled by committee" : "certified" };
  };

  return <div class="bn">
    <Show when={!p.embedded && page() !== undefined}>
      <div class="lens-head">
        <div>
          <h1>Explorer</h1>
          <Show when={lens() !== "trade"}>
            <p class="lead">
              Batches as this browser checks them, deposits and withdrawals, the vault, and a framed specimen whose bytes can be flipped.
            </p>
          </Show>
        </div>
        <div class="actions">
          <a class="button" href="#/studio">ZK Generative Studio</a>
        </div>
      </div>
    </Show>

    <Show when={page() !== undefined}>
      <Plates label="What the network last made final">
        <Plate
          label="Finality"
          value={finality().value}
          sub={finality().sub}
          state={chain.link().is === "up" ? "ok" : "wait"}
        />
        <Plate
          label="Settled Batches"
          value={`#${latestBatch()}`}
          sub={chain.state()?.slot ? `L1 slot ${count(BigInt(chain.state()!.slot))}` : "Live root transition"}
        />
        <Plate
          label="L1 Verifier Footprint"
          value="~22 sBPF ops"
          sub="vault_node.so + trampoline.so"
        />
        <Plate
          label="Root Frame Arity"
          value="5 × 32-byte roots"
          sub="(pre, post, inputs, exits, qax)"
        />
      </Plates>

      <Panel
        title="Flip a byte of a framed specimen"
        note="An 80-byte frame laid out as the head of a proof is. Flip one bit and its verifier says which check refuses the frame, and at which byte. It is not a proof of a batch: those are checked on the batch's own page."
        side={<Badge kind="browser">Checked in this browser</Badge>}
      >
        <ByteFlipperVerifier initialKind="mosaic_gbf2" />
      </Panel>

      <Show when={lens() === "verify"}>
        <Panel title="Root Public Input Frame & Mechanized Soundness" side={<Badge kind="browser">Verify / Math</Badge>}>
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
              ["Unilateral exit bound", "ESCAPE / RESOLVE_LIVENESS guaranteed <= 2 Td without committee liveness"],
            ]}
          />
        </Panel>
      </Show>

      <Show when={lens() === "wire"}>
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
          sdk={`await chain.node().batch(${latestBatch().replaceAll(",", "")});`}
        />
      </Show>
    </Show>

    <Search chain={chain} small={page() === undefined} at={p.at} />
    <Show when={page() !== undefined}><nav class="tabs" aria-label="Explorer"><For each={PAGES}>{([at, name]) => <a href={"#/ledger" + (at && "/" + at)} aria-current={p.at === at ? "page" : undefined}>{name}</a>}</For></nav></Show>
    <Switch fallback={<p class="empty">The explorer has no page {p.at}.</p>}>
      <Match when={p.at === ""}><Batches chain={chain} /><Show when={chain.status()?.sealed}>{s => <SealedOrders of={s()} now={chain.round()} many={!!chain.producers()} />}</Show></Match>
      <Match when={p.at === "objects"}><Things chain={chain} /></Match>
      <Match when={p.at === "moves"}><Moves chain={chain} /></Match>
      <Match when={p.at === "vault"}><Vault chain={chain} /></Match>
      <Match when={/^\d+$/.test(p.at) && p.at}>{at => <Batch chain={chain} seq={Number(at())} />}</Match>
      <Match when={p.at.startsWith("tx/") && p.at.slice(3)}>{at => <Transaction chain={chain} digest={at()} />}</Match>
      <Match when={p.at.startsWith("account/") && p.at.slice(8)}>{at => <Account chain={chain} session={p.session} address={at()} />}</Match>
    </Switch>
  </div>;
}

/** Finds a batch by its number, an account by its address, and a transaction by its digest here or its signature on Solana. */
function Search(p: { chain: Chain; small: boolean; at: string }) {
  const [query, setQuery] = createSignal(""), [above, setAbove] = createSignal<Found & { is: "solana" }>(), [called, setCalled] = createSignal<Thing[]>([]);
  createEffect(on(() => p.at, () => { setQuery(""); setAbove(undefined); setCalled([]); find.clear(); }, { defer: true }));
  /** The things of the network whose name or kind has the words in it. An address or a number is none of them. */
  const byName = (q: string) => q.length < 3 || /^\d+$/.test(q) || /^[0-9A-Za-z]{32,}$/.test(q) ? [] : directory(p.chain).all().filter(t => [label(t), KINDS[t.kind].one, KINDS[t.kind].many].some(n => n.toLowerCase().includes(q.toLowerCase())));
  const go = (to: string) => { setQuery(""); location.hash = "#/ledger/" + to; };
  const find = doing(async () => {
    const q = query().trim().replace(/,(?=\d{3})/g, "");
    setAbove(undefined); setCalled([]);
    if (!q) return;
    const things = byName(q);
    if (things.length === 1) return go("account/" + base58(things[0]!.address));
    if (things.length) { setCalled(things); return; }
    if (!/^[0-9A-Za-z]{1,100}$/.test(q)) throw new Error("Nothing of this network is called so. A batch number, an address and a transaction have no spaces or signs in them.");
    const { found: f } = await explore<{ found: Found | null }>(p.chain, "/find/" + q).catch(e => { throw new Error("The search does not answer. " + said(e)); });
    if (f?.is === "batch") go(String(f.seq)); else if (f?.is === "transaction") go("tx/" + f.digest); else if (f?.is === "account") go("account/" + f.address);
    else if (f?.is === "solana") setAbove(f);
    else throw new Error(/^\d+$/.test(q) ? `There is no batch ${q} yet.` : "Nothing here has this. A transaction appears a few seconds after it was sent. One on Solana is found if it named this network's vault.");
  });
  return <form class="search" classList={{ small: p.small }} role="search" onSubmit={e => { e.preventDefault(); void find.start(); }}>
    <label class="field"><span classList={{ unseen: p.small }}>Batch, address, transaction or name</span><span class="box"><input type="text" value={query()} placeholder={p.small ? "Batch, address, transaction or name" : ""} autocomplete="off" autocapitalize="off" spellcheck={false} onInput={e => { setQuery(e.currentTarget.value); find.clear(); setAbove(undefined); setCalled([]); }} /></span></label>
    <Go of={find} name="Search" busy="Searching…" quiet />
    <Show when={called().length}><p class="outcome" role="status">{called().length} are called so: <For each={called()}>{(t, i) => <>{i() > 0 && ", "}<Named of={t} /></>}</For></p></Show>
    <Show when={above()}>{f => <p class="outcome" role="status">That is a transaction on Solana. <For each={f().acts as Act[]}>{a => <Show when={acted(a)}>{t => <>{t()}. </>}</Show>}</For><Show when={f().seq !== null}><a href={"#/ledger/" + f().seq}>Batch {f().seq}</a>, </Show><Sent chain={p.chain} of={f().signature}>see it on Solana</Sent></p>}</Show>
  </form>;
}
