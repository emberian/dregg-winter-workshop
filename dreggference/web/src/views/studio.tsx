// SPDX-License-Identifier: AGPL-3.0-or-later
// The studio: a picture drawn from a secret, a proof that a public RISC-V program drew it, and the pieces that people minted so. The secret goes into the module
// that draws and proves in this browser, and into nothing that is sent.
import { For, type JSX, Match, Show, Switch, batch, createEffect, createMemo, createResource, createSignal, on } from "solid-js";
import { type Held, type Proved, type Secret, TRAITS, traitsOf } from "../../wallet-ext/src/pieces";
import { hex, unhex } from "../../wallet-ext/src/wire";
import type { Chain } from "../chain";
import { count, ms, said, size } from "../format";
import type { Session } from "../session";
import { studio } from "../studio";
import { Choice, Copy, CopyButton, type Fact, Facts, Field, Go, Panel, doing } from "../ui";
import { To, addressed } from "./names";

/** 64 by 64 pixels, four bytes each. */
function Picture(p: { of: Uint8Array | undefined; what: string }) {
  let at!: HTMLCanvasElement;
  createEffect(() => { const b = p.of, c = at.getContext("2d"); if (!c) return; if (b) c.putImageData(new ImageData(new Uint8ClampedArray(b), 64, 64), 0, 0); else c.clearRect(0, 0, 64, 64); });
  return <canvas ref={at} class="picture" width="64" height="64" role="img" aria-label={p.what} />;
}
/** Shares are in 256ths of the picture. */
const worth = (which: number, n: number) => which === 1 || which === 2 ? Math.round(n / 2.56) + "%" : String(n);
const Traits = (p: { of: number[] }) => <Facts of={TRAITS.map((t, i): Fact => [t, i === 0 ? `${p.of[i]}${p.of[i]! > 0 ? `. One in ${count(2 ** p.of[i]!)} has as much` : ""}` : worth(i, p.of[i]!)])} />;

// --- The secret ---

/** The four tables of the rule word: where each begins, and the numbers of live cells that it has an entry for. */
const TABLES = [["Outside, a cell is born with", 0, 0], ["Outside, it stays alive with", 10, 1], ["Inside, a cell is born with", 20, 0], ["Inside, it stays alive with", 30, 1]] as const;
const fresh = (n: number) => crypto.getRandomValues(new Uint8Array(n));
const anySeed = () => hex(fresh(32));
/** Forty random bits, without those that no cell reads. */
const anyRule = () => { let w = 0n; for (const b of fresh(5)) w = w << 8n | BigInt(b); return TABLES.reduce((s, [, at, from]) => s | (w >> BigInt(at + from) & 0x1ffn) << BigInt(at + from), 0n); };
/** The seed that a text stands for: 64 hex digits are the seed, and anything else is hashed. */
async function seedOf(text: string): Promise<string> {
  const t = text.trim();
  return /^[0-9a-f]{64}$/.test(t) ? t : hex(new Uint8Array(await crypto.subtle.digest("SHA-256", new TextEncoder().encode("solana-squared studio seed:" + t))));
}

function Make(p: { session: Session; minted: () => void }) {
  const { session } = p, [text, setText] = createSignal(anySeed()), [rule, setRule] = createSignal(0n), [open, setOpen] = createSignal(false), [shown, setShown] = createSignal(false);
  const [made, setMade] = createSignal<Proved<{ process: string; proofBytes: number }>>(), [drawn, setDrawn] = createSignal<{ pixels: Uint8Array; traits: number[] }>(), [trouble, setTrouble] = createSignal("");
  let turn = 0;
  const secret = async (): Promise<Secret> => ({ seed: await seedOf(text()), rule: String(rule()) });
  /** Until something is alive in it, and not everything. */
  const another = async () => {
    for (let i = 0; i < 40; i++) {
      const s = { seed: anySeed(), rule: String(anyRule()) }, d = await studio.draw(s), live = d.traits[1]!;
      if (live < 26 || live > 200) continue;
      batch(() => { setText(s.seed); setRule(BigInt(s.rule)); }); return;
    }
  };
  createEffect(on([text, rule], async () => {
    const mine = ++turn;
    setMade(undefined);
    try { const d = await studio.draw(await secret()); if (mine === turn) { setDrawn(d); setTrouble(""); } } catch (e) { if (mine === turn) setTrouble(said(e)); }
  }));
  void another().catch(e => setTrouble(said(e)));
  const weak = () => { const t = text().trim(); return !/^[0-9a-f]{64}$/.test(t) && t.length < 24; };
  const mint = doing(async () => {
    if (!text().trim()) throw new Error("Enter a seed, or draw another picture.");
    await session.mint(studio, await secret(), shown(), setMade);
    p.minted();
    return "Minted. It is yours.";
  });
  return <Panel title="Make a piece" note="Two sets of rules grow this picture from a seed. Only your browser knows the seed and the rules.">
    <Show when={trouble()}>{e => <p class="outcome" data-is="failed" role="alert">{e()}</p>}</Show>
    <div class="easel"><Picture of={drawn()?.pixels} what="Your picture" />
      <div class="stack"><Show when={drawn()}>{d => <Traits of={d().traits} />}</Show><div class="actions"><button type="button" onClick={() => void another()}>Draw another</button></div></div></div>
    <div class="form">
      <Show when={open()} fallback={<p class="fine">The seed is 32 random bytes. It is sent to nobody. <button type="button" class="text" onClick={() => setOpen(true)}>Show or change it</button></p>}>
        <Field name="Secret seed" value={text()} set={setText} area help={weak() ? "Short. Everybody can see a digest of the seed and rules, so somebody who guesses both can tell that they were right." : "Any text, or 64 hexadecimal digits. It is sent to nobody."} /></Show>
      <details class="settings"><summary>Secret rules</summary>
        <p class="fine">In each step a cell counts the live cells of the three by three block around it, itself included. Each number is a count that brings a dead cell to life, or keeps a live one alive. The picture has two kinds of regions, each with its own rules.</p>
        <For each={TABLES}>{([name, at, from]) => <div class="rule" role="group" aria-label={name}><span>{name}</span><div><For each={[0, 1, 2, 3, 4, 5, 6, 7, 8]}>{i => { const bit = 1n << BigInt(at + from + i); return <button type="button" aria-pressed={(rule() & bit) !== 0n} onClick={() => setRule(rule() ^ bit)}>{from + i}</button>; }}</For></div></div>}</For>
      </details>
      <Choice name="Who sees the picture" of={[["mine", "Only the holder sees it"], ["all", "Everybody sees it"]]} value={shown() ? "all" : "mine"} set={v => setShown(v === "all")} />
      <Show when={session.me()} fallback={<p class="empty">To mint it you need an account. <a href="#/">Open one</a>, which is free.</p>}>
        <Go of={mint} name="Prove it and mint it" busy={made() ? "Proved. Waiting for a batch…" : "Proving on this device…"} /></Show>
      <Show when={made()}>{m => <div class="answer"><h3>What was proved</h3><Made of={m()} instructions={0} /><p class="fine">The node was sent the proof, the picture{shown() ? "" : ", encrypted,"} and five digests. It was not sent the seed or the rules. <CopyButton text={text() + "\n" + rule()} name="Copy the seed and rules" /></p></div>}</Show>
    </div>
  </Panel>;
}

/** Where a proof was made and how long it took. */
const Made = (p: { of: Proved<unknown>; instructions: number }) => {
  const [programs] = createResource(() => studio.programs()), ran = () => programs()?.[p.instructions];
  return <Facts of={[["Proved on", p.of.gpu ? `Your GPU (${p.of.gpu}) and processor` : "Your processor"], ["Time", ms(p.of.ms)], ["Run", ran() ? `${count(ran()!.instructions)} RISC-V instructions of ${ran()!.name}` : "…"], ["Proof", size(proofOf(p.of))], ["Checked again here", ms(p.of.checkMs)]]} />;
};
const proofOf = (m: Proved<unknown>) => (m.ok as { proofBytes?: number } | null)?.proofBytes ?? m.blob.length;

// --- The programs ---

function Programs() {
  const [all] = createResource(() => studio.programs()), DOES: Record<string, string> = { gen_art_nft: "Draws a piece from a secret seed and secret rules", gen_art_move: "Shows that its prover holds a piece", gen_art_trait: "Shows that a trait is at least a bound" };
  const save = async (which: number, name: string) => keep(await studio.elf(which), name + ".elf");
  return <Panel title="The programs" note="Each is a RISC-V program written in Rust. A proof shows that it ran to its end on some private input and wrote the digests that everybody sees.">
    <Show when={all()} fallback={<p class="empty">{all.error ? said(all.error) : "Loading them…"}</p>}>{l => <For each={l()}>{(x, i) => <details class="settings"><summary>{x.name}</summary><p class="fine">{DOES[x.name]}</p>
      <Facts of={[["Instructions in a run", count(x.instructions)], ["Words of the circuit", count(x.words)], ["SHA-256 of the ELF", <Copy text={x.elfSha256} what="the program's SHA-256" head={12} tail={8} />], ["Digest of the circuit", <Copy text={x.key} what="the circuit's digest" head={12} tail={8} />]]} />
      <p><button type="button" onClick={() => void save(i(), x.name)}>Download the ELF, {size(x.elfBytes)}</button></p></details>}</For>}</Show>
    <p class="fine">The circuit is made from the ELF by a compiler written in Lean, with a theorem that ties the two: a proof that checks means that such a run exists. The meaning of each RISC-V instruction there is proved to agree with the official Sail model. Reading the private input and writing the output are our own two calls, which Sail does not have.</p>
  </Panel>;
}
function keep(b: Uint8Array | string, name: string) {
  const a = document.createElement("a"), url = URL.createObjectURL(new Blob([b as BlobPart]));
  a.href = url; a.download = name; a.click();
  setTimeout(() => URL.revokeObjectURL(url), 10_000);
}

// --- The pieces ---

/** What a proof of a trait says, in a file that its holder sends to whoever asked. */
type Claim = { studio: string; piece: number; trait: number; atLeast: number; for: string; level: number; proof: string };

export function Studio(p: { chain: Chain; session: Session; at: string }) {
  const { chain, session } = p, [which, setWhich] = createSignal<"all" | "mine">("all");
  const [all, { refetch }] = createResource(() => chain.state() && !session.opening() ? { batches: chain.state()!.batches, me: session.me()?.address } : undefined, async (_, { value }: { value: Held[] | undefined }) => {
    // A batch that leaves a piece as it was leaves it as it is on the page, with what the user is typing beside it.
    const now = await session.pieces(studio), same = (a: Held, b: Held) => a.number === b.number && a.moves === b.moves && !a.mine === !b.mine;
    return now.map(x => value?.find(y => same(x, y)) ?? x);
  });
  const list = () => (all.error ? [] : all.latest ?? []).filter(x => which() === "all" || x.mine).slice().reverse();
  const one = createMemo(() => /^\d+$/.test(p.at) ? (all.error ? [] : all.latest ?? []).find(x => x.number === Number(p.at)) : undefined);
  return <Switch>
    <Match when={/^\d+$/.test(p.at)}><p class="crumbs"><a href="#/studio">All pieces</a></p>
      <Show when={one()} fallback={<><h1>Piece {p.at}</h1><p class="empty">{all.error ? said(all.error) : all.loading ? "Looking it up…" : "There is no piece of that number."}</p></>} keyed>{x => <One chain={chain} session={session} of={x} changed={() => void refetch()} />}</Show></Match>
    <Match when={true}><h1>Studio</h1>
      <p class="lead">Draw a picture from a secret. Your browser proves that a public program drew it, and nobody learns the secret. One seed with its rules can be minted once.</p>
      <div class="columns"><div class="stack"><Make session={session} minted={() => void refetch()} /></div><div class="stack"><Programs /></div></div>
      <Panel title="Pieces" side={<Choice name="Which pieces" of={[["all", "All"], ["mine", "Yours"]]} value={which()} set={setWhich} />}>
        <Show when={all.error}><p class="banner" role="alert">{said(all.error)}</p></Show>
        <Show when={list().length} fallback={<p class="empty">{all.loading ? "Checking them against the ledger…" : which() === "mine" ? "You hold none yet." : "Nobody has minted one yet."}</p>}>
          <ul class="wall"><For each={list()}>{x => <li><a href={"#/studio/" + x.number}><Of piece={x} /><span>Piece {x.number}{x.mine ? ", yours" : ""}</span></a></li>}</For></ul></Show>
      </Panel></Match>
  </Switch>;
}

/** A piece's picture, where this browser can see it. */
function Of(p: { piece: Held }): JSX.Element {
  const can = () => p.piece.shown || p.piece.mine !== null, [pixels] = createResource(() => can() ? p.piece : undefined, x => studio.picture(x));
  return <Show when={can()} fallback={<span class="picture covered">Only its holder sees it</span>}><Picture of={pixels.error ? undefined : pixels()} what={"Piece " + p.piece.number} /></Show>;
}

function One(p: { chain: Chain; session: Session; of: Held; changed: () => void }) {
  const { chain, session, of } = p, at = () => studio.at(chain.node(), chain.network()!);
  const check = doing(async () => { const r = await studio.provenance(of, chain.node(), await at()); return `The proof checks: ${size(r.proofBytes)}, in ${ms(r.ms)}.`; });
  return <><h1>Piece {of.number}</h1><div class="columns"><div class="stack"><Panel title="Picture"><Of piece={of} /><Show when={of.mine}>{m => <Traits of={traitsOf(m().traitWord)} />}</Show></Panel></div>
    <div class="stack">
      <Panel title="Where it is from" note="Ask for the proof that was made when the piece was minted, and check it in this browser: some seed and rules that were never published draw this very picture.">
        <Facts of={[["Digest of the picture", <Copy text={of.art} what="the picture's digest" head={12} tail={8} />], ["Digest of the seed and rules", <Copy text={of.process} what="the digest of the seed and rules" head={12} tail={8} />], ["Changed hands", of.moves === 1 ? "once" : `${count(of.moves)} times`], ["Holder", of.mine ? "You" : "Not shown"]]} />
        <div class="form"><Go of={check} name="Check the proof" busy="Fetching and checking it…" quiet /></div></Panel>
      <Show when={of.mine} fallback={<Shown of={of} at={at} />}><Tell of={of} at={at} /><Give session={session} of={of} changed={p.changed} /></Show>
    </div></div></>;
}

type At = () => Promise<{ instance: string; level: number }>;

/** Prove one trait, and say nothing else. */
function Tell(p: { of: Held; at: At }) {
  const mine = () => traitsOf(p.of.mine!.traitWord), [which, setWhich] = createSignal(0), [bound, setBound] = createSignal(String(mine()[0])), [asked, setAsked] = createSignal(""), [made, setMade] = createSignal<Proved<null>>();
  const go = doing(async () => {
    const n = Number(bound());
    if (!/^\d{1,3}$/.test(bound().trim()) || n > mine()[which()]!) throw new Error(`Enter a number up to ${mine()[which()]}, which is what the piece has.`);
    if (!asked().trim()) throw new Error("Say whom the proof is for. It is good for nobody else.");
    setMade(undefined);
    const { level, instance } = await p.at(), t = await studio.trait(p.of, which(), n, asked().trim(), level);
    setMade(t);
    const claim: Claim = { studio: instance, piece: p.of.number, trait: which(), atLeast: n, for: asked().trim(), level, proof: hex(t.blob) };
    keep(JSON.stringify(claim), `piece-${p.of.number}-${TRAITS[which()]!.toLowerCase().replace(" ", "-")}.json`);
    return "Proved. The file is with your downloads: send it to them.";
  });
  return <Panel title="Prove one trait" note="Show somebody that a trait is at least a number. The file does not show the picture, the exact value, the other traits or the seed.">
    <div class="form"><Choice name="Trait" of={TRAITS.map((t, i) => [String(i), t] as const)} value={String(which())} set={v => { setWhich(Number(v)); setBound(String(mine()[Number(v)])); setMade(undefined); }} />
      <div class="pair"><Field name="Is at least" value={bound()} set={setBound} numeric help={which() === 1 || which() === 2 ? "In 256ths of the picture" : undefined} /><Field name="For whom" value={asked()} set={setAsked} placeholder="A name or a question" /></div>
      <Go of={go} name="Prove it" busy="Proving on this device…" quiet /></div>
    <Show when={made()}>{m => <div class="answer"><Made of={m()} instructions={2} /></div>}</Show>
  </Panel>;
}

/** Check what the holder of a piece proved. */
function Shown(p: { of: Held; at: At }) {
  const [said_, setSaid] = createSignal<Claim>(), [name, setName] = createSignal("");
  const check = async (f: File) => {
    const c = JSON.parse(await f.text()) as Claim, at = await p.at();
    if (c.piece !== p.of.number || c.studio !== at.instance) throw new Error("That file is about another piece.");
    await studio.checkTrait(c.piece, c.trait, c.atLeast, c.for, at.level, unhex(c.proof));
    setSaid(c);
  };
  let file: File | undefined;
  const go = doing(async () => { setSaid(undefined); if (!file) throw new Error("Choose the file that the holder sent you."); await check(file); });
  return <Panel title="Check a trait" note="The holder of a piece can prove one trait of it to you, in a file.">
    <div class="form"><label class="button file">{name() || "Choose the file"}<input type="file" accept="application/json,.json" onChange={e => { file = e.currentTarget.files?.[0]; setName(file?.name ?? ""); void go.start(); }} /></label><Show when={go.state().is === "failed"}><p class="outcome" data-is="failed" role="alert">{(go.state() as { text: string }).text}</p></Show></div>
    <Show when={said_()}>{c => <p class="outcome" data-is="done" role="status">It is true: the {TRAITS[c().trait]!.toLowerCase()} of piece {c().piece} is at least {worth(c().trait, c().atLeast)}. The proof was made for “{c().for}”. If that is not you or your question, ask for one of your own.</p>}</Show>
  </Panel>;
}

function Give(p: { session: Session; of: Held; changed: () => void }) {
  const to = addressed(p.session, "payment");
  const go = doing(async () => {
    const at = to.named() ? to.at() : to.text().trim().toLowerCase(), found = to.found();
    if (!at) throw new Error(to.named() ? "Look the name up first." : "Say who gets it.");
    if (!/^(?:[0-9a-f]{2})+$/.test(at)) throw new Error("That is no name and no payment address.");
    await p.session.handOn(studio, p.of, at, found ? "@" + found.name : "a payment address");
    p.changed();
  });
  return <Panel title="Give it away" note="Everybody sees that the piece changed hands. Only the two of you know whose they are.">
    <form class="form" onSubmit={e => { e.preventDefault(); void go.start(); }}><To session={p.session} of={to} name="To" placeholder="@name, or a payment address" />
      <Show when={!to.named() || to.at()}><Go of={go} name={to.found() ? `Give it to @${to.found()!.name}` : "Give it away"} busy="Proving that it is yours…" quiet /></Show></form>
    <p class="fine">You will still know its picture and traits. Whoever gets it cannot undo that.</p>
  </Panel>;
}
