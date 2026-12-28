// SPDX-License-Identifier: AGPL-3.0-or-later
// The studio: a picture drawn from a secret, a proof that a public program drew it, and the pieces that people minted so. The secret goes into the module that draws
// and proves in this browser, and into nothing that is sent.
import { For, type JSX, Match, Show, Switch, batch, createEffect, createMemo, createResource, createSignal, on } from "solid-js";
import { type Claim, type Held, KINDS, type Palette, type Proved, type Secret, traitsOf } from "../../wallet-ext/src/pieces";
import { hex, unhex } from "../../wallet-ext/src/wire";
import type { Chain } from "../chain";
import { count, ms, said, short, size, some } from "../format";
import type { Session } from "../session";
import { studio } from "../studio";
import { directory, directoryWrite, objectHref, RECORDS } from "../objects";
import { Copy, CopyButton, Facts, Field, Go, Outcome, Panel, Tabs, doing } from "../ui";
import { linkOf } from "./links";
import { To, addressed } from "./names";
import "./studio.css";

const SIDE = 128;
const collection = "#/" + RECORDS.piece[1];
const pieceHref = (number: number) => collection + "/" + number;
/** What each program does, and what its detail changes. */
const ABOUT = [
  ["Fold a landscape into contour lines.", "Lines", "few", "many"],
  ["Grow four cells with alternating rules.", "Rhythm", "slow", "fast"],
  ["Wind random colours into spirals.", "Winding", "loose", "tight"],
] as const;
const [palettes, { refetch: retryPalettes }] = createResource(() => studio.palettes());
const paletteName = (n: number) => (!palettes.error ? palettes()?.[n]?.name : undefined) ?? `number ${n}`;

function Picture(p: { of: Uint8Array | undefined; what: string }) {
  let at!: HTMLCanvasElement;
  createEffect(() => { const b = p.of, c = at.getContext("2d"); if (!c) return; if (b) c.putImageData(new ImageData(new Uint8ClampedArray(b), SIDE, SIDE), 0, 0); else c.clearRect(0, 0, SIDE, SIDE); });
  return <canvas ref={at} class="picture" width={SIDE} height={SIDE} role={p.what ? "img" : undefined} aria-hidden={p.what ? undefined : true} aria-label={p.what || undefined} />;
}
/** A piece's picture where this browser can see it, and otherwise a cover that says why not. */
function Of(p: { piece: Held }): JSX.Element {
  const can = () => p.piece.shown || p.piece.mine !== null, [pixels] = createResource(() => can() ? p.piece : undefined, x => studio.picture(x));
  return <Show when={can()} fallback={<span class="picture covered"><svg viewBox="0 0 24 24" width="28" height="28" aria-hidden="true"><path d="M6 11V8a6 6 0 0 1 12 0v3M5 11h14v9H5z" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linejoin="round" /></svg>Kept private</span>}>
    <Show when={!pixels.error} fallback={<span class="picture covered">Preview unavailable</span>}>
      <Picture of={pixels()} what={titleOf(p.piece)} /></Show></Show>;
}
const titleOf = (x: { kind: number; number: number }) => `${KINDS[x.kind]} ${x.number}`;
const took = (t: number) => t < 1000 ? ms(t) : (t / 1000).toFixed(1) + " s";
const percent = (n: number) => Math.round(n / 2.56) + "%";
/** Traits in words. */
const traitWords = (t: readonly number[]): string[] => [t[0] ? `Rarity ${t[0]}, which one seed in ${count(2 ** t[0]!)} reaches` : "Rarity 0", `${percent(t[1]!)} light`, `Detail ${t[2]} of 15`, `Palette ${paletteName(t[3]!)}`];

// --- Making one ---

const fresh = (n: number) => crypto.getRandomValues(new Uint8Array(n));
/** The seed that a text stands for: 64 hex digits are the seed, and anything else is hashed. */
async function seedOf(text: string): Promise<string> {
  const t = text.trim();
  return /^[0-9a-f]{64}$/.test(t) ? t : hex(new Uint8Array(await crypto.subtle.digest("SHA-256", new TextEncoder().encode("solana-squared studio seed:" + t))));
}
type Draft = { kind: number; seed: string; palette: number; detail: number };
/** A picture that is neither nearly dark nor nearly blank. */
async function another(kind: number): Promise<Draft> {
  for (let tries = 0; ; tries++) {
    const [a, b] = fresh(2), d = { kind, seed: hex(fresh(32)), palette: a! & 15, detail: b! & 15 }, light = (await studio.draw(d)).traits[1]!;
    if (light > 40 && light < 215 || tries > 20) return d;
  }
}

const Swatch = (p: { of: Palette }) => <svg viewBox="0 0 16 1" preserveAspectRatio="none" aria-hidden="true"><For each={p.of.colours.slice(0, 16)}>{(c, i) => <rect x={i()} width="1.05" height="1" fill={"#" + c} />}</For></svg>;

function Make(p: { chain: Chain; session: Session; all: () => readonly Held[]; room: () => number | undefined; ready: () => boolean; minted: () => void }) {
  const { session } = p, [draft, setDraft] = createSignal<Draft>(), [before, setBefore] = createSignal<readonly Draft[]>([]), [shown, setShown] = createSignal(true), [open, setOpen] = createSignal(false);
  const [drawn, setDrawn] = createSignal<{ of: Draft; pixels: Uint8Array; traits: number[]; process: string }>(), [small, setSmall] = createSignal<(Uint8Array | undefined)[]>([]), [trouble, setTrouble] = createSignal("");
  const [made, setMade] = createSignal<Proved<{ process: string; proofBytes: number }>>();
  let chosen = 0;
  const secretOf = async (d: Draft): Promise<Secret> => ({ ...d, seed: await seedOf(d.seed) });
  const change = (to: Partial<Draft>) => { chosen++; setDraft(d => d && { ...d, ...to }); };
  /** Drawing another takes a moment. Whoever chooses something meanwhile keeps what they chose and see. */
  const next = async () => {
    const was = draft(), from = ++chosen;
    try {
      const d = await another(was?.kind ?? fresh(1)[0]! % KINDS.length);
      if (from === chosen) batch(() => { if (was) setBefore(b => [...b, was].slice(-30)); setDraft(d); });
    } catch (e) { if (from === chosen) setTrouble(said(e)); }
  };
  const back = () => batch(() => { chosen++; const b = before(); setDraft(b.at(-1)); setBefore(b.slice(0, -1)); });
  let turn = 0;
  createEffect(on(draft, async d => {
    if (!d) return;
    const mine = ++turn;
    batch(() => { setMade(undefined); mint.clear(); });
    try {
      const s = await secretOf(d), now = await studio.draw(s);
      if (mine !== turn) return;
      batch(() => { setDrawn({ ...now, of: d }); setTrouble(""); });
      // The same seed by each program, for the buttons.
      const each = await Promise.all(KINDS.map((_, kind) => studio.draw({ ...s, kind }).then(x => x.pixels)));
      if (mine === turn) setSmall(each);
    } catch (e) { if (mine === turn) setTrouble(said(e)); }
  }));
  void next();
  const short = () => { const t = draft()?.seed.trim() ?? ""; return !/^[0-9a-f]{64}$/.test(t) && t.length < 24; };
  const [seconds, setSeconds] = createSignal(0);
  const mint = doing(async () => {
    chosen++; // Ignore any unfinished redraw once minting starts.
    const from = Date.now(), clock = setInterval(() => setSeconds(Math.round((Date.now() - from) / 1000)), 500);
    setSeconds(0);
    try { await minted(); } finally { clearInterval(clock); }
  });
  const minted = async () => {
    const d = draft();
    if (!d?.seed.trim()) throw new Error("Enter a seed, or draw another picture.");
    if (!p.ready()) throw new Error("Check the collection and the connection before minting.");
    if (!session.me()) await session.start("new");
    await session.mint(studio, await secretOf(d), shown(), setMade);
    p.minted();
  };
  const mine = () => made() && p.all().find(x => x.mine && x.process === made()!.ok.process), busy = () => mint.state().is === "busy", full = () => p.room() !== undefined && p.all().length >= p.room()!;
  const kind = () => draft()?.kind ?? 0;
  return <>
    <Show when={trouble()}><p class="outcome" data-is="failed" role="alert">{trouble()}</p></Show>
    <div class="easel">
    <div class="easel-picture"><Picture of={drawn()?.pixels} what={`${KINDS[kind()]} preview`} />
      <div class="actions"><button type="button" disabled={busy()} onClick={() => void next()}>Draw another</button><button type="button" disabled={busy() || !before().length} onClick={back}>Previous drawing</button></div></div>
    <div class="easel-side">
      <Show when={mine()} fallback={<fieldset disabled={busy() || !draft()}>
        <div class="drawing">
        <h2>Pattern</h2>
        <div class="kinds" role="group" aria-label="Pattern"><For each={KINDS}>{(k, i) => <button type="button" aria-pressed={draft()?.kind === i()} onClick={() => change({ kind: i() })}><Picture of={small()[i()]} what="" />{k}</button>}</For></div>
        <p class="fine">{ABOUT[kind()]![0]}</p>
        </div>
        <div class="drawing">
        <h2>Palette <small>{draft() && paletteName(draft()!.palette)}</small></h2>
        <Show when={palettes.error}><p class="outcome" data-is="failed" role="alert">Could not load palettes. <button type="button" onClick={() => void retryPalettes()}>Retry</button></p></Show>
        <div class="palettes" role="group" aria-label="Palette"><For each={palettes.error ? [] : palettes()}>{(x, i) => <button type="button" aria-pressed={draft()?.palette === i()} aria-label={x.name} title={x.name} onClick={() => change({ palette: i() })}><Swatch of={x} /></button>}</For></div>
        <label class="slide"><strong>{ABOUT[kind()]![1]}</strong><small>{ABOUT[kind()]![2]}</small>
          <input type="range" min="0" max="15" aria-label={ABOUT[kind()]![1]} value={draft()?.detail ?? 0} onInput={e => change({ detail: Number(e.currentTarget.value) })} />
          <small>{ABOUT[kind()]![3]}</small><output>{draft()?.detail ?? ""}</output></label>
        </div>
        <div class="drawing">
        <h2>Visibility</h2>
        <div class="who-sees" role="radiogroup" aria-label="Who sees the picture">
          <label><input type="radio" name="sees" checked={shown()} onChange={() => setShown(true)} /><span><strong>Public</strong><small>Anyone can see the picture.</small></span></label>
          <label><input type="radio" name="sees" checked={!shown()} onChange={() => setShown(false)} /><span><strong>Keep the picture private</strong><small>Only the holder can open it.</small></span></label></div>
        </div>
        <Show when={directoryWrite(p.chain, "studio")} fallback={<p class="fine" role="status">You can draw here. Minting and transfers require a Studio proof on this network.</p>}>
          <Show when={!busy()} fallback={<ol class="progress" role="status"><li data-is={made() ? "done" : "now"}>{made() ? `Proved on this device in ${took(made()!.ms)}` : `Proving on this device, ${count(seconds())} s`}</li><li data-is={made() ? "now" : "later"}>Waiting for the network to take it into a batch</li></ol>}>
            <button type="button" class="primary big" disabled={!p.ready() || !drawn() || drawn()!.of !== draft() || full()} onClick={() => void mint.start()}>{session.me() ? "Mint it" : "Open wallet and mint"}</button></Show>
        </Show>
        <Outcome of={mint} />
        <div class="studio-seed">
          <Show when={directoryWrite(p.chain, "studio")}><small>Minting is free. <Show when={p.room()}>{n => <>{full() ? "The collection is full." : `${count(n() - p.all().length)} of ${count(n())} places left.`}</>}</Show></small></Show>
          <button type="button" class="text" aria-expanded={open()} onClick={() => setOpen(!open())}>{open() ? "Hide the seed" : "Show the seed"}</button>
        </div>
        <Show when={open()}><Field name="Secret seed" value={draft()?.seed ?? ""} set={seed => change({ seed })} area help={short() ? "Use a longer secret. The public digest lets people check their guesses." : "Enter text or 64 lowercase hexadecimal digits. The seed stays in this browser."} /></Show>
      </fieldset>}>{x => <div class="minted"><h2>{titleOf(x())} is yours</h2>
        <p>{shown() ? "Everybody can see it now." : "Only you can see it."} The network was sent the picture{shown() ? "" : ", encrypted,"} and a proof of {size(made()!.ok.proofBytes)}, made here in {took(made()!.ms)}{made()!.gpu ? ` with your GPU (${made()!.gpu})` : ""}. It was not sent the seed.</p>
        <div class="actions"><a class="button primary" href={pieceHref(x().number)}>See its page</a><Share chain={p.chain} of={x()} /><button type="button" onClick={() => void next()}>Make another</button></div>
        <p class="fine">To draw it again without this wallet you need its seed and settings. <CopyButton text={JSON.stringify(draft())} name="Copy them" /></p></div>}</Show>
    </div></div></>;
}

/** Send a piece's page to somebody: by what the phone has for that, or as a link to paste. */
function Share(p: { chain: Chain; of: Held }) {
  const link = () => linkOf(p.chain, p.of.number), sheet = typeof navigator.share === "function" && matchMedia("(pointer: coarse)").matches;
  return <Show when={sheet} fallback={<CopyButton text={link()} name="Copy the link" />}><button type="button" onClick={() => void navigator.share({ title: titleOf(p.of), url: link() }).catch(() => undefined)}>Share</button></Show>;
}
function keep(b: Uint8Array | string | Blob, name: string) {
  const a = document.createElement("a"), url = URL.createObjectURL(b instanceof Blob ? b : new Blob([b as BlobPart]));
  a.href = url; a.download = name; a.click();
  setTimeout(() => URL.revokeObjectURL(url), 10_000);
}
/** The picture as a file, eight times as large, with its pixels sharp. */
async function save(x: Held): Promise<void> {
  const small = new OffscreenCanvas(SIDE, SIDE), large = new OffscreenCanvas(8 * SIDE, 8 * SIDE), c = large.getContext("2d")!;
  small.getContext("2d")!.putImageData(new ImageData(new Uint8ClampedArray(await studio.picture(x)), SIDE, SIDE), 0, 0);
  c.imageSmoothingEnabled = false; c.drawImage(small, 0, 0, 8 * SIDE, 8 * SIDE);
  keep(await large.convertToBlob({ type: "image/png" }), `${titleOf(x).replace(" ", "-").toLowerCase()}.png`);
}

// --- The programs ---

const DOES = ["Draws an Agate", "Draws a Bloom", "Draws a Weave", "Shows that a trait is within bounds"];
function Programs() {
  const [all] = createResource(() => studio.programs());
  return <details class="programs"><summary>Drawing programs and mint proofs</summary>
    <p class="note">Your browser proves the pinned word circuit for a drawing program on a seed and settings it keeps private. Anyone can check the mint proof on the piece’s page, and on proof-settled networks L1 checks that pinned word circuit through the Studio transition proof. A handover proves that the new envelope encrypts the committed key and traits for the chosen recipient. Both rely on the published circuit key and assumptions about the verifier. <a href="#/docs/private-programs/an-example-that-uses-it">How the studio works</a></p>
    <Show when={!all.error && all()} fallback={<p class="empty">{all.error ? said(all.error) : "Loading them…"}</p>}>{l => <ul class="rows"><For each={l()}>{(x, i) => <li><strong>{x.name}</strong><div><span>{DOES[i()]}</span><small>{count(x.instructions)} instructions in a run. SHA-256 of the program <Copy text={x.elfSha256} what="the program's SHA-256" />, digest of its circuit <Copy text={x.key} what="the circuit's digest" /></small></div>
      <button type="button" onClick={() => void studio.elf(i()).then(b => keep(b, x.name + ".elf"))}>Download, {size(x.elfBytes)}</button></li>}</For></ul>}</Show></details>;
}

// --- The pieces ---

export function Studio(p: { chain: Chain; session: Session; at: string }) {
  return <Show when={p.chain.runs().studio} fallback={<><h1>Studio</h1><p class="empty">Studio is unavailable on this network.</p></>}>
    <Collection {...p} />
  </Show>;
}

function Collection(p: { chain: Chain; session: Session; at: string }) {
  const { chain, session } = p, [which, setWhich] = createSignal<"all" | "shown" | "mine">("all");
  const [room, setRoom] = createSignal<number>();
  const [query, setQuery] = createSignal(""), [limit, setLimit] = createSignal(12);
  const objects = directory(chain);
  const account = () => objects.all().find(t => t.kind === "directory" && t.studio);
  const [all, { refetch }] = createResource(() => chain.state() && !session.opening() ? { batches: chain.state()!.batches, me: session.me()?.address } : undefined, async (_, { value }: { value: Held[] | undefined }) => {
    // A batch that leaves a piece as it was leaves it as it is on the page, with what the user is typing beside it.
    const now = await session.pieces(studio);
    const previous = new Map<number, Held>();
    for (const piece of value ?? []) previous.set(piece.number, piece);
    setRoom(studio.room);
    return now.map(x => {
      const old = previous.get(x.number);
      return old && old.moves === x.moves && Boolean(old.mine) === Boolean(x.mine) &&
        old.process === x.process && old.art === x.art && old.shown === x.shown ? old : x;
    });
  });
  const every = () => all.error ? [] : all.latest ?? [];
  const writable = () => directoryWrite(chain, "studio") && !all.error && !!all.latest && chain.link().is === "up" && !chain.status()?.vault?.frozen && !session.elsewhere();
  const canGive = () => directoryWrite(chain, "studioMove") && !all.error && !!all.latest && chain.link().is === "up" && !chain.status()?.vault?.frozen && !session.elsewhere();
  const list = createMemo(() => {
    const q = query().trim().toLowerCase();
    return every().filter(x => (which() === "all" || (which() === "shown" ? x.shown : x.mine)) &&
      (!q || titleOf(x).toLowerCase().includes(q) || x.process.startsWith(q) || x.shown && x.art.startsWith(q))).reverse();
  });
  /** Which piece the address names: by its number, or by how the digest of its seed and settings begins, or of its picture where that is shown. A beginning that two pieces share names neither. */
  const head = () => p.at.split("/")[0] ?? "", number = () => /^\d{1,7}$/.test(head()) ? head() : undefined, digest = () => number() === undefined && /^[0-9a-f]{16,100}$/.test(head()) ? head() : undefined;
  const one = createMemo(() => {
    const n = number(), d = digest();
    if (n !== undefined) return every().find(x => x.number === Number(n));
    const named = d === undefined ? [] : every().filter(x => x.process.startsWith(d) || (x.shown && x.art.startsWith(d)));
    return named.length === 1 ? named[0] : undefined;
  });
  let editor!: HTMLElement;
  const retry = () => <p class="banner" role="alert">Could not read the collection. {all.error && said(all.error)} <button type="button" onClick={() => void refetch()}>Retry</button></p>;
  return <Switch>
    <Match when={head()}><p class="crumbs"><a href="#/apps">Apps</a> / <a href={collection}>Studio</a></p>
      <Show when={one()} fallback={<><h1>{number() === undefined ? "A piece by its digest" : `Piece ${number()}`}</h1><Show when={!all.error} fallback={retry()}><p class="empty" role="status">{all.loading || !all.latest ? "Looking up the piece…" : number() === undefined ? "This digest does not identify a unique piece." : "No piece with this number on this network."}</p></Show></>} keyed>{x => <One chain={chain} session={session} of={x} writable={canGive} last={every().length - 1} changed={() => void refetch()} />}</Show></Match>
    <Match when={true}>
      <p class="crumbs"><a href="#/apps">Apps</a></p>
      <div class="section-head">
        <h1>Studio</h1>
        <button class="primary" type="button" onClick={() => { editor.focus(); editor.scrollIntoView({ block: "start" }); }}>Draw a piece</button>
      </div>
      <p class="lead">Browse minted pieces and check their proofs, including pieces whose picture is private.</p>
      <section aria-label="Gallery">
        <div class="search">
          <Field name="Find a piece" placeholder="Pattern, number or digest" value={query()} set={q => { setQuery(q); setLimit(12); }} />
          <Tabs<"all" | "shown" | "mine"> name="Which pieces" of={[["all", "All"], ["shown", "Public"], ["mine", "Yours"]]}
            value={which()} set={filter => { setWhich(filter); setLimit(12); }} />
        </div>
        <Show when={!all.error} fallback={retry()}>
          <Show when={list().length} fallback={<p class="empty" role="status">{!all.latest ? "Checking the collection against the ledger…" : which() === "mine" && !session.me()
            ? <a href="#/you">Open your wallet to see your pieces</a> : query().trim()
            ? <>No matching pieces. <button type="button" class="text" onClick={() => setQuery("")}>Clear search</button></>
            : which() === "mine" ? "You have no pieces yet." : which() === "shown" ? "No public pieces yet." : "No pieces minted yet."}</p>}>
            <ul class="wall"><For each={list().slice(0, limit())}>{x =>
              <li><a href={pieceHref(x.number)}>
                <Of piece={x} />
                <span><strong>{titleOf(x)}</strong><Show when={x.mine}> <small>Yours</small></Show></span>
                <small class="mono" title={x.process}>{short(x.process, 8, 6)}</small>
              </a></li>
            }</For></ul>
            <Show when={list().length > limit()}><p class="actions">
              <button type="button" onClick={() => setLimit(n => n + 12)}>Show more</button>
              <small>{count(limit())} of {some(list().length, "piece")}</small>
            </p></Show>
          </Show>
        </Show>
        <Show when={account()}>{a => <p class="fine"><a href={objectHref(a())}>Directory account and history</a></p>}</Show>
      </section>
      <section class="gallery" ref={editor} tabindex="-1" aria-label="Draw a piece">
        <h2>Draw a piece</h2>
        <p class="lead">Draw a picture from a secret seed that stays in this browser.</p>
        <Make chain={chain} session={session} all={every} ready={writable} room={() => all.error ? undefined : room()} minted={() => void refetch()} />
      </section>
      <Programs />
      <details class="settings">
        <summary>Collection API</summary>
        <pre>{"GET /studio\nGET /studio/whole"}</pre>
        <a href="#/docs/http-api">HTTP reference</a>
      </details>
    </Match>
  </Switch>;
}

type At = () => Promise<{ instance: string; level: number }>;

function One(p: { chain: Chain; session: Session; of: Held; writable: () => boolean; last: number; changed: () => void }) {
  const { chain, session, of } = p, at: At = () => studio.at(chain.node(), chain.network()!), sees = of.shown || of.mine !== null, name = KINDS[of.kind]!;
  const [checked, setChecked] = createSignal<{ proofBytes: number; ms: number }>();
  const check = doing(async () => { setChecked(await studio.provenance(of, chain.node(), await at())); });
  const download = doing(() => save(of));
  const objects = directory(chain);
  const account = () => objects.all().find(t => t.kind === "directory" && t.studio);
  return <div class="piece"><div class="piece-picture"><Of piece={of} />
      <div class="actions"><Share chain={chain} of={of} /><Show when={sees}><Go of={download} name="Save PNG" busy="Saving…" quiet /></Show>
        <span class="turns"><Show when={of.number > 0}><a href={pieceHref(of.number - 1)} aria-label="The piece before">‹ {of.number - 1}</a></Show><Show when={of.number < p.last}><a href={pieceHref(of.number + 1)} aria-label="The piece after">{of.number + 1} ›</a></Show></span></div></div>
    <div class="piece-side"><h1>{titleOf(of)}</h1>
      <p class="lead">{of.mine ? "Yours. " : ""}{of.shown ? "Public picture. The seed stays private." : of.mine ? "Only you see the picture." : "Private picture. You can still check its mint proof."}</p>
      <Facts of={[
        ["Picture digest", <Copy text={of.art} what="the picture digest" />],
        ["Process digest", <Copy text={of.process} what="the process digest" />],
        ["Transfers", count(of.moves)],
      ]} />
      <Show when={of.mine}>{m => <p class="traits"><For each={traitWords(traitsOf(m().traitWord))}>{t => <span>{t}</span>}</For></p>}</Show>
      <section class="proof" data-is={checked() ? "done" : undefined}>
        <Show when={checked()} fallback={<><Go of={check} name="Check the proof" busy="Checking it in this browser…" /><p class="fine">Your browser fetches the proof, about half a megabyte, and checks it itself.</p></>}>{c => <>
          <h2>The proof holds</h2><p>Your browser checked {size(c().proofBytes)} in {took(c().ms)}.</p></>}</Show>
        <details class="settings"><summary>What the proof covers</summary>
        <p>The pinned word circuit for {name} produced {of.shown ? "this picture" : "the holder’s picture"} from a private seed and settings. The proof reveals neither the artist nor the holder.</p>
        <p class="fine">The artist chooses the seed. The network checks that the same seed and settings have not already been minted with this program. <a href="#/docs/private-programs/an-example-that-uses-it">How minting works</a></p></details></section>
      <Show when={of.mine} fallback={<Show when={!of.shown}><Told of={of} at={at} /></Show>}><Tell of={of} at={at} /><Show when={p.writable()}><Give session={session} of={of} changed={p.changed} /></Show></Show>
      <Show when={of.mine && of.shown}><details class="settings"><summary>Check a trait file</summary><Told of={of} at={at} /></details></Show>
      <Show when={account()}>{a => <p class="fine"><a href={objectHref(a())}>Directory account and history</a></p>}</Show>
      <details class="settings">
        <summary>Mint proof API</summary>
        <p class="note">A node can return the proof if it handled this mint.</p>
        <pre>{`GET /studio/proof/${of.process}`}</pre>
        <a href="#/docs/http-api">HTTP reference</a>
      </details>
    </div></div>;
}

/** What a holder can say of a piece, and the bounds that say it. */
const says = (which: number, least: number, most: number): string => which === 3 ? `its palette is ${paletteName(least)}` : which === 2 ? `its detail is ${least === most ? least : `at least ${least}`} of 15` : which === 1 ? `at least ${percent(least)} of it is light` : `its rarity is at least ${least}`;

/** Prove one trait, and say nothing else. */
function Tell(p: { of: Held; at: At }) {
  const t = traitsOf(p.of.mine!.traitWord), bounds = (k: number): [number, number] => k > 1 ? [t[k]!, t[k]!] : [t[k]!, 255];
  const [which, setWhich] = createSignal(3), [asked, setAsked] = createSignal("");
  const go = doing(async () => {
    const whom = asked().trim(), k = which(), [least, most] = bounds(k);
    if (!whom) throw new Error("Say whom it is for. The proof names them, so nobody can pass it off as an answer to somebody else.");
    const { level, instance } = await p.at(), made = await studio.trait(p.of, k, [least, most], whom, level);
    const claim: Claim = { studio: instance, piece: p.of.number, trait: k, least, most, for: whom, level, proof: hex(made.blob) };
    keep(JSON.stringify(claim), `piece-${p.of.number}-${["rarity", "light", "detail", "palette"][k]}.json`);
    return `Proved in ${took(made.ms)}. Send the file from your downloads to ${whom}, who opens it on this piece's page.`;
  });
  return <Panel title="Prove one thing about it" note="Whoever you send it to learns this one thing, and neither the picture nor the rest.">
    <div class="form"><div class="things" role="radiogroup" aria-label="What to prove"><For each={[3, ...(t[0] ? [0] : []), 1, 2]}>{k => <label><input type="radio" name="thing" checked={which() === k} onChange={() => setWhich(k)} /><span>{says(k, ...bounds(k)).replace(/^./, c => c.toUpperCase())}</span></label>}</For></div>
      <Field name="For whom" value={asked()} set={setAsked} placeholder="A name, or their question" />
      <Go of={go} name="Prove it" busy="Proving on this device…" quiet /></div></Panel>;
}

/** Check what the holder of a piece proved. */
function Told(p: { of: Held; at: At }) {
  const [claim, setClaim] = createSignal<Claim>();
  let file: File | undefined;
  const go = doing(async () => {
    setClaim(undefined);
    if (!file) return;
    let c: Claim;
    try { c = JSON.parse(await file.text()) as Claim; unhex(c.proof); } catch { throw new Error("That is no file from the holder of a piece."); }
    const at = await p.at();
    if (c.piece !== p.of.number || c.studio !== at.instance) throw new Error("That file is about another piece.");
    await studio.checkTrait(c.piece, c.trait, [c.least, c.most], c.for, at.level, unhex(c.proof));
    setClaim(c);
  });
  return <Panel title="Did its holder send you a file?" note="It proves one thing about the piece. Open it here and your browser checks it.">
    <div class="form"><label class="button file">Open the file<input type="file" accept="application/json,.json" onChange={e => { file = e.currentTarget.files?.[0]; e.currentTarget.value = ""; void go.start(); }} /></label><Outcome of={go} /></div>
    <Show when={claim()}>{c => <p class="outcome" data-is="done" role="status">It is true that {says(c().trait, c().least, c().most)}. This was proved for “{c().for}”. If that is not you or your question, ask for one of your own.</p>}</Show></Panel>;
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
  return <Panel title="Give it to somebody" note="Everybody sees that it changed hands, and not between whom. You will still know its picture.">
    <form class="form" onSubmit={e => { e.preventDefault(); void go.start(); }}><To session={p.session} of={to} name="To" placeholder="@name, or a payment address" />
      <Show when={!to.named() || to.at()}><Go of={go} name={to.found() ? `Give it to @${to.found()!.name}` : "Give it"} busy="Proving that it is yours, then waiting for a batch…" quiet /></Show></form></Panel>;
}
