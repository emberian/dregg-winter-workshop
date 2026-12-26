// SPDX-License-Identifier: AGPL-3.0-or-later
// The documentation: the files of `docs/guide`, which GitHub shows too. There is no second copy of any of it here, so change it there.
// `#/docs/<page>/<heading>` is a place in it. It needs no node.
import { For, Show, createEffect, createMemo, createSignal, on } from "solid-js";
import { type Block, Markdown, parse, plain } from "../markdown";

const FILES = import.meta.glob<string>("../../../../docs/guide/*.md", { query: "?raw", import: "default", eager: true });
const REPOSITORY = "https://github.com/emberian/dregg-winter-workshop/blob/main/";
/** The pages in the order they are read, under what they are for. A file that is not named here is not shown. */
const PARTS = [
  ["Use it", ["user-manual"]],
  ["Protocol", ["README", "architecture", "privacy"]],
  ["Run a network", ["localnet", "operating", "consensus", "provers", "ledgers", "following", "monitoring"]],
  ["Build", ["solana-programs", "ethereum-orders", "replaceable-verifiers", "private-programs", "credentials", "trading", "markets", "http-api"]],
] as const;

type Page = { name: string; title: string; blocks: Block[] };
const page = (name: string): Page => {
  const blocks = parse(FILES[`../../../../docs/guide/${name}.md`] ?? ""), h = blocks[0];
  return { name, title: name === "README" ? "Overview" : h?.is === "heading" ? plain(h.text) : name, blocks };
};
const PAGES = PARTS.flatMap(([, names]) => names.map(page)), at = (name: string, id = "") => "#/docs" + (name === "README" && !id ? "" : "/" + name) + (id ? "/" + id : "");

/** Where a link of a file goes: to a page here, or to the file in the repository. */
const from = (here: string) => (to: string) => {
  if (/^https?:/.test(to)) return { href: to, out: true };
  const [file = "", id] = to.split("#"), name = file ? file.replace(/\.md$/, "") : here;
  if (PAGES.some(p => p.name === name)) return { href: at(name, id), out: false };
  return { href: REPOSITORY + new URL(file, "http://x/docs/guide/").pathname.slice(1) + (id ? "#" + id : ""), out: true };
};

/** A stretch of a page under one heading, for the search. */
type Part = { page: Page; id: string; title: string; text: string };
const words = (b: Block): string => b.is === "list" ? b.items.map(plain).join(" · ") : b.is === "table" ? [b.head, ...b.rows].map(r => r.map(plain).filter(Boolean).join(" · ")).join(" · ") : b.is === "code" ? b.text : plain(b.text);
const STRETCHES: Part[] = PAGES.flatMap(p => {
  const out: Part[] = [];
  for (const b of p.blocks) if (b.is === "heading") out.push({ page: p, id: b.level === 1 ? "" : b.id, title: plain(b.text), text: "" }); else out[out.length - 1]!.text += " " + words(b);
  return out;
});
function find(asked: string) {
  const all = asked.toLowerCase().split(/\s+/).filter(Boolean);
  if (all.join("").length < 2) return undefined;
  return STRETCHES.flatMap(s => {
    const title = (s.page.title + " " + s.title).toLowerCase(), text = s.text.toLowerCase();
    if (!all.every(w => title.includes(w) || text.includes(w))) return [];
    const i = Math.max(0, text.indexOf(all.find(w => text.includes(w)) ?? "") - 50);
    return [{ ...s, score: all.filter(w => title.includes(w)).length, near: (i ? "…" : "") + s.text.slice(i, i + 160).trim() + "…" }];
  }).sort((a, b) => b.score - a.score).slice(0, 20);
}

export default function Docs(p: { at: string }) {
  const where = createMemo(() => { const [name = "", id = ""] = p.at.split("/"); return { page: PAGES.find(x => x.name === (name || "README")), id }; });
  const [asked, setAsked] = createSignal(""), found = createMemo(() => find(asked()));
  const beside = () => { const i = PAGES.indexOf(where().page!); return { before: PAGES[i - 1], after: PAGES[i + 1] }; };
  // On a phone the list of pages is folded away, and again when one was chosen.
  const wide = matchMedia("(min-width: 761px)"), [open, setOpen] = createSignal(wide.matches);
  const headings = () => where().page!.blocks.filter(b => b.is === "heading" && b.level === 2) as Extract<Block, { is: "heading" }>[];
  createEffect(on(where, w => {
    setAsked(""); setOpen(wide.matches);
    if (w.page) document.title = (w.page.name === "README" ? "Documentation" : w.page.title) + " - Solana²";
    if (w.id) queueMicrotask(() => { const h = document.getElementById(w.id); h?.scrollIntoView(); h?.focus({ preventScroll: true }); });
  }));
  return <div class="docs">
    <aside>
      <label class="field"><span>Search the documentation</span><span class="box"><input type="search" value={asked()} autocomplete="off" spellcheck={false} onInput={e => setAsked(e.currentTarget.value)} /></span></label>
      <details open={open()} onToggle={e => setOpen(e.currentTarget.open)}><summary>All pages</summary><nav aria-label="Documentation"><For each={PARTS}>{([part, names]) => <section><h2>{part}</h2><ul><For each={names}>{name => <li>
        <a href={at(name)} aria-current={where().page?.name === name ? "page" : undefined}>{PAGES.find(x => x.name === name)!.title}</a>
        <Show when={where().page?.name === name && name !== "README"}><ul class="inside"><For each={headings()}>{h => <li><a href={at(name, h.id)}>{plain(h.text)}</a></li>}</For></ul></Show></li>}</For></ul></section>}</For></nav></details>
    </aside>
    <article class="text">
      <Show when={found()} fallback={<Show when={where().page} fallback={<><h1>There is no such page</h1><p><a href="#/docs">All of the documentation</a></p></>}>{x => <>
        <Markdown of={x().blocks} link={from(x().name)} />
        <nav class="beside-pages" aria-label="Next and previous page">
          <Show when={beside().before}>{b => <a href={at(b().name)}><small>Previous</small>{b().title}</a>}</Show>
          <Show when={beside().after}>{a => <a class="after" href={at(a().name)}><small>Next</small>{a().title}</a>}</Show></nav>
        <p class="fine"><a href={REPOSITORY + "docs/guide/" + x().name + ".md"} target="_blank" rel="noopener">This page in the repository</a></p></>}</Show>}>
        {f => <><h1>Results for “{asked().trim()}”</h1>
          <Show when={f().length} fallback={<p>Nothing has all of these words. Try fewer.</p>}>
            <ul class="found"><For each={f()}>{r => <li><a href={at(r.page.name, r.id)} onClick={() => setAsked("")}>{r.page.title}{r.id ? " / " + r.title : ""}</a><p>{r.near}</p></li>}</For></ul></Show></>}</Show>
    </article>
  </div>;
}
