// SPDX-License-Identifier: AGPL-3.0-or-later
// The documentation: the files of `docs/guide`, which GitHub shows too. There is no second copy of any of it here, so change it there.
// `#/docs/<page>/<heading>` is a place in it. It needs no node.
import { For, Match, Show, Switch, createEffect, createMemo, createSignal, on, onCleanup } from "solid-js";
import type { Chain } from "../chain";
import { type Block, Markdown, parse, plain } from "../markdown";
import type { Session } from "../session";
import { About } from "./about";
import { Build } from "./build";

// Include the two interactive pages in the same search as the written guide.
const TOOLS = [
  { name: "about", title: "How it works", text: "See how this network settles payments, how recursive proofs work and what you still trust." },
  { name: "build", title: "Build", text: "Simulate a balance read, copy a Rust call to the vault, inspect HTTP responses or start a local network." },
] as const;

export function DocsHome(p: { chain: Chain; session: Session; at: string }) {
  const section = () => TOOLS.find(t => t.name === p.at);
  createEffect(() => {
    const active = section();
    if (active) document.title = active.title + " - Solana²";
  });
  return <>
    <nav class="tabs" aria-label="Documentation sections">
      <a href="#/docs" aria-current={!section() ? (p.at ? "location" : "page") : undefined}>Guide</a>
      <For each={TOOLS}>{t => <a href={at(t.name)} aria-current={section() === t ? "page" : undefined}>{t.title}</a>}</For>
    </nav>
    <Switch fallback={<Guide at={p.at} />}>
      <Match when={p.at === "about"}><About chain={p.chain} /></Match>
      <Match when={p.at === "build"}><Build chain={p.chain} session={p.session} /></Match>
    </Switch>
  </>;
}

const FILES = import.meta.glob<string>("../../../../docs/guide/*.md", { query: "?raw", import: "default", eager: true });
const REPOSITORY = "https://github.com/emberian/dregg-winter-workshop/blob/main/";
/** The pages in the order they are read, under what they are for. A file that is not named here is not shown. */
const PARTS = [
  ["Get started", ["README", "user-manual", "relay-split"]],
  ["Protocol", ["architecture", "privacy", "private-note-sync"]],
  ["Run a network", ["localnet", "operating", "consensus", "provers", "ledgers", "following", "monitoring", "runbook", "key-handling", "upgrades", "mainnet-evaluation"]],
  ["Developer reference", ["solana-programs", "ethereum-orders", "replaceable-verifiers", "private-programs", "credentials", "trading", "markets", "http-api"]],
] as const;

type Page = { name: string; title: string; blocks: Block[] };
const page = (name: string): Page => {
  const blocks = parse(FILES[`../../../../docs/guide/${name}.md`] ?? ""), h = blocks[0];
  return { name, title: name === "README" ? "Guide index" : h?.is === "heading" ? plain(h.text) : name, blocks };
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
type Part = { page: Pick<Page, "name" | "title">; id: string; title: string; text: string };
const words = (b: Block): string => b.is === "list" ? b.items.map(plain).join("  ") : b.is === "table" ? [b.head, ...b.rows].map(r => r.map(plain).filter(Boolean).join("  ")).join("  ") : b.is === "code" ? b.text : plain(b.text);
const STRETCHES: Part[] = [...TOOLS.map(t => ({ page: t, id: "", title: t.title, text: t.text })), ...PAGES.flatMap(p => {
  const out: Part[] = [];
  for (const b of p.blocks) if (b.is === "heading") out.push({ page: p, id: b.level === 1 ? "" : b.id, title: plain(b.text), text: "" }); else if (out.length) out[out.length - 1]!.text += " " + words(b);
  return out;
})];
function find(asked: string) {
  const all = asked.toLowerCase().split(/\s+/).filter(Boolean);
  if (all.join("").length < 2) return undefined;
  return STRETCHES.flatMap(s => {
    const title = (s.page.title + " " + s.title).toLowerCase(), text = s.text.toLowerCase();
    if (!all.every(w => title.includes(w) || text.includes(w))) return [];
    const i = Math.max(0, text.indexOf(all.find(w => text.includes(w)) ?? "") - 50);
    const score = all.filter(w => title.includes(w)).length + (s.title.toLowerCase().includes(all.join(" ")) ? 2 : 0);
    return [{ ...s, score, near: (i ? "…" : "") + s.text.slice(i, i + 160).trim() + (s.text.length > i + 160 ? "…" : "") }];
  }).sort((a, b) => b.score - a.score);
}

function Guide(p: { at: string }) {
  const where = createMemo(() => { const [name = "", id = ""] = p.at.split("/"); return { page: PAGES.find(x => x.name === (name || "README")), id }; });
  const [asked, setAsked] = createSignal(""), found = createMemo(() => find(asked()));
  const beside = () => { const i = PAGES.indexOf(where().page!); return { before: PAGES[i - 1], after: PAGES[i + 1] }; };
  const headings = () => (where().page?.blocks ?? []).filter((b): b is Extract<Block, { is: "heading" }> => b.is === "heading" && b.level === 2);
  // Keep the menu accessible when resizing from phone to desktop or back.
  const wide = matchMedia("(min-width: 761px)"), [desktop, setDesktop] = createSignal(wide.matches);
  const resetMenu = () => setDesktop(wide.matches);
  wide.addEventListener("change", resetMenu);
  onCleanup(() => wide.removeEventListener("change", resetMenu));

  let article!: HTMLElement;
  function reveal(id: string) {
    setAsked("");
    resetMenu();
    queueMicrotask(() => {
      if (!article.isConnected) return;
      article.querySelector<HTMLDetailsElement>(".doc-sections")?.removeAttribute("open");
      const h = document.getElementById(id);
      if (h && article.contains(h)) {
        h.scrollIntoView();
        h.focus({ preventScroll: true });
      } else scrollTo(0, 0);
    });
  }
  createEffect(on(where, w => {
    document.title = (!w.page ? "Page not found" : w.page.name === "README" ? "Documentation" : w.page.title) + " - Solana²";
    reveal(w.id);
  }));
  // A result for the section already in the address bar won't fire hashchange.
  function sameSection(e: MouseEvent) {
    if (e.ctrlKey || e.metaKey || e.shiftKey || e.altKey || e.button !== 0) return;
    const a = (e.target as Element).closest("a");
    if (a?.href === location.href) { e.preventDefault(); reveal(where().id); }
  }
  return <div class="docs" onClick={sameSection}>
    <aside>
      <label class="field"><span>Search documentation</span><span class="box">
        <input type="search" value={asked()} autocomplete="off" spellcheck={false} placeholder="Topic or API path"
          onInput={e => {
            setAsked(e.currentTarget.value);
            resetMenu();
            if (article.getBoundingClientRect().top < 0) scrollTo(0, 0);
          }} />
      </span></label>
      <Show when={desktop()} fallback={
        <label class="field">Guide
          <select value={where().page?.name ?? ""} onChange={e => {
            const name = e.currentTarget.value;
            if (name === where().page?.name) reveal("");
            else location.hash = at(name);
          }}>
            <For each={PARTS}>{([part, names]) => <optgroup label={part}>
              <For each={names}>{name => <option value={name} selected={where().page?.name === name}>{PAGES.find(x => x.name === name)!.title}</option>}</For>
            </optgroup>}</For>
          </select>
        </label>
      }>
        <nav aria-label="Documentation">
          <For each={PARTS}>{([part, names]) => <section><strong class="guide-group">{part}</strong>
            <ul><For each={names}>{name => <li>
              <a href={at(name)} aria-current={where().page?.name === name ? "page" : undefined}>{PAGES.find(x => x.name === name)!.title}</a>
              <Show when={where().page?.name === name && name !== "README"}>
                <ul class="inside"><For each={headings()}>{h => <li>
                  <a href={at(name, h.id)} aria-current={where().id === h.id ? "location" : undefined}>{plain(h.text)}</a>
                </li>}</For></ul>
              </Show>
            </li>}</For></ul>
          </section>}</For>
        </nav>
      </Show>
    </aside>
    <article class="text" ref={article}>
      <Show when={found()} fallback={<Show when={where().page} fallback={<><h1>Guide not found</h1><p><a href="#/docs">Browse all guides</a></p></>}>{x => <>
        <Markdown of={x().blocks.slice(0, 1)} link={from(x().name)} />
        <Show when={x().name === "README" && x().blocks[1]?.is === "text" && x().blocks[2]?.is === "text"}
          fallback={<>
            <Show when={headings().length > 1}>
              <details class="doc-sections">
                <summary>On this page</summary>
                <nav class="guide-links" aria-label="On this page">
                  <For each={headings()}>{h => <a href={at(x().name, h.id)}>{plain(h.text)}</a>}</For>
                </nav>
              </details>
            </Show>
            <Markdown of={x().blocks.slice(1)} link={from(x().name)} />
          </>}>
          <details class="guide-intro"><summary>About Solana² and this guide</summary>
            <Markdown of={x().blocks.slice(1, 3)} link={from(x().name)} />
          </details>
          <Markdown of={x().blocks.slice(3)} link={from(x().name)} />
        </Show>
        <nav class="beside-pages" aria-label="Next and previous page">
          <Show when={beside().before}>{b => <a href={at(b().name)}><small>Previous</small>{b().title}</a>}</Show>
          <Show when={beside().after}>{a => <a class="after" href={at(a().name)}><small>Next</small>{a().title}</a>}</Show>
        </nav>
        <p class="fine"><a href={REPOSITORY + "docs/guide/" + x().name + ".md"} target="_blank" rel="noopener">View source on GitHub</a></p>
      </>}</Show>}>
        {f => <>
          <h1>Search results</h1>
          <div class="actions">
            <p role="status">{f().length ? `${f().length > 20 ? "First 20 of " : ""}${f().length} matching section${f().length === 1 ? "" : "s"}` : "No section contains all those words. Try a shorter query."}</p>
            <button type="button" class="text" onClick={() => reveal(where().id)}>Clear search</button>
          </div>
          <Show when={f().length}>
            <ul class="found"><For each={f().slice(0, 20)}>{r => <li>
              <a href={at(r.page.name, r.id)}>{r.page.title}{r.id ? " / " + r.title : ""}</a>
              <p>{r.near}</p>
            </li>}</For></ul>
          </Show>
        </>}
      </Show>
    </article>
  </div>;
}
