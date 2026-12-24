// SPDX-License-Identifier: AGPL-3.0-or-later
// The Markdown of `docs/guide`, as elements. It reads what those files use and no more: headings, paragraphs, lists of one level, tables, fenced code, and
// in a line code, bold, emphasis and links. Nothing in a file becomes HTML.
import { For, type JSX } from "solid-js";
import { CopyButton } from "./ui";

export type Block =
  | { is: "heading"; level: number; text: string; id: string }
  | { is: "text"; text: string }
  | { is: "list"; ordered: boolean; items: string[] }
  | { is: "table"; head: string[]; rows: string[][] }
  | { is: "code"; text: string };

/** The words of a line, without its marks. */
export const plain = (s: string) => s.replace(/\[([^\]]*)\]\([^)]*\)/g, "$1").replace(/[`*]/g, "");
/** The name of a heading, as GitHub makes it. */
export const slug = (s: string) => plain(s).toLowerCase().replace(/[^\p{L}\p{N}\s_-]/gu, "").trim().replace(/\s/g, "-");

const ITEM = /^(?:[-*]|\d+\.) +/, cells = (l: string) => l.trim().replace(/^\||\|$/g, "").split(/(?<!\\)\|/).map(c => c.trim().replace(/\\\|/g, "|"));

export function parse(md: string): Block[] {
  const lines = md.split("\n"), out: Block[] = [];
  for (let i = 0; i < lines.length;) {
    const l = lines[i]!, h = /^(#{1,4}) (.+)$/.exec(l);
    if (!l.trim()) i++;
    else if (h) { out.push({ is: "heading", level: h[1]!.length, text: h[2]!, id: slug(h[2]!) }); i++; }
    else if (l.startsWith("```")) {
      const from = ++i;
      while (i < lines.length && !lines[i]!.startsWith("```")) i++;
      out.push({ is: "code", text: lines.slice(from, i++).join("\n") });
    } else if (l.startsWith("|")) {
      const from = i;
      while (lines[i]?.startsWith("|")) i++;
      const [head = [], , ...rows] = lines.slice(from, i).map(cells);
      out.push({ is: "table", head, rows });
    } else if (ITEM.test(l)) {
      const items: string[] = [], ordered = /^\d/.test(l);
      for (; i < lines.length && (ITEM.test(lines[i]!) || /^ +\S/.test(lines[i]!)); i++)
        if (ITEM.test(lines[i]!)) items.push(lines[i]!.replace(ITEM, "")); else items[items.length - 1] += " " + lines[i]!.trim();
      out.push({ is: "list", ordered, items });
    } else {
      const from = i;
      while (i < lines.length && lines[i]!.trim() && !/^(#{1,4} |```|\|)/.test(lines[i]!) && (i === from || !ITEM.test(lines[i]!))) i++;
      out.push({ is: "text", text: lines.slice(from, i).join(" ") });
    }
  }
  return out;
}

const SPAN = /`([^`]+)`|\*\*(.+?)\*\*|\*([^*\s][^*]*)\*|\[((?:`[^`]*`|[^\]])*)\]\(([^)]+)\)/g;
/** A line, with `link` saying where a link of the files goes here. */
export function inline(s: string, link: (to: string) => { href: string; out: boolean }): JSX.Element {
  const out: JSX.Element[] = [];
  let at = 0;
  for (const m of s.matchAll(SPAN)) {
    if (m.index > at) out.push(s.slice(at, m.index));
    at = m.index + m[0].length;
    if (m[1] !== undefined) out.push(<code>{m[1]}</code>);
    else if (m[2] !== undefined) out.push(<strong>{inline(m[2], link)}</strong>);
    else if (m[3] !== undefined) out.push(<em>{inline(m[3], link)}</em>);
    else {
      const to = link(m[5]!);
      out.push(to.out ? <a href={to.href} target="_blank" rel="noopener">{inline(m[4]!, link)}</a> : <a href={to.href}>{inline(m[4]!, link)}</a>);
    }
  }
  if (at < s.length) out.push(s.slice(at));
  return out;
}

export function Markdown(p: { of: readonly Block[]; link: (to: string) => { href: string; out: boolean } }) {
  const line = (s: string) => inline(s, p.link);
  return <For each={p.of}>{b => {
    switch (b.is) {
      case "heading": return b.level === 1 ? <h1 id={b.id}>{line(b.text)}</h1> : b.level === 2 ? <h2 id={b.id} tabindex="-1">{line(b.text)}</h2> : <h3 id={b.id} tabindex="-1">{line(b.text)}</h3>;
      case "text": return <p>{line(b.text)}</p>;
      case "list": { const items = <For each={b.items}>{i => <li>{line(i)}</li>}</For>; return b.ordered ? <ol>{items}</ol> : <ul>{items}</ul>; }
      case "table": return <div class="scroll"><table><thead><tr><For each={b.head}>{c => <th scope="col">{line(c)}</th>}</For></tr></thead><tbody><For each={b.rows}>{r => <tr><For each={r}>{c => <td>{line(c)}</td>}</For></tr>}</For></tbody></table></div>;
      case "code": return <div class="snippet"><pre tabindex="0">{b.text}</pre><CopyButton text={b.text} name="Copy" /></div>;
    }
  }}</For>;
}
