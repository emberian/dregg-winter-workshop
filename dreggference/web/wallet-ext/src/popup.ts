// SPDX-License-Identifier: AGPL-3.0-or-later
// The toolbar popup (account and connected sites) and, with ?id=, one request's approval window.
import type { PublicAccount } from "./signer.ts";
import { CHANNEL, type Pending, type Reply, decode } from "./wire.ts";

async function ask<T>(message: Record<string, unknown>): Promise<T> {
  const reply = await chrome.runtime.sendMessage({ channel: CHANNEL, ...message }) as Reply;
  if ("error" in reply) throw new Error(reply.error);
  return decode(reply.ok) as T;
}
function el(tag: string, text = "", cls = "", ...children: Node[]): HTMLElement {
  const e = document.createElement(tag);
  e.textContent = text;
  if (cls) e.className = cls;
  e.append(...children);
  return e;
}
function button(text: string, cls: string, run: () => void): HTMLElement {
  const b = el("button", text, cls);
  b.addEventListener("click", run);
  return b;
}
const main = document.querySelector("main")!;

async function approval(id: string) {
  const p = (await ask<Pending[]>({ popup: "pending" })).find(p => p.id === id);
  if (!p) { main.replaceChildren(el("p", "This request is no longer waiting.")); return; }
  const settle = (approved: boolean) => ask({ popup: "settle", id, approved }).finally(() => window.close());
  main.replaceChildren(el("h1", p.title), el("p", p.origin, "site"),
    el("div", "", "lines", ...p.lines.map(line => el("p", line))),
    el("div", "", "row", button("Decline", "", () => settle(false)), button("Approve", "primary", () => settle(true))));
}
async function overview() {
  const { account, sites } = await ask<{ account: PublicAccount; sites: string[] }>({ popup: "account" });
  const hex = Array.from(account.pqDevice, x => x.toString(16).padStart(2, "0")).join("");
  main.replaceChildren(el("h1", "Solana² PQ Wallet"), el("p", "Solana Devnet and local networks only"),
    el("p", "Solana address"), el("code", account.address), el("p", "ML-DSA-65 device"), el("code", hex),
    el("p", sites.length ? "Connected sites" : "No connected sites"),
    ...sites.map(site => el("div", "", "row", el("span", site, "site"),
      button("Disconnect", "", () => { void ask({ popup: "forget", site }).then(overview); }))));
}
const id = new URLSearchParams(location.search).get("id");
(id ? approval(id) : overview()).catch(e => main.replaceChildren(el("p", e instanceof Error ? e.message : String(e))));
