// SPDX-License-Identifier: AGPL-3.0-or-later
// The service worker: the seed, the sites the user connected, and one approval window per request.
// The seed is a test-network key kept in extension storage, unencrypted, out of content scripts' reach.
import { type Request, Signer, review } from "./signer.ts";
import { CHANNEL, type Pending, type Reply, decode, encode } from "./wire.ts";

const guarded = chrome.storage.local.setAccessLevel({ accessLevel: "TRUSTED_CONTEXTS" });
let opened: Promise<Signer> | undefined;
const signer = () => opened ??= (async () => {
  await guarded;
  let { seed } = await chrome.storage.local.get("seed") as { seed?: number[] };
  if (!seed) await chrome.storage.local.set({ seed: seed = [...crypto.getRandomValues(new Uint8Array(32))] });
  return new Signer(Uint8Array.from(seed));
})();
async function sites(): Promise<string[]> {
  return ((await chrome.storage.local.get("sites")) as { sites?: string[] }).sites ?? [];
}

const pending = new Map<string, Pending & { settle(approved: boolean): void; window?: number }>();
async function approved(origin: string, r: Request): Promise<boolean> {
  const id = crypto.randomUUID(), { title, lines } = review(r);
  const answer = new Promise<boolean>(settle => pending.set(id, { id, origin, title, lines, settle }));
  try {
    const window = await chrome.windows.create({ url: chrome.runtime.getURL("popup.html?id=" + id), type: "popup", width: 400, height: 560 });
    const entry = pending.get(id);
    if (entry && window?.id !== undefined) entry.window = window.id;
    return await answer;
  } finally { pending.delete(id); }
}
chrome.windows.onRemoved.addListener(id => { for (const p of pending.values()) if (p.window === id) p.settle(false); });

async function serve(origin: string, r: Request): Promise<unknown> {
  const connected = (await sites()).includes(origin);
  switch (r.method) {
    case "connect":
      if (!connected) {
        if (r.silent) return [];
        if (!await approved(origin, r)) throw new Error("The request was declined.");
        await chrome.storage.local.set({ sites: [...new Set([...await sites(), origin])] });
      }
      return (await signer()).run(r);
    case "disconnect":
      await chrome.storage.local.set({ sites: (await sites()).filter(s => s !== origin) });
      return undefined;
    default:
      if (!connected) throw new Error("Connect this site first.");
      if (!await approved(origin, r)) throw new Error("The request was declined.");
      return (await signer()).run(r);
  }
}

chrome.runtime.onMessage.addListener((m, sender, send: (r: unknown) => void) => {
  if (m?.channel !== CHANNEL || sender.id !== chrome.runtime.id) return;
  const answer = (work: Promise<unknown>) => {
    work.then<Reply, Reply>(ok => ({ ok: encode(ok) }), e => ({ error: e instanceof Error ? e.message : String(e) })).then(send);
    return true;
  };
  // Our own popup page; a content script's sender URL is its web page's.
  if (sender.url?.startsWith(chrome.runtime.getURL("popup.html"))) {
    if (m.popup === "pending") return answer(Promise.resolve([...pending.values()].map(({ id, origin, title, lines }) => ({ id, origin, title, lines }))));
    if (m.popup === "settle") { pending.get(m.id)?.settle(m.approved === true); return answer(Promise.resolve()); }
    if (m.popup === "account") return answer(signer().then(async s => ({ account: s.account, sites: await sites() })));
    if (m.popup === "forget") return answer((async () => {
      await chrome.storage.local.set({ sites: (await sites()).filter(s => s !== m.site) });
      for (const tab of await chrome.tabs.query({})) {
        if (tab.id !== undefined) chrome.tabs.sendMessage(tab.id, { channel: CHANNEL, event: "disconnect", site: m.site }).catch(() => {});
      }
    })());
    return;
  }
  const origin = sender.origin;
  if (!sender.tab || !origin || origin === "null") return answer(Promise.reject(new Error("This page has no origin to connect.")));
  return answer((async () => serve(origin, decode(m.request) as Request))());
});
