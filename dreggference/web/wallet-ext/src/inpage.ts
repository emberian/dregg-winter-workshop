// SPDX-License-Identifier: AGPL-3.0-or-later
// Runs in the page's own world. It holds no key: every request goes to the service worker, which
// takes the site's origin from the browser and asks the user.
import { createWallet, register } from "./provider.ts";
import { CHANNEL, type Reply, decode, encode } from "./wire.ts";

const waiting = new Map<string, { resolve(v: unknown): void; reject(e: Error): void }>();
let disconnected = () => {};
window.addEventListener("message", e => {
  if (e.source !== window || e.data?.channel !== CHANNEL || e.data.to !== "page") return;
  if (e.data.event === "disconnect") return disconnected();
  const call = waiting.get(e.data.id), reply = e.data.reply as Reply;
  if (!call) return;
  waiting.delete(e.data.id);
  if ("error" in reply) call.reject(new Error(reply.error)); else call.resolve(decode(reply.ok));
});
register(createWallet({
  request: r => new Promise((resolve, reject) => {
    const id = crypto.randomUUID();
    waiting.set(id, { resolve, reject });
    window.postMessage({ channel: CHANNEL, to: "wallet", id, request: encode(r) }, window.location.origin);
  }),
  onDisconnect: listener => { disconnected = listener; },
}));
