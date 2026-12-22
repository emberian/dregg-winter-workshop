// SPDX-License-Identifier: AGPL-3.0-or-later
// Carries messages between the page and the service worker, and decides nothing.
import { CHANNEL } from "./wire.ts";

window.addEventListener("message", async e => {
  if (e.source !== window || e.data?.channel !== CHANNEL || e.data.to !== "wallet" || typeof e.data.id !== "string") return;
  let reply: unknown;
  try { reply = await chrome.runtime.sendMessage({ channel: CHANNEL, request: e.data.request }); }
  catch { reply = { error: "The wallet extension was reloaded. Reload this page." }; }
  window.postMessage({ channel: CHANNEL, to: "page", id: e.data.id, reply: reply ?? { error: "The wallet did not answer." } }, window.location.origin);
});
chrome.runtime.onMessage.addListener(m => {
  if (m?.channel === CHANNEL && m.event === "disconnect" && m.site === window.location.origin) window.postMessage({ channel: CHANNEL, to: "page", event: "disconnect" }, window.location.origin);
});
