// SPDX-License-Identifier: AGPL-3.0-or-later
// One of the wallet's question windows. Its URL has an opaque number; it asks the background, once, what it is about.
import type { Kind } from "./gate.ts";
import { draw, el } from "./ui.ts";
import { CHANNEL, type Reply } from "./wire.ts";

const root = document.querySelector("main")!, request = new URLSearchParams(location.search).get("request");
async function send(m: Record<string, unknown>): Promise<unknown> {
  const reply = await chrome.runtime.sendMessage({ channel: CHANNEL, to: "decisions", request, ...m }) as Reply;
  if ("error" in reply) throw new Error(reply.error);
  return reply.ok;
}
(async () => {
  const { kind, details, token } = await send({ claim: true }) as { kind: Kind; details: unknown; token: string };
  draw(root, kind, details, { attempt: x => send({ token, attempt: x }), decide: async answer => {
    await send({ token, answer });
    // While a proof is made the window stays, and the background closes it.
    if (answer === null || !(details as { proves?: boolean } | null)?.proves) window.close();
  } });
})().catch(e => root.replaceChildren(el("p", "danger", e instanceof Error ? e.message : String(e))));
