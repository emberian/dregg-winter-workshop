// SPDX-License-Identifier: AGPL-3.0-or-later
// The toolbar's page: set up, unlock, accounts, sites, the pinned network and guardian recovery.
import type { Account } from "./core.ts";
import type { Permissions } from "./gate.ts";
import { button, draw, el, setup } from "./ui.ts";
import type { Sealed } from "./vault.ts";
import type { Network, Recovered } from "./wallet.ts";
import { CHANNEL, type Reply } from "./wire.ts";

type State = { exists: boolean; account: Account | null; permissions: Permissions; network: Network | null; passkey: Sealed["passkey"] | null };
const root = document.querySelector("main")!;
async function send(m: Record<string, unknown>): Promise<unknown> {
  const reply = await chrome.runtime.sendMessage({ channel: CHANNEL, to: "wallet", ...m }) as Reply;
  if ("error" in reply) throw new Error(reply.error);
  return reply.ok;
}
const said = (e: unknown) => e instanceof Error ? e.message : String(e);

/** A box for a JSON document, and what comes of it. */
function paste(title: string, explain: string, label: string, name: string, start: string, run: (v: unknown) => Promise<string>): HTMLElement {
  const text = document.createElement("textarea"), out = el("p", "outcome");
  text.name = name; text.spellcheck = false; text.value = start; text.setAttribute("aria-label", title);
  return el("details", "", el("summary", "", title), el("p", "quiet", explain), text, out, el("div", "row", button(label, "", async () => {
    out.textContent = "";
    try { out.textContent = await run(JSON.parse(text.value)); } catch (e) { out.textContent = said(e); }
  })));
}

async function overview(): Promise<void> {
  const s = await send({ do: "state" }) as State;
  if (!s.exists) return setup(root, async v => { await send({ do: "create", ...v }); await overview(); });
  if (!s.account) return draw(root, "unlock", { passkey: s.passkey }, { attempt: x => send({ do: "unlock", ...x as object }), decide: async a => { if (a) await overview(); else window.close(); } });
  const sites = Object.entries(s.permissions);
  root.replaceChildren(el("h1", "", "Solana² Cipherclerk"), el("p", "quiet", "Solana Devnet and local networks. The keys leave memory after ten minutes, or when the browser stops the wallet."),
    el("h2", "", "Solana address"), el("code", "address", s.account.address), el("h2", "", "ML-DSA-65 device"), el("code", "device", s.account.pqDevice),
    el("h2", "", sites.length ? "Sites" : "No sites"),
    ...sites.map(([origin, methods]) => el("div", "permission", el("span", "site", origin), el("span", "quiet", Object.keys(methods).join(", ")),
      button("Forget", "", async () => { await send({ do: "forget", site: origin }); await overview(); }))),
    paste("Network", "The deployment whose bridge and committee this wallet trusts, as JSON: name, rpc, sequencer, bridge, vault, chain, instance, anchor. You are shown what changes before it does.",
      "Review the change", "network", JSON.stringify(s.network ?? {}, null, 1), async v => (await send({ do: "network", network: v })) ? "Pinned." : "Not changed."),
    paste("Guardian recovery", "A request to replace a guarded account's devices, with its guardians' releases, as JSON: policy, before, poster, slot, releases. A release is a 64-byte seed that opens its guardian's leaf for this request alone.",
      "Check the releases", "recovery", "", async v => {
        const r = await send({ do: "recovery", recovery: v }) as Recovered;
        const why = r.refused.flatMap((x, i) => x === null ? [] : [` Release ${i + 1} does not count: ${x}.`]).join("");
        return (r.why === null ? `Anyone may finish this recovery. ${r.devices.need} of ${r.devices.keys.length} new devices then spend: ${r.devices.keys.map(k => k === s.account!.pqDevice ? "this wallet" : k.slice(0, 16)).join(", ")}.` : `The recovery at lane ${r.lane} cannot finish: ${r.why}.`) + why;
      }),
    el("div", "row", button("Lock", "primary", async () => { await send({ do: "lock" }); await overview(); })));
}
overview().catch(e => root.replaceChildren(el("p", "danger", said(e))));
