// SPDX-License-Identifier: AGPL-3.0-or-later
// The toolbar's page: set up, unlock, what the wallet holds on the pinned network and what it can do there, sites, the network and
// guardian recovery. A browser closes this page when a question's window opens. The work goes on in the background, and the list of
// what was done says how it ended.
import { authorityPanel } from "./extension-authority.ts";
import type { Account } from "./core.ts";
import { type Credential, DEMO_SCHEMA } from "./credentials.ts";
import type { Permissions } from "./gate.ts";
import { type Crossing, type Entry, type Overview, SHOWN_LINKS } from "./ledger.ts";
import { partsOf } from "./parts.ts";
import { button, draw, el, field, setup } from "./ui.ts";
import type { Sealed } from "./vault.ts";
import type { Network, Recovered } from "./wallet.ts";
import { CHANNEL, type Reply, encode, unhex, units as amountOf } from "./wire.ts";

type State = { exists: boolean; account: Account | null; permissions: Permissions; network: Network | null; passkey: Sealed["passkey"] | null; alone: boolean };
const root = document.querySelector("main")!;
async function send(m: Record<string, unknown>): Promise<unknown> {
  const reply = await chrome.runtime.sendMessage({ ...m, channel: CHANNEL, to: "wallet" }) as Reply;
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

// --- Amounts ---

/** `text` in units of 10^-places. */
function units(text: string, places: number): string {
  const n = amountOf(text, places);
  if (n === undefined) throw new Error("Enter an amount, with at most " + places + " decimals, such as 0.5.");
  if (n === 0n) throw new Error("Enter an amount above zero.");
  return String(n);
}
const sol = (n: string) => {
  const s = n.padStart(10, "0"), part = s.slice(-9).replace(/0+$/, "");
  return BigInt(s.slice(0, -9)).toLocaleString("en-US") + (part && "." + part) + " SOL";
};
/** The wallet knows an asset of a ledger by its number, and no more. */
const of = (asset: string, n: string) => asset === "0" ? sol(n) : BigInt(n).toLocaleString("en-US") + " units of asset " + asset;

// --- The network ---

/** A form whose one button does something in the background. */
function act(title: string, fields: [HTMLElement, HTMLInputElement][], label: string, ask: () => Promise<Record<string, unknown>>, after: () => Promise<void>): HTMLElement {
  const out = el("p", "outcome");
  out.setAttribute("role", "status");
  const b = button(label, "", async () => {
    b.disabled = true; out.textContent = "Working. The wallet asks you in a window of its own.";
    try { out.textContent = (await send(await ask()) as Entry).detail.replace(/(\d+) lamports/g, (_, n: string) => sol(n)) || "Done."; await after(); } catch (e) { out.textContent = said(e); await after().catch(() => {}); }
    finally { b.disabled = false; }
  });
  return el("section", "act", el("h3", "", title), ...fields.map(f => f[0]), el("div", "row", b), out);
}
const row = (name: string, value: string, cls = "") => [el("dt", cls, name), el("dd", cls, value)];
const text = (label: string, name: string, value = "") => { const f = field(label, "text", name); f[1].value = value; return f; };
function side(name: string): [HTMLElement, () => boolean] {
  const s = document.createElement("select");
  s.name = name;
  s.append(new Option("SOL for the pool's asset", "buy"), new Option("the pool's asset for SOL", "sell"));
  return [el("label", "field", "Give", s), () => s.value === "sell"];
}

/** Where the app of the network is, if it is on the node's own server as our front serves it: then a link can be opened there. */
const site = (n: Network) => n.sequencer.endsWith("/node") ? n.sequencer.slice(0, -"/node".length) + "/#/take/" : "";
function copies(text: string): HTMLButtonElement {
  const b = button("Copy the link", "", async () => { try { await navigator.clipboard.writeText(text); b.textContent = "Copied"; } catch { b.textContent = "Not copied"; } setTimeout(() => { b.textContent = "Copy the link"; }, 1500); });
  return b;
}

function ledger(account: Account, n: Network): { panel: HTMLElement; refresh: () => Promise<void> } {
  const solanaToo = n.solana !== null, has = partsOf(n), links = el("div", "exits");
  const facts = el("dl", "facts"), notes = el("ul", "notes"), exits = el("div", "exits"), list = el("ul", "activity"), problem = el("p", "danger");
  const claims = el("div", "exits");
  let last: Overview | undefined, showAllLinks = false;
  const refresh = async () => {
    let o: Overview;
    try { o = last = await send({ do: "overview", checkLinks: showAllLinks ? "all" : SHOWN_LINKS }) as Overview; problem.textContent = ""; } catch (e) {
      problem.textContent = said(e);
      // The browser stopped the background, and the keys went with it.
      if (!(await send({ do: "state" }) as State).account) await overview();
      return;
    }
    const { batch, account: a, solana, pool } = o;
    facts.replaceChildren(
      ...batch === null ? row("Last batch", "none yet") : "error" in batch ? row("Refused", batch.error, "danger")
        : row("Last batch", `${batch.seq}, checked here: ${batch.signers} of the committee signed it, and ${batch.bytes.toLocaleString("en-US")} bytes show that whoever made it had its data`),
      ...a === null ? row("Public account", "none yet") : "error" in a ? row("Public account", a.error, "danger")
        : a.plain ? row("Your account there", sol(a.lamports) + ", as a Solana account that messages use, as batch " + a.seq + " has it")
        : a.held ? row("Your account there", sol(a.lamports) + ", in the hands of a program, as batch " + a.seq + " has it")
        : !a.mine ? row("Public account", "It has another key now than this wallet made it with.", "danger")
        : row("Public account", sol(a.lamports) + (a.tokens === "0" ? "" : " and " + of(a.asset, a.tokens)) + ", as batch " + a.seq + " has it"),
      ..."error" in solana ? row("Solana", solana.error, "danger") : row("On Solana", sol(solana.balance) + "; the vault has settled " + solana.settled + " batches"),
      ...pool ? row("Pool", sol(pool.lamports) + " and " + of(o.asset ?? "?", pool.tokens)) : []);
    disclosure.textContent = o.told ? shared : kept;
    const live = o.notes.filter(n => !n.spent);
    notes.replaceChildren(...live.length
      ? live.map(n => el("li", "", el("strong", "", of(n.asset, n.amount)), el("code", "", " note " + n.leafIndex)))
      : [el("li", "quiet", o.recordsWhole === false ? "Waiting for this node to finish loading payment history." : "No private notes of yours.")]);
    exits.replaceChildren(...o.exits.map(x => el("div", "exit", el("span", "", `${sol(x.lamports)}, batch ${x.seq}: ` + (x.claimed ? "claimed on Solana" : x.settled ? "settled on Solana" : "not settled yet")),
      ...x.settled && !x.claimed ? [button("Claim", "", async () => { try { await send({ do: "claim", id: x.id }); } catch (e) { problem.textContent = said(e); } await refresh(); })] : [])));
    const openLinks = o.links.filter(l => !l.taken), shownLinks = showAllLinks ? openLinks : openLinks.slice(0, SHOWN_LINKS);
    links.replaceChildren(
      ...shownLinks.map(l => el("div", "exit", el("span", "", `${sol(l.lamports)} in a link that is not claimed yet`), copies(site(n) + l.seed + (site(n) && "/" + n.vault.slice(0, 8))),
        button("Take it back", "", async () => { try { await send({ do: "take", seed: l.seed }); } catch (e) { problem.textContent = said(e); } await refresh(); }))),
      ...!showAllLinks && openLinks.length > SHOWN_LINKS ? [el("div", "row", button(`Show all ${openLinks.length} open links`, "", async () => { showAllLinks = true; await refresh(); }))] : [],
    );
    const ready = o.waiting.filter(w => w.cleared || w.waited || (!w.over && !w.opened && !w.unknown));
    const ids = ready.map(w => `${w.id}:${w.cleared}:${w.waited}:${w.over}:${w.windowNonPublic}:${w.windowPublicMaker}`).join(",");
    if (claims.dataset.ids !== ids) {
      claims.dataset.ids = ids;
      claims.replaceChildren(...ready.map(w => {
        if (w.cleared) {
          return act("Cleared order " + w.id.slice(0, 8), [], "Collect payout", async () => ({ do: "settleFlow", id: w.id }), refresh);
        }
        const np = w.windowNonPublic ?? 0, pm = w.windowPublicMaker ?? 0;
        const countLine = `${np} of 3 non-public ${np === 1 ? "order" : "orders"} in the window${pm > 0 ? ` (+ ${pm} standing maker, not counted)` : ""}.`;
        if (w.waited) {
          const out = el("p", "outcome");
          const run = (action: string) => async () => {
            out.textContent = "Working…";
            try { const r = await send({ do: action, id: w.id }) as Entry | undefined; out.textContent = r?.detail || "Done."; await refresh(); }
            catch (e) { out.textContent = said(e); await refresh().catch(() => {}); }
          };
          return el("section", "act",
            el("h3", "", "Waiting order " + w.id.slice(0, 8)),
            el("p", "", countLine + " Wait on, trade now though the others in the batch may work out your order, or take it back."),
            el("div", "row",
              button("Wait on", "", run("waitOnFlow")),
              button("Trade now (others may work out your order)", "", run("tradeNowFlow")),
              button("Take it back", "", run("renew"))),
            out);
        }
        return el("section", "act",
          el("h3", "", "Waiting order " + w.id.slice(0, 8)),
          el("p", "quiet", countLine),
          el("div", "row", button("Take it back", "", async () => { try { await send({ do: "renew", id: w.id }); } catch (e) { problem.textContent = said(e); } await refresh(); })));
      }));
    }
    list.replaceChildren(...o.activity.filter((e, i) => i < 8 || !!e.offer || !!e.draft).map(e => {
      const status = e.status === "working" ? "under way" : e.status === "failed" ? "not done" :
        e.status === "unconfirmed" ? "unconfirmed" : e.offer && e.flowOutcome?.state !== "credited" ? "submitted" : "done";
      const row = el("li", e.status, el("strong", "", e.title),
        el("span", "quiet", " " + status + (e.seq === undefined ? "" : ", batch " + e.seq)), el("p", "", e.detail));
      if ((e.offer || e.draft) && e.status !== "working") {
        const check = button("Check settled notes", "", async () => {
          check.disabled = true;
          try { await send({ do: "checkOrder", id: e.id }); await refresh(); }
          catch (err) { check.disabled = false; problem.textContent = "No fresh receipt. " + said(err); }
        });
        row.append(check);
      }
      return row;
    }));
    const none = a === null;
    for (const [e, on] of [[opening, none], [deposit, !none || solanaToo], [withdraw, !none], [give, !none]] as const) e.hidden = !on;
    if (!pool) swap.hidden = true;
    faucet.hidden = none;
  };
  /** The least that is taken: 1 % under what the pool pays now. */
  const least = async (sell: boolean, amount: string) => String(BigInt(await send({ do: "quote", sell, amount, privateFlow: true }) as string) * 99n / 100n);
  const [way, sells] = side("way");
  const gives = text("Amount: SOL, or units of the asset", "amount"), out = text("SOL", "exitAmount"), to = text("To the Solana address", "exitTo", account.address);
  const put = text("SOL", "depositAmount"), take = text("SOL", "withdrawAmount");
  const amount = (i: HTMLInputElement, sell: boolean) => units(i.value, sell ? 0 : 9);
  const keeper = field("Let a keeper collect for me", "checkbox", "useKeeper");
  const kept = "By default, return to this wallet after clearing to collect both notes. A keeper can collect while you are away and reads your side, size and limit. The batch sum is public either way.";
  const shared = "This network takes no private order without its terms: every producer reads your side, size and limit. Tick the box to agree. The batch that clears the order pays you.";
  const disclosure = el("p", "quiet", kept);
  const trade = async () => { const n = amount(gives[1], sells()); return { do: "swap", sell: sells(), amount: n, useKeeper: keeper[1].checked, least: await least(sells(), n) }; };
  const faucet = act("Test SOL, once for each account", [], "Get test SOL", async () => ({ do: "faucet" }), refresh);
  const swap = act("Swap a private note", [[way, gives[1]], gives, keeper, [disclosure, keeper[1]]], "Swap", trade, refresh);
  const exit = act("Take a private note out", [out, to], "Exit to Solana", async () => ({ do: "exit", address: to[1].value, amount: units(out[1].value, 9) }), refresh);
  const opening = act("Open a public account", [], "Open the account", async () => ({ do: "open" }), refresh);
  const deposit = act("Bring SOL from Solana", [put, ...solanaToo ? [[el("p", "quiet", "With no public account open, this makes a Solana account at your address there, for messages to the network's programs. The address has room for one of the two."), put[1]] as [HTMLElement, HTMLInputElement]] : []], "Deposit", async () => ({ do: "deposit", amount: units(put[1].value, 9) }), refresh);
  const home = text("To the Solana address", "withdrawTo", account.address);
  const withdraw = act("Take SOL back to Solana", [take, home], "Withdraw", async () => ({ do: "withdraw", amount: units(take[1].value, 9), address: home[1].value }), refresh);
  const sum = text("SOL", "giveAmount"), found_ = text("The link, or the code at its end", "link");
  const give = act("Send by link", [sum], "Make the link", async () => ({ do: "give", amount: units(sum[1].value, 9) }), refresh);
  const grab = act("Take a payment", [found_], "Take it", async () => { const seed = found_[1].value.trim().match(/[0-9a-f]{64}(?=\/[0-9a-f]{8}$|$)/)?.[0]; if (!seed) throw new Error("That is no payment link."); return { do: "take", seed }; }, refresh);

  const where = text("Address of an account", "crossing"), found = el("dl", "crossing");
  const crossing = el("section", "act", el("h3", "", "Where is an account?"), el("p", "quiet", "A Solana account can live on Solana or on the ledger, on one at a time."), where[0], el("div", "row", button("Look", "", async () => {
    found.replaceChildren();
    try {
      const c = await send({ do: "crossing", address: where[1].value }) as Crossing;
      found.replaceChildren(...row("Now", c.where), ...c.solana ? row("Solana has", `${sol(c.solana.lamports)} and ${c.solana.bytes} bytes there, of program ${c.solana.owner.slice(0, 16)}…`) : [],
        ...c.shell ? row("Its shell on Solana", `${c.shell.phase}, departure ${c.shell.number}, of program ${c.shell.owner.slice(0, 16)}…`) : [],
        ...c.ledger ? row("The ledger has", `${sol(c.ledger.lamports)}${c.ledger.held ? ` and ${c.ledger.held.data.length / 2} bytes, departure ${c.ledger.held.number}: ${c.ledger.held.data.slice(0, 160)}` : ""}, checked under batch ${c.ledger.seq}`) : []);
    } catch (e) { found.replaceChildren(...row("Not found out", said(e), "danger")); }
  })), found);
  const timer = setInterval(() => { if (!root.contains(facts)) clearInterval(timer); else if (last && document.visibilityState === "visible") void refresh(); }, 4000);
  return { refresh, panel: el("div", "ledger", facts, problem, faucet, give, grab, links,
    ...has.has("notes") ? [el("h2", "", "Private notes"), notes, claims] : [], exits,
    ...has.has("notes") ? [el("details", "", el("summary", "", "Private notes: swap, send to Solana"), swap, exit)] : [],
    el("details", "", el("summary", "", "Open an account, add SOL, withdraw"),
      el("p", "quiet", "If this network stops for good, SOL in your account and private notes can leave only by a command and with the wallet's recovery code. SOL at a Solana address needs that address's own key. A payment link that nobody has claimed can't leave."), opening, deposit, withdraw), el("details", "", el("summary", "", "Accounts that cross"), crossing), el("h2", "", "Activity"), list) };
}

/** What the wallet keeps of each credential. Here it is shown to its holder, whole but for the blinding factor. */
async function credentials(): Promise<HTMLElement[]> {
  const all = await send({ do: "credentials" }) as Credential[];
  if (!all.length) return [];
  const names = ["Age", "Region", "Person", "Accredited", "Day of issue", "Serial number"];
  return [el("h2", "", "Credentials"), ...all.map(c => el("details", "", el("summary", "", `Number ${c.slot} in the list of issuer ${c.issuer.slice(0, 16)}`),
    el("dl", "facts", ...c.attrs.flatMap((a, i) => row(c.schema === DEMO_SCHEMA ? names[i]! : `Attribute ${i + 1}`, a))),
    el("p", "quiet", "It stays on this device. When a site asks, a window says what of it the site would get."),
    button("Forget it", "", async () => { await send({ do: "dropCredential", slot: c.slot }); await overview(); })))];
}

function connect(network: Network | null, done: () => Promise<void>): HTMLElement {
  const url = text("Address of a node, or of your onion gateway", "node", network?.sequencer ?? ""), out = el("p", "outcome");
  return el("section", "act", url[0], el("div", "row", button("Connect", network ? "" : "primary", async () => {
    out.textContent = "";
    try { out.textContent = await send({ do: "connect", url: url[1].value }) ? "Connected." : "Not changed."; await done(); } catch (e) { out.textContent = said(e); }
  })), out);
}

/** Take the wallet out of the browser. `alone`: a passkey makes its keys again, and otherwise only the recovery code does. */
function remove(alone: boolean, done: () => Promise<void>): HTMLElement {
  const sure = document.createElement("input"), out = el("p", "outcome"), label = document.createElement("label");
  sure.type = "checkbox"; sure.name = "sure";
  label.append(sure, alone ? " I know which passkey opens it" : " I have the recovery code");
  return el("details", "", el("summary", "", "Remove this wallet"),
    el("p", "quiet", "This removes the keys, the credentials, the list of what the wallet did and the sites it let in. " + (alone ? "Its passkey opens it again." : "Only its recovery code brings it back, and without that everything it holds is lost.")
      + " Links and payments to names that nobody has taken can then be taken back by nobody: take them back first. The record of which one-time keys have signed stays, so that none signs twice if you come back."),
    label, out, el("div", "row", button("Remove", "", async () => {
      if (!sure.checked) { out.textContent = "Tick the box first."; return; }
      await send({ do: "remove" }); await done();
    })));
}

async function overview(): Promise<void> {
  const s = await send({ do: "state" }) as State;
  // The toolbar's popup closes when the user turns to write the recovery code down, and would show another the next time.
  if (!s.exists && chrome.extension.getViews({ type: "popup" }).includes(window)) { await chrome.tabs.create({ url: chrome.runtime.getURL("popup.html") }); return window.close(); }
  if (!s.exists) { await setup(root, async v => { await send({ do: "create", ...v }); await overview(); },
    { salt: async () => unhex(await send({ do: "prfSalt", rp: location.hostname }) as string), create: async p => { await send({ do: "createOfPasskey", ...encode(p) as object }); await overview(); } });
    root.append(authorityPanel()); return;
  }
  if (!s.account) return draw(root, "unlock", { passkey: s.passkey, alone: s.alone }, { attempt: x => send({ do: "unlock", ...x as object }), decide: async a => { if (a) await overview(); else window.close(); } });
  const held = await credentials(), sites = Object.entries(s.permissions), l = s.network ? ledger(s.account, s.network) : undefined;
  root.replaceChildren(el("h1", "", "Solana² Cipherclerk"), el("p", "quiet", "Solana Devnet and local networks. The keys leave memory after ten minutes, or when the browser stops the wallet."),
    el("h2", "", s.network ? s.network.name : "No network"), ...l ? [l.panel] : [el("p", "", "Connect to a node of a Solana² network. You are shown what is pinned before it is."), connect(null, overview)],
    el("h2", "", "Solana address"), el("code", "address", s.account.address), el("h2", "", "ML-DSA-65 device"), el("code", "device", s.account.pqDevice), ...held,
    el("h2", "", sites.length ? "Sites" : "No sites"),
    ...sites.map(([origin, methods]) => el("div", "permission", el("span", "site", origin), el("span", "quiet", Object.keys(methods).join(", ")),
      button("Forget", "", async () => { await send({ do: "forget", site: origin }); await overview(); }))),
    ...s.network ? [el("details", "", el("summary", "", "Another node"), connect(s.network, overview))] : [],
    paste("Network", "The deployment whose bridge and committee this wallet trusts, as JSON: name, rpc, sequencer, bridge, vault, chain, instance, anchor, solana, programs, sealers. You are shown what changes before it does.",
      "Review the change", "network", JSON.stringify(s.network ?? {}, null, 1), async v => (await send({ do: "network", network: v })) ? "Pinned." : "Not changed."),
    paste("Guardian recovery", "A request to replace a guarded account's devices, with its guardians' releases, as JSON: policy, before, poster, slot, releases. A release is a 64-byte seed that opens its guardian's leaf for this request alone.",
      "Check the releases", "recovery", "", async v => {
        const r = await send({ do: "recovery", recovery: v }) as Recovered;
        const why = r.refused.flatMap((x, i) => x === null ? [] : [` Release ${i + 1} does not count: ${x}.`]).join("");
        return (r.why === null ? `Anyone may finish this recovery. ${r.devices.need} of ${r.devices.keys.length} new devices then spend: ${r.devices.keys.map(k => k === s.account!.pqDevice ? "this wallet" : k.slice(0, 16)).join(", ")}.` : `The recovery at lane ${r.lane} cannot finish: ${r.why}.`) + why;
      }),
    authorityPanel(), remove(s.alone, overview),
    el("div", "row", button("Open in a tab", "", () => chrome.tabs.create({ url: chrome.runtime.getURL("popup.html") })), button("Lock", "primary", async () => { await send({ do: "lock" }); await overview(); })));
  await l?.refresh();
}
overview().catch(e => root.replaceChildren(el("p", "danger", said(e))));
