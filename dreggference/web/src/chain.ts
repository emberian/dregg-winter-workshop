// SPDX-License-Identifier: AGPL-3.0-or-later
// The node this page reads, and what the page itself finds out about what it says. The wallet's WebAssembly module runs here without
// any keys: it checks each header against the committee's entry that was pinned when the node was first seen.
import { batch as update, createSignal } from "solid-js";
import { Core } from "../wallet-ext/src/core";
import { type AgentBeacon, Node, type NodeState, type TransportStatus, baseUrl, behindRelays, transportStatus } from "../wallet-ext/src/node";
import { parseAgentBeacon } from "./lib/agent_proof";
import { fetched } from "../wallet-ext/src/prover";
import { type Network, networkOf, readNetwork } from "../wallet-ext/src/wallet";
import { settlementMethod } from "../wallet-ext/src/readiness";
import { unhex } from "../wallet-ext/src/wire";
import { type Header, type RawBatch, type Step, evidence, header, steps } from "./batch";
import { concat, said } from "./format";
import { exitFile, keepExitFile } from "./lib/exit_file";
import walletModule from "./wasm/wallet.wasm?url";

/** Where `solana-squared localnet up` serves wallets. */
export const LOCAL = "http://127.0.0.1:18902";
/** Where on its server this page is: `solana-squared front` sets `<meta name="solana2-place">` on nested SSR routes such as `/studio/<id>`. */
const SSR_PLACE = typeof document !== "undefined" ? document.querySelector('meta[name="solana2-place"]')?.getAttribute("content") : null;
export const PLACE = new URL(SSR_PLACE || ".", location.href).href;
/** Where this page's own node is: a path is one beside the page. */
export const HOME = new URL(import.meta.env.VITE_SOLANA2_NODE as string | undefined ?? LOCAL, PLACE).href.replace(/\/$/, "");
/** The page of the network at `node`, if that is one of this site's. */
const pageOf = (node: string): string | undefined => node.startsWith(location.origin + "/") && HOME.startsWith(location.origin + "/") ? node.replace(/node\/?$/, "") : undefined;

/** Of one batch: who made it in which slot, by whose stake it is final, and what became of its sealed orders. `null` where the node does not know. */
export type Block = { seq: number; slot: number; producer: number | null; producer_hex: string; gear?: "scheduled" | "lottery"; fast_view?: number | null; slot_proof_checked: boolean; final: boolean };
export type Final = { seq: number; signers: number[]; signed: string | null; needed: string | null; total: string | null };
export type Orders = { locked: number; opened: number; void: number; empty: number };
export type Made = { block: Block | null; final: Final | null; sealed: Orders | null };
export type Producers = { list: { key_hex: string; stake: string | null; seats: number | null }[]; total: string | null; needed: string | null; others: string | null; blocks: Block[]; final: Final | null; final_on_l1: number | null };
export type Sealed = { seats: number; threshold: number; sealed_across_rounds: boolean; batches: (Orders & { seq: number })[] };
/** What a producer says of the sealed orders for the batch that is being made. */
export type Round = { seq: number; round: number; takes: boolean; waiting: number; proposed: number | null; locked: boolean };

/** What a network has beside accounts that pay, as its node says in `GET /network`. */
const PARTS = ["notes", "markets", "agents", "contracts", "provenTreasuries", "provenContracts", "programCalls", "layers", "names", "studio", "credentials", "proved"] as const;
export type Runs = Record<typeof PARTS[number], boolean>;
const runsOf = (raw: Record<string, unknown>) => ({ ...Object.fromEntries(PARTS.map(p => [p, raw[p] === true])), proved: settlementMethod(raw) === "proof" }) as Runs;
/** A network that this site shows. */
export type Place = { url: string; name: string; runs: Runs; vault: string };
/** The networks of this site (`solana-squared front`). A server that has one network and no such list says so with anything that is no JSON. */
async function places(): Promise<Place[]> {
  const home = new URL(HOME);
  if (home.origin !== location.origin) return [];
  const r = await fetch("/networks", { cache: "no-store", credentials: "omit", signal: AbortSignal.timeout(20_000) });
  if (!r.ok || !r.headers.get("content-type")?.includes("json")) return [];
  const v = await r.json() as { ok?: { at: string; network: Record<string, unknown> | null }[] };
  return (v.ok ?? []).flatMap(({ at, network: n }) => n && typeof n.name === "string" ? [{ url: new URL(at, home.origin).href, name: n.name, runs: runsOf(n), vault: String(n.vault) }] : []);
}

/** Whether a URL is of the machine that reads it. */
const local = (u: string) => URL.canParse(u) && /^(localhost|127\.[\d.]+|\[::1\])$/.test(new URL(u).hostname);
/** A network whose Solana is a runtime beside its nodes names it by an address that only they reach: whoever is elsewhere asks it by way of the node. */
const reachable = (rpc: string, node: string) => local(rpc) && !local(node) ? node + "/solana" : rpc;

export type ProofTask = { what: string; first: number; last: number };
export type ProofWork = ProofTask & { provers: number[]; for_ms: number | null };
export type TicketSlabs = {
  tickets: number; first_given: number;
  slabs: { slab: number; epoch: string; registered: number; given: number }[];
  wanted: { slab: number; epoch: string }[];
};
export type WindowOrder = NodeState["window"][number] & { shut?: string };
type State = Omit<NodeState, "window"> & { window: WindowOrder[] };
/** `GET /status` of a node that serves wallets. */
export type Status = {
  role: string; /** The commit of the node's program, as whoever built it said. Nothing where nobody said it. */ build?: string; epoch: number; certified_seq: number | null; l1_slot: number; shows_settled: boolean;
  /** What Solana takes a batch on: a proof that it checks. */
  settled_by?: "proof" | "committee"; l1Proved?: boolean;
  vault: { seq: number; inbox: number; deposits_waiting: number; frozen: boolean; staked: number; bonded: number; convicted: boolean;
    wind_slots_left: number | null; held_lamports: string; owed_lamports: string | null; solvent: boolean | null } | null;
  l1?: { answered_ms_ago: number | null; error: string | null };
  /** `null` where one sequencer makes the batches, and where no orders are sealed to a round. */
  producers: Producers | null; sealed: Sealed | null;
  proving?: ProofWork[];
  to_prove?: ProofTask[];
  together?: { joined: number; proved: number; proofs: number; root: { first: number; last: number; made: boolean } | null } | null;
  ticket_slabs?: TicketSlabs;
  inputs?: { sealed: number; last_ms: number; most_ms: number; opening: boolean };
};
/** Seconds that a batch takes to be checked on Solana, one after another: measured on this Devnet network, until this page has seen for itself. */
const SETTLES = 6;
export type Light = { seq: string; signers: number; soundnessBits: number; sampled: [number, number]; postState: string; ms: number; bytes: number };
export type Checked = { seq: number; raw: RawBatch; header: Header; digest: string; steps: Step[]; signers: number; ms: number };
export type Seen = { at: number; text: string; seq?: number };

let module: Promise<ArrayBuffer> | undefined;
/** The wallet's module, fetched once. */
export const walletBytes = () => module ??= fetched(walletModule).catch(e => { module = undefined; throw e; });
let keyless: Promise<Core> | undefined;
/** The module with no keys in it. */
export const checker = () => keyless ??= walletBytes().then(b => Core.load(b)).catch(e => { keyless = undefined; throw e; });

const PINS = "solana2/pins", NODE = "solana2/node", RESTARTED = "solana2/restarted/", LAST_NET = "solana2/last-network/";
const FOLLOWER = (import.meta.env.VITE_SOLANA2_FOLLOWER as string | undefined)?.trim();
const pins = (): Record<string, string> => JSON.parse(localStorage.getItem(PINS) ?? "{}") as Record<string, string>;

/** The node that this page begins with on one unified proof-settled network. */
function begin(): string {
  const last = localStorage.getItem(NODE) ?? HOME, page = pageOf(last);
  if (page === undefined || page === PLACE) return last;
  localStorage.setItem(NODE, HOME);
  return HOME;
}

/** The server gives another page by now than the one that is open: its first script has another name. A page left open through a new release reads the network with the code of the old one. */
async function renewed(): Promise<boolean> {
  const first = (d: Document) => d.querySelector('script[type="module"][src]')?.getAttribute("src");
  const mine = first(document);
  if (!import.meta.env.PROD || !mine) return false;
  const html = await fetch(location.pathname, { cache: "no-store", signal: AbortSignal.timeout(10_000) }).then(r => r.ok ? r.text() : undefined, () => undefined);
  const theirs = html === undefined ? undefined : first(new DOMParser().parseFromString(html, "text/html"));
  return !!theirs && theirs !== mine;
}

export function createChain() {
  const [url, setUrl] = createSignal(begin());
  const [link, setLink] = createSignal<{ is: "connecting" | "up" } | { is: "down"; why: string }>({ is: "connecting" });
  const [network, setNetwork] = createSignal<Network>(), [stranger, setStranger] = createSignal<string>();
  const [agentBeacon, setAgentBeacon] = createSignal<AgentBeacon>();
  const [unsupported, setUnsupported] = createSignal(false);
  const [transport, setTransport] = createSignal<TransportStatus>();
  const [status, setStatus] = createSignal<Status>(), [state, setState] = createSignal<State>();
  const [runs, setRuns] = createSignal<Runs>(runsOf({})), [networks, setNetworks] = createSignal<readonly Place[]>([]);
  const [light, setLight] = createSignal<Light | { error: string }>();
  const [seen, setSeen] = createSignal<readonly Seen[]>([]), [round, setRound] = createSignal<Round | null>();
  /** Seconds a batch takes to settle, as this page saw it last. */
  const [pace, setPace] = createSignal(SETTLES);
  /** Whether the network of this page's own server is a new one since this browser was here last, and no account was opened on it from here yet. */
  const [restarted, setRestarted] = createSignal(false);
  const [savedExit, setSavedExit] = createSignal<number>(), [exitProblem, setExitProblem] = createSignal<string>();
  let saving = false;
  let run = 0, lastSettled: { at: number; waited: boolean } | undefined;

  const note = (text: string, seq?: number) => setSeen(l => [{ at: Date.now(), text, ...(seq !== undefined && { seq }) }, ...l].slice(0, 40));

  /** What a visit begins with, asked at once and not one after the other: whether the network is the pinned one is looked at before any of it is used. */
  type First = { status: Promise<{ value: Status; headers: Headers }>; state: Promise<NodeState> };
  // Watch settlements even when no new batch was certified. The site can advertise
  // a follower under the node URL, or name one separately for its home network.
  async function keep(n: Network, mine: number, seq: number, beside: boolean) {
    if (saving || !Number.isSafeInteger(seq) || seq <= (savedExit() ?? 0)) return;
    const configured = n.sequencer === HOME && transport()?.mode === "direct" && FOLLOWER;
    if (!beside && !configured) return;
    saving = true;
    try {
      const at = beside ? n.sequencer : baseUrl(configured, "backup follower");
      const saved = await keepExitFile(n, at, seq);
      if (mine === run) { setSavedExit(saved); setExitProblem(undefined); }
    } catch (e) {
      if (mine === run) setExitProblem(said(e));
    } finally { saving = false; }
  }
  let windowRead = 0;
  async function look(node: Node, mine: number, n: Network, first?: First) {
    const { value: s, headers } = await (first?.status ?? responseOf<Status>(node, "/status"));
    if (mine !== run) return;
    const settled = status()?.vault?.seq;
    if (settled !== undefined && s.vault && s.vault.seq > settled) {
      note(`Solana settled batch ${s.vault.seq - 1}`, s.vault.seq - 1);
      // The time from one settlement to the next is what a batch takes, if the next was waiting already.
      if (lastSettled && lastSettled.waited && s.vault.seq === settled + 1) setPace(Math.round((Date.now() - lastSettled.at) / 1000));
      lastSettled = { at: Date.now(), waited: (s.certified_seq ?? -1) >= s.vault.seq };
    }
    setStatus(s);
    if (s.vault) void keep(n, mine, s.vault.seq, headers.get("X-Solana2-Exit") === "1");
    // The node asks a producer for this. When none answers, the rest is still there.
    if (s.sealed) void asked<{ sealed_round: Round | null }>(node, "/next").then(n => n.sealed_round, () => null).then(r => { if (mine === run) setRound(r); });
    // A failed opening changes window[].shut, and arriving beacon secrets flip a cut agent from waiting to "crank", without advancing the certified batch.
    const sameBatch = s.certified_seq === null ? !!state() : state()?.batches === String(s.certified_seq + 1);
    const awaitingBeacon = !!state()?.agents?.some(a => a.cut && a.next !== "crank" && a.next !== "pass");
    if (sameBatch && !awaitingBeacon && (!state()?.window.some(o => !o.shut) || Date.now() - windowRead < 15_000)) return;
    const next = await (first?.state ?? node.state()), core = await checker(), from = performance.now();
    if (mine !== run) return;
    windowRead = Date.now();
    if (sameBatch && next.commitment === state()?.commitment && JSON.stringify(next.window) === JSON.stringify(state()?.window)
      && JSON.stringify(next.agents?.map(a => a.next)) === JSON.stringify(state()?.agents?.map(a => a.next))) return;
    if (next.light) {
      const bytes = unhex(next.light);
      try {
        const c = core.call<Omit<Light, "ms" | "bytes">>({ verifyLight: { anchor: n.anchor } }, bytes), took = performance.now() - from;
        if (c.postState !== next.commitment) throw new Error("The node shows another state than the committee signed.");
        setLight({ ...c, ms: took, bytes: bytes.length });
      } catch (e) { setLight({ error: said(e) }); }
    }
    setState(next);
  }

  const read = new Map<string, Promise<Checked>>();
  /** Batch `seq`, every byte of it checked against the header that the committee signed. The page keeps the last ones that it read. */
  function batch(seq: number): Promise<Checked> {
    const at = network()?.anchor + "/" + seq, had = read.get(at) ?? checked(seq);
    read.delete(at); read.set(at, had);
    // One that Solana has not settled may still learn who made it final.
    had.then(c => { if (!c.raw.settled) read.delete(at); }, () => read.delete(at));
    if (read.size > 32) read.delete(read.keys().next().value!);
    return had;
  }
  async function checked(seq: number): Promise<Checked> {
    const n = network();
    if (!n) throw new Error("No network yet.");
    const raw = await asked<RawBatch>(new Node(url()), "/light/batch/" + seq), { package: light, data } = evidence(raw), core = await checker(), from = performance.now();
    const c = core.call<{ seq: string; digest: string; signers: number }>({ verifyBatch: { anchor: n.anchor, light: light.length } }, concat([light, data]));
    const took = performance.now() - from, h = header(raw.header_hex);
    if (c.seq !== String(seq)) throw new Error("The node shows another batch.");
    return { seq, raw, header: h, digest: c.digest, steps: steps(raw.data_hex, key => core.call<string>({ accountAt: { key } })), signers: c.signers, ms: took };
  }

  let stopListening: (() => void) | undefined;
  async function follow(at: string) {
    const mine = ++run;
    stopListening?.();
    stopListening = undefined;
    let node: Node, n: Network | undefined, socket: WebSocket | undefined, wake: (() => void) | undefined;
    // Never publish a new URL alongside the previous node's network or settlement evidence.
    lastSettled = undefined;
    read.clear();
    update(() => {
      setUrl(at); setUnsupported(false); setLink({ is: "connecting" }); setRestarted(false); setStranger(undefined);
      setNetwork(undefined); setAgentBeacon(undefined); setTransport(undefined); setRuns(runsOf({})); setStatus(undefined); setState(undefined);
      setLight(undefined); setRound(undefined); setSeen([]); setPace(SETTLES);
      setSavedExit(undefined); setExitProblem(undefined);
    });
    try { node = new Node(at); } catch (e) { setLink({ is: "down", why: said(e) }); return; }
    let first: First | undefined = { status: responseOf<Status>(node, "/status"), state: node.state() };
    // The module is needed for all that follows. What fails here is asked again below, and said there.
    for (const x of [first.status, first.state, checker()]) x.catch(() => undefined);
    // Whoever serves this page chooses its node too, so a pin of that one protects nobody from them: a new network there is taken, and said.
    const ours = node.url === new Node(HOME).url || new URL(node.url).origin === location.origin;
    /** Another network came to this page's own server while the page was open. The page of now goes with it. */
    const replaced = async () => ours && n !== undefined && await node.network().then(v => (v as Partial<Network>).anchor !== undefined && (v as Partial<Network>).anchor !== n!.anchor, () => false);
    // Rarer each time, for a node may have no socket at all. The poll below goes on without one.
    let reconnect: ReturnType<typeof setTimeout> | undefined, pause = 5_000;
    const retry = () => {
      if (mine !== run || reconnect !== undefined) return;
      reconnect = setTimeout(() => { reconnect = undefined; listen(); }, pause);
      pause = Math.min(2 * pause, 300_000);
    };
    const listen = () => {
      if (mine !== run || socket || reconnect !== undefined) return;
      let ws: WebSocket;
      try { ws = new WebSocket(node.url.replace(/^http/, "ws") + "/ws"); }
      catch { retry(); return; }
      socket = ws;
      ws.onopen = () => { pause = 5_000; };
      ws.onmessage = ({ data }) => {
        if (mine !== run || socket !== ws) return;
        let e: { event: string; seq?: number; detail?: string } | null;
        try { e = JSON.parse(String(data)); } catch { return; }
        if (!e?.event) return;
        if (e.event === "batch_certified") note(`The ${status()?.producers ? "producers" : "committee"} certified batch ${e.seq}`, e.seq);
        else if (e.event === "watchtower_alert") note(`Watchtower: ${e.detail}`);
        wake?.();
      };
      ws.onerror = () => ws.close();
      ws.onclose = () => {
        if (socket !== ws) return;
        socket = undefined;
        retry();
      };
    };
    stopListening = () => {
      clearTimeout(reconnect);
      socket?.close();
      wake?.();
    };
    while (mine === run) {
      try {
        if (!n) {
          // This page and the wallet in it go on asking the address the user gave, which may be a gateway, whatever the node calls itself.
          const raw = await node.network();
          if (mine !== run) return;
          setUnsupported(settlementMethod(raw) === "unsupported");
          const got = networkOf({ ...raw, rpc: reachable(String(raw.rpc), node.url), sequencer: node.url }), known = pins()[node.url];
          if (known !== undefined && known !== got.anchor && ours) localStorage.setItem(RESTARTED + got.vault, "1");
          else if (known !== undefined && known !== got.anchor) { setStranger(got.anchor); setLink({ is: "down", why: "This address served another network before. Its vault and committee are not the ones this page pinned." }); return; }
          localStorage.setItem(PINS, JSON.stringify({ ...pins(), [node.url]: got.anchor }));
          localStorage.setItem(LAST_NET + node.url, JSON.stringify(got));
          setRuns(runsOf(raw));
          setAgentBeacon(parseAgentBeacon(raw.agentBeacon));
          setRestarted(ours && localStorage.getItem(RESTARTED + got.vault) !== null);
          const tx = await transportStatus(node.url, got.relays, got.onionGateway, { vault: got.vault, anchor: got.anchor });
          if (mine !== run) return;
          setTransport(tx);
          setNetwork(n = tx.mode === "onion" && tx.gateway !== got.sequencer ? { ...got, onionGateway: tx.gateway } : got);
        }
        const begins = first; first = undefined;
        await look(node, mine, n, begins);
        if (mine === run) setLink({ is: "up" });
      } catch (e) {
        if (!n) {
          // A retry must read a fresh pair with its /network. A saved pin is for recovery only.
          first = undefined;
          // If every network node is down, restore the last pinned Network descriptor from this
          // browser so the frozen-vault exit door (#/you/escape) can still talk directly to Solana RPC.
          try {
            const raw = localStorage.getItem(LAST_NET + node.url);
            if (raw) {
              const cached = readNetwork(JSON.parse(raw));
              if (mine === run && pins()[node.url] === cached.anchor) {
                if (!network()) setNetwork(cached);
                void exitFile(cached).then(file => {
                  if (mine === run && file && file.seq > (savedExit() ?? 0)) setSavedExit(file.seq);
                }, () => undefined);
              }
            }
          } catch {}
        }
        if (mine === run) setLink({ is: "down", why: said(e) });
      }
      if (mine === run && (link().is === "down" || light()?.hasOwnProperty("error")) && await replaced() && mine === run) { location.reload(); return; }
      // A header that this page cannot read, where the server has a newer page: the one that is open is of the release before. The newer one finds nothing newer, so this happens once.
      if (mine === run && light()?.hasOwnProperty("error") && await renewed() && mine === run) { location.reload(); return; }
      if (mine !== run) break;
      // By relays each look sends and brings half a megabyte, whatever it is.
      const hidden = await behindRelays(node.url).catch(() => true);
      if (mine !== run) break;
      if (n && !hidden) listen();
      await new Promise<void>(r => { const t = setTimeout(r, document.visibilityState === "visible" ? hidden ? 6_000 : 1_500 : 10_000); wake = () => { clearTimeout(t); r(); }; });
    }
  }

  void follow(url());
  void places().then(setNetworks, () => undefined);
  return {
    /** What this network has, and the networks of this site. */
    runs, networks, unsupported,
    /** The network of this site, other than this one, that has `what`. */
    other: (what: keyof Runs) => networks().find(p => p.url !== url() && p.runs[what]),
    /** The network of this site whose vault's name begins with `tag`, as a link has it. `null` where there is none now: it is of another site, or was replaced by a new vault. */
    placed: (tag: string): Place | null => networks().find(p => p.vault.startsWith(tag)) ?? null,
    /** Go to another network of this site, which has a page of its own. */
    go(to: string, hash = location.hash) {
      const page = pageOf(to) ?? PLACE;
      localStorage.setItem(NODE, to);
      if (page === PLACE) { location.hash = hash; location.reload(); } else location.assign(page + hash);
    },
    /** Whether Solana has settled batch `seq`, and about how many seconds are left if not. */
    settles(seq: number): { done: boolean; seconds: number } { const v = status()?.vault?.seq ?? 0; return { done: v > seq, seconds: Math.max(1, seq - v + 1) * pace() }; },
    /** Who makes the batches, where that is not one sequencer. */
    producers: () => status()?.producers ?? undefined,
    url, link, network, agentBeacon, transport, status, state, light, seen, stranger, restarted, round, batch, savedExit, exitProblem,
    /** This browser has an account on the new network. */
    arrived() { localStorage.removeItem(RESTARTED + network()?.vault); setRestarted(false); },
    node: () => new Node(url()),
    /** Read another node from now on. */
    use(text: string) { const at = baseUrl(text, "node's address"); localStorage.setItem(NODE, at); void follow(at); },
    /** Pin the network that is at this address now. */
    accept() { const all = pins(); delete all[new Node(url()).url]; localStorage.setItem(PINS, JSON.stringify(all)); void follow(url()); },
    retry() { void follow(url()); },
  };
}
export type Chain = ReturnType<typeof createChain>;

export async function asked<T>(node: Node, path: string): Promise<T> {
  return (await responseOf<T>(node, path)).value;
}

async function responseOf<T>(node: Node, path: string) {
  let r: Response;
  try { r = await fetch(node.url + path, { cache: "no-store", credentials: "omit", signal: AbortSignal.timeout(20_000) }); } catch { throw new Error("The node does not answer."); }
  const v = await r.json().catch(() => undefined) as { ok?: T; error?: string } | undefined;
  if (v?.ok === undefined) throw new Error("The node: " + (v?.error ?? "HTTP " + r.status));
  return { value: v.ok, headers: r.headers };
}
