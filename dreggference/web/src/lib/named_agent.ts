// SPDX-License-Identifier: AGPL-3.0-or-later
import { sha256 } from "@noble/hashes/sha2.js";
import { isSlotName, OPERATIONS, RIGHTS, why } from "../../wallet-ext/src/name-tree.ts";
import type { Agent } from "../../wallet-ext/src/node.ts";
import { hex, units } from "../../wallet-ext/src/wire.ts";
import type { Chain } from "../chain";
import type { Session } from "../session";
import { observationWords } from "./agent_brain.ts";
import { agentReady, letterOf, letterTag } from "./agent_actions.ts";
import { checkNameReceipt, current } from "./name_comparison.ts";
import { parseNameLocator } from "./zooko_resolver.ts";

type Open = (chain: Chain, address: string, mind: string, floor: number) => Promise<{ agent: Agent; seq: number; digest: string }>;

export function agentPath(input: string) {
  const a = parseNameLocator(input);
  if (a.kind === "GlobalHandle") return a.handle;
  if (a.kind === "ScopedPublic" && a.owner.length < 64) {
    const rest = a.slot === "agent" ? a.path.slice(0, -1) : a.path;
    if (rest.length <= 16 && !rest.some(isSlotName)) return [a.owner, ...rest].join("/");
  }
  throw new Error("Use a public @handle or @handle/team/agent.");
}

function tip(chain: Chain) {
  const t = chain.light(), state = chain.state(), runs = chain.runs();
  if (!runs.names || !runs.agents || !runs.proved || chain.link().is !== "up" ||
      !state?.l1Proved || !t || "error" in t || t.postState !== state.commitment ||
      !Number.isSafeInteger(Number(t.seq)) || Number(t.seq) < 0 || String(Number(t.seq) + 1) !== state.batches)
    throw new Error("Wait for a checked batch on a proof network with names and agents.");
  return t;
}

const key = /^(?!0{64}$)[0-9a-f]{64}$/;

/** Read the explicit /agent slot through the wallet's normal contact checks.
 * A receipt alone says nothing about the account now at that address. */
export async function findAgent(chain: Chain, session: Session, open: Open, input: string, floor = 0) {
  const name = agentPath(input), route = "@" + name + "/agent";
  const network = chain.network(), url = chain.url(), start = tip(chain);
  const deployment = pin(network);
  function ensure() {
    if (!network || network !== chain.network() || url !== chain.url() || deployment !== pin(chain.network()))
      throw new Error("Network changed. Check the name again.");
  }
  ensure();
  const got = await session.resolve(route);
  ensure();
  if (got.kind === "Ended") throw new Error(why(got.names, got.ended));
  if (got.kind === "PhishingShadowRefusal") throw new Error("This name conflicts with a saved contact.");
  if (got.kind !== "Lookup" || !got.of || got.of.via !== "DirectoryName" || got.of.name !== name ||
      got.of.slot !== "agent" || got.of.warning || !got.of.root || !key.test(got.of.root) ||
      !got.of.receipt?.bytes.length || got.of.end?.slot !== "agent")
    throw new Error("This path has no verified agent slot.");
  const receipt = { batch: got.of.receipt.batch, bytes: got.of.receipt.bytes.slice() };
  const reading = await checkNameReceipt(chain, session, receipt.bytes, () => true);
  ensure();
  current(chain, reading, reading);
  const { of: r, seq } = reading;
  if (String(seq) !== receipt.batch || seq < Math.max(floor, Number(start.seq)) ||
      (Number(start.seq) === seq && reading.state !== start.postState))
    throw new Error("The name receipt is behind the checked batch or on a different branch.");
  const p = r.place, end = r.end, found = got.of.end;
  if (!network || !("handle" in r.name) || "origin" in r.name ||
      [r.name.handle, ...r.path].join("/") !== name || r.slot !== "agent" || r.ended ||
      !p || p.owner !== got.of.owner || p.sequence !== got.of.changes || !key.test(p.owner) ||
      p.key !== got.of.place?.key || p.authority !== got.of.place.authority || p.expiry !== got.of.place.expiry ||
      end?.slot !== "agent" || !key.test(end.agent) ||
      !p.slots.some(s => s.slot === "agent" && s.agent === end.agent && s.verifier === end.verifier &&
        s.operations === end.operations && s.allowed === end.allowed) ||
      end.agent !== found.agent || end.verifier !== found.verifier || end.operations !== found.operations ||
      end.allowed !== found.allowed || !/^[0-9a-f]{100}$/.test(end.verifier))
    throw new Error("The checked directory receipt does not match this name and agent.");
  // The handle has the lease. A scoped child can have zero expiry.
  // Check the complete grant chain again at send time, even when a renewed
  // delegation ends at the same address with exactly the same rights.
  const parents = r.mounts ?? [];
  if (parents.length !== r.path.length || (parents[0]?.owner ?? p.owner) !== got.of.root ||
      parents.some((m, i) => m.segment !== r.path[i] || m.child !== (parents[i + 1]?.owner ?? p.owner)))
    throw new Error("The receipt must show each delegation from the public name. Refresh the site and check again.");
  const expiry = parents[0]?.expiry ?? p.expiry;
  if (BigInt(expiry) <= BigInt(r.directorySlot)) throw new Error("The name lease has expired.");
  const grants = parents.map(m => [m.key, m.owner, m.sequence, m.expiry, m.authority, m.segment, m.child, m.path, m.operations]);
  const authority = BigInt(p.authority);
  const allowed = authority & RIGHTS.agent ? authority & BigInt(end.operations) & OPERATIONS : 0n;
  if (allowed === 0n || String(allowed) !== end.allowed) throw new Error("The directory does not permit this route.");
  if (!agentReady(chain, end.agent)) throw new Error("No proof policy for this agent.");
  const opened = await open(chain, end.agent, end.verifier, seq);
  ensure();
  current(chain, reading, reading);
  const a = opened.agent;
  if (!Number.isSafeInteger(opened.seq) || opened.seq < Math.max(seq, Number(tip(chain).seq)) ||
      (opened.seq === seq && opened.digest !== r.header) || !agentReady(chain, end.agent) ||
      a.address !== end.agent || (a.mind.is !== "reflex" && a.mind.is !== "brain") || a.mind.digest !== end.verifier || a.next_mind)
    throw new Error("The agent or its program changed. Check the name again.");
  const brain = a.mind.is === "brain";
  const installed = brain ? { pin: chain.agentBrainPin(), shape: chain.agentBrainShape() } : undefined;
  if (a.mind.is === "brain") {
    const rows = chain.state()?.agents?.filter(row => row.address === a.address);
    const summary = rows?.length === 1 ? rows[0]?.mind : undefined;
    if (!installed?.pin || !installed.shape || a.mind.name !== null || a.mind.key !== installed.pin + "00".repeat(18) ||
        summary?.is !== "brain" || summary.key !== a.mind.key || summary.digest !== end.verifier ||
        summary.determinism !== "checked_unique" || summary.obs_scope !== "summary_and_first_letter" ||
        a.words < 3)
      throw new Error("Only the installed threshold rebalancer can receive an observation here.");
  }
  const fee = BigInt(a.least_fee);
  if (fee < 0n || fee >= 1n << 62n) throw new Error("Agent fee outside the account limit.");
  const identity = JSON.stringify([deployment, route, got.of.root, grants, p.key, p.owner, p.sequence, p.expiry, p.authority,
    end.agent, end.verifier, end.operations, end.allowed, a.terms, a.least_fee, a.room, a.words, ...(installed ? [installed.pin, installed.shape] : [])]);
  return { route, network, url, receipt, identity, deployment, agent: a, installed, rules: a.mind.is === "reflex" ? a.mind.rules : [], seq: opened.seq, fee,
    root: got.of.root, owner: p.owner, expiry, unrestricted: allowed === OPERATIONS };
}

export type Destination = Awaited<ReturnType<typeof findAgent>>;

function pin(n: ReturnType<Chain["network"]>) {
  return JSON.stringify([n?.vault, n?.instance, n?.anchor, n?.sequencer, n?.chain, n?.bridge]);
}

// A consistency check, not a signature. Never import a URL, a letter, a
// wallet identity or signing instructions from a shared invitation.
const checksum = (...fields: unknown[]) => hex(sha256(new TextEncoder().encode(JSON.stringify(["named-agent/v1", ...fields]))));
export function invitation(d: Destination) {
  return ["v1", checksum(d.deployment), d.seq, checksum(d.seq, d.identity), d.route].join("/");
}

export function readInvitation(path: string) {
  if (path.length > 1200) return;
  const [version, network, batch, target, ...labels] = path.split("/");
  const floor = Number(batch), route = labels.join("/");
  if (version !== "v1" || !network || !key.test(network) || !Number.isSafeInteger(floor) ||
      floor < 0 || String(floor) !== batch || !target || !key.test(target)) return;
  try {
    if ("@" + agentPath(route) + "/agent" === route) return { network, floor, target, route };
  } catch { /* never echo unrecognized input */ }
}

export async function followInvitation(chain: Chain, session: Session, open: Open, path: string) {
  const link = readInvitation(path);
  if (!link) throw new Error("Invalid agent invitation.");
  if (!chain.network() || checksum(pin(chain.network())) !== link.network)
    throw new Error("This invitation is for a different network. Check your connection.");
  const now = await findAgent(chain, session, open, link.route, link.floor);
  if (checksum(link.floor, now.identity) !== link.target)
    throw new Error("This invitation no longer matches the name, agent or terms. Ask for a fresh link.");
  return now;
}

function canWrite(chain: Chain, session: Session, d: Destination, words: readonly bigint[]) {
  const owner = session.me()?.address;
  if (!owner || session.elsewhere() || chain.network() !== d.network || chain.url() !== d.url || !agentReady(chain, d.agent.address))
    throw new Error("Open your wallet on the same proof network and check the name again.");
  if (d.installed && (chain.agentBrainPin() !== d.installed.pin || chain.agentBrainShape() !== d.installed.shape))
    throw new Error("The installed rebalancer changed. Check the name again.");
  // The directory defines no correspondence between a letter tag and a permission bit.
  if (!d.unrestricted) throw new Error("This path restricts operations. It has no explicit permission for public mail.");
  if (d.agent.inbox.length >= d.agent.room) throw new Error("The agent’s inbox is full.");
  if (words.length > d.agent.words) throw new Error("The letter exceeds this agent’s word limit.");
  return { owner, ledger: session.ledger() };
}

export function reviewLetter(chain: Chain, session: Session, d: Destination, tag: string, amount: string, text: string, observation?: string) {
  const t = letterTag(tag), n = units(amount, 9);
  if (t === undefined || n === undefined) throw new Error("Enter a whole tag and a SOL request with up to nine decimal places.");
  if (/[\p{Cs}\u0000]/u.test(text)) throw new Error("Remove invalid characters or zero bytes from the letter.");
  if (d.installed && (t !== 1n || text || observation === undefined)) throw new Error("A rebalancer requires a public observation and tag 1.");
  if (!d.installed && observation !== undefined) throw new Error("This program takes an ordinary letter.");
  const words = Object.freeze(d.installed ? observationWords(observation!, n) : letterOf(n, text, t));
  return { ...canWrite(chain, session, d, words), d, words, text };
}

export type Letter = ReturnType<typeof reviewLetter>;

export async function sendLetter(chain: Chain, session: Session, open: Open, review: Letter, current: () => boolean) {
  const { owner, ledger, d, words } = review;
  function check(dest: Destination) {
    const now = canWrite(chain, session, dest, words);
    if (!current() || now.ledger !== ledger || now.owner !== owner || dest.identity !== d.identity ||
        dest.network !== d.network || dest.url !== d.url)
      throw new Error("The wallet, name or agent changed. Review a new letter.");
  }
  check(d);
  const fresh = await findAgent(chain, session, open, d.route, d.seq);
  check(fresh);
  const entry = await session.actEntry(l => {
    check(fresh);
    if (l !== ledger) throw new Error("Wallet changed before sending.");
    return l.mail(d.agent.address, [...words], d.fee);
  });
  return { fresh, entry };
}
