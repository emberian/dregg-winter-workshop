// SPDX-License-Identifier: AGPL-3.0-or-later
import { type Agent, type AgentAct, type AgentLetter, type NodeState, U64, Unconfirmed } from "../../wallet-ext/src/node.ts";
import { sameDeployment, snapshotMethod } from "../../wallet-ext/src/readiness.ts";
import { units } from "../../wallet-ext/src/wire.ts";
import type { Chain } from "../chain";
import type { Session } from "../session";
import { agentProof } from "./agent_proof.ts";
import { dueWords, reflexView } from "./agent_reflex_view.ts";
import { actionMethod } from "./settlement.ts";

export const TEXT = 112;
const MAX = (1n << 64n) - 1n;

export function letterTag(text: string) {
  if (/^\d{1,20}$/.test(text.trim())) {
    const n = BigInt(text);
    if (n <= MAX) return n;
  }
}

/** Tag, request, then UTF-8 packed eight bytes per little-endian word. */
export function letterOf(lamports: bigint, text: string, tag = 1n): bigint[] {
  if (tag < 0n || tag > MAX || lamports < 0n || lamports > MAX) throw new Error("Letter word out of range.");
  const b = new TextEncoder().encode(text), words = [tag, lamports];
  if (b.length > TEXT) throw new Error(`The network reads ${TEXT} bytes of text, and this has ${b.length}.`);
  for (let at = 0; at < b.length; at += 8) words.push(b.slice(at, at + 8).reduceRight((n, x) => n << 8n | BigInt(x), 0n));
  return words;
}

export function readLetter(l: AgentLetter) {
  const [tag, asks, ...rest] = l.words.map(BigInt);
  if (tag === undefined || asks === undefined) return;
  const b = rest.flatMap(w => Array.from({ length: 8 }, (_, i) => Number(w >> BigInt(8 * i) & 255n)));
  while (b.length && b.at(-1) === 0) b.pop();
  try {
    return { tag, asks, text: new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(new Uint8Array(b)) };
  } catch { return; } // binary program message
}

export function answers(letters: readonly AgentLetter[], done: readonly AgentAct[], refused: readonly AgentAct[], liked?: readonly number[]): ("paid" | "refused" | "nothing")[] {
  const left = { paid: [...done], refused: [...refused] };
  return letters.map((l, place) => {
    if (l.words[0] !== "1" || (liked && !liked.includes(place))) return "nothing";
    const asks = readLetter(l)?.asks;
    for (const what of ["paid", "refused"] as const) {
      const i = left[what].findIndex(a => a.is === "pay" && a.to === l.from && BigInt(a.lamports) === asks);
      if (i >= 0) { left[what].splice(i, 1); return what; }
    }
    return "nothing";
  });
}

/** Only the built-in letter model returns grant positions. A reflex can pay
 * a fixed recipient, send, write or wake, even for tag 1. */
export function grantResults(mind: Agent["mind"], e: NonNullable<Agent["last"]>) {
  if (mind.is === "brain" && mind.name === "letters" && e.proof_bytes > 0)
    return answers(e.letters, e.done, e.refused, e.places);
}

export function agentReady(chain: Chain, address: string) {
  return chain.runs().agents && chain.runs().proved && chain.status()?.settled_by === "proof" &&
    agentProof(chain.state(), address) && actionMethod(chain) === "proof";
}

export function reviewDeposit(chain: Chain, session: Session, agent: Agent, input: string) {
  const lamports = units(input, 9);
  if (!lamports || lamports >= 1n << 62n) throw new Error("Enter a positive SOL amount within the account limit.");
  const owner = session.me()?.address, network = chain.network();
  if (!owner || session.elsewhere() || !network || !agentReady(chain, agent.address))
    throw new Error("Open your wallet on this agent’s proof network before funding.");
  return { owner, network, address: agent.address, mind: agent.mind.digest, lamports };
}

export type Deposit = ReturnType<typeof reviewDeposit>;

/** Only the separate confirmation button calls this. Never open or top up
 * an account here. Ledger checks and signs the Fund deed for this amount. */
export async function confirmDeposit(chain: Chain, session: Session, review: Deposit) {
  const { address, lamports, owner, network, mind } = review;
  const agent = chain.state()?.agents?.find(a => a.address === address);
  if (!agent || agent.mind.digest !== mind || session.me()?.address !== owner || session.elsewhere() ||
      !sameDeployment(network, chain.network()) || !agentReady(chain, address))
    throw new Error("Wallet, network or agent changed. Review the deposit again.");
  await session.act(l => l.fundAgent(address, lamports));
}

/** Only Above and Letter can be collected without an account. The latter
 * must fit the receiving agent's Mail leg in the very same transaction. */
export function collectionIssue(state: NodeState, a: Agent, place: number) {
  const d = a.dues[place];
  if (!d || (d.way !== "letter" && d.way !== "above")) return "No public collection at this position.";
  if (!agentProof(state, a.address)) return "Waiting for proof support for this agent.";
  if (d.way === "above") return;
  const target = state.agents?.find(b => b.address === d.to);
  if (!target || !agentProof(state, target.address)) return "The receiving agent has no current proof support.";
  if (a.address === target.address) return "An agent cannot write to itself.";
  if (BigInt(d.lamports) < BigInt(target.least_fee)) return "The letter fee is below the receiver’s minimum.";
  if ((d.words?.length ?? 0) > target.words) return "The letter exceeds the receiver’s word limit.";
  if (target.inbox.length >= target.room) return "The receiving inbox is full. Cut its waiting letters first.";
  const depth = target.beacon?.depth;
  if (depth && depth <= 32 && BigInt(state.slot) + 1n >= (1n << BigInt(depth)) - 1n)
    return "The receiver’s beacon has no draws left.";
}

/** Collect addresses a position, so re-read both agents and compare the
 * displayed due before submitting. Never retry a write at a shifted index. */
export async function collectPublic(chain: Chain, a: Agent, place: number) {
  const network = chain.network(), node = chain.node(), d = a.dues[place];
  if (!network || !d || !agentReady(chain, a.address)) throw new Error("Check the network and agent before collecting.");
  const [state, status] = await Promise.all([node.state(), node.status()]);
  if (!sameDeployment(network, chain.network()) || !agentReady(chain, a.address) ||
      status.settled_by !== "proof" || snapshotMethod(network, status, state) !== "proof")
    throw new Error("The proof network changed. Check the latest batch.");
  const source = state.agents?.find(b => b.address === a.address), current = source?.dues[place];
  const payload = (b: Agent) => dueWords(b.dues[place]!, place, reflexView(b))?.join(" ");
  if (!source || !current || current.way !== d.way || current.to !== d.to || current.lamports !== d.lamports ||
      current.last_slot !== d.last_slot || (d.way === "letter" && (payload(a) === undefined || payload(a) !== payload(source))))
    throw new Error("The outgoing item changed. Check the list again.");
  const issue = collectionIssue(state, source, place);
  if (issue) throw new Error(issue);
  const number = new U64(crypto.getRandomValues(new BigUint64Array(1))[0]!);
  const receipt = await node.submit({ kind: "agent_move", address_hex: a.address, what: { move: "collect", place }, number, with: null });
  if (!Number.isSafeInteger(receipt?.seq) || receipt.seq < 0) throw new Unconfirmed("Missing batch number.");
  return receipt.seq;
}
