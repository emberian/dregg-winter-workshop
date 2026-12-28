// SPDX-License-Identifier: AGPL-3.0-or-later
import type { Agent, AgentBeacon, AgentLetter, NodeAccount } from "../../wallet-ext/src/node.ts";
import { stepChain as chain, stepWord as block } from "../../wallet-ext/src/polytope.ts";
import { settlementMethod, snapshotMethod } from "../../wallet-ext/src/readiness.ts";
import { address32, hex, Reader, unhex } from "../../wallet-ext/src/wire.ts";
import type { Chain, Light } from "../chain";
import { agentProof, describeAgentBeacon } from "./agent_proof.ts";
import { type Instruction, reflexView } from "./agent_reflex_view.ts";
import { copyRules } from "./reflex_copy.ts";
import { encodeBrainTermsHex, encodeMindVkHex, rebalancerPin } from "./agent_brain.ts";
import { brainProgram, reflexProgram } from "./reflex_home.ts";

type PublicAgent = Agent & { terms_hex: string; agent_hex: string; pays_for_brains: null };
type Opening = { agent: PublicAgent; account: NodeAccount & { key_hex: string; commitment_hex: string } };
type Shown = { seq: string; nonce: string | null; asset: string; tokens: string; lamports: string;
  commitment: string | null; under: string | null };
type Header = { instance: string; seq: string; postState: string; digest: string };
const KEY = /^(?!0{64}$)[0-9a-f]{64}$/;
const ZERO = block();
const wide = (root: Uint8Array) => hex(root) + "00".repeat(18);

function check(ok: unknown): asserts ok {
  if (!ok) throw new Error("The agent does not match its certified account opening.");
}

// Match the node's agent::does summaries too. Write payloads live only in the bytes.
function summary(action: Instruction) {
  if (action.kind === "wake") return `wake up ${action.after} slots later`;
  const who = action.to === null ? "whoever wrote" : address32(action.to);
  const n = action.fromWord ? `the lamports in word ${action.n} of the letter` : `${action.n} lamports`;
  if (action.kind === "write") return `write to ${who} with ${n}`;
  return `pay ${who} ${n}` + (action.kind === "send" ? " on Solana" : "");
}

type Installation = { pin: string; shape: string };

/** Reconstruct the exact SOL-only program before checking its account opening. */

function program(a: PublicAgent, shape: string, beacon: AgentBeacon, installed?: Installation) {
  if (a.mind.is === "brain") {
    // The opening endpoint returns agent::shown without the operational
    // annotations of /state. Bind the actual key and code, never a label.
    check(installed && installed.shape !== shape && installed.pin !== shape && a.mind.name === null &&
      a.mind.key === installed.pin + "00".repeat(18) && a.agent_hex.length <= 262144 && a.terms_hex.length <= 2048);
    const mindHex = encodeMindVkHex(installed.pin);
    check(a.agent_hex.startsWith(mindHex));
    const t = new Reader(a.terms_hex);
    const expected = encodeBrainTermsHex({
      least: t.u64(), reserve: t.u64(), epochCap: t.u64(), epochSlots: t.u64(), bounty: t.u64(),
      room: t.u64(), words: t.u64(), lapse: t.u64(), delay: t.u64(), assetCaps: [], beacon,
    });
    check(expected === a.terms_hex && a.words >= 3 && a.room > 0);
    return { ...brainProgram(expected, installed.pin, installed.shape), mindHex, memory: a.episodes === "0" ? 0 : 2 };
  }
  const view = reflexView(a);
  if (!view?.simple || a.mind.is !== "reflex") throw new Error("Only simple lamport reflexes can be checked here.");
  // Re-encode the whole program with the builder, including delay and beacon.
  copyRules(a, beacon);
  check(Array.isArray(a.mind.rules));
  for (const [i, rule] of view.rules.entries()) {
    const row = a.mind.rules[i]!;
    check(Array.isArray(row.does) && rule.actions.every((act, j) => row.does[j] === summary(act)));
  }
  const reflex = reflexProgram(a.terms_hex, view.mindHex, shape);
  return { ...reflex, mindHex: view.mindHex, memory: reflex.ruleCount };
}

function checkAgent(a: PublicAgent, shown: Shown, expectedMind: string, shape: string, beacon: AgentBeacon,
    slot: bigint, installed?: Installation) {
  const { mind, terms, vk, mindHex, memory: expectedMemory } = program(a, shape, beacon, installed);
  check(wide(mind) === expectedMind && a.mind.digest === expectedMind && wide(terms) === a.terms && hex(vk) === shown.under);
  check(describeAgentBeacon(a.beacon, beacon)?.matchesNetwork && a.beacon?.holders === undefined);
  const t = new Reader(a.terms_hex);
  for (const x of [a.least_fee, a.reserve, a.epoch_cap, a.epoch_slots, a.bounty]) check(String(t.u64()) === x);
  check(Number(t.u64()) === a.room && Number(t.u64()) === a.words && String(t.u64()) === a.lapse);
  check(a.epoch === String((slot + 1n) / BigInt(a.epoch_slots)));
  check(a.next_mind === null && a.pays_for_brains === null);
  for (const xs of [a.asset_treasury, a.asset_dues, a.soon_ports]) check(Array.isArray(xs) && !xs.length);
  // Agent::to_bytes after the mind. Read all u64s losslessly, including
  // the cut budget and places that the human-readable JSON leaves out.
  const r = new Reader(a.agent_hex);
  r.take(mindHex.length / 2);
  function number(text: string) {
    const n = r.u64();
    check(String(n) === text);
    return n;
  }
  function vector<T>(items: T[], limit: number, entry: (item: T) => Uint8Array) {
    check(Array.isArray(items) && items.length <= limit && r.u64() === BigInt(items.length));
    return chain(...items.map(entry));
  }
  function key(address: string) {
    check(r.hex(32) === address && r.hex(18) === "00".repeat(18));
    return unhex(address);
  }
  function letter(l: AgentLetter) {
    const from = key(l.from), words = vector(l.words, a.words, w => block(number(w)));
    return chain(from, block(0, 0, 0, number(l.fee)), words);
  }
  check(a.memory.length === expectedMemory);
  const memory = vector(a.memory, 8, w => block(number(w))), episodes = number(a.episodes);
  const inbox = vector(a.inbox, a.room, letter);
  const fees = a.inbox.reduce((sum, l) => sum + BigInt(l.fee), 0n);
  const c = a.cut;
  check(r.u64() === (c === null ? 0n : 1n));
  let cut: Uint8Array = ZERO, reward = 0n;
  if (c !== null) {
    const at = number(c.slot), letters = vector(c.letters, a.room, letter);
    check(typeof c.woke === "boolean" && r.u64() === BigInt(c.woke));
    reward = number(c.reward);
    const budget = r.u64(), places = r.u64();
    check(r.u64() === 0n && r.u64() === 0n);
    cut = chain(block(at, BigInt(c.woke), reward, budget), block(places, r.u64()), letters, ZERO);
  }
  check(a.draw_slot === (c ? String(BigInt(c.slot) + 1n) : null));
  const treasury = number(a.treasury), epoch = number(a.spent_epoch), spent = number(a.spent);
  check(r.u64() === (a.wake_at === null ? 0n : 1n));
  const wake = a.wake_at === null ? ZERO : block(1, number(a.wake_at));
  let held = treasury + fees + reward;
  const dues = vector(a.dues, a.room, d => {
    const to = key(d.to), amount = number(d.lamports), kind = r.u64();
    check(d.ask === null && kind <= 2n && d.way === ["here", "above", "letter"][Number(kind)]);
    held += amount;
    let payload: Uint8Array = ZERO;
    if (kind === 2n) {
      check(d.words !== null);
      payload = vector(d.words, 16, w => {
        const n = r.u64();
        check(Number.isSafeInteger(w) && BigInt(w) === n);
        return block(n);
      });
    } else check(d.words === null);
    return chain(block(kind, amount, number(d.last_slot)), to, ZERO, payload);
  });
  check(r.u64() === 0n && r.u64() === 0n && r.u64() === 0n && !r.left);
  // agent/digest.rs Agent::blocks, with no pending mind or asset balances.
  const root = chain(block(0x2f5447412f515353n, 3), block(treasury, epoch, spent, episodes),
    block(a.inbox.length, fees, a.dues.length), wake, mind, memory, inbox, cut, dues, ZERO, ZERO);
  check(shown.commitment === wide(root) && shown.lamports === String(held) && a.held === shown.lamports);
  // The node's operational hints and previous episode aren't in Agent::blocks.
  return { ...a, next: null, last: null };
}

/** A certified snapshot at or after the route lookup. This does not establish L1 settlement. */
export async function verifiedAgent(chain: Chain, addressHex: string, expectedMindHex: string, minimumSeq: number):
    Promise<{ agent: Agent; seq: number; digest: string }> {
  if (typeof addressHex !== "string" || !KEY.test(addressHex) || typeof expectedMindHex !== "string" ||
      !/^[0-9a-f]{64}0{36}$/.test(expectedMindHex) || !Number.isSafeInteger(minimumSeq) || minimumSeq < 0)
    throw new Error("Invalid agent address, mind or lookup batch.");
  const network = chain.network(), url = chain.url(), node = chain.node(), beacon = chain.agentBeacon();
  function current() {
    const state = chain.state(), tip = chain.light();
    if (!network || network !== chain.network() || url !== chain.url() || chain.link().is !== "up" ||
        !state || !tip || "error" in tip || tip.postState !== state.commitment || BigInt(tip.seq) + 1n !== BigInt(state.batches) ||
        snapshotMethod(network, chain.status(), state) !== "proof" || !agentProof(state, addressHex))
      throw new Error("Wait for a checked network snapshot with a proof policy for this agent.");
    return tip;
  }
  const start = current();
  if (!network || !beacon) throw new Error("Missing agent network information.");
  const { asked, checker } = await import("../chain");
  const [raw, reply, core] = await Promise.all([node.network(), asked<Opening | null>(node, "/light/agent/" + addressHex), checker()]);
  const tip = current(), shape = raw.agentShape;
  if ((["vault", "chain", "instance", "anchor", "bridge"] as const).some(k => raw[k] !== network[k]) ||
      raw.agents !== true || raw.programCalls !== true || raw.settledBy !== "proof" || raw.l1Proved !== true ||
      settlementMethod(raw) !== "proof" || typeof shape !== "string" || !KEY.test(shape) ||
      !describeAgentBeacon(raw.agentBeacon as AgentBeacon, beacon)?.matchesNetwork)
    throw new Error("This network does not confirm the agent proof program.");
  const account = reply?.account, opening = account?.escape?.self;
  if (!reply || !account || !opening || account.key_hex !== addressHex || reply.agent.address !== addressHex)
    throw new Error("Missing the requested agent opening.");
  let installed: Installation | undefined;
  if (reply.agent.mind.is === "brain") {
    const pin = rebalancerPin(raw), brainShape = chain.agentBrainShape();
    if (!pin || !brainShape || raw.agentBrainShape !== brainShape || pin !== chain.agentBrainPin())
      throw new Error("The installed rebalancer changed. Check the network and name again.");
    installed = { pin, shape: brainShape };
  }
  const bytes = unhex(account.package_hex), anchor = network.anchor;
  const header = core.call<Header>({ verifyLight: { anchor } }, bytes);
  const shown = core.call<Shown>({ verifyAccount: { anchor, account: { address: addressHex, opening, held: null } } }, bytes);
  return matchAgentOpening(reply, header, shown, { vault: network.vault, shape, beacon, addressHex, expectedMindHex, minimumSeq, installed }, [start, tip]);
}

/** Bind the two WASM results to the route, checked page heads and node rendering.
 * Supply only the header and account verified from this reply's package and opening. */
export function matchAgentOpening(reply: Opening, header: Header, shown: Shown, route: {
  vault: string; shape: string; installed?: Installation | undefined; beacon: AgentBeacon; addressHex: string; expectedMindHex: string; minimumSeq: number;
}, heads: readonly Pick<Light, "postState" | "seq">[]) {
  const { vault, shape, beacon, addressHex, expectedMindHex, minimumSeq } = route;
  const { account, agent } = reply, opening = account.escape.self;
  check(account.key_hex === addressHex && agent.address === addressHex && opening);
  const seq = Number(header.seq);
  check(header.instance === vault && Number.isSafeInteger(seq) && seq >= minimumSeq);
  for (const head of heads) {
    check(seq >= Number(head.seq) && (header.seq !== head.seq || header.postState === head.postState));
  }
  check(header.seq === shown.seq && account.seq === shown.seq && shown.nonce !== null && shown.nonce === account.nonce);
  check(shown.asset === "0" && shown.tokens === "0" && account.lamports === shown.lamports &&
    shown.commitment !== null && shown.commitment.slice(0, 64) === account.commitment_hex);
  // wind_out::account_at authenticates the slot and the record under this header.
  const r = new Reader(opening);
  check(r.u8() === 0); // SELF
  r.take(64 + 16); // done/registry roots, vault and fees
  const slot = r.u64();
  r.take(8 + 64); // bond, account key and verifier
  check(r.u64() === 5n); // TAG_PLAIN, no replaceable floor
  return { agent: checkAgent(agent, shown, expectedMindHex, shape, beacon, slot, route.installed), seq, digest: header.digest };
}
