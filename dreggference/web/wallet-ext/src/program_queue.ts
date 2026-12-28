// SPDX-License-Identifier: AGPL-3.0-or-later
import type { CleanVault, VaultHead } from "./custody.ts";
import type { Ledger } from "./ledger.ts";
import { type Deployment, type Deployments, type MessageCheck, type MessageStatus, type Node, isLoopbackUrl } from "./node.ts";
import { callMessage, readAccounts, readData } from "./programs.ts";
import { digest50Framed } from "./polytope.ts";
import type { Network } from "./wallet.ts";
import { hex } from "./wire.ts";

const SYSTEM = "00".repeat(32);
const address = (s: string) => /^[0-9a-f]{64}$/.test(s);
const natural = (n: number) => Number.isSafeInteger(n) && n >= 0;
const FEE = 5_000n;

export function queuedCalls(n: Network | undefined, view: Deployments): n is Network & { solana: string } {
  return !!n && view.runs === true && view.queuedCalls === true && isLoopbackUrl(n.rpc) && isLoopbackUrl(n.sequencer)
    && n.proved === true && n.l1Proofs?.room === "custody-span" && !!n.solana && view.lifetime_hex === n.solana.slice(0, 48);
}

export const supported = (version: number) => version === 0 || version === 3;
type Input = { assign: boolean; lamports: string; accounts: string; data: string };
type Instruction = ReturnType<typeof instruction>;

/** The payer and duplicate keys get their effective legacy privileges everywhere. */
export function instruction(n: Network, view: Deployments, d: Deployment, payer: string, input: Input) {
  const program = d.address_hex;
  if (!queuedCalls(n, view) || !supported(d.version) || !address(payer) || !address(program) ||
      program === SYSTEM || program === payer || payer === SYSTEM || n.programs.includes(program) ||
      !view.programs.some(p => p.address_hex === program && p.name_hex === d.name_hex && p.version === d.version))
    throw new Error("This program is unavailable through the local vault.");
  if (!/^[1-9][0-9]{0,15}$/.test(input.lamports) || !natural(Number(input.lamports)))
    throw new Error("Enter a positive whole number of lamports within the browser’s exact range.");
  const amount = BigInt(input.lamports), assign = input.assign;
  const raw = readAccounts(assign ? "payer:ws" : input.accounts, payer);
  if (raw.length >= 128 || raw.some(a => a.address === program && a.writable))
    throw new Error("Use at most 127 accounts and keep the program read only.");
  const accounts = raw.map(({ address }) => ({
    address, signer: address === payer, writable: address === payer || raw.some(a => a.address === address && a.writable),
  }));
  const target = assign ? SYSTEM : program;
  const data = readData(assign ? "01000000" + program : input.data);
  const message = hex(callMessage(n.solana, crypto.getRandomValues(new Uint8Array(8)), payer, target, accounts, data));
  if (message.length > 3584 * 2) throw new Error("This instruction exceeds one vault entry.");
  return { payer, amount, assign, program, target, accounts, data: hex(data), message };
}

function validate(i: Instruction, check: MessageCheck) {
  const allowed = new Set([i.payer, ...i.accounts.map(a => a.address)]);
  if (!check || !natural(check.units) || check.fee !== Number(FEE) || !Array.isArray(check.accounts) ||
      check.accounts[0]?.address !== i.payer || check.accounts.some(a => !allowed.delete(a.address) ||
        !address(a.owner) || !natural(a.lamports) || !/^(?:[a-f0-9]{2})*$/.test(a.data_hex)))
    throw new Error("The node returned inconsistent fees or accounts.");
  const payer = check.accounts[0]!;
  if (i.assign && (payer.owner !== i.program || payer.data_hex !== "" || BigInt(payer.lamports) !== i.amount - FEE))
    throw new Error("Assign would not create the requested fresh account.");
  return check;
}

type Context = { network: Network; node: Node; ledger: Pick<Ledger, "accountAt">; vault: CleanVault; deployed: Deployment };
export async function preflight(c: Context, i: Instruction) {
  const { node, network, deployed, ledger, vault } = c;
  const view = await node.programs();
  if (node.url !== network.sequencer || !queuedCalls(network, view) ||
      !view.programs.some(d => d.address_hex === i.program && d.version === deployed.version && d.name_hex === deployed.name_hex))
    throw new Error("This queue or deployment changed.");
  // accountAt opens this exact address against the committee header.
  // deployed::vk is the first 32 bytes of the framed label, zero-extended
  // to the account's wide key. Its commitment records the executable name.
  const account = await ledger.accountAt(i.program);
  const under = hex(digest50Framed("solana-squared.vk.deployed-program/v1", []).slice(0, 32));
  if (!account || account.under !== under || account.commitment !== deployed.name_hex + "00".repeat(18))
    throw new Error("The wallet could not verify this program’s name at this address.");
  if (i.assign && await ledger.accountAt(i.payer))
    throw new Error("Use a fresh wallet. Assign would give away an existing account.");
  const q = await vault.programEntry(i.payer, i.message.length / 2);
  const total = i.amount + q.fee + q.rent + FEE;
  if (q.balance < total) throw new Error(`The local fee payer needs ${total} lamports including rent and fees.`);
  const result = validate(i, await node.checkMessage(i.message, i.amount));
  return { ...q, total, result, message: i.message, amount: i.amount, program: i.program, payer: i.payer };
}

export type Preview = Awaited<ReturnType<typeof preflight>>;
/** Recheck the same bytes and placement after the user has read them. A
 * fresh nonce, another inbox or a different result needs fresh consent. */
export async function submit(c: Context, i: Instruction, was: Preview, current: () => void, sending: (signature: string) => void) {
  current();
  if (i.message !== was.message || i.amount !== was.amount || i.program !== was.program || i.payer !== was.payer)
    throw new Error("The instruction changed. Review it again.");
  const now = await preflight(c, i);
  current();
  if (now.inbox !== was.inbox || now.inboxSeq !== was.inboxSeq || now.total !== was.total ||
      now.fee !== was.fee || JSON.stringify(now.result) !== JSON.stringify(was.result))
    throw new Error("The queue or preview changed. Review the instruction again.");
  await c.vault.postProgram(was, current, sending);
}

/** Consumption includes paid refunds. The node can tell us that a batch
 * picked up an entry, but only the pinned vault can confirm settlement. */
export function position(entry: bigint, head: VaultHead, status?: MessageStatus) {
  if (BigInt(head.consumedSeq) > entry) return "settled";
  if (head.frozen) return "frozen";
  if (status && natural(status.entry) && BigInt(status.entry) === entry && status.status === "in a batch" &&
      natural(status.taken_through) && status.taken_through > status.entry) return "in a batch";
  return "waiting";
}
