// SPDX-License-Identifier: AGPL-3.0-or-later
import { ClerkRpc } from "../../wallet-ext/src/clerk-rpc.ts";
import type { Keeper } from "../../wallet-ext/src/embedded.ts";
import type { Network } from "../../wallet-ext/src/wallet.ts";
import type { Ran } from "../../webgpu-prover/plan.ts";
import { changed, storedTurn } from "./naming_storage.ts";
import type { Custody, Lookup, LookupTarget, Operation, Person, Request, Response } from "./naming_book.ts";
import type { PhishingShadowRefusal } from "./zooko_resolver.ts";

import type { Exchange } from "./naming_v2.ts";
import { type CheckedReceipt, why } from "../../wallet-ext/src/name-tree.ts";

type Directory = { network: Network; custody?: Custody | { scope: string } };
/** `threads` names the channel that is told when a thread of the directory's module stops. */
export type StartNaming = { port: MessagePort } & ((Directory & { threads: string }) | { stopped: string });
export type Registration = { made: Uint8Array; ran: Ran };
export type WalletRequest = { scope: string; request: Request | null };

function spawn(options: Directory | { stopped: string }) {
  const worker = new Worker(new URL("./naming_worker.ts", import.meta.url), { type: "module" }), threads = "dregg-names-" + crypto.randomUUID();
  const { port1, port2 } = new MessageChannel();
  const rpc = new ClerkRpc(port1, async () => { throw new Error("Unexpected naming callback."); });
  let closed = false;
  // The worker waits for a thread that stopped, and would for good. Whoever asked is told, and the next question starts another.
  const ended = new BroadcastChannel(threads);
  const close = () => { closed = true; ended.close(); worker.terminate(); rpc.close(); };
  ended.onmessage = close;
  worker.onerror = worker.onmessageerror = close;
  try { worker.postMessage({ ...options, ...("stopped" in options ? {} : { threads }), port: port2 } as StartNaming, [port2]); }
  catch (error) { close(); throw error; }
  return { rpc, close, closed: () => closed };
}

/** Called only by Cipherclerk after wallet approval. The private witness moves
 * directly to a disposable proving instance, separate from the reader's memory. */
export async function proveRegistration(job: Uint8Array, stopped: string): Promise<Registration> {
  const worker = spawn({ stopped });
  try {
    const bytes = job.buffer instanceof ArrayBuffer && job.byteOffset === 0 && job.byteLength === job.buffer.byteLength ? job : job.slice();
    return await worker.rpc.call<Registration>("prove", [bytes], [bytes.buffer]);
  } finally { worker.close(); }
}

export function openDirectory(options: Directory) {
  const { rpc, close, closed } = spawn(options);
  return { close, closed, call: (request: Request) => rpc.call<Response>("directory", [request]) };
}

export class ShadowError extends Error {
  readonly refusal: PhishingShadowRefusal;
  constructor(refusal: PhishingShadowRefusal) {
    super(refusal.match === "principal" ? "This record disagrees with a saved identity. Check with the person before continuing."
      : "This name looks like a saved contact but belongs to someone else. Use ~ followed by your private name for them.");
    this.name = refusal.kind;
    this.refusal = refusal;
  }
}

type Session = { keeper: Keeper | undefined; address: string; prefix: string; still: () => boolean };

export class NamingClient {
  private readonly network: Network;
  private readonly session: Session | undefined;
  private directory: ReturnType<typeof openDirectory> | undefined;
  private closed = false;
  private prepared = false;
  constructor(network: Network, session?: Session) {
    this.network = network;
    this.session = session;
  }

  close() {
    this.closed = true;
    this.directory?.close();
    if (this.session?.keeper) this.session.keeper.closeNaming(this.scope);
  }

  private get scope() { return this.network.vault + "/" + this.session?.address; }

  private async send(request: Request): Promise<Response> {
    if (this.closed || (this.session && !this.session.still())) throw new Error(changed);
    if (this.session?.keeper) return this.session.keeper.naming({ scope: this.scope, request } satisfies WalletRequest) as Promise<Response>;
    // External wallets never disclose a storage key to a site. Use the same
    // non-extractable browser key as their other page lists, inside the worker.
    if (this.directory?.closed()) this.directory = undefined;
    this.directory ??= openDirectory({ network: this.network, ...(this.session ? { custody: { scope: this.scope } } : {}) });
    return this.directory.call(request);
  }

  private async call(op: Operation) {
    const session = this.session;
    if (!session || op.kind === "check" || op.kind === "prepare") return (await this.send({ op })).result;
    const turn = () => storedTurn(localStorage, session.prefix, () => !this.closed && session.still(), storage => this.send({ op, storage }));
    if (!navigator.locks) throw new Error("This browser cannot safely coordinate contact updates across tabs.");
    return navigator.locks.request("solana2/naming", turn);
  }

  async migrate() {
    if (this.session && (localStorage.getItem(this.session.prefix + "people") !== null || localStorage.getItem(this.session.prefix + "naming.v2") !== null))
      await this.contacts({ kind: "contacts" });
  }

  /** Somebody is writing a name: what every look-up begins with is fetched meanwhile, once. */
  prepare() {
    if (this.prepared) return;
    this.prepared = true;
    this.call({ kind: "prepare" }).catch(() => { this.prepared = false; });
  }

  async contacts(op: Extract<Operation, { kind: "contacts" | "save" | "remove" }>) {
    const answer = await this.call(op);
    if (answer.kind !== "contacts") throw new Error("Could not update contacts.");
    return answer.contacts;
  }

  async exchange(input: Exchange) {
    const answer = await this.call({ kind: "v2", input });
    if (answer.kind !== "v2") throw new Error("Unexpected v2 response.");
    return answer;
  }

  async resolve(text: LookupTarget): Promise<Lookup> {
    const answer = await this.call({ kind: "lookup", text });
    if (answer.kind === "contacts" || answer.kind === "v2" || answer.kind === "receipt") throw new Error("Unexpected lookup response.");
    return answer;
  }

  async person(text: string): Promise<Person | null | undefined> {
    const answer = await this.resolve(text);
    if (answer.kind === "PhishingShadowRefusal") throw new ShadowError(answer);
    if (answer.kind === "Ended") throw new Error(why(answer.names, answer.ended));
    if (answer.kind !== "Lookup") throw new Error("Use a registered handle or saved contact for this action.");
    return answer.of;
  }

  /** What a receipt shows under a header that the page has checked. */
  async check(header: string, receipt: Uint8Array): Promise<CheckedReceipt> {
    const answer = await this.call({ kind: "check", header, receipt });
    if (answer.kind !== "receipt") throw new Error("Unexpected answer to a receipt.");
    return answer.checked;
  }

  // Ledger rechecks the exact canonical handle before submitting a payment or registration.
  find(name: string) { return this.person("@" + name); }
}
