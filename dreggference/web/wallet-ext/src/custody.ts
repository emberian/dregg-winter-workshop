// SPDX-License-Identifier: AGPL-3.0-or-later
// Direct Solana custody, including when the sequencer cannot serve a request.
// All keys are 32-byte lower-case hex. All amounts are in the smallest unit.
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { keccak_256 } from "@noble/hashes/sha3.js";
import type { Party, Payer } from "./ledger.ts";
import type { Network } from "./wallet.ts";
import { type L1Snapshot, behindRelays, type NodeBatch, Node, Solana, Unanswered, Unconfirmed, clusterOf, isLoopbackUrl } from "./node.ts";
import { evidence } from "./tape.ts";
import { address32, base58, concat, encode, hex, unhex } from "./wire.ts";

export type VaultHead = {
  epoch: string; epochEncKeyHash: string; sealWindowLog2: number; inboxSeq: string; consumedSeq: string; batchSeq: string;
  frozen: boolean; stateRoot: string; decider: string; inbox: string; outbox: string;
};
export type WindowColumn = { member: number; key: string; path: string };
export type Enqueued = { inboxSeq: string; inbox: string; signature: string };
/** What is asked and told while an upload goes in: whether the wallet and the network are still the ones that the user approved, and how far it is. */
export type UploadApproval = { assertCurrent(): void; beforeFirst?(inboxSeq: string): Promise<void>; confirmed?(next: number, entry: Enqueued): Promise<void> };
/** A registration in the parts by which Solana's inbox takes it in, and what it goes by there. */
export type Upload = { id: string; parts: string[] };

const text = (s: string) => new TextEncoder().encode(s);
const partOf = (tag: string, ...data: Uint8Array[]) => turboshake256(concat([text(tag), ...data]), { D: 0x1f, dkLen: 32 });

/** Check the complete upload before any Solana signature is asked for. */
function uploadParts(upload: Upload): Uint8Array[] {
  const bad = new Error("Invalid directory upload.");
  if (!upload || !Array.isArray(upload.parts) || upload.parts.length < 2 || upload.parts.length > 65) throw bad;
  const all = upload.parts.map(p => {
    if (!p || p.length > 5120) throw bad;
    return unhex(p);
  });
  const [manifest, ...parts] = all;
  if (!manifest || manifest.length !== 8 + 32 * parts.length || hex(manifest.subarray(0, 8)) !== hex(text("DRGNFRM1")) ||
      hex(partOf("DRGNAME/UPLOAD/v1", manifest)) !== upload.id) throw bad;
  const prefix = hex(text("DRGNFRP1")) + upload.id;
  parts.forEach((part, i) => {
    const body = part.subarray(42), index = Uint8Array.of(i, 0);
    if (!body.length || (i + 1 < parts.length && part.length !== 2560) ||
        hex(part.subarray(0, 42)) !== prefix + hex(index) ||
        hex(partOf("DRGNAME/UPLOAD-PART/v1", index, body)) !== hex(manifest.subarray(8 + 32 * i, 40 + 32 * i))) throw bad;
  });
  if (hex(parts[0]!.subarray(42, 50)) !== hex(text("DRGNAM02"))) throw bad;
  return all;
}

/** The operation `op`, as `POST /names/v2/submit` takes it, for Solana's inbox. It is the same signed operation: it runs once, whichever way it comes, and a lease in it is paid from the
 * payer's Solana² account in the transaction that registers the name. */
export function registrationUpload(op: string): Upload {
  const raw = text("DRGNAM02" + op);
  if (raw.length > 64 * 2518) throw new Error("This registration exceeds the Solana inbox upload limit.");
  const bodies = Array.from({ length: Math.ceil(raw.length / 2518) }, (_,i) => raw.subarray(2518*i,2518*(i+1)));
  const manifest = concat([text("DRGNFRM1"),...bodies.map((b,i) => partOf("DRGNAME/UPLOAD-PART/v1",Uint8Array.of(i,0),b))]);
  const id = partOf("DRGNAME/UPLOAD/v1",manifest);
  return { id:hex(id), parts:[hex(manifest),...bodies.map((b,i) => hex(concat([text("DRGNFRP1"),id,Uint8Array.of(i,0),b])))] };
}

/** Single-signer Solana v1 ENQUEUE. Same header and account order as
 * bridge_vault::encode_enqueue_v3_header and enqueue_sol_v3_accounts.
 * Only an explicit external payer signs these raw directory packets. */
export function uploadTransaction(keys: string[], blockhash: string, payload: Uint8Array) {
  if (keys.length !== 5 || new Set(keys).size !== 5 ||
      [...keys, blockhash].some(k => !/^[0-9a-f]{64}$/.test(k))) throw new Error("Invalid inbox account.");
  const data = new Uint8Array(113 + payload.length);
  data[0] = 2; // OP_ENQUEUE, native mint, zero decimals
  data.set(unhex(keys[0]!), 41); // refundable rent
  data.set(unhex(keys[0]!), 73);
  data[105] = 3; // KIND_SEAL
  data.set(payload, 113);
  const limits = new Uint8Array(8), v = new DataView(limits.buffer);
  v.setUint32(0, 1_400_000, true);
  v.setUint32(4, 64 << 20, true);
  return hex(concat([
    Uint8Array.of(0x81, 1, 0, 2, 12, 0, 0, 0), unhex(blockhash), Uint8Array.of(1, 5), ...keys.map(unhex),
    limits, Uint8Array.of(4, 4, data.length & 255, data.length >> 8, 0, 1, 2, 3), data, new Uint8Array(64),
  ]));
}

export type ExitProof = {
  batch: bigint; index: bigint; amount: bigint; recipient: string; mint?: string;
  /** From leaf to root, exactly eleven 32-byte hashes. */
  siblings: readonly string[];
};
type Reader = Pick<Party, "account" | "network" | "core" | "approve">;
type Snapshot = { data: Uint8Array; head: VaultHead; window: L1Snapshot | undefined };

/** Verify the exact window before reading any amount, bitmap or absence from it. */
export async function verifiedWindow(wallet: Pick<Reader, "core">, n: Network, node: Node): Promise<L1Snapshot> {
  const s = await node.l1();
  const rows = (rs: L1Snapshot["records"]) => rs.map(r => ({ seq: r.seq, dataHex: r.data_hex }));
  const window = { settled: s.settled, from: s.from, vaultHex: s.vault_hex, lightHex: s.light_hex, witnessHex: s.witness_hex,
    inbox: rows(s.inbox), records: rows(s.records) };
  wallet.core.call({ snapshot: { anchor: n.anchor, vault: n.vault, now: String(Math.floor(Date.now() / 1000)), window } });
  return s;
}
/** The account of a vault that settles by proofs, `VAULT_V3_LEN` of the wire. No other vault is so long. */
export const CLEAN_VAULT_BYTES = 424;
const SOL = "00".repeat(32);
const TOKEN = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
const TOKEN_2022 = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb";

const tag = (text: string) => new TextEncoder().encode(text);
const le = (x: bigint) => {
  if (x < 0n || x > 0xffffffffffffffffn) throw new Error("Not an unsigned 64-bit integer.");
  const b = new Uint8Array(8);
  new DataView(b.buffer).setBigUint64(0, x, true);
  return b;
};

/** The first byte of an exit's kind says that it is tokens, and the second has the mint's decimals (`ledger_run::TOKEN`). */
const isToken = (e: { kind: number }) => (e.kind & 0xff) === 5;

/** Convert the node's published native exits to the V3 tree. A call can be a
 * sibling of a value exit. Only the supplied value is claimed, after WASM
 * checks the path against Solana. Empty subtrees are shared at each level. */
export function nativeExitProof(vault: string, batch: bigint, exits: NodeBatch["exits"], index: number): ExitProof {
  return valueExitProof(vault, batch, exits, index);
}

export function valueExitProof(vault: string, batch: bigint, exits: NodeBatch["exits"], index: number, mint?: string): ExitProof {
  const x = exits[index];
  if (!x || x.kind === 1 || exits.length > 2048 || (mint === undefined ? isToken(x) : !isToken(x) || x.what_hex !== mint || x.tokens == null))
    throw new Error(mint === undefined ? "No native value exit at this index." : "No matching token exit at this index.");
  const { to, siblings } = exitPath(vault, exits, index);
  return { batch, index: BigInt(index), recipient: to(x), amount: BigInt(mint === undefined ? x.lamports : x.tokens!), ...(mint ? { mint } : {}), siblings };
}

function exitPath(vault: string, exits: NodeBatch["exits"], index: number) {
  const settler = hex(tag("SSQ exit to whoever settled this"));
  const to = (e: NodeBatch["exits"][number]) => e.kind === 0 && e.recipient_hex === settler ? "ff".repeat(32) : e.recipient_hex;
  const leaf = concat([tag("SSQEXIT3"), unhex(vault)]), zero = unhex(SOL);
  const leafOf = (i: number, mint: Uint8Array, amount: bigint, decimals: bigint, to: Uint8Array, call: Uint8Array) => keccak_256(concat([leaf, le(BigInt(i)), mint, le(amount), le(decimals), to, call]));
  let layer = exits.map((e, i) => {
    // l1_clean::leaves: tokens leave from their mint's reserve, to whom their entry named.
    if (isToken(e)) return leafOf(i, unhex(e.what_hex), BigInt(e.tokens!), BigInt(e.kind >> 8), unhex(e.recipient_hex), zero);
    // Every other but a call is lamports, returned entries included.
    return leafOf(i, zero, BigInt(e.lamports), 0n, unhex(to(e)), e.kind === 1 ? unhex(e.what_hex) : zero);
  });
  const node = tag("SSQENOD3"), parent = (a: Uint8Array, b: Uint8Array) => keccak_256(concat([node, a, b]));
  const siblings = [];
  let empty = zero;
  for (let d = 0; d < 11; d++) {
    siblings.push(hex(layer[(index >> d) ^ 1] ?? empty));
    const next = [];
    for (let i = 0; i < layer.length; i += 2) next.push(parent(layer[i]!, layer[i + 1] ?? empty));
    layer = next;
    empty = parent(empty, empty);
  }
  return { to, siblings, root: layer[0] && hex(layer[0]) };
}

type PayoutHeader = {
  prevState: string; postState: string; epoch: string; inbox: string; exits: NodeBatch["exits"];
};
type Payout = { proof: ExitProof; claimed: boolean };

/** Like l1::custody_payout, check every possible placement of an outbox, including
 * placements which omit the requested header. The V3 counter numbers proofs. An
 * outbox commits to the ordered leaves, but contains no logical header number.
 * Inputs must come from checked headers and the pinned Solana accounts. */
export async function locateTokenExit(vault: string, head: VaultHead, seq: bigint, index: number, mint: string,
  read: (seq: bigint) => Promise<PayoutHeader>, record: (id: bigint) => Promise<Uint8Array | undefined>): Promise<Payout | undefined> {
  const count = BigInt(head.batchSeq), width = 64n; // custody_span::MAX_BATCHES
  if (seq < 0n || seq >= count * width || !Number.isInteger(index) || index < 0) return;
  const atHead = (b: PayoutHeader) => b.postState.slice(0, 64) === head.stateRoot && b.inbox === head.consumedSeq;
  const seen = new Map<bigint, PayoutHeader>();
  const get = async (n: bigint) => {
    const saved = seen.get(n);
    if (saved) return saved;
    if (seen.size >= 128) throw new Error("Custody history too long to establish this payout.");
    const b = await read(n);
    seen.set(n, b);
    return b;
  };
  const own = await get(seq);
  if (!own.exits[index] || own.exits[index]!.what_hex !== mint || !isToken(own.exits[index]!)) return;
  let last = seq >= count - 1n && atHead(own) ? seq : count - 1n;
  while (last < count * width && !atHead(await get(last))) last++;
  if (last === count * width || seq > last) return;
  const extra = last + 1n - count, high = seq < count ? seq : count - 1n;
  const low = seq === last ? count - 1n : seq / width > seq - extra ? seq / width : seq - extra;
  // A missing record, a gap or a range too wide to check in the wallet
  // is inconclusive. In particular it never means "already paid".
  if (high - low >= 64n || last - low >= 128n) return;
  for (let n = last; n > low; n--) {
    if ((await get(n)).prevState !== (await get(n - 1n)).postState) return;
  }
  let exact: Payout | undefined, work = 0;
  for (let id = high; id >= low; id--) {
    const data = await record(id);
    if (!data) continue;
    if (data.length !== 344 || hex(data.subarray(0, 8)) !== hex(tag("SSQOUTBX"))) throw new Error("Invalid custody outbox.");
    const root = hex(data.subarray(8, 40)), size = new DataView(data.buffer, data.byteOffset).getBigUint64(72, true);
    if (size === 0n || size > 2048n) throw new Error("Invalid outbox count.");
    const later = count - id - 1n;
    let includes = false, excludes = false;
    // Every following proof settles 1..64 headers. Grow each possible
    // placement once and hash only when it reaches the outbox count.
    const earliest = last - later * width, latest = last - later;
    const from = id > earliest - width + 1n ? id : earliest - width + 1n;
    for (let first = from; first <= id * width && first <= latest; first++) {
      const all: NodeBatch["exits"] = [];
      let offset = -1;
      const epoch = (await get(first)).epoch;
      for (let n = first; n < first + width && n <= latest; n++) {
        const b = await get(n);
        if (b.epoch !== epoch || all.length + b.exits.length > Number(size)) break;
        if (n === seq) offset = all.length + index;
        all.push(...b.exits);
        if (n < earliest || all.length !== Number(size)) continue;
        // Extra empty headers cannot include the requested token or move its bit.
        work += all.length + 11;
        if (work > 32768) return;
        const path = exitPath(vault, all, Math.max(0, offset));
        if (path.root !== root) break;
        if (offset < 0) { excludes = true; break; }
        includes = true;
        if (exact && (exact.proof.batch !== id || exact.proof.index !== BigInt(offset))) return;
        const proof = valueExitProof(vault, id, all, offset, mint);
        exact = { proof, claimed: (data[88 + (offset >> 3)]! & (1 << (offset & 7))) !== 0 };
        break;
      }
    }
    if (includes && excludes) return;
  }
  return exact;
}

/** Slots of a window of sealed entries, and how many blocks a blockhash lives. */
const WINDOW = 64n, LIVES = 150n;
/** The slots that `n` transactions need to land one after the other. */
const lands = (n: number) => BigInt(Math.min(4 + 8 * n, 52));
class Late extends Error {}

/** The first slot of the window to seal `n` entries to at `slot`: with a blockhash from before, transactions still live when that begins, and are dead before it is over. `undefined`: ask again some slots later. */
export function windowAfter(slot: bigint, n = 1): bigint | undefined {
  const first = (slot + LIVES - 1n) / WINDOW * WINDOW;
  return first + lands(n) <= slot + LIVES ? first : undefined;
}

/** An action's JSON as a message of the queue: its signatures and roots as bytes, which is half of their length in hex (the runtime's `forced_windows::text_of`). */
export function inParts(json: string): Uint8Array {
  const out: Uint8Array[] = [text("SSQPARTS")];
  const part = (kind: number, bytes: Uint8Array) => { for (let i = 0; i < bytes.length; i += 65_535) { const b = bytes.subarray(i, i + 65_535); out.push(Uint8Array.of(kind, b.length & 255, b.length >> 8), b); } };
  for (const run of json.split(/((?:[0-9a-f]{2}){24,})/)) if (run) /^(?:[0-9a-f]{2}){24,}$/.test(run) ? part(1, unhex(run)) : part(0, text(run));
  return concat(out);
}

const hashOf = (key: unknown) => typeof key === "string" && /^535351574b455931(?:[0-9a-f]{2})+$/.test(key) ? hex(keccak_256(unhex(key))) : undefined;

/** A client for one pinned vault. The program checks the accounts again on execution. */
export class CleanVault {
  readonly #wallet: Reader;
  readonly #network: Network;
  readonly #rpc: Solana;
  readonly #pins: { bridge: string; vault: string };

  constructor(wallet: Reader, network: Network) {
    this.#wallet = wallet;
    this.#network = network;
    // Do not ask the refusing sequencer to supply the vault's encryption key
    // or forward the transaction. Preserve the wallet's local relay policy.
    const local = ["localhost", "127.0.0.1", "[::1]"].includes(new URL(network.sequencer).hostname);
    this.#rpc = new Solana(network.rpc, local ? network.sequencer : undefined);
    this.#pins = { bridge: network.bridge, vault: network.vault };
  }

  async #account(key: string, owner: string): Promise<Uint8Array> {
    const a = await this.#rpc.account(base58(key));
    if (!a || address32(a.owner) !== owner) throw new Error("Missing Solana account or wrong owner for " + base58(key));
    return a.data;
  }

  async #read(seq?: bigint): Promise<Snapshot> {
    const n = this.#network;
    const window = await behindRelays(n.sequencer) ? await verifiedWindow(this.#wallet, n, new Node(n.sequencer)) : undefined;
    const data = window ? unhex(window.vault_hex) : await this.#account(this.#pins.vault, this.#pins.bridge);
    const head = this.#wallet.core.call<VaultHead>({ vaultV3: { pins: this.#pins, seq } }, data);
    return { data, head, window };
  }

  async #record(s: Snapshot, seq: bigint, kind: "inbox" | "outbox", optional = false): Promise<Uint8Array | undefined> {
    if (!s.window) {
      const a = await this.#rpc.account(base58(s.head[kind]));
      if (a && address32(a.owner) !== this.#pins.bridge) throw new Error("Wrong owner for the " + kind + ".");
      if (!a && !optional) throw new Error("Missing " + kind + " record.");
      return a?.data;
    }
    const input = kind === "inbox", end = BigInt(input ? s.head.inboxSeq : s.head.batchSeq);
    if (seq < 0n || seq >= end || seq < (input ? end - 35n : BigInt(s.window.from))) throw new Error("Record outside the verified L1 window.");
    const r = (input ? s.window.inbox : s.window.records).find(r => BigInt(r.seq) === seq);
    if (!r && !optional) throw new Error("Missing " + kind + " record.");
    return r && unhex(r.data_hex);
  }

  /** Return the next inbox PDA or look up both record addresses at a specific sequence. */
  async head(seq?: bigint): Promise<VaultHead> { return (await this.#read(seq)).head; }

  async #asset(mint: string) {
    if (mint === SOL) return { decimals: 0, token2022: false };
    const a = await this.#rpc.account(base58(mint));
    if (!a || (a.owner !== TOKEN && a.owner !== TOKEN_2022) || a.data.length < 82 || a.data[45] !== 1) throw new Error("Invalid SPL mint.");
    return { decimals: a.data[44]!, token2022: a.owner === TOKEN_2022 };
  }

  /** The transactions of `operations`, signed. A payer who can sign them all at once is asked once. */
  async #sign(s: Snapshot, operations: object[], blockhash: string, token2022 = false, tokenAccount?: string, by?: Payer, told: (i: number) => void = () => {}): Promise<Uint8Array[]> {
    const w = this.#wallet, n = await w.network();
    if (n?.vault !== this.#pins.vault || n.bridge !== this.#pins.bridge || n.rpc !== this.#network.rpc) throw new Error("The pinned vault changed.");
    const me = by?.publicKey ?? w.account?.publicKey;
    if (!me) throw new Error("The wallet is locked.");
    const made = operations.map(operation => {
      const custody = encode({ vault: s.data, operation, blockhash, token2022, tokenAccount });
      return { custody, transaction: w.core.call<string>({ vaultTransaction: { pins: { ...this.#pins, solana: n.solana }, custody, me } }) };
    });
    const together = operations.length > 1 && by?.signAll ? await by.signAll(made.map(m => m.transaction)) : undefined;
    const out: Uint8Array[] = [];
    for (const [i, { custody, transaction }] of made.entries()) {
      told(i);
      const signed = together ? together[i] : by ? await by.sign(transaction) : (await w.approve({ custody })).signedTransaction;
      if (typeof signed !== "string") throw new Error("The wallet did not sign.");
      const at = transaction.startsWith("81") ? transaction.length - 128 : 2;
      if (signed.length !== transaction.length || signed.slice(0, at) !== transaction.slice(0, at) ||
          signed.slice(at + 128) !== transaction.slice(at + 128)) throw new Error("The signed transaction changed.");
      out.push(unhex(signed));
    }
    return out;
  }

  async #send(s: Snapshot, operation: object, token2022 = false, tokenAccount?: string, by?: Payer): Promise<string> {
    const [signed] = await this.#sign(s, [operation], address32(await this.#rpc.blockhash()), token2022, tokenAccount, by);
    return this.#rpc.send(signed!);
  }

  async #enqueue(start: Snapshot, operation: object, token2022 = false, source?: string, by?: Payer): Promise<Enqueued> {
    let s = start;
    for (let tries = 1; ; tries++) {
      const { inboxSeq, inbox } = s.head;
      try {
        return { inboxSeq, inbox, signature: await this.#send(s, operation, token2022, source, by) };
      } catch (e) {
        // A missing response could mean it landed. Only a definite refusal and a
        // moved PDA permit a new signature. Never reseal for a different epoch.
        if (tries === 3 || e instanceof Unanswered || !(e instanceof Error) || !/^Solana(:| refused)/.test(e.message)) throw e;
        s = await this.#read();
        if (BigInt(s.head.inboxSeq) <= BigInt(inboxSeq) || s.head.epoch !== start.head.epoch) throw e;
      }
    }
  }

  /** Quote a single local paid entry against the pinned V3 account. The
   * high bit of V3_LAG_SLOTS admits kind 1. V3_FORCED_FEE uses 56 bits. */
  async #programSnapshot() {
    const n = this.#network;
    if (!isLoopbackUrl(n.rpc) || !isLoopbackUrl(n.sequencer) || !n.solana || n.proved !== true ||
        n.l1Proofs?.room !== "custody-span" || await clusterOf(n) !== "solana:localnet")
      throw new Error("This queue requires a local proof network.");
    const s = await this.#read();
    if (s.head.frozen || !(s.data[383]! & 128) || s.head.inboxSeq === "18446744073709551615")
      throw new Error("The vault is closed to paid messages.");
    return s;
  }

  async programEntry(payer: string, bytes: number) {
    const s = await this.#programSnapshot();
    const fee = new DataView(s.data.buffer, s.data.byteOffset).getBigUint64(416, true) & 0x00ff_ffff_ffff_ffffn;
    const [rent, balance] = await Promise.all([this.#rpc.rent(200 + bytes), this.#rpc.balance(base58(payer))]);
    return { inboxSeq: s.head.inboxSeq, inbox: s.head.inbox, fee, rent, balance };
  }

  /** No re-signing for a different position. Only this wallet may sign, and
   * both the unsigned transaction and the signature are checked before RPC. */
  async postProgram(post: { program: string; message: string; amount: bigint; payer: string; inbox: string },
                    current: () => void, sending: (signature: string) => void): Promise<void> {
    const { payer, program, message, amount } = post;
    const s = await this.#programSnapshot();
    if (s.head.inbox !== post.inbox || this.#wallet.account?.publicKey !== payer)
      throw new Error("The queue or payer changed. Check again.");
    const hash = address32(await this.#rpc.blockhash());
    current();
    const [tx] = await this.#sign(s, [{ postProgram: { program, message, amount } }], hash);
    if (!tx || (tx[0] !== 1 && tx[0] !== 0x81)) throw new Error("Expected one signature.");
    const v1 = tx[0] === 0x81, sig = v1 ? tx.slice(-64) : tx.slice(1, 65);
    const key = await crypto.subtle.importKey("raw", Uint8Array.from(unhex(payer)), "Ed25519", false, ["verify"]);
    if (!await crypto.subtle.verify("Ed25519", key, sig, v1 ? tx.slice(0, -64) : tx.slice(65)))
      throw new Error("The payer did not sign this transaction.");
    current();
    const id = base58(hex(sig));
    sending(id);
    if (await this.#rpc.send(tx) !== id) throw new Unconfirmed("The RPC returned a different signature.");
  }

  /** Deposit SOL or SPL tokens. The wallet funds the first reserve, if needed. */
  async deposit(to: string, amount: bigint, mint = SOL, source?: string, by?: Payer, expectedDecimals?: number): Promise<Enqueued> {
    const { decimals, token2022 } = await this.#asset(mint);
    if (expectedDecimals !== undefined && expectedDecimals !== decimals) throw new Error("Wrong mint decimals.");
    return this.#enqueue(await this.#read(), { deposit: { to, amount, mint, decimals } }, token2022, source, by);
  }

  /** Send a registration through Solana's inbox. It costs fees and refundable rent, and no lease: that one is paid here when the name is registered. */
  async enqueueRegistration(upload: Upload, payer: Payer, approval: UploadApproval): Promise<Enqueued> {
    return this.#directory(upload, uploadParts(upload), payer, approval);
  }

  /** Look in the vault's inbox for the manifest and any data parts
   * already on Solana, so that recovery resumes after them.
   * When `fromSeq` is saved before the first send, the manifest PDA at that
   * exact sequence is checked directly even after many later inbox entries. */
  async uploadProgress(upload: Upload, fromSeq?: bigint): Promise<{
    next: number; manifestSeq?: string; absent?: boolean; consumed?: boolean; outsideWindow?: boolean;
  }> {
    const parts = uploadParts(upload);
    const s = await this.#read();
    const end = BigInt(s.head.inboxSeq);
    const consumed = BigInt(s.head.consumedSeq ?? "0");
    if (end === 0n) return { next: 0 };
    const seedHex = hex(tag("SSQINBOX"));
    const byPayload = new Map<string, number>();
    parts.forEach((p, idx) => byPayload.set(hex(p), idx));
    const readEntry = async (seq: bigint): Promise<{ present: boolean; match?: number | undefined }> => {
      const head = this.#wallet.core.call<VaultHead>({ vaultV3: { pins: this.#pins, seq } }, s.data);
      const rec = await this.#record({ ...s, head }, seq, "inbox", true);
      if (!rec) return { present: false };
      if (rec.length < 200 || hex(rec.subarray(0, 8)) !== seedHex) return { present: true };
      return { present: true, match: byPayload.get(hex(rec.subarray(200))) };
    };
    const seen = new Set<number>();
    const maxScan = s.window ? 35n : 64n;
    const floor = end > maxScan ? end - maxScan : 0n;
    let manifestSeq: string | undefined;
    let wasConsumed = false;
    if (fromSeq !== undefined) {
      if (fromSeq < 0n || fromSeq >= end) return { next: 0 };
      if (s.window && fromSeq < floor) return { next: 0, outsideWindow: true, ...(fromSeq < consumed ? { consumed: true } : {}) };
      const first = await readEntry(fromSeq);
      if (first.match === 0) {
        manifestSeq = String(fromSeq);
        seen.add(0);
      } else if (first.present) {
        return { next: 0, absent: true };
      } else if (fromSeq < consumed) {
        manifestSeq = String(fromSeq);
        seen.add(0);
        wasConsumed = true;
      } else {
        return { next: 0 };
      }
      const nearEnd = fromSeq + 65n < end ? fromSeq + 65n : end;
      for (let seq = fromSeq + 1n; seq < nearEnd; seq++) {
        const m = (await readEntry(seq)).match;
        if (m !== undefined) seen.add(m);
      }
      if (seen.size < parts.length && end > nearEnd) {
        const tailStart = floor > nearEnd ? floor : nearEnd;
        for (let seq = tailStart; seq < end; seq++) {
          const m = (await readEntry(seq)).match;
          if (m !== undefined) seen.add(m);
        }
      }
    } else {
      for (let seq = end - 1n; seq >= floor; seq--) {
        const match = (await readEntry(seq)).match;
        if (match === undefined) continue;
        seen.add(match);
        if (match === 0) {
          manifestSeq = String(seq);
          break;
        }
      }
    }
    if (manifestSeq === undefined) return { next: 0 };
    let next = 1;
    while (next < parts.length && seen.has(next)) next++;
    return { next, manifestSeq, ...(wasConsumed ? { consumed: true } : {}) };
  }

  /** Send the parts from `next` on. Those that are there already are idempotent. */
  async resumeUpload(upload: Upload, next: number, payer: Payer, current: () => void,
      confirmed: (next: number, entry: Enqueued) => Promise<void>): Promise<Enqueued> {
    if (!Number.isSafeInteger(next) || next < 1 || next >= upload.parts.length) throw new Error("No part is left to send.");
    return this.#directory(upload, uploadParts(upload).slice(next), payer, { assertCurrent: current, confirmed: (n, e) => confirmed(next + n, e) });
  }

  async #directory(upload: Upload, parts: Uint8Array[], payer: Payer, approval: UploadApproval): Promise<Enqueued> {
    const from = payer.publicKey;
    const check = (n: Network | undefined | null) => {
      approval.assertCurrent();
      if (n?.vault !== this.#pins.vault || n.bridge !== this.#pins.bridge || n.rpc !== this.#network.rpc ||
          n.instance !== this.#network.instance || from !== payer.publicKey)
        throw new Error("Changed vault or payer.");
      return n;
    };
    let last: Enqueued | undefined;
    approval.assertCurrent();
    const packet = (n: Network, inbox: string, hash: string, i: number) =>
      uploadTransaction([from, n.vault, inbox, SOL, n.bridge], hash, parts[i]!);
    const checked = (message: string, signed: string) => {
      if (signed.length !== message.length || signed.slice(0, -128) !== message.slice(0, -128))
        throw new Error("The signed upload changed.");
      return unhex(signed);
    };
    // Request all signatures together where the wallet supports it. Derive
    // each successive inbox PDA in the pinned light client. Validate every
    // returned message before sending the first.
    let batch: { first: bigint; txs: Uint8Array[] } | undefined;
    if (payer.signAll) {
      const { data, head } = await this.#read();
      if (head.frozen) throw new Error("Frozen vault.");
      const first = BigInt(head.inboxSeq), hash = address32(await this.#rpc.blockhash());
      const n = check(await this.#wallet.network());
      const messages = parts.map((_, i) => {
        const { inbox } = this.#wallet.core.call<VaultHead>({ vaultV3: { pins: this.#pins, seq: first + BigInt(i) } }, data);
        return packet(n, inbox, hash, i);
      });
      const signed = await payer.signAll([...messages]);
      if (signed.length !== messages.length) throw new Error("The payer did not sign the complete upload.");
      batch = { first, txs: messages.map((m,i) => checked(m,signed[i]!)) };
    }
    for (const [i] of parts.entries()) {
      try {
        const { head } = await this.#read();
        const n = check(await this.#wallet.network());
        if (head.frozen) throw new Error("Frozen vault.");
        let tx: Uint8Array;
        if (batch && BigInt(head.inboxSeq) === batch.first + BigInt(i)) tx = batch.txs[i]!;
        else {
          // Another depositor can take a position while the payer signs.
          const message = packet(n, head.inbox, address32(await this.#rpc.blockhash()), i);
          tx = checked(message, await payer.sign(message));
        }
        check(await this.#wallet.network());
        if (i === 0) await approval.beforeFirst?.(head.inboxSeq);
        let signature;
        try { signature = await this.#rpc.send(tx); }
        catch { throw new Unconfirmed("Check the directory upload " + upload.id + " at inbox entry " + head.inboxSeq + "."); }
        last = { inbox: head.inbox, inboxSeq: head.inboxSeq, signature };
        await approval.confirmed?.(i+1,last);
      } catch (e) {
        if (last && !(e instanceof Unconfirmed)) throw new Unconfirmed("Part of the upload landed. Reconcile upload " + upload.id + " before sending part " + i + ".");
        throw e;
      }
    }
    return last!;
  }

  /** The keys of `window`, and the columns that the entry is sealed to: each that so many members show that one of them is honest, for an honest member has it with all the others. The sequencer's word
   * does not count, and nobody is waited for longer than some seconds. Everything is checked against the vault's hash of the keys when it is sealed. */
  async #sealedTo(window: bigint, keyHash: string): Promise<{ key: string; columns: WindowColumn[] }> {
    const members = this.#network.members ?? [];
    const ask = (u: string) => Promise.race([new Node(u).forcedWindow(window), new Promise<undefined>(r => setTimeout(r, 4_000))]).catch(() => undefined);
    const all = (await Promise.all(members.map(ask))).flatMap(w => w?.window === String(window) && Array.isArray(w.columns) && hashOf(w.key) === keyHash ? [w] : []);
    if (!all[0]) throw new Error("No member shows the keys that this vault's entries are sealed to.");
    const key = unhex(all[0].key), word = (at: number) => Number(new DataView(key.buffer, key.byteOffset).getBigUint64(at, true));
    const threshold = word(16), least = word(24) - threshold + 1;
    if (all.length < least) throw new Error(`Only ${all.length} of the members answered, and ${least} have to. Try again in a moment.`);
    const seen = new Map<string, { column: WindowColumn; by: Set<number> }>();
    all.forEach((w, i) => { for (const { member, key, path } of w.columns) {
      const id = member + ":" + key + ":" + path;
      if (!seen.has(id)) seen.set(id, { column: { member, key, path }, by: new Set() });
      seen.get(id)!.by.add(i);
    } });
    const columns = [...seen.values()].filter(c => c.by.size >= least).map(c => c.column).sort((a, b) => a.member - b.member);
    if (columns.length < threshold) throw new Error("Too few members have shown their keys of the coming minute. Try again in a moment.");
    return { key: all[0].key, columns };
  }

  async #now(): Promise<bigint> { return BigInt(await this.#rpc.ask<number>("getSlot", { commitment: "confirmed" })); }

  /** Post a message to Solana's queue, sealed: an action's JSON ([`inParts`]), or a serialized SealedPayload. One that an entry does not hold goes in several of the same window, and the ledger reads it
   * when it has them all. The window is one that begins when the owner has had time to approve, and the transactions die with it. If the owner takes longer, or somebody else took a place in the queue
   * between them, all is sealed again for a later window. `told` hears what it waits for. The answer is of the last entry. */
  async force(message: Uint8Array, by?: Payer, told: (step: string) => void = () => {}): Promise<Enqueued> {
    if (!message.length) throw new Error("An empty message.");
    const me = by?.publicKey ?? this.#wallet.account?.publicKey, pause = (ms: number) => new Promise(r => setTimeout(r, ms));
    if (!me) throw new Error("The wallet is locked.");
    for (let tries = 1; ; tries++) {
      const s = await this.#read(), from = BigInt(s.head.inboxSeq);
      if (/^0*$/.test(s.head.epochEncKeyHash)) throw new Error("This vault names no keys that an entry could be sealed to.");
      let blockhash = "", first: bigint | undefined;
      for (;;) {
        blockhash = address32(await this.#rpc.blockhash());
        first = windowAfter(await this.#now(), Math.ceil(message.length / 1_600));
        if (first !== undefined) break;
        await pause(1_000);
      }
      const { key, columns } = await this.#sealedTo(first / WINDOW, s.head.epochEncKeyHash);
      const random = crypto.getRandomValues(new Uint8Array(32));
      let envelopes: string[];
      try { envelopes = this.#wallet.core.call<string[]>({ sealL1: { pins: this.#pins, key, slot: first, columns, plaintext: message, random, me } }, s.data); } finally { random.fill(0); }
      const last = first + WINDOW - 4n;
      try {
        const signed = await this.#sign(s, envelopes.map((envelope, i) => ({ force: { envelope, slot: first, seq: from + BigInt(i) } })), blockhash, false, undefined, by,
          i => told(`Approve entry ${i + 1} of ${envelopes.length}`));
        told("Waiting for the window that it is sealed to");
        for (let now = await this.#now(); now < first; now = await this.#now()) await pause(400);
        let signature = "";
        for (const [i, t] of signed.entries()) {
          if (await this.#now() >= last) throw new Late("The approval took longer than the message's window.");
          told(`Posting entry ${i + 1} of ${signed.length} on Solana`);
          signature = await this.#rpc.send(t);
        }
        // All of it is there. Nothing is asked any more that could make this look refused.
        const seq = from + BigInt(signed.length - 1), { inbox } = this.#wallet.core.call<VaultHead>({ vaultV3: { pins: this.#pins, seq } }, s.data);
        return { inboxSeq: String(seq), inbox, signature };
      } catch (e) {
        // A part of a message is no message, so all of it is sealed anew, and what was posted of it holds nothing.
        const moved = !(e instanceof Unanswered) && e instanceof Error && /^Solana(:| refused)/.test(e.message) && BigInt((await this.#read()).head.inboxSeq) > from;
        if (tries === 3 || !(e instanceof Late) && !moved) throw e;
      }
    }
  }

  /** Read the actual token payout. An exit index is local to its header until
   * the ordered exits prove which outbox and bit represent it. */
  async tokenPayout(node: Node, seq: bigint, index: number, mint: string): Promise<Payout | undefined> {
    const s = await this.#read(), pins = this.#pins, anchor = this.#network.anchor;
    return locateTokenExit(pins.vault, s.head, seq, index, mint, async n => {
      const b = await node.batch(n), { package: light, data } = evidence(b);
      const head = this.#wallet.core.call<Omit<PayoutHeader, "exits"> & { seq: string; instance: string }>(
        { verifyBatch: { anchor, light: light.length } }, concat([light, data]));
      if (head.seq !== String(n) || head.instance !== pins.vault) throw new Error("Wrong vault or header.");
      const of = { header: b.header_hex, exits: b.exits.map(x => ({
        to: x.recipient_hex, lamports: x.tokens ?? x.lamports, kind: String(x.kind), data: x.what_hex,
      })) };
      this.#wallet.core.call({ exits: { pins, of, to: SOL } });
      return { ...head, exits: b.exits };
    }, id => {
      const head = this.#wallet.core.call<VaultHead>({ vaultV3: { pins, seq: id } }, s.data);
      return this.#record({ ...s, head }, id, "outbox", true);
    });
  }

  /** The program closes the outbox when the last exit is paid. */
  async claimed(batch: bigint, index: number): Promise<boolean> {
    const s = await this.#read(batch);
    if (BigInt(s.head.batchSeq) <= batch) return false;
    const d = await this.#record(s, batch, "outbox", true);
    if (!d) return true;
    if (d.length !== 344 || hex(d.subarray(0, 8)) !== hex(tag("SSQOUTBX")) ||
        !Number.isInteger(index) || index < 0 || index >= 2048 || BigInt(index) >= new DataView(d.buffer, d.byteOffset).getBigUint64(72, true)) {
      throw new Error("Invalid exit or outbox.");
    }
    return (d[88 + (index >> 3)]! & (1 << (index & 7))) !== 0;
  }

  async claimExit(proof: ExitProof, destination?: string, by?: Payer): Promise<string> {
    const s = await this.#read(proof.batch), mint = proof.mint ?? SOL;
    const outbox = (await this.#record(s, proof.batch, "outbox"))!;
    const { decimals, token2022 } = await this.#asset(mint);
    return this.#send(s, { claim: { ...proof, mint, decimals, outbox } }, token2022, destination, by);
  }

  async closeConsumedInbox(seq: bigint): Promise<string> {
    const s = await this.#read(seq), record = (await this.#record(s, seq, "inbox"))!;
    return this.#send(s, { close: { seq, record } });
  }

  async #slot(s: Snapshot): Promise<bigint> {
    return s.head.frozen ? 0n : BigInt(await this.#rpc.ask<number>("getSlot", { commitment: "confirmed" }));
  }

  async reclaimUnconsumedInbox(seq: bigint, destination?: string): Promise<string> {
    const s = await this.#read(seq), record = (await this.#record(s, seq, "inbox"))!;
    if (record.length < 200) throw new Error("Short inbox record.");
    const { token2022, decimals } = await this.#asset(hex(record.subarray(24, 56)));
    if (record[132] !== decimals) throw new Error("Wrong inbox mint decimals.");
    return this.#send(s, { reclaim: { seq, record, slot: await this.#slot(s) } }, token2022, destination);
  }

  /** The decider must already have verified the escape proof on Solana. */
  async escapeFrozen(receipt: string, destination?: string): Promise<string> {
    const s = await this.#read(), owner = s.head.decider, data = await this.#account(receipt, owner);
    if (data.length < 448) throw new Error("Short escape receipt.");
    const { token2022, decimals } = await this.#asset(hex(data.subarray(232, 264)));
    if (data[296] !== decimals) throw new Error("Wrong receipt mint decimals.");
    return this.#send(s, { escape: { receipt, owner, data: data.subarray(0, 448), slot: await this.#slot(s) } }, token2022, destination);
  }
}
