// SPDX-License-Identifier: AGPL-3.0-or-later
// Direct Solana custody, including when the sequencer cannot serve a request.
// All keys are 32-byte lower-case hex. All amounts are in the smallest unit.
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { keccak_256 } from "@noble/hashes/sha3.js";
import type { Party, Payer } from "./ledger.ts";
import type { Network } from "./wallet.ts";
import { type L1Snapshot, behindRelays, type NodeBatch, Node, Solana, Unanswered, Unconfirmed, actionJson, type Receipt } from "./node.ts";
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
function uploadTransaction(keys: string[], blockhash: string, payload: Uint8Array) {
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
  const count = BigInt(head.batchSeq), width = 64n; // quorum_seat::MOST_LEVEL = 6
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
    for (let len = 1n; len <= width && len <= extra + 1n; len *= 2n) {
      for (let first = id; first <= id * width && first + len <= id + extra + 1n; first++) {
        const back = first + len - 1n;
        if (last - back < later || last - back > later * width) continue;
        const all: NodeBatch["exits"] = [];
        let offset = -1, valid = true;
        const epoch = (await get(first)).epoch;
        for (let n = first; n <= back; n++) {
          const b = await get(n);
          if (b.epoch !== epoch || all.length + b.exits.length > Number(size)) { valid = false; break; }
          if (n === seq) offset = all.length + index;
          all.push(...b.exits);
        }
        if (!valid || all.length !== Number(size)) continue;
        work += all.length + 11;
        if (work > 32768) return;
        const path = exitPath(vault, all, Math.max(0, offset));
        if (path.root !== root) continue;
        if (offset < 0) { excludes = true; continue; }
        includes = true;
        if (exact && (exact.proof.batch !== id || exact.proof.index !== BigInt(offset))) return;
        const proof = valueExitProof(vault, id, all, offset, mint);
        exact = { proof, claimed: (data[88 + (offset >> 3)]! & (1 << (offset & 7))) !== 0 };
      }
    }
    if (includes && excludes) return;
  }
  return exact;
}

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

  async #send(s: Snapshot, operation: object, token2022 = false, tokenAccount?: string, by?: Payer): Promise<string> {
    const blockhash = address32(await this.#rpc.blockhash()), w = this.#wallet, n = await w.network();
    if (n?.vault !== this.#pins.vault || n.bridge !== this.#pins.bridge || n.rpc !== this.#network.rpc) throw new Error("The pinned vault changed.");
    const custody = encode({ vault: s.data, operation, blockhash, token2022, tokenAccount });
    const me = by?.publicKey ?? w.account?.publicKey;
    if (!me) throw new Error("The wallet is locked.");
    const transaction = w.core.call<string>({ vaultTransaction: { pins: this.#pins, custody, me } });
    const signed = by ? await by.sign(transaction) : (await w.approve({ custody })).signedTransaction;
    if (typeof signed !== "string") throw new Error("The wallet did not sign.");
    const at = transaction.startsWith("81") ? transaction.length - 128 : 2;
    if (signed.length !== transaction.length || signed.slice(0, at) !== transaction.slice(0, at) ||
        signed.slice(at + 128) !== transaction.slice(at + 128)) throw new Error("The signed transaction changed.");
    return this.#rpc.send(unhex(signed));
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

  /** Already signed MempoolAction JSON or a serialized SealedPayload, sealed to the current clock window (`slot >> sealWindowLog2`). */
  async force(plaintext: Uint8Array, columns: readonly WindowColumn[], key = this.#network.l1EpochKey, slot?: bigint): Promise<Enqueued> {
    if (!key) throw new Error("This network has no L1 window epoch key.");
    if (!columns.length) throw new Error("Window ticket columns are required to seal a forced L1 entry.");
    if (!plaintext.length || plaintext.length > 1664) throw new Error("A forced action must fit in 1664 bytes.");
    const me = this.#wallet.account?.publicKey;
    if (!me) throw new Error("The wallet is locked.");
    const message = plaintext.slice();
    const s = await this.#read();
    const currentSlot = slot ?? BigInt(await this.#rpc.ask<number>("getSlot", { commitment: "confirmed" }));
    const random = crypto.getRandomValues(new Uint8Array(32));
    let envelope: string;
    try {
      envelope = this.#wallet.core.call<string>(
        { sealL1: { pins: this.#pins, key, slot: currentSlot, columns, plaintext: message, random, me } },
        s.data,
      );
    } finally { random.fill(0); message.fill(0); }
    return this.#enqueue(s, { force: { envelope, slot: currentSlot } });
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

/** Try the signed packet once. A sequencing receipt without a preconfirmation
 * still counts. A queued L1 entry has no batch number or fill yet. */
export async function submitOrEnqueue(
  wallet: Reader,
  n: Network,
  node: Node,
  action: Record<string, unknown>,
  columns?: readonly WindowColumn[],
  slot?: bigint,
): Promise<Receipt | Enqueued> {
  const body = actionJson(action);
  try {
    const receipt = await node.submit(action);
    if (!receipt || receipt.seq === undefined) throw new Unanswered("The node gave no receipt.");
    return receipt;
  } catch (e) {
    if (!n.l1EpochKey || !columns?.length || (!(e instanceof Unanswered) && !(e instanceof Error && e.message.startsWith("The node:")))) throw e;
    if (!(e instanceof Unanswered) && /^The node: (invalid (action|signature)|an order past its last slot|more than the account has|the owner's signature of an order)\b/i.test(e.message)) throw e;
    if (action.kind === "compact_dark_order") throw new Error("A compact order must go directly to its batch.");
    if (action.kind === "flow_curve_order") throw new Error("The ledger cannot clear a FlowCurve order inside a window ticket envelope.");
    return new CleanVault(wallet, n).force(new TextEncoder().encode(body), columns, n.l1EpochKey, slot);
  }
}
