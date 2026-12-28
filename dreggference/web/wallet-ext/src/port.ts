// SPDX-License-Identifier: AGPL-3.0-or-later
// A wallet of three devices, of which this wallet is one: an account of a network that settles by proofs, under the key of the wallet's port (Lean
// `PanZk.Zkvm.WalletAuthorityBook`, `wallet-wasm/src/port.rs`). Its terms are for good: the three devices' keys, the one address on Solana that it pays, and its caps.
//
// * One device pays a little, two pay more, all three pay anything. One freezes it, and all three end that. There is no other turn: no change of a device, and nobody who recovers one.
// * A slot is the ledger's, one a batch, and no length of time. A turn is signed for one slot: the batch of that slot takes it, or none does, and then it is signed again for the wallet's
//   next count. Each count uses up one of a device's 1022 one-time keys for the wallet, and the wallet has no other keys.
// * A turn goes from device to device as text (`turnText`). The device whose signature completes it has a node make the proof. The proof has nothing in it that the devices did not
//   sign, and the node that makes it learns the wallet's terms and its state.
// * The account's state is not published, only its commitment. Each device keeps the state (`Kept.opening`) and holds it against the commitment under the committee's last header before
//   it signs. A device that took no part in a turn gets the state from one that did (`walletText`).
import type { Check, Exit } from "./frozen-port.ts";
import type { Core } from "./core.ts";
import { Node, U64, words } from "./node.ts";
import type { PageStore } from "./page-records.ts";
import type { Network } from "./wallet.ts";
import { address32, base58, hex, unhex } from "./wire.ts";

export type Terms = {
  /** Thirty-two bytes that make this wallet's address its own. */
  charter: string;
  devices: [string, string, string];
  /** The address on Solana that the wallet pays, in hex. */
  payee: string;
  /** Batches that a payment of one or two devices counts for. */
  window: string;
  /** The most that one device pays at once, and in a window. */
  perTx: string; hot: string;
  /** The most that two devices pay in a window. */
  standard: string;
  /** Batches that a freeze lasts. */
  freezeFor: string;
  /** The most that one or two devices ever pay. */
  drawdown: string;
};
type Four = [string, string, string, string];
/** What the account's commitment is of: when it last moved, until when it is frozen, what one or two devices have paid in all, and their last four payments with their slots. */
export type Opening = { wallet: string; slot: string; frozenUntil: string; spent: string; times: Four; amounts: Four };
export type Tier = "hot" | "standard" | "cold" | "freeze" | "thaw";
/** How many devices sign a turn. */
export const NEEDS: Record<Tier, number> = { hot: 1, standard: 2, cold: 3, freeze: 1, thaw: 3 };
/** One-time keys that a device has for a wallet (`ledger_run::LEG_KEYS`). */
export const TURNS = 1022n;
/** Lamports of a payment that the ledger keeps. A freeze and its end pay none. */
export const FEE = 5_000n;
const LIMIT = 1n << 62n;
const ZERO = "00".repeat(32);
/** The state that a wallet begins in. */
export const FIRST: Opening = { wallet: ZERO, slot: "0", frozenUntil: "0", spent: "0", times: ["0", "0", "0", "0"], amounts: ["0", "0", "0", "0"] };

/** A wallet as everybody may know it: its address is of these and of the program that the wallet's module pins. */
export type Wallet = { terms: Terms; first: Opening; number: string };
/** A turn on its way round the devices. `signatures` are by the devices' places in the terms. */
export type Turn = { before: Opening; nonce: string; slot: string; tier: Tier; debit: string; fee: string; salt: string; signatures: [string | null, string | null, string | null] };
/** A wallet as this browser keeps it. `opening` is the last state that it held against the account; `next` the state after a turn that it signed, until the account shows which of the two it is. */
export type Kept = Wallet & { address: string; key: string; name: string; opening: Opening; earlier?: Opening[]; next?: { opening: Opening; nonce: string; slot: string } | undefined };

/** Who works a wallet of three devices: this wallet, or a page of ours that asks it. */
export interface Device {
  /** Of a page, the module without keys. */
  readonly core: Core;
  lists(): PageStore;
  network(): Promise<Network | undefined>;
  pins(): Promise<Record<string, unknown>>;
  approve(request: Record<string, unknown>): Promise<Record<string, unknown>>;
  /** A new tree of one-time keys of this wallet's, for one wallet of three devices: its key. */
  portDevice(): Promise<string>;
  /** The keys of the trees that it has in the pinned network, each with the last count that it signed for. */
  portDevices(): Promise<{ device: string; signed: string | null }[]>;
}

const sol = (n: bigint | string) => { const s = BigInt(n).toString().padStart(10, "0"); return (s.slice(0, -9) + "." + s.slice(-9)).replace(/\.?0+$/, "") + " SOL"; };
const n = (x: string) => BigInt(x);
const is32 = (x: unknown): x is string => typeof x === "string" && /^[0-9a-f]{64}$/.test(x);
const isNum = (x: unknown): x is string => typeof x === "string" && /^(0|[1-9][0-9]{0,19})$/.test(x) && BigInt(x) < 1n << 64n;

/** What of the last four payments of one or two devices still counts in `slot`, the oldest first. */
function recent(p: Terms, s: Opening, slot: bigint): bigint[] {
  return s.times.map((t, i) => slot < n(t) + n(p.window) ? n(s.amounts[i]!) : 0n);
}

/** The state after a turn (`Turn::after` of the program, which the wallet's module runs before it signs). It throws what the terms have against the turn. */
export function after(p: Terms, s: Opening, t: Pick<Turn, "slot" | "tier" | "debit" | "fee">): Opening {
  const slot = n(t.slot), amount = n(t.debit), fee = n(t.fee), limited = t.tier === "hot" || t.tier === "standard";
  if (new Set(p.devices).size !== 3 || n(p.window) === 0n || n(p.freezeFor) === 0n || [p.window, p.freezeFor, p.perTx, p.hot, p.standard, p.drawdown, s.spent, ...s.amounts].some(x => n(x) >= LIMIT) || n(s.spent) > n(p.drawdown))
    throw new Error("These are not the terms and the state of a wallet of three devices.");
  if (slot >= LIMIT || amount >= LIMIT) throw new Error("Not an amount, or not a slot.");
  if (n(s.slot) > slot || s.times.some(x => n(x) > slot)) throw new Error(`The wallet last moved in slot ${s.slot}, and this turn is for slot ${slot}.`);
  if ((limited || t.tier === "freeze") && slot < n(s.frozenUntil))
    throw new Error(`The wallet is frozen up to slot ${s.frozenUntil}. Until then all three devices pay, and all three end the freeze.`);
  if (limited && n(s.spent) + amount > n(p.drawdown))
    throw new Error(`One or two devices have paid ${sol(s.spent)} of the ${sol(p.drawdown)} that they ever pay. All three pay past that.`);
  const next: Opening = { ...s, times: [...s.times], amounts: [...s.amounts], slot: t.slot };
  if (t.tier === "freeze" || t.tier === "thaw") {
    if (amount !== 0n || fee !== 0n) throw new Error("A freeze and its end move nothing.");
    next.frozenUntil = t.tier === "freeze" ? String(slot + n(p.freezeFor)) : "0";
    return next;
  }
  if (amount <= fee) throw new Error("A payment pays the address something beyond its fee.");
  if (t.tier === "cold") return next;
  const [oldest, ...rest] = recent(p, s, slot), paid = rest.reduce((a, b) => a + b, 0n), cap = n(t.tier === "hot" ? p.hot : p.standard);
  if (oldest !== 0n) throw new Error(`Four payments of one or two devices fit ${p.window} batches. The next is good from slot ${n(s.times[0]) + n(p.window)}.`);
  if (t.tier === "hot" && amount > n(p.perTx)) throw new Error(`One device pays at most ${sol(p.perTx)} at once.`);
  if (paid + amount > cap) throw new Error(`${t.tier === "hot" ? "One device pays" : "Two devices pay"} at most ${sol(cap)} in ${p.window} batches, and ${sol(paid)} of that is paid.`);
  next.times = [s.times[1], s.times[2], s.times[3], t.slot];
  next.amounts = [s.amounts[1], s.amounts[2], s.amounts[3], t.debit];
  next.spent = String(n(s.spent) + amount);
  return next;
}

/** The most that leaves the wallet in `slot` by one device and by two, the fee with it; `0n` where nothing does. */
export function allowance(p: Terms, s: Opening, slot: bigint): { hot: bigint; standard: bigint; frozen: boolean } {
  const frozen = slot < n(s.frozenUntil), [oldest, ...rest] = recent(p, s, slot), paid = rest.reduce((a, b) => a + b, 0n);
  const ever = n(p.drawdown) - n(s.spent), least = (...l: bigint[]) => l.reduce((a, b) => a < b ? a : b), room = (cap: string) => n(cap) > paid ? n(cap) - paid : 0n;
  if (frozen || oldest !== 0n || ever <= 0n) return { hot: 0n, standard: 0n, frozen };
  return { hot: least(n(p.perTx), room(p.hot), ever), standard: least(room(p.standard), ever), frozen };
}

const b64 = (b: Uint8Array) => { let s = ""; for (const x of b) s += String.fromCharCode(x); return btoa(s).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, ""); };
const un64 = (s: string) => Uint8Array.from(atob(s.replace(/-/g, "+").replace(/_/g, "/")), c => c.charCodeAt(0));
const WALLET = "solana2-wallet-of-three:", TURN = "solana2-turn-of-three:";
/** How long a one-time signature is (`step::Signature::BYTES`). */
const SIGNATURE = 24 + 32 * (128 + 10);

function readTerms(v: unknown): Terms {
  const t = v as Terms | null;
  if (!t || typeof t !== "object" || !is32(t.charter) || !is32(t.payee) || !Array.isArray(t.devices) || t.devices.length !== 3 || !t.devices.every(is32) ||
      ![t.window, t.perTx, t.hot, t.standard, t.freezeFor, t.drawdown].every(isNum)) throw new Error("Not the terms of a wallet of three devices.");
  return { charter: t.charter, devices: [t.devices[0], t.devices[1], t.devices[2]], payee: t.payee, window: t.window, perTx: t.perTx, hot: t.hot, standard: t.standard, freezeFor: t.freezeFor, drawdown: t.drawdown };
}
function readOpening(v: unknown): Opening {
  const o = v as Opening | null, four = (l: unknown): l is Four => Array.isArray(l) && l.length === 4 && l.every(isNum);
  if (!o || typeof o !== "object" || !is32(o.wallet) || ![o.slot, o.frozenUntil, o.spent].every(isNum) || !four(o.times) || !four(o.amounts)) throw new Error("Not the state of a wallet of three devices.");
  return { wallet: o.wallet, slot: o.slot, frozenUntil: o.frozenUntil, spent: o.spent, times: [...o.times] as Four, amounts: [...o.amounts] as Four };
}
function readWallet(v: unknown): Wallet {
  const w = v as Wallet | null;
  if (!w || typeof w !== "object" || !isNum(w.number)) throw new Error("Not a wallet of three devices.");
  return { terms: readTerms(w.terms), first: readOpening(w.first), number: w.number };
}
/** What a text says after its head, and the parts that follow that, each after a point. Space and line breaks in it are a mail program's. */
function parse(text: string, head: string, what: string): { said: Record<string, unknown>; rest: string[] } {
  const body = text.replace(/\s+/g, "");
  if (!body.startsWith(head)) throw new Error(`This is not ${what}. It begins with “${head}”.`);
  const [first, ...rest] = body.slice(head.length).split(".");
  try { return { said: JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(un64(first!))) as Record<string, unknown>, rest }; }
  catch { throw new Error(`This is not all of ${what}: some of the text is missing or changed.`); }
}
const pack = (head: string, v: unknown) => head + b64(new TextEncoder().encode(JSON.stringify(v)));

/** A wallet for another of its devices, with the state that this one keeps. Nothing in it is secret, and whoever has it sees what the wallet is and pays. */
export const walletText = (k: Pick<Kept, "terms" | "first" | "number" | "name" | "opening">): string => pack(WALLET, { terms: k.terms, first: k.first, number: k.number, name: k.name, opening: k.opening });
export function readWalletText(text: string): Wallet & { name: string; opening: Opening } {
  const v = parse(text, WALLET, "a wallet of three devices").said;
  return { ...readWallet(v), name: typeof v.name === "string" ? v.name.slice(0, 64) : "", opening: readOpening(v.opening) };
}
/** A turn with the signatures that it has, for the next device: the turn, and after it each device's signature or a dash. A signature is about 6,000 characters. */
export const turnText = (w: Wallet, { signatures, ...t }: Turn): string =>
  [pack(TURN, { wallet: { terms: w.terms, first: w.first, number: w.number }, turn: t }), ...signatures.map(s => s === null ? "-" : b64(unhex(s)))].join(".");
export function readTurnText(text: string): { wallet: Wallet; turn: Turn } {
  const { said: v, rest } = parse(text, TURN, "a turn of a wallet of three devices"), t = v.turn as Omit<Turn, "signatures"> | null;
  if (!t || typeof t !== "object" || !(t.tier in NEEDS) || ![t.nonce, t.slot, t.debit, t.fee].every(isNum) || !is32(t.salt)) throw new Error("Not a turn of a wallet of three devices.");
  if (rest.length !== 3) throw new Error("This is not all of a turn of a wallet of three devices: some of the text is missing or changed.");
  const signatures = rest.map(s => {
    if (s === "-") return null;
    let b: Uint8Array;
    try { b = un64(s); } catch { b = new Uint8Array(); }
    if (b.length !== SIGNATURE) throw new Error("A signature in this turn is cut short.");
    return hex(b);
  }) as Turn["signatures"];
  return { wallet: readWallet(v.wallet), turn: { before: readOpening(t.before), nonce: t.nonce, slot: t.slot, tier: t.tier, debit: t.debit, fee: t.fee, salt: t.salt, signatures } };
}

const EXIT = "solana2-exit-of-three:";
export const exitText = (exit: Exit, payer: string) => pack(EXIT, { ...exit, payer });
export function readExitText(text: string): { exit: Exit; payer: string } {
  const { said: v, rest } = parse(text, EXIT, "a frozen withdrawal");
  if (rest.length || !is32(v.payer) || !is32(v.vault) || !is32(v.root) || !isNum(v.inbox) ||
      typeof v.opening !== "string" || !/^(?:[0-9a-f]{2}){1,10048}$/.test(v.opening) ||
      !Array.isArray(v.signatures) || v.signatures.length !== 3 ||
      !v.signatures.every(s => s === null || (typeof s === "string" && s.length === SIGNATURE * 2 && /^[0-9a-f]+$/.test(s))))
    throw new Error("Incomplete frozen withdrawal.");
  return { payer: v.payer, exit: { ...readWallet(v), state: readOpening(v.state), vault: v.vault, root: v.root,
    inbox: v.inbox, opening: v.opening, signatures: v.signatures as Exit["signatures"] } };
}

/** The account under the committee's last header. */
type Shown = { seq: string; lamports: string; nonce: string | null; commitment: string | null; under: string | null };
/** How a wallet stands: what its account holds and has counted to under the committee's last header, the slot of the batch that is made now, whether the state that this browser keeps is the
 *  account's, which of the devices this wallet is, and how many turns its one-time keys have left. `behind`: batches that are made and that the committee's last header does not have yet. */
export type Standing = { kept: Kept; lamports: string; nonce: string; seq: string; slot: string; behind: number; current: boolean; place: number | null; signed: string | null; left: string };
/** What came of a turn here: it waits for more devices, as text; or a batch has it. */
export type Outcome = { done: false; text: string; have: number; need: number; slot: string } | { done: true; seq: number; paid: string };

/** A turn's batch is over, or the account has gone on: it is begun again, for the next count. */
export class Missed extends Error {}

const wait = (ms: number) => new Promise(r => setTimeout(r, ms));

export class Ports {
  readonly by: Device;
  #writes: Promise<unknown> = Promise.resolve();
  constructor(by: Device) { this.by = by; }

  async #sides(): Promise<{ net: Network; node: Node }> {
    const net = await this.by.network();
    if (!net) throw new Error("No network is pinned.");
    return { net, node: new Node(net.sequencer) };
  }

  /** The key and the address of a wallet, by the program that the module pins, and the commitment of `state`. A node is not asked. */
  account(w: Wallet, state: Opening = w.first): { key: string; address: string; commitment: string } {
    const made = this.by.core.call<{ key: string; address: string; commitment: string }>({ portAccount: { terms: w.terms, first: w.first, number: w.number } });
    return state === w.first ? made : { ...made, commitment: this.by.core.call<{ commitment: string }>({ portAccount: { terms: w.terms, first: state, number: "0" } }).commitment };
  }

  async kept(): Promise<Kept[]> { return (await this.by.lists().get("ports") ?? []) as Kept[]; }
  /** Write `k`, and answer it as written: with the states that it displaced. */
  async #keep(k: Kept, fresh = false): Promise<Kept> {
    const save = async () => {
      const store = this.by.lists(), all = await this.kept();
      if (fresh) {
        // A public key can also be used by someone else. Reject reuse we
        // can see here, even after Forget. Existing accounts may still
        // choose which one will spend the tree's single exit signature.
        const used = new Set([...(await store.get("port-keys") ?? []) as string[], ...all.flatMap(w => w.terms.devices)]);
        if (k.terms.devices.some(d => used.has(d)))
          throw new Error("Make three new device keys. Two wallets sharing a key cannot both withdraw from a frozen vault.");
        await store.set("port-keys", [...used, ...k.terms.devices]);
      }
      // A committee header may be many turns ahead of the last settlement.
      // Keep displaced private states locally. walletText exports only the
      // current opening. The frozen proof selects one by its commitment.
      const prior = all.find(w => w.address === k.address);
      if (prior) {
        const history = new Map((prior.earlier ?? []).map(o => [JSON.stringify(o), o]));
        for (const old of [prior.opening, prior.next?.opening]) if (old) history.set(JSON.stringify(old), old);
        for (const current of [k.first, k.opening, k.next?.opening]) if (current) history.delete(JSON.stringify(current));
        k = { ...k, earlier: [...history.values()] };
      }
      await store.set("ports", [k, ...all.filter(x => x.address !== k.address)]);
      return k;
    };
    const write = this.#writes.then(async () => {
      let kept = k;
      const saved = async () => { kept = await save(); };
      if (globalThis.navigator?.locks) await navigator.locks.request("solana2-ports", saved);
      else await saved();
      return kept;
    });
    this.#writes = write.then(() => {}, () => {});
    return write;
  }
  async #of(address: string): Promise<Kept> {
    const k = (await this.kept()).find(x => x.address === address);
    if (!k) throw new Error("This browser does not keep that wallet. Add it from the text that one of its devices shows.");
    return k;
  }
  /** Take a wallet off this browser's list. Its device key stays in the wallet, and the account is as it was. */
  async forget(address: string): Promise<void> {
    const write = this.#writes.then(async () => this.by.lists().set("ports", (await this.kept()).filter(x => x.address !== address)));
    this.#writes = write.catch(() => {});
    return write;
  }

  /** A new key of this wallet's for one wallet of three devices. Whoever opens that wallet puts it in the terms. */
  device(): Promise<string> { return this.by.portDevice(); }

  /** Whether the pinned network takes such wallets. */
  async #takes(node: Node): Promise<void> {
    if ((await node.network()).programCalls !== true) throw new Error("This network takes no wallets of three devices: its vault does not check the proofs of programs.");
  }

  /** Open a wallet with these terms: its account is made, empty, and what it holds is paid in from Solana. */
  async open(terms: Omit<Terms, "charter">, name: string): Promise<Kept> {
    const w: Wallet = { terms: readTerms({ ...terms, charter: hex(crypto.getRandomValues(new Uint8Array(32))) }), first: FIRST, number: "0" };
    after(w.terms, FIRST, { slot: "0", tier: "thaw", debit: "0", fee: "0" });
    if ([w.terms.perTx, w.terms.hot, w.terms.standard, w.terms.drawdown].some(x => n(x) <= FEE)) throw new Error("A cap that is no more than a payment's fee lets nothing be paid.");
    const mine = (await this.by.portDevices()).map(d => d.device);
    if (!w.terms.devices.some(d => mine.includes(d))) throw new Error("None of the three keys is a device key of this wallet. Make one here first.");
    await this.#takes((await this.#sides()).node);
    const { key, address } = this.account(w), k: Kept = { ...w, address, key, name: name.trim().slice(0, 64), opening: FIRST };
    // Kept before it is sent: the terms are what the address is made of, and an answer may be lost.
    await this.#keep(k, true);
    await this.make(address);
    return k;
  }

  /** Send the opening of a wallet that this browser keeps, again where the first answer was lost. The node makes one account at an address. */
  async make(address: string): Promise<void> {
    const k = await this.#of(address), { node } = await this.#sides(), { key, commitment } = this.account(k);
    await this.#takes(node);
    await node.submit({ kind: "create_account", vk: words(key), commitment: words(commitment), number: new U64(BigInt(k.number)), signer_pubkey_hex: null });
  }

  /** Keep a wallet that another of its devices opened, from its text. The state in the text is kept where it is the account's. */
  async add(text: string): Promise<Standing> {
    const w = readWalletText(text), { key, address } = this.account(w), had = (await this.kept()).find(x => x.address === address);
    const shown = await this.#shown(address, key);
    if (!shown) throw new Error("No account is at this wallet's address in the pinned network. Whoever opened it is in another network, or its batch is not there yet.");
    const state = [w.opening, had?.next?.opening, had?.opening, w.first].find(o => o && this.#is(w, o, shown));
    await this.#keep({ terms: w.terms, first: w.first, number: w.number, address, key, name: had?.name || w.name, opening: state ?? had?.opening ?? w.opening });
    return this.standing(address);
  }

  #is(w: Wallet, state: Opening, shown: Shown): boolean { return this.account(w, state).commitment + "00".repeat(18) === shown.commitment; }

  /** The account at `address` under the committee's last header, if it is under `key`: `null` where the node has none. */
  async #shown(address: string, key: string): Promise<Shown | null> {
    const { net, node } = await this.#sides(), a = await node.account(address);
    if (a === null) return null;
    const opening = Object.values(a.escape).find(o => typeof o === "string" && o.length > 0);
    if (!opening) throw new Error("The node does not open the account.");
    const shown = this.by.core.call<Shown>({ verifyAccount: { anchor: net.anchor, account: { address, opening, held: null } } }, unhex(a.package_hex));
    if (shown.under !== key || shown.nonce === null || shown.commitment === null)
      throw new Error("The account at this address is not under the key that these terms make with the wallet's program. Nothing is signed for it.");
    return shown;
  }

  /** How the wallet at `address` stands. The state that a turn signed here came to takes the place of the kept one when the account shows it. */
  async standing(address: string): Promise<Standing> {
    let k = await this.#of(address);
    const { node } = await this.#sides(), [shown, next, devices] = await Promise.all([this.#shown(address, k.key), node.next(), this.by.portDevices()]);
    if (!shown) throw new Error("No account is at this wallet's address yet. A wallet that was just opened is there with its batch.");
    let current = this.#is(k, k.opening, shown);
    if (!current && k.next && this.#is(k, k.next.opening, shown)) { k = await this.#keep({ ...k, opening: k.next.opening, next: undefined }); current = true; }
    // The account has counted past a turn that was signed here, and is not in the state that it came to: another turn took its place.
    else if (k.next && n(shown.nonce!) > n(k.next.nonce)) { k = await this.#keep({ ...k, next: undefined }); }
    const behind = Number(n(next.seq) - 1n - n(shown.seq));
    const place = k.terms.devices.findIndex(d => devices.some(x => x.device === d)), signed = place < 0 ? null : devices.find(x => x.device === k.terms.devices[place])!.signed;
    const from = signed !== null && n(signed) + 1n > n(shown.nonce!) ? n(signed) + 1n : n(shown.nonce!);
    return { kept: k, lamports: shown.lamports, nonce: shown.nonce!, seq: shown.seq, slot: next.slot, behind: behind > 0 ? behind : 0, current, place: place < 0 ? null : place, signed, left: String(from < TURNS ? TURNS - from : 0n) };
  }

  /** How the wallet stands, for a turn to begin from. A turn that was signed here may be in a batch that the committee's last header does not have yet: then the account is read again, for
   *  what is signed from the state before that batch is refused, and its one-time key is spent. */
  async #settled(address: string): Promise<Standing> {
    for (let tries = 0; ; tries++) {
      const s = await this.standing(address);
      if (!s.kept.next || s.behind === 0 || n(s.kept.next.slot) >= n(s.slot)) return s;
      if (tries === 20) throw new Error("A turn that this device signed may be in a batch that is not certified yet. Try again in a moment.");
      await wait(1_000);
    }
  }

  /** Begin a turn on this device and sign it: `lamports` to the wallet's address by `tier`, a freeze, or its end. `ahead` batches after the one that is made now take it, for a turn that
   *  has to go round other devices in a network that makes batches all the time. Where this device's signature is enough the turn is proved and sent. */
  async begin(address: string, tier: Tier, lamports: bigint, ahead = 0n): Promise<Outcome> {
    const s = await this.#settled(address), k = s.kept, moves = tier !== "freeze" && tier !== "thaw";
    if (!s.current) throw new Error("Another device has moved the wallet since this browser saw it. Add the wallet’s text from that device, which has its state.");
    if (s.place === null) throw new Error("This wallet is none of the three devices.");
    const nonce = s.signed !== null && n(s.signed) + 1n > n(s.nonce) ? n(s.signed) + 1n : n(s.nonce);
    if (nonce >= TURNS) throw new Error("The devices have signed for every count that they have keys for. Nothing more leaves this wallet.");
    const debit = moves ? lamports + FEE : 0n;
    if (moves && (lamports <= 0n || debit > n(s.lamports))) throw new Error(lamports <= 0n ? "Enter an amount." : `The wallet holds ${sol(s.lamports)}, and this pays ${sol(debit)} with its fee.`);
    const turn: Turn = { before: k.opening, nonce: String(nonce), slot: String(n(s.slot) + ahead), tier, debit: String(debit), fee: String(moves ? FEE : 0n),
      salt: hex(crypto.getRandomValues(new Uint8Array(32))), signatures: [null, null, null] };
    return this.#sign(k, turn, s.place);
  }

  /** Sign a turn that another device began, from its text. The wallet is kept here if it was not. */
  async cosign(text: string): Promise<Outcome> {
    const { wallet, turn } = readTurnText(text), { address, key } = this.account(wallet);
    let k = (await this.kept()).find(x => x.address === address);
    if (!k) { k = { ...wallet, address, key, name: "", opening: turn.before }; await this.#keep(k); }
    const s = await this.#settled(address);
    if (s.place === null) throw new Error("This wallet is none of the three devices.");
    if (n(turn.nonce) < n(s.nonce)) throw new Missed("The wallet has gone on since this turn was begun. It is begun again.");
    if (n(turn.slot) < n(s.slot)) throw new Missed(`This turn was for the batch of slot ${turn.slot}, which is over: the ledger makes slot ${s.slot} now. It is begun again, and each device signs with its next one-time key.`);
    const shown = await this.#shown(address, key);
    if (!shown || !this.#is(k, turn.before, shown)) throw new Error("This turn begins from another state than the account has under the committee’s last header. Nothing is signed.");
    if (n(turn.debit) > n(shown.lamports)) throw new Error(`The wallet holds ${sol(shown.lamports)}, and this turn pays ${sol(turn.debit)} with its fee.`);
    if (!s.current) await this.#keep(k = { ...s.kept, opening: turn.before, next: undefined });
    return this.#sign(s.current ? s.kept : k, turn, s.place);
  }

  /** Have the user approve the turn, keep the state that it comes to, and send it on: to the next device as text, or to a batch. */
  async #sign(k: Kept, turn: Turn, place: number): Promise<Outcome> {
    const next = after(k.terms, turn.before, turn);
    const signed = await this.by.approve({ port: { terms: k.terms, first: k.first, number: k.number, ...turn, device: k.terms.devices[place] } }) as { signatures: Turn["signatures"]; account: string; commitment: string };
    // The module runs the program's rule itself. Where this page's reading of it comes to another state, the page is wrong and stops.
    if (signed.account !== k.address || signed.commitment !== this.account(k, next).commitment) throw new Error("The wallet signed for another state than this page expected. Nothing was sent.");
    const done: Turn = { ...turn, signatures: signed.signatures }, have = done.signatures.filter(s => s !== null).length, need = NEEDS[turn.tier];
    await this.#keep({ ...k, next: { opening: next, nonce: turn.nonce, slot: turn.slot } });
    if (have < need) return { done: false, text: turnText(k, done), have, need, slot: turn.slot };
    return this.#send(k, done, next);
  }

  /** Have a node make the proof of a turn that enough devices signed, in the batch of its slot, and hand it in. The node that makes the proof sees the terms and the state. */
  async #send(k: Kept, turn: Turn, next: Opening): Promise<Outcome> {
    const { node } = await this.#sides();
    await this.#takes(node);
    for (let waited = 0; ; waited += 1_000) {
      const slot = n((await node.next()).slot);
      if (slot > n(turn.slot)) throw new Missed(`The batch of slot ${turn.slot} is over before the turn could be sent. It is begun again, and each device signs with its next one-time key.`);
      if (slot === n(turn.slot)) break;
      if (waited >= 600_000) throw new Error(`The ledger is at slot ${slot}, and this turn is for slot ${turn.slot}. A network that makes a batch only when somebody sends something does not get there by itself: keep the text, and send it when the ledger is there.`);
      await wait(1_000);
    }
    const words64 = (x: string) => new U64(x), state = (o: Opening) => ({ wallet_hex: o.wallet, slot: words64(o.slot), frozen_until: words64(o.frozenUntil), spent: words64(o.spent), times: o.times.map(words64), amounts: o.amounts.map(words64) });
    const t = k.terms, commitment = this.account(k, next).commitment;
    const proved = await node.portProve({
      terms: { charter_hex: t.charter, devices_hex: t.devices, payee_hex: t.payee, window: words64(t.window), per_tx: words64(t.perTx), hot: words64(t.hot), standard: words64(t.standard), freeze_for: words64(t.freezeFor), drawdown: words64(t.drawdown) },
      before: state(turn.before), next_wallet_hex: turn.before.wallet, account_hex: k.address, nonce: words64(turn.nonce), slot: words64(turn.slot), tier: turn.tier,
      debit: words64(turn.debit), fee: words64(turn.fee), salt_hex: turn.salt, signatures_hex: turn.signatures,
    });
    if (proved.commitment_hex !== commitment) throw new Error("The node made a proof of another turn than the devices signed. Nothing was sent.");
    // The turn is made here of what the devices signed. Of the node's answer it has the proof alone.
    const receipt = await node.portTurn({ account_hex: k.address, commitment_hex: commitment, nonce: words64(turn.nonce), debit: words64(turn.debit), fee: words64(turn.fee),
      payee_hex: n(turn.debit) === 0n ? null : t.payee, salt_hex: turn.salt, proof_hex: proved.proof_hex });
    return { done: true, seq: receipt.seq, paid: String(n(turn.debit) - n(turn.fee)) };
  }

  /** A handoff is self-contained. A cosigner need not have kept the wallet
   * or its latest state, or have a node or a copy of the whole ledger. */
  checkExit(exit: Exit): Check {
    return this.by.core.call<Check>({ checkPortExit: exit });
  }

  /** A pending live turn may be the last one settled. Try both openings
   * against the frozen record, then the initial state for an unused port. */
  recoverExit(w: Wallet & Pick<Kept, "opening" | "next" | "earlier">, proof: Pick<Exit, "vault" | "root" | "inbox" | "opening">): Exit {
    const { terms, first, number } = w;
    for (const state of [w.next?.opening, w.opening, first, ...(w.earlier ?? [])]) {
      if (!state) continue;
      const exit: Exit = { terms, first, number, state, ...proof, signatures: [null, null, null] };
      try { this.checkExit(exit); return exit; } catch { /* only an authenticated match will be used */ }
    }
    throw new Error("No saved state matches the funded frozen account. Try the wallet text from the last device to move it and the final exit.ssq.");
  }

  async signExit(exit: Exit, payer: string): Promise<Exit> {
    const before = this.checkExit(exit), mine = await this.by.portDevices();
    const at = exit.terms.devices.findIndex((d, i) => !exit.signatures[i] && mine.some(m => m.device === d));
    if (at < 0) throw new Error("This wallet has no unsigned device key for this withdrawal.");
    const answer = await this.by.approve({ portExit: { exit, payer, device: exit.terms.devices[at] } });
    const signed = { ...exit, signatures: answer.signatures as Exit["signatures"] };
    if (answer.account !== before.account || answer.commitment !== before.commitment || !signed.signatures[at]
        || exit.signatures.some((s, i) => i !== at && signed.signatures[i] !== s)
        || this.checkExit(signed).message !== before.message) throw new Error("The wallet returned a different withdrawal.");
    return signed;
  }

  /** Send a turn that all its devices signed, from its text: for one that waited for its slot, or whose answer was lost. The node refuses what is not for the batch that it makes. */
  async send(text: string): Promise<Outcome> {
    const { wallet, turn } = readTurnText(text), { address } = this.account(wallet), k = await this.#of(address);
    if (turn.signatures.filter(s => s !== null).length < NEEDS[turn.tier]) throw new Error("Not enough devices have signed this turn yet.");
    return this.#send(k, turn, after(k.terms, turn.before, turn));
  }
}

/** The address on Solana that a wallet pays, as people write it. */
export const payeeOf = (t: Terms): string => base58(t.payee);
/** Terms from what somebody typed: three device keys in hex, an address on Solana, and amounts in lamports. */
export function termsOf(devices: readonly string[], payee: string, caps: Record<"window" | "perTx" | "hot" | "standard" | "freezeFor" | "drawdown", bigint>): Omit<Terms, "charter"> {
  const keys = devices.map(d => d.trim().toLowerCase());
  if (keys.length !== 3 || !keys.every(is32)) throw new Error("A device’s key is 64 letters and digits, as the device shows it.");
  if (new Set(keys).size !== 3) throw new Error("The three devices have three different keys.");
  const { window, perTx, hot, standard, freezeFor, drawdown } = caps;
  if (window <= 0n || freezeFor <= 0n) throw new Error("A window and a freeze last at least one batch.");
  if (perTx > hot || hot > standard || standard > drawdown) throw new Error("Set the caps from the smallest to the largest: at once, by one device in a window, by two in a window, by one or two ever.");
  return { devices: [keys[0]!, keys[1]!, keys[2]!], payee: address32(payee), window: String(window), perTx: String(perTx), hot: String(hot), standard: String(standard), freezeFor: String(freezeFor), drawdown: String(drawdown) };
}
