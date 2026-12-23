// SPDX-License-Identifier: AGPL-3.0-or-later
// What the wallet itself does with the pinned network: it asks the node and Solana, checks what they say with its own module, and sends
// what the user approved. Everything that is signed or proved goes through `Wallet.approve`, which shows it first.
//
// The node is not believed: a state counts when the pinned committee signed its header, and an account when it opens under that header.
// The list of notes is the node's word. One that is made up cannot be spent, and one kept back is missing here.
import { Node, type NodeBatch, type NodeState, Solana, U64, words } from "./node.ts";
import type { Core } from "./core.ts";
import type { Holding, Network, ShieldedAccount, Store } from "./wallet.ts";
import { address32, unhex } from "./wire.ts";

type Checked = { seq: string; postState: string; signers: number; soundnessBits: number };
/** An account under a header of the committee's. */
type Shown = { seq: string; lamports: string; asset: string; tokens: string; nonce: string | null; commitment: string | null; mine: boolean; plain: boolean; held: { owner: string; data: string; number: string } | null };

/** Lamports the ledger is paid for an order or an exit. */
const FEE = 5_000n;
/** Slots of the ledger, one a batch, that an offer is good for. */
const GOOD_FOR = 20n;
/** The state an account is made with that a key alone signs for. It says nothing. */
const PLAIN = "01" + "00".repeat(31);

export type Entry = {
  id: string; at: number; title: string; status: "working" | "done" | "failed"; detail: string;
  /** The batch that has it. */
  seq?: string;
  /** Lamports on their way to L1. */
  exit?: { to: string; lamports: string; index: number; claimed: boolean };
};
export type Exit = { id: string; seq: string; lamports: string; settled: boolean; claimed: boolean };
type Or<T> = T | { error: string };
export type Overview = {
  network: { name: string; node: string };
  batch: Or<{ seq: string; postState: string; signers: number; soundnessBits: number; bytes: number } | null>;
  notes: Holding[]; asset: string | null; pool: NodeState["pool"];
  /** The account at the wallet's own address in the ledger: `null` when the node says there is none. */
  account: Or<Shown | null>;
  solana: Or<{ balance: string; settled: string }>;
  exits: Exit[]; activity: Entry[];
};
export type Crossing = { where: string; solana: { owner: string; lamports: string; bytes: number } | null; shell: { phase: string; owner: string; number: string } | null; ledger: Shown | null };

const said = (e: unknown) => e instanceof Error ? e.message : String(e);
const failing = <T>(p: Promise<T>): Promise<Or<T>> => p.catch(e => ({ error: said(e) }));
const wait = (ms: number) => new Promise(r => setTimeout(r, ms));

/** Who works the network: the wallet itself, or a page of ours that asks it through its Wallet Standard features. */
export interface Party {
  /** Of a page, the module without keys. */
  readonly core: Core;
  readonly store: Store;
  readonly account: { address: string; publicKey: string } | undefined;
  network(): Promise<Network | undefined>;
  pins(): Promise<Record<string, unknown>>;
  /** Have the user approve a request, and get what it was signed or proved to. */
  approve(request: Record<string, unknown>): Promise<Record<string, unknown>>;
  holdings(of: ShieldedAccount): Promise<Holding[]>;
  /** A payment address of the wallet. */
  receive(nonce: bigint): Promise<string>;
}

export class Ledger {
  readonly wallet: Party;
  /** What this instance is at. An entry of an earlier one that still says so was cut short. */
  readonly #working = new Set<string>();
  #writes: Promise<unknown> = Promise.resolve();
  constructor(wallet: Party) { this.wallet = wallet; }

  async #sides(): Promise<{ n: Network; node: Node; solana: Solana }> {
    const n = await this.wallet.network();
    if (!n) throw new Error("No network is pinned.");
    return { n, node: new Node(n.sequencer), solana: new Solana(n.rpc) };
  }
  async #pinned(): Promise<{ n: Network; node: Node; solana: Solana; me: string; address: string }> {
    const a = this.wallet.account;
    if (!a) throw new Error("The wallet is locked.");
    return { ...await this.#sides(), me: a.publicKey, address: a.address };
  }

  // --- What there is ---

  /** The node's state, if it is the one that the committee signed last. */
  #checked(n: Network, s: NodeState): Checked | null {
    if (!s.light) return null;
    const c = this.wallet.core.call<Checked>({ verifyLight: { anchor: n.anchor } }, unhex(s.light));
    if (c.postState !== s.commitment || BigInt(c.seq) + 1n !== BigInt(s.batches)) throw new Error("The node shows another state than the committee signed.");
    return c;
  }

  async #account(address: string): Promise<Shown | null> {
    const { n, node } = await this.#sides(), a = await node.account(address), me = this.wallet.account?.publicKey;
    if (a === null) return null;
    const opening = a.escape.self ?? a.escape.signer ?? a.escape.one_time ?? a.escape.owner;
    if (!opening) throw new Error("The node does not open the account.");
    const shown = this.wallet.core.call<Shown>({ verifyAccount: { anchor: n.anchor, me, account: { address, opening,
      held: a.owner_hex === null ? null : { owner: a.owner_hex, data: a.data_hex, number: a.number } } } }, unhex(a.package_hex));
    // What an account that left leaves behind: an address where nothing is.
    return shown.plain && shown.lamports === "0" ? null : shown;
  }

  async #settled(n: Network, solana: Solana): Promise<{ settled: string; data: Uint8Array }> {
    const { vault } = this.wallet.core.call<{ vault: string }>({ places: { pins: await this.wallet.pins() } }), a = await solana.account(vault);
    if (!a || address32(a.owner) !== n.bridge) throw new Error("The pinned vault is not on this Solana.");
    return { settled: this.wallet.core.call<{ settled: string }>("vault", a.data).settled, data: a.data };
  }

  async overview(): Promise<Overview> {
    const { n, node, solana, me, address } = await this.#pinned();
    const [s, account, l1] = await Promise.all([node.state(), failing(this.#account(me)),
      failing(Promise.all([solana.balance(address), this.#settled(n, solana)]).then(([b, v]) => ({ balance: String(b), settled: v.settled })))]);
    let batch: Overview["batch"];
    try { const c = this.#checked(n, s); batch = c && { seq: c.seq, postState: c.postState, signers: c.signers, soundnessBits: c.soundnessBits, bytes: s.light.length / 2 }; } catch (e) { batch = { error: said(e) }; }
    const good = !batch || !("error" in batch);
    const notes = good && s.of ? await this.wallet.holdings(s.of) : [];
    const activity = await this.activity();
    const exits = await Promise.all(activity.filter(a => a.exit && a.seq).map(async (a): Promise<Exit> => {
      const settled = !("error" in l1) && BigInt(l1.settled) > BigInt(a.seq!);
      return { id: a.id, seq: a.seq!, lamports: a.exit!.lamports, settled, claimed: a.exit!.claimed || (settled && (await failing(this.#claim(a)) as { claimed?: boolean }).claimed === true) };
    }));
    return { network: { name: n.name, node: node.url }, batch, notes, asset: s.of?.asset ?? null, pool: s.pool, account, solana: l1, exits, activity };
  }

  /** Where the Solana account at `text` is, as each side says it. */
  async crossing(text: string): Promise<Crossing> {
    const { solana } = await this.#sides(), address = address32(text), pins = await this.wallet.pins();
    const places = this.wallet.core.call<{ shell: string }>({ places: { pins, account: address } });
    const [above, kept, ledger] = await Promise.all([solana.account(text.trim()), solana.account(places.shell), this.#account(address)]);
    const shell = kept?.data.length ? this.wallet.core.call<{ phase: string; owner: string; number: string }>({ shell: { pins, account: address } }, kept.data) : null;
    const where = ledger?.held || ledger?.plain ? "On SolanaSquared, as the committee's header has it."
      : shell?.phase === "home" ? "Back on Solana, for its program to fetch."
      : shell?.phase === "away" ? "Away from Solana: on its way in, or on its way home for somebody to land."
      : above ? "On Solana." : "Nowhere that either side shows.";
    return { where, shell, ledger, solana: above ? { owner: address32(above.owner), lamports: String(above.lamports), bytes: above.data.length } : null };
  }

  // --- What was done ---

  async activity(): Promise<Entry[]> {
    const l = (await this.wallet.store.get("activity") ?? []) as Entry[];
    return l.map(e => e.status === "working" && !this.#working.has(e.id) ? { ...e, status: "failed", detail: "The browser stopped the wallet meanwhile. It may have been carried out: look at what you hold." } : e);
  }

  #note(id: string, change: Partial<Entry>): Promise<void> {
    const done = this.#writes.then(async () => {
      const l = await this.activity(), at = l.findIndex(e => e.id === id);
      if (at < 0) l.unshift({ id, at: Date.now(), title: "", status: "working", detail: "", ...change }); else l[at] = { ...l[at]!, ...change };
      // An exit that nobody claimed is kept: it is how the wallet finds it.
      await this.wallet.store.set("activity", l.filter((e, i) => i < 30 || (e.exit && !e.exit.claimed)));
    });
    this.#writes = done.catch(() => {});
    return done;
  }

  /** Do something that takes a while. The toolbar's page may close meanwhile: what became of it is in the list. */
  async #do(title: string, run: () => Promise<Partial<Entry>>): Promise<Entry> {
    const id = crypto.randomUUID();
    this.#working.add(id);
    try {
      await this.#note(id, { title });
      await this.#note(id, { status: "done", ...await run() });
    } catch (e) {
      await this.#note(id, { status: "failed", detail: said(e) });
      throw e;
    } finally { this.#working.delete(id); }
    return (await this.activity()).find(e => e.id === id)!;
  }

  /** Until the node has batch `seq`: the state then, checked. */
  async #until(node: Node, n: Network, seq: bigint): Promise<NodeState> {
    for (const end = Date.now() + 120_000; ; await wait(300)) {
      const s = await node.state();
      if (BigInt(s.batches) > seq) { this.#checked(n, s); return s; }
      if (Date.now() > end) throw new Error("The node has not shown batch " + seq + " yet.");
    }
  }

  async #shielded(node: Node, n: Network): Promise<NodeState & { of: NonNullable<NodeState["of"]> }> {
    const s = await node.state();
    this.#checked(n, s);
    if (!s.of) throw new Error("This network has no shielded account.");
    return s as NodeState & { of: NonNullable<NodeState["of"]> };
  }

  // --- Shielded notes ---

  async quote(sell: boolean, amount: bigint): Promise<string> { return (await (await this.#pinned()).node.quote(sell, amount)).pays; }

  faucet(): Promise<Entry> {
    return this.#do("Test notes", async () => {
      const { node, n } = await this.#pinned();
      const address = await this.wallet.receive(crypto.getRandomValues(new BigUint64Array(1))[0]!);
      await node.desk("/faucet", { address });
      const s = await node.state();
      return { seq: this.#checked(n, s)?.seq ?? "0", detail: "Two notes were paid to a new address of this wallet." };
    });
  }

  /** `to` is a payment address of somebody else, who is paid instead of this wallet. */
  swap(sell: boolean, amount: bigint, least: bigint, to?: string): Promise<Entry> {
    return this.#do("Shielded swap", async () => {
      const { node, n } = await this.#pinned(), { of, slot } = await this.#shielded(node, n), until = BigInt(slot) + GOOD_FOR;
      const p = await this.wallet.approve({ shieldedSwap: { of, sell, amount, least, until, to } });
      const done = await node.desk<{ paid: string; commitment: string }>("/swap", { offer: p.offer, until, spend: p.spend, payout: p.payout, change: p.change });
      const s = await this.#shielded(node, n), seq = this.#checked(n, s)!.seq, proved = `Proved on this device in ${String(p.spend).length / 2} bytes`;
      if (to !== undefined) return { seq, detail: `${proved}. The holder of the other address is paid ${done.paid} ${sell ? "lamports" : "units of asset " + of.asset}, as the node says.` };
      const held = await this.wallet.holdings(s.of), got = held.find(h => h.commitment === done.commitment);
      // A page that the user showed no notes has only the node's word.
      if (!held.length) return { seq, detail: `${proved}. The node says it paid ${done.paid} ${sell ? "lamports" : "units of asset " + of.asset} as a new note.` };
      if (!got || BigInt(got.amount) < least) throw new Error("The node says the swap was made, and shows no note of it that pays the limit.");
      return { seq, detail: `${proved}, and paid ${got.amount} ${got.asset === "0" ? "lamports" : "units of asset " + got.asset} as a new note.` };
    });
  }

  /** Lamports of a note to an address on L1, without a word on whose they were. */
  exit(to: string, lamports: bigint): Promise<Entry> {
    return this.#do("Shielded exit", async () => {
      const { node, n } = await this.#pinned(), { of, batches } = await this.#shielded(node, n), at = address32(to);
      const p = await this.wallet.approve({ shieldedExit: { of, to: at, lamports, fee: FEE } });
      await node.desk("/exit", { to: at, lamports, fee: FEE, spend: p.spend, change: p.change });
      return this.#left(node, n, BigInt(batches), at, lamports);
    });
  }

  /** Find the exit in the batches from `from` on, by the headers. */
  async #left(node: Node, n: Network, from: bigint, to: string, lamports: bigint): Promise<Partial<Entry>> {
    const s = await node.state(), known = new Set((await this.activity()).filter(a => a.exit).map(a => a.seq + "/" + a.exit!.index));
    this.#checked(n, s);
    for (let seq = from; seq < BigInt(s.batches); seq++) {
      const b = await node.batch(seq), paying = await this.#paying(b, to);
      const found = paying.find(x => BigInt(b.exits[x.index]!.lamports) === lamports && !known.has(seq + "/" + x.index));
      if (found) return { seq: String(seq), exit: { to, lamports: String(lamports), index: found.index, claimed: false }, detail: "It is in a certified batch. When that is settled on Solana, claim it." };
    }
    throw new Error("The node took the exit, and shows no batch that pays it.");
  }

  // --- The public account ---

  async #mine(): Promise<Shown & { nonce: string; commitment: string }> {
    const a = await this.#account((await this.#pinned()).me);
    if (!a) throw new Error("Open the public account first.");
    // Whoever is first makes the account at an address, under a key of their choice.
    if (!a.mine) throw new Error("The account at your address is under somebody else's key. Pay nothing into it.");
    return a as Shown & { nonce: string; commitment: string };
  }

  /** Make the account at the wallet's own address, under its Ed25519 key. */
  open(): Promise<Entry> {
    return this.#do("Public account", async () => {
      const { node, n, me } = await this.#pinned(), vk = this.wallet.core.call<string>({ signerKey: { me } });
      const { seq } = await node.submit({ kind: "create_account", key: words(me), vk: words(vk), commitment: words(PLAIN), signer_pubkey_hex: me });
      await this.#until(node, n, BigInt(seq));
      await this.#mine();
      return { seq: String(seq), detail: "It is at your Solana address, under your Ed25519 key." };
    });
  }

  /** Lamports from L1 into it. Where nothing is yet, a network that runs Solana programs makes a Solana account of them. */
  deposit(lamports: bigint): Promise<Entry> {
    return this.#do("Deposit from Solana", async () => {
      const { n, solana, me } = await this.#pinned(), pins = await this.wallet.pins(), at = await this.#account(me);
      const before = at?.plain || (at === null && n.solana !== null) ? at : await this.#mine();
      const { data } = await this.#settled(n, solana), blockhash = address32(await solana.blockhash());
      const transaction = this.wallet.core.call<string>({ deposit: { pins, me, deposit: { to: me, lamports: String(lamports), blockhash } } }, data);
      const signature = await this.#sendL1(solana, transaction);
      for (const end = Date.now() + 90_000; Date.now() < end; await wait(500)) {
        const now = await this.#account(me);
        if (now && BigInt(now.lamports) >= BigInt(before?.lamports ?? 0) + lamports) return { seq: now.seq, detail: "Solana took it as " + signature + ", and the account has it." };
      }
      return { detail: "Solana took it as " + signature + ". No batch has taken it in yet." };
    });
  }

  async #sendL1(solana: Solana, transaction: string): Promise<string> {
    const { signedTransaction } = await this.wallet.approve({ transaction: { transaction } });
    return solana.send(unhex(String(signedTransaction)));
  }

  /** An order to the pool from the public account, which everybody sees. */
  order(sell: boolean, amount: bigint, least: bigint): Promise<Entry> {
    return this.#do("Public order", async () => {
      const { node, n, me } = await this.#pinned(), s = await node.state(), a = await this.#mine();
      this.#checked(n, s);
      if (!s.of) throw new Error("This network has no pool.");
      const until = BigInt(s.slot) + GOOD_FOR;
      const signed = await this.wallet.approve({ order: { pool: s.of.pool, asset: s.of.asset, sell, amount, least, fee: FEE, until, owner: me, nonce: a.nonce } });
      const { seq } = await node.submit({ kind: "fission_order", owner_key: words(me), signer_pubkey_hex: me, sell, amount: new U64(amount), least: new U64(least), fee: new U64(FEE), until: new U64(until), signature_hex: signed.signature });
      await this.#until(node, n, BigInt(seq));
      const now = await this.#mine(), got = sell ? BigInt(now.lamports) - BigInt(a.lamports) + FEE : BigInt(now.tokens) - BigInt(a.tokens);
      return { seq: String(seq), detail: got >= least ? `Filled: ${got} ${sell ? "lamports" : "units of asset " + s.of.asset}.` : "Not filled: the pool's price was past the limit." };
    });
  }

  /** Lamports of the public account to the wallet's own address on L1. */
  withdraw(lamports: bigint): Promise<Entry> {
    return this.#do("Withdrawal to Solana", async () => {
      const { node, n, me } = await this.#pinned(), s = await node.state(), at = await this.#account(me);
      if (at?.plain) {
        const nonce = String(crypto.getRandomValues(new BigUint64Array(1))[0]);
        const transaction = this.wallet.core.call<string>({ home: { pins: await this.wallet.pins(), me, lamports: String(lamports), nonce } });
        const signed = String((await this.wallet.approve({ transaction: { transaction } })).signedTransaction);
        // One signature, and the message.
        const { seq } = await node.submit({ kind: "message", message_hex: signed.slice(2 + 128), signatures_hex: [signed.slice(2, 2 + 128)] });
        await this.#until(node, n, BigInt(seq));
        return this.#left(node, n, BigInt(seq), me, lamports);
      }
      const a = await this.#mine(), salt = [...crypto.getRandomValues(new Uint8Array(32))].map(x => x.toString(16).padStart(2, "0")).join("");
      this.#checked(n, s);
      const signed = await this.wallet.approve({ leg: { ledger: "step", scheme: "ed25519", under: { signer: { key: me } }, key: me + "00".repeat(18), nonce: a.nonce, slot: BigInt(s.slot) + 1n, state: { same: a.commitment },
        deltas: [{ asset: "0", delta: -(lamports + FEE) }], tx: { step: { salt, exits: [{ to: me, lamports }], keys: [me] } } } });
      const { seq } = await node.submit({ kind: "transfer_or_exit", salt: words(salt), from: words(me), from_new_commitment: words(a.commitment.slice(0, 64)), to: null, to_new_commitment: null, exit_recipient_hex: me,
        lamports: new U64(lamports), asset: new U64(0n), token_amount: new U64(0n), fee: new U64(FEE), auth_hex: signed.signature, signer_pubkey_hex: me });
      await this.#until(node, n, BigInt(seq));
      return this.#left(node, n, BigInt(seq), me, lamports);
    });
  }

  // --- Claims on L1 ---

  async #paying(b: NodeBatch, to: string, record: Uint8Array = new Uint8Array()): Promise<{ index: number; claimed: boolean }[]> {
    return this.wallet.core.call({ exits: { pins: await this.wallet.pins(), of: this.#exits(b), to } }, record);
  }
  #exits(b: NodeBatch) { return { header: b.header_hex, exits: b.exits.map(x => ({ to: x.recipient_hex, lamports: x.lamports, kind: String(x.kind), data: x.what_hex })) }; }

  /** The settled batch of an exit, the batch's record on L1, and whether the exit is claimed. */
  async #claim(a: Entry): Promise<{ batch: NodeBatch; record: Uint8Array; claimed: boolean }> {
    const { node, solana } = await this.#pinned(), batch = await node.batch(BigInt(a.seq!));
    const { batch: at } = this.wallet.core.call<{ batch: string }>({ places: { pins: await this.wallet.pins(), seq: a.seq } });
    const record = (await solana.account(at))?.data ?? new Uint8Array();
    return { batch, record, claimed: (await this.#paying(batch, a.exit!.to, record)).find(x => x.index === a.exit!.index)?.claimed ?? false };
  }

  claim(id: string): Promise<Entry> {
    return this.#do("Claim on Solana", async () => {
      const a = (await this.activity()).find(e => e.id === id), { n, solana, me } = await this.#pinned();
      if (!a?.exit || a.seq === undefined) throw new Error("There is no such exit.");
      if (BigInt((await this.#settled(n, solana)).settled) <= BigInt(a.seq)) throw new Error("Its batch is not settled on Solana yet.");
      const { batch, record, claimed } = await this.#claim(a);
      if (!claimed) {
        const blockhash = address32(await solana.blockhash());
        const signature = await this.#sendL1(solana, this.wallet.core.call<string>({ claim: { pins: await this.wallet.pins(), me, claim: { of: this.#exits(batch), index: a.exit.index, blockhash } } }, record));
        await this.#note(id, { exit: { ...a.exit, claimed: true } });
        return { seq: a.seq, detail: "Solana paid it by " + signature + "." };
      }
      await this.#note(id, { exit: { ...a.exit, claimed: true } });
      return { seq: a.seq, detail: "It was claimed already." };
    });
  }
}
