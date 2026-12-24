// SPDX-License-Identifier: AGPL-3.0-or-later
// What the wallet itself does with the pinned network: it asks the node and Solana, checks what they say with its own module, and sends
// what the user approved. Everything that is signed or proved goes through `Wallet.approve`, which shows it first.
//
// The node is not believed: a state counts when the pinned committee signed its header, and an account when it opens under that header.
// The list of notes is the node's word. One that is made up cannot be spent, and one kept back is missing here.
import { type Contract, Node, type NodeBatch, type NodeState, Solana, U64, Unanswered, words } from "./node.ts";
import type { Core } from "./core.ts";
import { type Policy, policyOf } from "./credentials.ts";
import type { Holding, Network, ShieldedAccount, Store } from "./wallet.ts";
import { address32, unhex } from "./wire.ts";

type Checked = { seq: string; postState: string; signers: number; soundnessBits: number };
/** An account under a header of the committee's. */
type Shown = { seq: string; lamports: string; asset: string; tokens: string; nonce: string | null; commitment: string | null; mine: boolean; plain: boolean; held: { owner: string; data: string; number: string } | null };

/** Lamports the ledger is paid for an order or an exit. */
const FEE = 5_000n;
/** Slots of the ledger, one a batch, that an offer is good for. */
const GOOD_FOR = 20n;
/** Slots a private offer waits for its price. */
const WAITS = 1_500n;
/** The state an account is made with that a key alone signs for. It says nothing. */
const PLAIN = "01" + "00".repeat(31), PLAIN_STATE = PLAIN + "00".repeat(18);

export type Entry = {
  id: string; at: number; title: string; status: "working" | "done" | "failed"; detail: string;
  /** The batch that has it. */
  seq?: string;
  /** Lamports that came into the wallet's account by it, or went out: decimal, with a sign. */
  moved?: string;
  /** What Solana ran for it. */
  signature?: string;
  /** Lamports on their way to L1. */
  exit?: { to: string; lamports: string; index: number; claimed: boolean };
  /** Lamports in an account that this seed opens, for whoever has it. */
  link?: { seed: string; lamports: string; taken: boolean };
  /** An offer of a shielded note, by the intent's commitment and the note's nullifier. */
  offer?: { intent: string; nullifier: string; sell: boolean; amount: string; least: string; until: string };
};
/** An offer that no batch has filled yet. Its note is not spent. `over`: no batch fills it any more. */
export type Waiting = { id: string; sell: boolean; amount: string; least: string; until: string; over: boolean };
export type Payment = { id: string; seed: string; lamports: string; taken: boolean };
export type Exit = { id: string; seq: string; to: string; lamports: string; settled: boolean; claimed: boolean };
type Or<T> = T | { error: string };
export type Overview = {
  network: { name: string; node: string };
  batch: Or<{ seq: string; postState: string; signers: number; soundnessBits: number; bytes: number } | null>;
  notes: Holding[]; asset: string | null; pool: NodeState["pool"];
  /** The wallet's account in the ledger: `null` when the node says there is none. */
  account: Or<Shown | null>;
  solana: Or<{ balance: string; settled: string }>;
  exits: Exit[]; links: Payment[]; waiting: Waiting[]; activity: Entry[];
};
export type Crossing = { where: string; solana: { owner: string; lamports: string; bytes: number } | null; shell: { phase: string; owner: string; number: string } | null; ledger: Shown | null };

/** Somebody whose Solana address pays for a transaction there: the wallet itself, or another that the user holds. */
export type Payer = { publicKey: string; sign(transaction: string): Promise<string> };

const said = (e: unknown) => e instanceof Error ? e.message : String(e);
const failing = <T>(p: Promise<T>): Promise<Or<T>> => p.catch(e => ({ error: said(e) }));
/** A node's refusal of an action for want of room in the batch it is making. The next has room. */
const full = (e: unknown) => /no room left/.test(said(e));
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
  /** What the wallet's account is under on a network that takes one-time keys. */
  oneTimeKey(): Promise<string>;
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
    return { n, node: new Node(n.sequencer), solana: new Solana(n.rpc, n.sequencer) };
  }
  /** `me` is the wallet's Solana address. Its public account is under `under`, at `here`, which is made of that key: nobody makes another account there. */
  async #pinned(): Promise<{ n: Network; node: Node; solana: Solana; me: string; address: string; under: string; here: string }> {
    const a = this.wallet.account;
    if (!a) throw new Error("The wallet is locked.");
    const sides = await this.#sides(), under = sides.n.oneTime ? await this.wallet.oneTimeKey() : this.wallet.core.call<string>({ signerKey: { me: a.publicKey } }).slice(0, 64);
    return { ...sides, me: a.publicKey, address: a.address, under, here: this.wallet.core.call<string>({ accountAt: { key: under } }) };
  }

  /** The address of the wallet's account in the ledger. */
  async here(): Promise<string> { return (await this.#pinned()).here; }

  /** What anybody's account holds, by the last header: `null` where there is none. It takes no wallet. */
  async holds(address: string): Promise<string | null> { return (await this.#account(address))?.lamports ?? null; }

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
    const oneTime = n.oneTime && me !== undefined && a !== null ? await this.wallet.oneTimeKey() : undefined;
    if (a === null) return null;
    const opening = a.escape.self ?? a.escape.signer ?? a.escape.one_time ?? a.escape.owner;
    if (!opening) throw new Error("The node does not open the account.");
    const shown = this.wallet.core.call<Shown>({ verifyAccount: { anchor: n.anchor, me, oneTime, account: { address, opening,
      held: a.owner_hex === null ? null : { owner: a.owner_hex, data: a.data_hex, number: a.number } } } }, unhex(a.package_hex));
    // What an account that left leaves behind: an address where nothing is.
    return shown.plain && shown.lamports === "0" ? null : shown;
  }

  /** The wallet's public account; or, on a network that runs Solana programs, its Solana account there. */
  async #own(): Promise<Shown | null> {
    const { n, me, here } = await this.#pinned();
    return await this.#account(here) ?? (n.solana === null ? null : await this.#account(me));
  }

  async #settled(n: Network, solana: Solana): Promise<{ settled: string; data: Uint8Array }> {
    const { vault } = this.wallet.core.call<{ vault: string }>({ places: { pins: await this.wallet.pins() } }), a = await solana.account(vault);
    if (!a || address32(a.owner) !== n.bridge) throw new Error("The pinned vault is not on this Solana.");
    return { settled: this.wallet.core.call<{ settled: string }>("vault", a.data).settled, data: a.data };
  }

  async overview(): Promise<Overview> {
    const { n, node, solana, address } = await this.#pinned();
    const [s, account, l1] = await Promise.all([node.state(), failing(this.#own()),
      // What the ledger has does not wait for Solana. A public RPC can take a quarter of a minute to let a call through.
      Promise.race([failing(Promise.all([solana.balance(address), this.#settled(n, solana)]).then(([b, v]) => ({ balance: String(b), settled: v.settled }))),
        wait(2_500).then(() => ({ error: "Solana has not answered yet." }))])]);
    let batch: Overview["batch"];
    try { const c = this.#checked(n, s); batch = c && { seq: c.seq, postState: c.postState, signers: c.signers, soundnessBits: c.soundnessBits, bytes: s.light.length / 2 }; } catch (e) { batch = { error: said(e) }; }
    const good = !batch || !("error" in batch);
    const notes = good && s.of ? await this.wallet.holdings(s.of) : [];
    const activity = await this.activity();
    const exits = await Promise.all(activity.filter(a => a.exit && a.seq).map(async (a): Promise<Exit> => {
      const settled = !("error" in l1) && BigInt(l1.settled) > BigInt(a.seq!);
      const claimed = a.exit!.claimed || (settled && (await failing(this.#claim(a)) as { claimed?: boolean }).claimed === true);
      // Somebody else had it paid, as the network's faucet does.
      if (claimed && !a.exit!.claimed) { a.exit = { ...a.exit!, claimed }; await this.#note(a.id, { exit: a.exit }); }
      return { id: a.id, seq: a.seq!, to: a.exit!.to, lamports: a.exit!.lamports, settled, claimed };
    }));
    const links = (await Promise.all(activity.filter(a => a.link && a.status !== "working").map(async (a): Promise<Payment[]> => {
      const { seed, lamports, taken } = a.link!, now = taken ? "0" : await failing(this.payment(seed));
      // One that was never paid. While the node does not answer, a payment that was made still counts.
      if (now === null || (typeof now === "object" && a.status !== "done")) return [];
      if (now === "0" && !taken) await this.#note(a.id, { link: { seed, lamports, taken: true } });
      return [{ id: a.id, seed, lamports, taken: now === "0" }];
    }))).flat();
    return { network: { name: n.name, node: node.url }, batch, notes, asset: s.of?.asset ?? null, pool: s.pool, account, solana: l1, exits, links, waiting: this.#waiting(s, activity), activity };
  }

  /** The offers of this wallet whose notes nothing has spent. */
  #waiting(s: NodeState, activity: Entry[]): Waiting[] {
    const spent = new Set(s.of?.spent ?? []), there = new Set((s.of ? s.window : []).map(w => w.intent));
    return activity.filter(a => a.offer && a.status === "done" && !spent.has(a.offer.nullifier))
      .map(({ id, offer: o }) => ({ id, sell: o!.sell, amount: o!.amount, least: o!.least, until: o!.until, over: !there.has(o!.intent) }))
      // One that is over, or was taken back by hand, is only a note again.
      .filter(w => !w.over || BigInt(w.until) + WAITS > BigInt(s.slot));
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
    return l.map(e => e.status === "working" && !this.#working.has(e.id) ? { ...e, status: "failed", detail: "The page was closed before this was done. It may have gone through: check your balance." } : e);
  }

  #note(id: string, change: Partial<Entry>): Promise<void> {
    const done = this.#writes.then(async () => {
      const l = await this.activity(), at = l.findIndex(e => e.id === id);
      if (at < 0) l.unshift({ id, at: Date.now(), title: "", status: "working", detail: "", ...change }); else l[at] = { ...l[at]!, ...change };
      // An exit that nobody claimed is kept, and a link that nobody opened: it is how the wallet finds them.
      await this.wallet.store.set("activity", l.filter((e, i) => i < 30 || (e.exit && !e.exit.claimed) || (e.link && !e.link.taken)));
    });
    this.#writes = done.catch(() => {});
    return done;
  }

  /** Do something that takes a while. The toolbar's page may close meanwhile: what became of it is in the list. */
  async #do(title: string, run: (id: string) => Promise<Partial<Entry>>): Promise<Entry> {
    const id = crypto.randomUUID();
    this.#working.add(id);
    try {
      await this.#note(id, { title });
      await this.#note(id, { status: "done", ...await run(id) });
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

  /** Until `node` makes another batch than the one of slot `slot`: the slot of that. */
  async #after(node: Node, slot: string): Promise<string> {
    for (const end = Date.now() + 60_000; ; await wait(500)) {
      const next = await failing(node.next());
      if ("slot" in next && next.slot !== slot) return next.slot;
      if (Date.now() > end) throw new Error("The network is busy: its next batch is full. Try again in a minute.");
    }
  }

  /** What `look` finds once it is there. An answer that a node gave a moment ago is good for others for a second. */
  async #appears<T>(look: () => Promise<T | null | undefined>): Promise<T | null | undefined> {
    for (const end = Date.now() + 6_000; ; await wait(500)) { const x = await look(); if ((x !== null && x !== undefined) || Date.now() > end) return x; }
  }

  async #shielded(node: Node, n: Network): Promise<NodeState & { of: NonNullable<NodeState["of"]> }> {
    const s = await node.state();
    this.#checked(n, s);
    if (!s.of) throw new Error("This network has no shielded account.");
    return s as NodeState & { of: NonNullable<NodeState["of"]> };
  }

  /** What the shielded account's venue asks beside a spend, on a network where it asks for anything. */
  async #gate(node: Node): Promise<Policy | undefined> {
    // A node that has no credentials says so. One that says nothing may have them.
    const desk = await node.credentials().catch(e => { if (e instanceof Unanswered) throw e; return undefined; });
    return desk?.venues.pool ? policyOf(desk.issuer, desk.venues.pool) : undefined;
  }

  // --- Shielded notes ---

  async quote(sell: boolean, amount: bigint): Promise<string> { return (await (await this.#pinned()).node.quote(sell, amount)).pays; }

  faucet(): Promise<Entry> {
    return this.#do("Test SOL from the faucet", async () => {
      const { node, n, me, here } = await this.#pinned();
      if (n.oneTime) {
        const before = BigInt((await this.#mine()).lamports), got = await node.lamports(here, me), given = BigInt(got.lamports);
        const paid = { signature: got.signature, moved: got.lamports, detail: BigInt(got.above) ? `And ${got.above} lamports on Devnet, for this wallet's fees there.` : "" };
        for (const end = Date.now() + 120_000; Date.now() < end; await wait(1000)) {
          const now = await this.#account(here);
          if (now && BigInt(now.lamports) >= before + given) return { seq: now.seq, ...paid };
        }
        return { ...paid, detail: "Solana has it, and no batch has taken it in yet." };
      }
      const address = await this.wallet.receive(crypto.getRandomValues(new BigUint64Array(1))[0]!);
      await node.desk("/faucet", { address });
      const s = await node.state();
      return { seq: this.#checked(n, s)?.seq ?? "0", detail: "Two notes were paid to a new address of this wallet." };
    });
  }

  /** `to` is a payment address of somebody else, who is paid instead of this wallet. */
  swap(sell: boolean, amount: bigint, least: bigint, to?: string): Promise<Entry> {
    return this.#do("Private swap", async () => {
      const { node, n } = await this.#pinned(), s0 = await this.#shielded(node, n), { of } = s0, until = BigInt(s0.slot) + WAITS;
      const avoid = (await this.activity()).flatMap(a => a.offer ? [a.offer.nullifier] : []);
      const p = await this.wallet.approve({ shieldedSwap: { of, sell, amount, least, until, to, avoid, gate: await this.#gate(node) } });
      const offer = { intent: String(p.spend).slice(192, 256), nullifier: String(p.nullifier), sell, amount: String(amount), least: String(least), until: String(until) };
      const done = await node.desk<{ paid: string; left: string; commitment: string } | { waits: true }>("/swap", { offer: p.offer, until, spend: p.spend, payout: p.payout, change: p.change, admission: p.admission });
      const s = await this.#shielded(node, n), seq = this.#checked(n, s)!.seq, proved = `Proved on this device in ${String(p.spend).length / 2} bytes`;
      const [gives, wants] = sell ? ["units of asset " + of.asset, "lamports"] : ["lamports", "units of asset " + of.asset];
      if ("waits" in done) return { offer, detail: `${proved}. The price has not reached your limit, so nothing is spent. The offer waits for it.` };
      const rest = BigInt(done.left) ? ` The price reached your limit part of the way: ${done.left} ${gives} came back.` : "";
      if (to !== undefined) return { seq, detail: `${proved}. The holder of the other address is paid ${done.paid} ${wants}, as the node says.${rest}` };
      const held = await this.wallet.holdings(s.of), got = held.find(h => h.commitment === done.commitment);
      // A page that the user showed no notes has only the node's word.
      if (!held.length) return { seq, detail: `${proved}. The node says it paid ${done.paid} ${wants} as a new note.${rest}` };
      // What was taken of the offer is paid at least the limit for that part, to a unit.
      const taken = amount - BigInt(done.left);
      if (!got || (BigInt(got.amount) + 1n) * amount < least * taken) throw new Error("The node says the swap was made, and shows no note of it that pays the limit.");
      return { seq, detail: `${proved}, and paid ${got.amount} ${wants} as a new note.${rest}` };
    });
  }

  /** Take the note of an offer that was not filled back, whatever the node does with the offer. Where a venue asks for credentials, the new note is clean there only
   *  if the wallet shows its credential with this (`shown`). */
  renew(id: string, shown = false): Promise<Entry> {
    return this.#do("Offer taken back", async () => {
      const { node, n } = await this.#pinned(), { of } = await this.#shielded(node, n), offer = (await this.activity()).find(a => a.id === id)?.offer;
      if (!offer) throw new Error("There is no such offer.");
      const p = await this.wallet.approve({ shieldedRenew: { of, nullifier: offer.nullifier, gate: shown ? await this.#gate(node) : undefined } });
      await node.desk("/renew", { spend: p.spend, kept: p.change, admission: p.admission });
      const s = await this.#shielded(node, n);
      return { seq: this.#checked(n, s)!.seq, detail: `Your note of ${offer.amount} ${offer.sell ? "units of asset " + of.asset : "lamports"} or more is a new note, and no batch can fill the offer.` };
    });
  }

  /** Lamports of a note to an address on L1, without a word on whose they were. With `shown` what is left of the note stays clean at a venue that asks for
   *  credentials, and the node sees the credential's tag beside the address. */
  exit(to: string, lamports: bigint, shown = false): Promise<Entry> {
    return this.#do("Shielded exit", async () => {
      const { node, n } = await this.#pinned(), { of, batches } = await this.#shielded(node, n), at = address32(to);
      const p = await this.wallet.approve({ shieldedExit: { of, to: at, lamports, fee: FEE, gate: shown ? await this.#gate(node) : undefined } });
      await node.desk("/exit", { to: at, lamports, fee: FEE, spend: p.spend, change: p.change, admission: p.admission });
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
      if (found) return { seq: String(seq), moved: String(-(lamports + FEE)), exit: { to, lamports: String(lamports), index: found.index, claimed: false }, detail: "" };
    }
    throw new Error("The node took the exit, and shows no batch that pays it.");
  }

  // --- The public account ---

  async #mine(): Promise<Shown & { nonce: string; commitment: string }> {
    const a = await this.#account((await this.#pinned()).here);
    if (!a || a.plain) throw new Error("Open the public account first.");
    if (!a.mine) throw new Error("The account has another key now than the wallet made it with.");
    return a as Shown & { nonce: string; commitment: string };
  }

  /** Make the wallet's account, under the kind of key that the network takes. Lamports that came to its address first are in it. */
  open(): Promise<Entry> {
    return this.#do("Account opened", async () => {
      const { node, n, me, under } = await this.#pinned();
      const make = { kind: "create_account", vk: words(under), commitment: words(PLAIN), number: new U64(0n), signer_pubkey_hex: n.oneTime ? null : me };
      let seq = 0;
      for (let tries = 1; ; tries++) {
        const { slot } = await node.next();
        try { ({ seq } = await node.submit(make)); break; } catch (e) { if (!full(e) || tries === 5) throw e; await this.#after(node, slot); }
      }
      await this.#until(node, n, BigInt(seq));
      await this.#appears(() => this.#own());
      await this.#mine();
      return { seq: String(seq), detail: "" };
    });
  }

  // --- Under one-time keys ---

  /** Have the wallet sign an update of its account, whose state is `at`, and hand it in: its batch. `under` is the key of a payee's account that is made with it.
   *  A signature is for one batch. When others closed that batch meanwhile and the node refused it for that, it is signed once more, for the next one.
   *  The same payment tried again is the same message, so a try that was lost on the way uses no key up. */
  async #update(at: { nonce: string; commitment: string }, lamports: bigint, fee: bigint, what: Record<string, Record<string, unknown>>, under?: string, of?: Record<string, unknown>): Promise<bigint> {
    const { node, n } = await this.#pinned(), said = JSON.stringify([n.vault, at.nonce, String(lamports), String(fee), what]);
    const salt = [...new Uint8Array(await crypto.subtle.digest("SHA-256", new TextEncoder().encode(said)))].map(x => x.toString(16).padStart(2, "0")).join("");
    const sign = async () => await this.wallet.approve({ update: { nonce: at.nonce, commitment: at.commitment, lamports, fee, what, slot: 0n, salt } }) as { auth: string[]; from: string; to: string | null; slot: string };
    let signed = await sign(), again = true;
    const leave = what.leave as { to: string } | undefined, stays = words(PLAIN);
    const action: Record<string, unknown> = of ? { ...of, salt: words(salt), auth_hex: signed.auth.join(","), signer_pubkey_hex: null } : { kind: "transfer_or_exit", salt: words(salt), from: words(signed.from), from_new_commitment: stays, to: signed.to === null ? null : words(signed.to),
      to_new_commitment: signed.to === null ? null : stays, to_new_vk: under === undefined ? null : words(under), exit_recipient_hex: leave?.to ?? null,
      lamports: new U64(lamports), asset: new U64(0n), token_amount: new U64(0n), fee: new U64(fee), auth_hex: signed.auth.join(","), signer_pubkey_hex: null };
    const { seq: first } = await node.next(), paying = BigInt((what.take as { link: { nonce: string } } | undefined)?.link.nonce ?? at.nonce);
    // One that was signed is handed in until it is answered, for as long as its slot is the next: another message would use the key again.
    for (let tries = 1; ; tries++) {
      try {
        const { seq } = await node.submit(action);
        await this.#until(node, n, BigInt(seq));
        return BigInt(seq);
      } catch (e) {
        const late = async () => { const next = await failing(node.next()); return "slot" in next && next.slot !== signed.slot; };
        if (again && full(e)) await this.#after(node, signed.slot);
        else if (!(e instanceof Unanswered) && tries === 1 && !(again && await late())) throw e;
        if (e instanceof Unanswered) await wait(4_000);
        // It may be in a batch, though nobody said so: then the account that pays has gone on.
        const now = await failing(this.#account(signed.from));
        if (now && "nonce" in now && now.nonce !== null && BigInt(now.nonce) > paying) return BigInt(first);
        const moved = await late();
        if (!(e instanceof Unanswered) && again && moved) { again = false; signed = await sign(); action.auth_hex = signed.auth.join(","); continue; }
        if (!(e instanceof Unanswered) || tries > 15 || moved) throw e;
      }
    }
  }

  // --- Contracts with a bounty ---

  async #contract(address: string): Promise<Contract> {
    const { n, node } = await this.#pinned(), s = await node.state();
    this.#checked(n, s);
    const c = s.contracts?.find(c => c.address === address);
    if (!c) throw new Error("The network has no such contract.");
    return c;
  }

  /** Lamports of the wallet's account into a contract, for its owner to pay out or for whoever makes its circuit cheaper. */
  fund(contract: string, principal: bigint, bounty: bigint): Promise<Entry> {
    return this.#do("Paid into a contract", async () => {
      const a = await this.#mine();
      const seq = await this.#update(a, principal + bounty, FEE, { fund: { contract } }, undefined,
        { kind: "bounty_fund", address_hex: contract, principal: new U64(principal), bounty: new U64(bounty), fee: new U64(FEE), from: words((await this.#pinned()).here), from_new_commitment: words(PLAIN) });
      return { seq: String(seq), moved: String(-(principal + bounty + FEE)), detail: "" };
    });
  }

  /** Offer a contract another circuit, with the certificate that it is an improvement, for the prize of the rows it saves. */
  improve(contract: string, next: { circuit: string; cost: bigint; certificate: string }): Promise<Entry> {
    return this.#do("Offered a contract a circuit", async () => {
      const a = await this.#mine(), c = await this.#contract(contract);
      const saved = BigInt(c.cost) > next.cost ? BigInt(c.cost) - next.cost : 0n, whole = saved * BigInt(c.reward), prize = whole < BigInt(c.bounty) ? whole : BigInt(c.bounty);
      const action = { kind: "bounty_improve", address_hex: contract, next_circuit_code_hex: next.circuit, zolean_cert_hex: next.certificate, to: words((await this.#pinned()).here), to_new_commitment: words(PLAIN) };
      // A one-time key signs twice at most, so the network is asked first what it would say.
      const { why } = await (await this.#pinned()).node.judge(contract, next.circuit, next.certificate);
      if (why !== null) throw new Error("The contract does not take it: " + why);
      if (!prize) throw new Error("The contract's bounty is used up.");
      const seq = await this.#update(a, prize, 0n, { earn: { contract } }, undefined, action);
      return { seq: String(seq), moved: String(prize), detail: "" };
    });
  }

  /** Put another verifier in force in an account that pays for one of fewer steps. `next` is the verifier, the program that checks the change of layout, and
   * a certificate of each. The account's state is public, and the new root is of the same state in the new layout. */
  evolve(address: string, next: { bytes: string; steps: bigint; layout: "chain" | "tree"; by: string; certificate: string; carries: string }): Promise<Entry> {
    return this.#do("Replaced a verifier", async () => {
      const a = await this.#mine(), { n, node, here } = await this.#pinned(), s = await node.state();
      this.#checked(n, s);
      const c = s.cells?.find(c => c.address === address);
      if (!c) throw new Error("The network has no such account.");
      const saved = BigInt(c.by.steps) - next.steps, whole = saved > 0n ? saved * BigInt(c.reward) : 0n, prize = whole < BigInt(c.bounty) ? whole : BigInt(c.bounty);
      if (!prize) throw new Error("It pays nothing for this verifier, so the holder of its key has to sign.");
      const { why } = await node.judgeVerifier(address, next.bytes, next.certificate);
      if (why !== null) throw new Error("The account does not take it: " + why);
      const reads = c.ports.map(p => p.reads!), [x, y, key] = reads as [string, string, string];
      const le = (v: number, bytes: number) => Array.from({ length: bytes }, (_, i) => (v >>> (8 * i) & 255).toString(16).padStart(2, "0")).join("");
      const list = (l: string[]) => le(l.length, 2) + l.join(""), blob = (h: string) => le(h.length / 2, 4) + h;
      // `solana_squared::agile::Move::to_bytes` of a replacement, which nobody but the paid account signs.
      const move = "02" + next.bytes + next.by + list(next.layout === "chain" ? [x, y, key] : [key, x, y]) + list([list(reads)]) + blob(next.certificate) + blob(next.carries) + list([]);
      const action = { kind: "agile_move", address_hex: address, move_hex: move, exits: [], fee: new U64(0n), other: words(here), other_new_commitment: words(PLAIN) };
      const seq = await this.#update(a, prize, 0n, { earn: { contract: address } }, undefined, action);
      return { seq: String(seq), moved: String(prize), detail: "" };
    });
  }

  /** Lamports in the account that a link's seed opens: `null` when no batch has made it. */
  async payment(seed: string): Promise<string | null> {
    const { address } = this.wallet.core.call<{ address: string }>({ link: { seed } });
    return (await this.#account(address))?.lamports ?? null;
  }

  /** Pay whoever gets a link. The seed that opens it is in the list of what was done before anything is paid. */
  give(lamports: bigint): Promise<Entry> {
    return this.#do("Sent by link", async id => {
      // A payment tried again at the same state of the account is into the same link, so that it is the same message.
      const a = await this.#mine(), kept = await this.wallet.store.get("link") as { nonce: string; seed: string } | undefined;
      const seed = kept?.nonce === a.nonce ? kept.seed : [...crypto.getRandomValues(new Uint8Array(32))].map(x => x.toString(16).padStart(2, "0")).join("");
      await this.wallet.store.set("link", { nonce: a.nonce, seed });
      const to = this.wallet.core.call<{ address: string; key: string }>({ link: { seed } });
      await this.#note(id, { link: { seed, lamports: String(lamports), taken: false } });
      const seq = await this.#update({ nonce: a.nonce, commitment: a.commitment }, lamports, FEE, { give: { link: { seed, nonce: "0", commitment: PLAIN_STATE } } }, to.key);
      if (await this.#appears(() => this.payment(seed)) !== String(lamports)) throw new Error("The batch has the payment, and the link's account does not hold it.");
      return { seq: String(seq), moved: String(-(lamports + FEE)), detail: "" };
    });
  }

  /** Take what a link holds into the wallet's account, which is made with it when there is none. */
  take(seed: string): Promise<Entry> {
    return this.#do("Received by link", async () => {
      const { here, under } = await this.#pinned(), { address } = this.wallet.core.call<{ address: string }>({ link: { seed } });
      const from = await this.#account(address), there = await this.#account(here), mine = there === null || there.plain ? null : await this.#mine();
      if (!from || from.lamports === "0" || from.nonce === null || from.commitment === null) throw new Error("Nothing is in this link. Somebody has taken it, or it was never paid.");
      const at = mine ?? { nonce: "0", commitment: PLAIN_STATE }, link = { seed, nonce: from.nonce, commitment: from.commitment };
      const seq = await this.#update({ nonce: at.nonce, commitment: at.commitment }, BigInt(from.lamports), 0n, { take: { link } }, mine ? undefined : under);
      return { seq: String(seq), moved: from.lamports, detail: "" };
    });
  }

  /** Lamports from L1 into it, of the wallet's own address there or of `by`. Where nothing is yet, a network that runs Solana programs makes a Solana account of them. */
  deposit(lamports: bigint, by?: Payer): Promise<Entry> {
    return this.#do("Added from Solana", async () => {
      const { n, solana, me, here } = await this.#pinned(), at = await this.#own();
      const before = at?.plain || (at === null && n.solana !== null) ? at : await this.#mine(), to = before && !before.plain ? here : me;
      const signature = await this.#depositL1(n, solana, to, lamports, by ?? this.#self(me));
      for (const end = Date.now() + 90_000; Date.now() < end; await wait(500)) {
        const now = await this.#account(to);
        if (now && BigInt(now.lamports) >= BigInt(before?.lamports ?? 0) + lamports) return { seq: now.seq, moved: String(lamports), signature, detail: "" };
      }
      return { signature, detail: `Solana has the ${lamports} lamports, and no batch has taken them in yet. They are safe there and will arrive.` };
    });
  }

  /** Pay lamports of `by`'s on L1 into anybody's account of the ledger. It takes no wallet of ours: the signature on Solana, once it landed. */
  async payIn(address: string, lamports: bigint, by: Payer): Promise<string> {
    const { n, solana } = await this.#sides(), to = address32(address), at = await this.#account(to);
    // An entry for an address without an account would make one that nobody has a key to.
    if (!at || at.nonce === null) throw new Error("No account of this network is at that address.");
    return this.#depositL1(n, solana, to, lamports, by);
  }

  async #depositL1(n: Network, solana: Solana, to: string, lamports: bigint, by: Payer): Promise<string> {
    const pins = await this.wallet.pins(), entries = (data: Uint8Array) => this.wallet.core.call<{ deposits: string }>("vault", data).deposits;
    for (let tries = 1; ; tries++) {
      const { data } = await this.#settled(n, solana), blockhash = address32(await solana.blockhash());
      const transaction = this.wallet.core.call<string>({ deposit: { pins, me: by.publicKey, deposit: { to, lamports: String(lamports), blockhash } } }, data);
      try { return await this.#sendL1(solana, transaction, by); } catch (e) {
        // A deposit names its number in the vault's queue. Solana refuses it, and moves nothing, when somebody else's took that number first: then it is made, and signed, for the next.
        if (e instanceof Unanswered || tries === 4 || !/^Solana(:| refused)/.test(said(e)) || entries((await this.#settled(n, solana)).data) === entries(data)) throw e;
      }
    }
  }

  #self(me: string): Payer {
    return { publicKey: me, sign: async transaction => String((await this.wallet.approve({ transaction: { transaction } })).signedTransaction) };
  }

  async #sendL1(solana: Solana, transaction: string, by: Payer): Promise<string> { return solana.send(unhex(await by.sign(transaction))); }

  /** An order to the pool from the public account, which everybody sees. */
  order(sell: boolean, amount: bigint, least: bigint): Promise<Entry> {
    return this.#do("Public order", async () => {
      const { node, n, me, here } = await this.#pinned(), s = await node.state(), a = await this.#mine();
      this.#checked(n, s);
      if (!s.of) throw new Error("This network has no pool.");
      const until = BigInt(s.slot) + GOOD_FOR;
      const signed = await this.wallet.approve({ order: { pool: s.of.pool, asset: s.of.asset, sell, amount, least, fee: FEE, until, owner: here, nonce: a.nonce } });
      const { seq } = await node.submit({ kind: "fission_order", owner_key: words(here), signer_pubkey_hex: me, sell, amount: new U64(amount), least: new U64(least), fee: new U64(FEE), until: new U64(until), signature_hex: signed.signature });
      await this.#until(node, n, BigInt(seq));
      const now = await this.#mine(), got = sell ? BigInt(now.lamports) - BigInt(a.lamports) + FEE : BigInt(now.tokens) - BigInt(a.tokens);
      return { seq: String(seq), detail: got >= least ? `Filled: ${got} ${sell ? "lamports" : "units of asset " + s.of.asset}.` : "Not filled: the pool's price was past the limit." };
    });
  }

  /** Lamports of the public account to an address on L1, the wallet's own unless there is another. */
  withdraw(lamports: bigint, address?: string): Promise<Entry> {
    return this.#do("Sent to Solana", async () => {
      const { node, n, me, here } = await this.#pinned(), s = await node.state(), at = await this.#own(), to = address?.trim() ? address32(address) : me;
      if (n.oneTime) {
        const a = await this.#mine();
        return this.#left(node, n, await this.#update({ nonce: a.nonce, commitment: a.commitment }, lamports, FEE, { leave: { to } }), to, lamports);
      }
      if (at?.plain && to !== me) throw new Error("A Solana account there goes home to its own address.");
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
      const signed = await this.wallet.approve({ leg: { ledger: "step", scheme: "ed25519", under: { signer: { key: me } }, key: here + "00".repeat(18), nonce: a.nonce, slot: BigInt(s.slot) + 1n, state: { same: a.commitment },
        deltas: [{ asset: "0", delta: -(lamports + FEE) }], tx: { step: { salt, exits: [{ to, lamports }], keys: [here] } } } });
      const { seq } = await node.submit({ kind: "transfer_or_exit", salt: words(salt), from: words(here), from_new_commitment: words(a.commitment.slice(0, 64)), to: null, to_new_commitment: null, exit_recipient_hex: to,
        lamports: new U64(lamports), asset: new U64(0n), token_amount: new U64(0n), fee: new U64(FEE), auth_hex: signed.signature, signer_pubkey_hex: me });
      await this.#until(node, n, BigInt(seq));
      return this.#left(node, n, BigInt(seq), to, lamports);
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

  /** Have L1 pay an exit to the address that it names. Whoever asks, `by` or the wallet, pays the fee of a transaction and gets nothing by it. */
  claim(id: string, by?: Payer): Promise<Entry> {
    return this.#do("Paid out on Solana", async () => {
      const a = (await this.activity()).find(e => e.id === id), { n, solana, me } = await this.#pinned();
      if (!a?.exit || a.seq === undefined) throw new Error("There is no such exit.");
      if (BigInt((await this.#settled(n, solana)).settled) <= BigInt(a.seq)) throw new Error("Its batch is not settled on Solana yet.");
      const { batch, record, claimed } = await this.#claim(a);
      if (!claimed) {
        const blockhash = address32(await solana.blockhash()), payer = by ?? this.#self(me);
        const signature = await this.#sendL1(solana, this.wallet.core.call<string>({ claim: { pins: await this.wallet.pins(), me: payer.publicKey, claim: { of: this.#exits(batch), index: a.exit.index, blockhash } } }, record), payer);
        await this.#note(id, { exit: { ...a.exit, claimed: true } });
        return { seq: a.seq, signature, detail: `${a.exit.lamports} lamports arrived at the address on Solana.` };
      }
      await this.#note(id, { exit: { ...a.exit, claimed: true } });
      return { seq: a.seq, detail: "It was paid already." };
    });
  }
}
