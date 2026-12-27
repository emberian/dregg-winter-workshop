// SPDX-License-Identifier: AGPL-3.0-or-later
// The Wallet Standard face of the wallet, which the extension's in-page script and the embedded provider build over a `Transport`.
import { registerWallet } from "@wallet-standard/core";
import type { IdentifierArray, StandardConnectFeature, StandardDisconnectFeature, StandardEventsFeature, StandardEventsListeners,
  Wallet, WalletAccount } from "@wallet-standard/core";
import type { SolanaSignMessageFeature, SolanaSignTransactionFeature } from "@solana/wallet-standard-features";
import type { Account } from "./core.ts";
import type { Act, CredentialSummary, Policy, Standing } from "./credentials.ts";
import type { Disclosure } from "./disclosure.ts";
import { RecordCursor } from "./record-history.ts";
import { clusterOf } from "./node.ts";
import { CHAINS, type DisclosureRequest, type Claim, type Holding, type PageRequest, type Recovered, type ShieldedAccount } from "./wallet.ts";
import type { SeenPiece } from "./wallet.ts";
import type { Mine } from "./pieces.ts";
import { encode, hex, unhex } from "./wire.ts";

export const WALLET_NAME = "Solana² Cipherclerk";
export type Transport = {
  request(r: PageRequest): Promise<unknown>;
  /** Called when the wallet itself disconnects this site. */
  onDisconnect?(listener: () => void): void;
};

export const SignPqLeg = "solanasquared:signPqLeg", VerifyZodaLight = "solanasquared:verifyZodaLight", Disclose = "solanasquared:disclose",
  Receive = "solanasquared:receive", Shielded = "solanasquared:shielded", OneTime = "solanasquared:oneTime", Credentials = "solanasquared:credentials", Naming = "solanasquared:names", Collecting = "solanasquared:pieces", Acting = "solanasquared:act";
/** One of `wallet-wasm/src/intent.rs` `Request` but for texts and transactions, as `{ leg: { … } }`: every field that the digest is of, with bytes as `Uint8Array` or hex, 64-bit integers as `bigint` or decimal strings. */
export type Intent = { [K in "leg" | "handover" | "gate" | "guarded" | "order" | "escape" | "release"]?: Record<string, unknown> };
export type PqSignature = { scheme: "ml-dsa-65" | "ed25519"; signedDigest: Uint8Array; signature: Uint8Array; publicKey: Uint8Array; device?: Uint8Array };
export type PinnedNetwork = { name: string; rpc: string; sequencer: string; vault: string };
export type CheckedHeader = { instance: string; epoch: string; seq: string; prevState: string; postState: string; zoda: string; inbox: string;
  exitsRoot: string; exitsTotal: string; signers: number; handoffs: number; sampled: [number, number]; soundnessBits: number };

export type PqLegFeature = { readonly [SignPqLeg]: {
  readonly version: "2.0.0";
  /** Sign what `request` does. The wallet makes the digest, and refuses what it cannot read. */
  readonly signPqLeg: (...inputs: readonly { account: WalletAccount; request: Intent }[]) => Promise<readonly PqSignature[]>;
  /** This device: its ML-DSA-65 key and the digest a keyset lists it by. */
  readonly device: (account: WalletAccount) => { publicKey: Uint8Array; digest: Uint8Array };
  /** Whether guardians' `pqtr-sched` releases let a request to replace a guarded account's devices finish. */
  readonly verifyRecovery: (recovery: Record<string, unknown>) => Promise<Recovered>;
} };
export type ZodaLightFeature = { readonly [VerifyZodaLight]: {
  readonly version: "2.0.0";
  /** Check a batch header from the committee the user pinned: hand-offs, a quorum's signatures, and a sample of the data under its 144 bytes. Rejects otherwise. */
  readonly verifyZodaLight: (input: { package: Uint8Array }) => Promise<CheckedHeader>;
  readonly network: () => PinnedNetwork | null;
} };
/** Show a site something about shielded notes: that one is innocent, by a proof that does not say which, or a note whole. `disclosure.ts` is the reader's check. */
export type DiscloseFeature = { readonly [Disclose]: { readonly version: "2.0.0"; readonly disclose: (about: DisclosureRequest) => Promise<Disclosure> } };
export type CredentialsFeature = { readonly [Credentials]: {
  readonly version: "1.0.0";
  /** The credentials that the wallet keeps, by issuer and schema. It does not say what is in them. */
  readonly list: (account: WalletAccount) => Promise<readonly CredentialSummary[]>;
  /** Have the network's demonstration issuer enroll these attributes, and keep the credential. */
  readonly enroll: (input: { account: WalletAccount; attrs: readonly string[] }) => Promise<Standing>;
  /** Show a venue what it asks of a credential. The proof is made on this device, when the user has seen what it shows. `admission` is what is handed in. */
  readonly present: (input: { account: WalletAccount; policy: Policy; act: Act; boundAccount?: string }) => Promise<{ admission: Uint8Array; tag: string; scope: string; subject: string }>;
} };
export type ReceiveFeature = { readonly [Receive]: { readonly version: "1.0.0"; readonly address: (nonce: bigint) => Promise<{ address: Uint8Array; ownerRoot: Uint8Array }> } };
/** A payment as a ledger publishes it. */
export type NoteRecord = { commitment: string; leafIndex: string; ciphertext: string; body: string; sealed: string | null };
/** A spend of a note of the wallet, proved on this device (`wallet-wasm/src/spend.rs` `Public`). */
export type ProvedSpend = {
  /** The root, two nullifiers, three commitments and the proof (`shielded_spend::Spend::from_bytes`). */
  spend: Uint8Array;
  until: string | null; payout: NoteRecord | null; change: NoteRecord | null; nullifier: string; root: string;
  /** What the venue asked for beside it, when the request named the venue's policy as its `gate`. */
  admission?: Uint8Array;
};
/** The pinned node can report a waiting order, a cleared escrow to collect, or two immediate payouts. The opening stays out of this reply. */
export type SubmittedOrder = { spend: Uint8Array; nullifier: string; secondNullifier?: string; until: string; settled: Record<string, unknown> };
/** Any request that the wallet reads (`wallet-wasm/src/intent.rs`), answered whole and with bytes in hex: signatures of several accounts, records of new notes, proofs in the order that the act has them, a sealed order. */
export type ActFeature = { readonly [Acting]: { readonly version: "1.0.0"; readonly act: (input: { account: WalletAccount; request: Record<string, unknown> }) => Promise<Record<string, unknown>> } };
export type ScannedNote = { commitment: string; leaf_index: string; owner_root: string; guardian_root: string; nullifier: string; asset: string; amount: string; salt: string };
export type ShieldedFeature = { readonly [Shielded]: {
  readonly version: "1.0.0";
  /** The wallet's own notes among an account's payments. */
  readonly notes: (of: ShieldedAccount) => Promise<readonly Holding[]>;
  /** Scan raw note records under `scope`, returning opening metadata + nullifier (zero keys leave WASM). */
  readonly scan: (records: readonly Record<string, unknown>[], scope: string) => Promise<readonly ScannedNote[]>;
  /** Check spent status against the pinned ledger using whole public epoch buckets. */
  readonly syncedNotes: (of: ShieldedAccount) => Promise<readonly Holding[]>;
  /** Those of its claims in a market whose claims add up (`wallet-wasm/src/claims.rs` `Claims`). */
  readonly claims: (of: Record<string, unknown>) => Promise<readonly Claim[]>;
  /** Order at most `amount` of the one for at least `least` of the other, until the slot `until`. Keep the terms, returned nullifiers and expiry for settlement.
   * Leave both flags absent for owner collection. Only useKeeper enables immediate settlement on a per-leg vault.
   * On a deferred vault, collectForMe instead asks to disclose the opening to the pinned node for unattended collection. */
  readonly swap: (input: { account: WalletAccount; of: ShieldedAccount; sell: boolean; amount: bigint; least: bigint; until: bigint; useKeeper?: boolean; collectForMe?: boolean; tradeNow?: boolean; to?: Uint8Array; avoid?: readonly string[]; gate?: Policy }) => Promise<SubmittedOrder>;
  /** Take back an offer that was not filled, or merge two unspent notes of `asset` via 2-in `Op::Renew` on L1. */
  readonly renew: (input: { account: WalletAccount; of: ShieldedAccount; nullifier?: string; secondNullifier?: string; asset?: string; avoid?: readonly string[]; gate?: Policy }) => Promise<ProvedSpend>;
  /** An order of the hall of baskets that a note pays for. */
  readonly basket: (input: { account: WalletAccount; of: ShieldedAccount; basket: Record<string, unknown> }) => Promise<ProvedSpend>;
  /** Take `lamports` out to the address `to` on L1. */
  readonly exit: (input: { account: WalletAccount; of: ShieldedAccount; to: Uint8Array; lamports: bigint; fee: bigint; gate?: Policy }) => Promise<ProvedSpend>;
} };
/** Signed by one-time keys: of the account that pays, and of the one that is paid if it is in the ledger (`wallet-wasm/src/update.rs` `Signed`). */
export type SignedUpdate = { auth: readonly Uint8Array[]; from: string; to: string | null; /** The last slot it is good in: send it again as it is until then. */ until: string; /** The transaction's digest: a batch that has the update has it. */ tx: string; readonly paid: Record<string, unknown> | null;
  /** The next tree of keys, where this one is nearly used up: the update puts the account under it. */
  readonly change: Record<string, unknown> | null };
export type OneTimeFeature = { readonly [OneTime]: {
  readonly version: "1.0.0";
  /** What the wallet's account is under in a ledger whose proof checks the signatures. */
  readonly key: (account: WalletAccount) => Promise<Uint8Array>;
  /** Whether that account, which has counted to `nonce`, is the wallet's still under `key`: it goes on from one key to the next, and `key` above is the first. */
  readonly holds: (account: WalletAccount, key: Uint8Array, nonce: string) => Promise<boolean>;
  /** Note that a page of the wallet's own made that account, which was not there, so that nothing was signed for it. Of another site it says nothing. */
  readonly made: (account: WalletAccount) => Promise<void>;
  /** Sign an update of it: lamports to L1, into a link, or out of one. The wallet keeps count of its keys. */
  readonly sign: (input: { account: WalletAccount; update: Record<string, unknown> }) => Promise<SignedUpdate>;
  /** A new tree of one-time keys, with which the wallet is a device of one wallet of three devices (`port.ts`): its key. */
  readonly device: (account: WalletAccount) => Promise<Uint8Array>;
  /** The keys of those trees in the pinned network, each with the last count that it signed for. */
  readonly devices: (account: WalletAccount) => Promise<{ device: string; signed: string | null }[]>;
} };
export type NamesFeature = { readonly [Naming]: {
  readonly version: "1.0.0";
  /** Take `name` for the wallet's account at `address` in the ledger, or change what it says when `replaces` is the number of its record. The transaction, proved on this device
   *  (`oblivious_naming::ZeroRevealTx`): it does not say which name. */
  readonly take: (input: { account: WalletAccount; name: string; address: string; replaces?: string }) => Promise<Uint8Array>;
  /** The payment links among `letters` that are sealed to this wallet. Whoever has a link's seed can take what is in it. */
  readonly letters: (letters: readonly { number: string; envelope: string }[]) => Promise<readonly { number: string; seed: string }[]>;
} };

export type PiecesFeature = { readonly [Collecting]: {
  readonly version: "1.0.0";
  /** Which of the studio's pieces this wallet holds, with the key of each one's picture and its traits (`panzk_zkvm::solana_squared::collection`). */
  readonly held: (pieces: readonly SeenPiece[]) => Promise<readonly Mine[]>;
  /** Give a piece to the holder of the payment address `to`, by a proof made on this device (`collection::Given`). */
  readonly give: (input: { account: WalletAccount; piece: SeenPiece; to: string; level: number }) => Promise<Uint8Array>;
} };

export type SolanaSquaredWallet = Wallet & {
  readonly features: StandardConnectFeature & StandardDisconnectFeature & StandardEventsFeature & SolanaSignMessageFeature
    & SolanaSignTransactionFeature & PqLegFeature & ZodaLightFeature & DiscloseFeature & ReceiveFeature & ShieldedFeature & ActFeature & OneTimeFeature & CredentialsFeature & NamesFeature & PiecesFeature;
};

const ICON = "data:image/svg+xml;base64," + btoa('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 32 32"><rect width="32" height="32" rx="7" fill="#17231f"/><path d="M8 11h13l3-3H11zM8 17h13l3-3H11zM8 23h13l3-3H11z" fill="#e2b45c"/></svg>') as `data:image/svg+xml;base64,${string}`;

export function createWallet(transport: Transport): SolanaSquaredWallet {
  const cursor = new RecordCursor();
  const listeners = new Set<StandardEventsListeners["change"]>();
  const devices = new WeakMap<WalletAccount, Account>();
  let accounts: readonly WalletAccount[] = [], network: PinnedNetwork | null = null;
  function set(next: readonly Account[]) {
    if (next.length === accounts.length && next.every((a, i) => a.address === accounts[i]!.address)) return;
    accounts = Object.freeze(next.map(a => {
      const account: WalletAccount = Object.freeze({ address: a.address, publicKey: unhex(a.publicKey), chains: CHAINS as IdentifierArray,
        features: ["solana:signMessage", "solana:signTransaction", SignPqLeg] as const });
      devices.set(account, a);
      return account;
    }));
    for (const listener of listeners) listener({ accounts });
  }
  transport.onDisconnect?.(() => set([]));
  const own = (account: WalletAccount) => {
    const device = devices.get(account);
    if (!device || !accounts.includes(account)) throw new Error("This account is not connected.");
    return device;
  };
  // One request at a time, in order, as each opens a window.
  async function each<I extends { account: WalletAccount }, O>(inputs: readonly I[], make: (input: I) => { request: Record<string, unknown>; chain?: string | undefined }, read: (r: Record<string, string>) => O): Promise<O[]> {
    const out: O[] = [];
    for (const input of inputs) {
      const { request, chain } = make(input);
      out.push(read(await transport.request({ method: "sign", account: own(input.account).address, request, ...(chain === undefined ? {} : { chain }) }) as Record<string, string>));
    }
    return out;
  }
  const spent = async (account: WalletAccount, request: Record<string, unknown>) => {
    const r = await transport.request({ method: "sign", account: own(account).address, request }) as Omit<ProvedSpend, "spend" | "admission"> & { spend: string; admission?: string };
    const { admission, ...rest } = r;
    return { ...rest, spend: unhex(r.spend), ...(admission === undefined ? {} : { admission: unhex(admission) }) };
  };
  return Object.freeze({
    version: "1.0.0" as const, name: WALLET_NAME, icon: ICON, chains: CHAINS as IdentifierArray,
    get accounts() { return accounts; },
    features: Object.freeze({
      "standard:connect": { version: "1.0.0" as const, connect: async (input?: { silent?: boolean }) => {
        const got = await transport.request({ method: "connect", silent: input?.silent === true }) as { accounts: Account[]; network?: PinnedNetwork | null };
        network = got.network ?? null;
        set(got.accounts);
        return { accounts };
      } },
      "standard:disconnect": { version: "1.0.0" as const, disconnect: async () => { await transport.request({ method: "disconnect" }); set([]); } },
      "standard:events": { version: "1.0.0" as const, on: (event: "change", listener: StandardEventsListeners["change"]) => {
        if (event !== "change") return () => {};
        listeners.add(listener);
        return () => { listeners.delete(listener); };
      } },
      "solana:signMessage": { version: "1.1.0" as const, signMessage: (...inputs) => each(inputs, i => ({ request: { message: { message: i.message } } }),
        r => ({ signedMessage: unhex(r.signedMessage!), signature: unhex(r.signature!) })) },
      "solana:signTransaction": { version: "1.0.0" as const, supportedTransactionVersions: ["legacy", 0] as const, signTransaction: (...inputs) =>
        each(inputs, i => ({ request: { transaction: { transaction: i.transaction } }, chain: i.chain }), r => ({ signedTransaction: unhex(r.signedTransaction!) })) },
      [SignPqLeg]: { version: "2.0.0" as const,
        signPqLeg: (...inputs) => each(inputs, i => ({ request: i.request }), r => ({ scheme: r.scheme as PqSignature["scheme"], signedDigest: unhex(r.signedDigest!),
          signature: unhex(r.signature!), publicKey: unhex(r.publicKey!), ...(r.device === undefined ? {} : { device: unhex(r.device) }) })),
        device: account => { const d = own(account); return { publicKey: unhex(d.pqPublicKey), digest: unhex(d.pqDevice) }; },
        verifyRecovery: async recovery => await transport.request({ method: "verifyRecovery", recovery }) as Recovered },
      [VerifyZodaLight]: { version: "2.0.0" as const, network: () => network,
        verifyZodaLight: async input => await transport.request({ method: "verifyZodaLight", package: input.package as unknown as string }) as CheckedHeader },
      [Disclose]: { version: "2.0.0" as const, disclose: async about => await transport.request({ method: "requestDisclosure", about }) as Disclosure },
      [Credentials]: { version: "1.0.0" as const,
        list: async account => { own(account); return await transport.request({ method: "credentials" }) as CredentialSummary[]; },
        enroll: async ({ account, attrs }) => { own(account); return await transport.request({ method: "enroll", attrs: [...attrs] }) as Standing; },
        present: async ({ account, policy, act, boundAccount }) => {
          own(account);
          const { admission, tag, scope, subject } = await transport.request({ method: "present", policy, act, ...(boundAccount ? { boundAccount } : {}) }) as Record<"admission" | "tag" | "scope" | "subject", string>;
          return { admission: unhex(admission), tag, scope, subject };
        } },
      [Receive]: { version: "1.0.0" as const, address: async nonce => {
        const r = await transport.request({ method: "receive", nonce: String(nonce) }) as { address: string; ownerRoot: string };
        return { address: unhex(r.address), ownerRoot: unhex(r.ownerRoot) };
      } },
      [OneTime]: { version: "1.0.0" as const,
        key: async account => { own(account); return unhex(await transport.request({ method: "oneTimeKey" }) as string); },
        holds: async (account, key, nonce) => { own(account); return await transport.request({ method: "holdsKey", key: hex(key), nonce }) === true; },
        made: async account => { own(account); await transport.request({ method: "madeOneTime" }); },
        device: async account => { own(account); return unhex(await transport.request({ method: "portDevice" }) as string); },
        devices: async account => { own(account); return await transport.request({ method: "portDevices" }) as { device: string; signed: string | null }[]; },
        sign: async ({ account, update }) => {
          const r = await transport.request({ method: "sign", account: own(account).address, request: { update } }) as { auth: string[]; from: string; to: string | null; until: string; tx: string; paid?: Record<string, unknown> | null; change?: Record<string, unknown> | null };
          return { auth: r.auth.map(unhex), from: r.from, to: r.to, until: r.until, tx: r.tx, paid: r.paid ?? null, change: r.change ?? null };
        } },
      [Naming]: { version: "1.0.0" as const,
        take: async ({ account, name, address, replaces }) =>
          unhex((await transport.request({ method: "sign", account: own(account).address, request: { name: { name, account: address, replaces: replaces ?? null } } }) as { spend: string }).spend),
        letters: async letters => await transport.request({ method: "letters", letters }) as { number: string; seed: string }[] },
      [Collecting]: { version: "1.0.0" as const,
        held: async pieces => await transport.request({ method: "pieces", pieces }) as Mine[],
        give: async ({ account, piece, to, level }) =>
          unhex((await transport.request({ method: "sign", account: own(account).address, request: { piece: { piece, to, level: String(level) } } }) as { spend: string }).spend) },
      [Acting]: { version: "1.0.0" as const, act: async ({ account, request }) => await transport.request({
        method: "sign", account: own(account).address, request,
        ...(request.custody ? { chain: await clusterOf(network ?? unpinned()) } : {}),
      }) as Record<string, unknown> },
      [Shielded]: { version: "1.0.0" as const,
        notes: async of => await transport.request({ method: "notes", of }) as Holding[],
        scan: async (records, scope) => await transport.request({ method: "scanNotes", records, scope }) as ScannedNote[],
        syncedNotes: async of => {
          // Slice before crossing the worker boundary. A restarted worker
          // replies null to a stale cursor. Replay the full snapshot once.
          for (const reset of [false, true]) {
            const part = cursor.prepare(of, reset);
            if (!part) return await transport.request({ method: "syncedNotes", of }) as Holding[];
            const reply = await transport.request({ method: "syncedNotes", of: part.of, sync: part.sync }) as [string, Holding[]] | Holding[] | null;
            if (!reply) continue;
            if (typeof reply[0] !== "string") {
              // An older worker ignores the cursor. Accept its answer only for a full snapshot.
              if (part.sync.prefix) continue;
              return reply as Holding[];
            }
            part.accept(reply[0]);
            return reply[1] as Holding[];
          }
          throw new Error("The wallet could not resume the payment history.");
        },
        claims: async of => await transport.request({ method: "claims", of }) as Claim[],
        swap: async ({ account, ...swap }) => {
          const r = await transport.request({ method: "sign", account: own(account).address, request: { submitFlowOrder: swap } }) as Omit<SubmittedOrder, "spend"> & { spend: string };
          return { ...r, spend: unhex(r.spend) };
        },
        renew: ({ account, ...renew }) => spent(account, { shieldedRenew: renew }),
        basket: ({ account, ...basket }) => spent(account, { shieldedBasket: basket }),
        exit: ({ account, ...exit }) => spent(account, { shieldedExit: exit }) },
    } satisfies SolanaSquaredWallet["features"]),
  });
}

/** Announce the wallet to every Wallet Standard dApp on the page, whichever of the two loads first. */
export function register(wallet: SolanaSquaredWallet): SolanaSquaredWallet {
  registerWallet(wallet);
  return wallet;
}

const unpinned = (): never => { throw new Error("The wallet has no pinned network."); };
/** What the wallet signs or proves for a page that works a ledger with it: the wallet's own answer, all of it, whatever the kind of request. The wallet reads what is asked and answers in a shape
 *  that is that kind's alone, so nothing here knows of kinds. A Solana transaction says by itself not which cluster it is for. */
export async function approved(wallet: SolanaSquaredWallet, request: Record<string, unknown>): Promise<Record<string, unknown>> {
  const account = wallet.accounts[0], f = wallet.features;
  if (!account) throw new Error("The wallet is locked.");
  const { transaction } = request as { transaction?: { transaction: string } };
  return encode(transaction ? (await f["solana:signTransaction"].signTransaction({ account, transaction: unhex(transaction.transaction), chain: await clusterOf(f[VerifyZodaLight].network() ?? unpinned()) }))[0]
    : await f[Acting].act({ account, request })) as Record<string, unknown>;
}
