// SPDX-License-Identifier: AGPL-3.0-or-later
// The Wallet Standard face of the wallet, which the extension's in-page script and the embedded provider build over a `Transport`.
import { registerWallet } from "@wallet-standard/core";
import type { IdentifierArray, StandardConnectFeature, StandardDisconnectFeature, StandardEventsFeature, StandardEventsListeners,
  Wallet, WalletAccount } from "@wallet-standard/core";
import type { SolanaSignMessageFeature, SolanaSignTransactionFeature } from "@solana/wallet-standard-features";
import type { Account } from "./core.ts";
import { CHAINS, type DisclosureRequest, type PageRequest, type Recovered } from "./wallet.ts";
import { unhex } from "./wire.ts";

export const WALLET_NAME = "Solana² Cipherclerk";
export type Transport = {
  request(r: PageRequest): Promise<unknown>;
  /** Called when the wallet itself disconnects this site. */
  onDisconnect?(listener: () => void): void;
};

export const SignPqLeg = "solanasquared:signPqLeg", VerifyZodaLight = "solanasquared:verifyZodaLight", Disclose = "solanasquared:disclose",
  Receive = "solanasquared:receive";
/** One of `wallet-wasm/src/intent.rs` `Request` but for texts and transactions, as `{ leg: { … } }`: every field that the digest is of, with bytes as `Uint8Array` or hex, 64-bit integers as `bigint` or decimal strings. */
export type Intent = { [K in "leg" | "handover" | "gate" | "guarded" | "order" | "shieldedSwap" | "escape"]?: Record<string, unknown> };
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
export type DiscloseFeature = { readonly [Disclose]: { readonly version: "1.0.0"; readonly disclose: (about: DisclosureRequest) => Promise<{ statement: unknown; publicKey: string; signature: string }> } };
export type ReceiveFeature = { readonly [Receive]: { readonly version: "1.0.0"; readonly address: (nonce: bigint) => Promise<{ address: Uint8Array; ownerRoot: Uint8Array }> } };
export type SolanaSquaredWallet = Wallet & {
  readonly features: StandardConnectFeature & StandardDisconnectFeature & StandardEventsFeature & SolanaSignMessageFeature
    & SolanaSignTransactionFeature & PqLegFeature & ZodaLightFeature & DiscloseFeature & ReceiveFeature;
};

const ICON = "data:image/svg+xml;base64," + btoa('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 32 32"><rect width="32" height="32" rx="7" fill="#17231f"/><path d="M8 11h13l3-3H11zM8 17h13l3-3H11zM8 23h13l3-3H11z" fill="#e2b45c"/></svg>') as `data:image/svg+xml;base64,${string}`;

export function createWallet(transport: Transport): SolanaSquaredWallet {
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
      [Disclose]: { version: "1.0.0" as const, disclose: async about => await transport.request({ method: "requestDisclosure", about }) as { statement: unknown; publicKey: string; signature: string } },
      [Receive]: { version: "1.0.0" as const, address: async nonce => {
        const r = await transport.request({ method: "receive", nonce: String(nonce) }) as { address: string; ownerRoot: string };
        return { address: unhex(r.address), ownerRoot: unhex(r.ownerRoot) };
      } },
    } satisfies SolanaSquaredWallet["features"]),
  });
}

/** Announce the wallet to every Wallet Standard dApp on the page, whichever of the two loads first. */
export function register(wallet: SolanaSquaredWallet): SolanaSquaredWallet {
  registerWallet(wallet);
  return wallet;
}
