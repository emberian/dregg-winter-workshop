// SPDX-License-Identifier: AGPL-3.0-or-later
// The Wallet Standard face of the wallet. The extension's in-page script and the embedded provider
// both build it, over a `Transport` that reaches the keys.
import { registerWallet } from "@wallet-standard/core";
import type { IdentifierArray, StandardConnectFeature, StandardDisconnectFeature, StandardEventsFeature, StandardEventsListeners,
  Wallet, WalletAccount } from "@wallet-standard/core";
import type { SolanaSignMessageFeature, SolanaSignTransactionFeature } from "@solana/wallet-standard-features";
import { CHAINS, type PqRequest, type PqSignature, type PublicAccount, type Request } from "./signer.ts";
import { type BatchHeader, type Guardian, type Release, bytes, parseHeader, releaseOpens } from "./ssq.ts";

export const WALLET_NAME = "Solana² PQ Wallet";
export type Transport = {
  request(r: Request): Promise<unknown>;
  /** Called when the wallet itself disconnects this site. */
  onDisconnect?(listener: () => void): void;
};

export const SignPqLeg = "solanasquared:signPqLeg", VerifyZodaLight = "solanasquared:verifyZodaLight";
export type PqLegFeature = {
  readonly [SignPqLeg]: {
    readonly version: "1.0.0";
    /** Sign a leg, or a handover of the account to a new key, with this device's ML-DSA-65 key. The wallet makes the digest. */
    readonly signPqLeg: (...inputs: readonly { account: WalletAccount; request: PqRequest }[]) => Promise<readonly PqSignature[]>;
    /** This device: its key and the digest a keyset lists it by. */
    readonly device: (account: WalletAccount) => { publicKey: Uint8Array; digest: Uint8Array };
    /** Check a guardian's seed release for a recovery event against its `pqtr-sched` commitment. */
    readonly verifyGuardianRelease: (guardian: Guardian, lane: bigint, release: Release) => boolean;
  };
};
/** The sampled-opening check of a batch's published data (Rust `Availability::sample_ok_under`), as a WebAssembly build of it runs. */
export type ZodaVerifier = (input: { bound: Uint8Array; zoda: Uint8Array; availability: Uint8Array }) => Promise<boolean>;
export type ZodaLightFeature = {
  readonly [VerifyZodaLight]: {
    readonly version: "1.0.0";
    /** Resolves only when the samples open under the header's 144-byte commitment. Rejects without a verifier. */
    readonly verifyZodaLight: (input: { header: Uint8Array; availability: Uint8Array }) => Promise<{ header: BatchHeader; available: boolean }>;
  };
};
export type SolanaSquaredWallet = Wallet & {
  readonly features: StandardConnectFeature & StandardDisconnectFeature & StandardEventsFeature & SolanaSignMessageFeature
    & SolanaSignTransactionFeature & PqLegFeature & ZodaLightFeature;
};

const ICON = "data:image/svg+xml;base64," + btoa('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 32 32"><rect width="32" height="32" rx="7" fill="#17231f"/><path d="M8 11h13l3-3H11zM8 17h13l3-3H11zM8 23h13l3-3H11z" fill="#e2b45c"/></svg>') as `data:image/svg+xml;base64,${string}`;

export function createWallet(transport: Transport, options: { zodaVerifier?: ZodaVerifier } = {}): SolanaSquaredWallet {
  const listeners = new Set<StandardEventsListeners["change"]>();
  const devices = new WeakMap<WalletAccount, PublicAccount>();
  let accounts: readonly WalletAccount[] = [];
  function set(next: readonly PublicAccount[]) {
    if (next.length === accounts.length && next.every((a, i) => a.address === accounts[i]!.address)) return;
    accounts = Object.freeze(next.map(a => {
      const account: WalletAccount = Object.freeze({ address: a.address, publicKey: a.publicKey.slice(), chains: CHAINS as IdentifierArray,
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
  // One request at a time, in order, as each may open an approval window.
  async function each<I extends { account: WalletAccount }, O>(inputs: readonly I[], make: (input: I, address: string) => Request): Promise<O[]> {
    const out: O[] = [];
    for (const input of inputs) out.push(await transport.request(make(input, own(input.account).address)) as O);
    return out;
  }
  return Object.freeze({
    version: "1.0.0" as const, name: WALLET_NAME, icon: ICON, chains: CHAINS as IdentifierArray,
    get accounts() { return accounts; },
    features: Object.freeze({
      "standard:connect": { version: "1.0.0" as const, connect: async (input?: { silent?: boolean }) => {
        set(await transport.request({ method: "connect", silent: input?.silent === true }) as PublicAccount[]);
        return { accounts };
      } },
      "standard:disconnect": { version: "1.0.0" as const, disconnect: async () => { await transport.request({ method: "disconnect" }); set([]); } },
      "standard:events": { version: "1.0.0" as const, on: (event: "change", listener: StandardEventsListeners["change"]) => {
        if (event !== "change") return () => {};
        listeners.add(listener);
        return () => { listeners.delete(listener); };
      } },
      "solana:signMessage": { version: "1.1.0" as const, signMessage: (...inputs) =>
        each(inputs, (i, address) => ({ method: "signMessage", address, message: i.message })) },
      "solana:signTransaction": { version: "1.0.0" as const, supportedTransactionVersions: ["legacy", 0] as const, signTransaction: (...inputs) =>
        each(inputs, (i, address) => ({ method: "signTransaction", address, transaction: i.transaction, chain: i.chain })) },
      [SignPqLeg]: { version: "1.0.0" as const,
        signPqLeg: (...inputs) => each(inputs, (i, address) => ({ method: "signPqLeg", address, request: i.request })),
        device: account => { const d = own(account); return { publicKey: d.pqPublicKey.slice(), digest: d.pqDevice.slice() }; },
        verifyGuardianRelease: releaseOpens },
      [VerifyZodaLight]: { version: "1.0.0" as const, verifyZodaLight: async ({ header, availability }) => {
        const parsed = parseHeader(header);
        if (!options.zodaVerifier) throw new Error("This build carries no ZODA verifier, so it cannot say whether the batch's data is available.");
        return { header: parsed, available: await options.zodaVerifier({ bound: header, zoda: bytes(parsed.zoda, 144, "commitment"), availability }) === true };
      } },
    } satisfies SolanaSquaredWallet["features"]),
  });
}

/** Announce the wallet to every Wallet Standard dApp on the page, whichever of the two loads first. */
export function register(wallet: SolanaSquaredWallet): SolanaSquaredWallet {
  registerWallet(wallet);
  return wallet;
}
