// Public SOL deposit only. The buyer owns the private grant and its recovery
// journal. Wallets receive a single legacy transaction with one instruction.
import { ed25519 } from "@noble/curves/ed25519.js";
import { sha256 } from "@noble/hashes/sha2.js";
import { asArrayBuffer, base58ToBytes, bytesToBase64, bytesToHex, concatBytes, readU64le, textBytes } from "../encoding";
import { programId } from "../pool5-deployment";
import { base58, checkGenesis, type Context, ledgerAddress, pause, POOL, poolState, rpc, slotOf, UncertainSend, vaultAddress } from "./funding-chain";
export { PAYWORD_VK, POOL, poolId, vaultAddress, pda, poolState, rpc, validatePool, validateVault } from "./funding-chain";

export const MAX_FEE = 5_000;
const chain = "solana:devnet";
const commitment = "confirmed";
type Receipt = { signature: string; slot: number };
export class DepositNotSent extends Error {
  constructor() { super("Stopped before sending the saved deposit."); }
}
export interface FundingWallet {
  readonly address: string;
  balance(signal: AbortSignal): Promise<number>;
  deposit(note: Uint8Array, signal: AbortSignal, record: (signature: string) => Promise<void>): Promise<Receipt>;
}

function lamports(value: number): number {
  if (!Number.isSafeInteger(value) || value < 0) throw Error("Invalid Devnet lamport amount.");
  return value;
}

export async function walletReserve(signal: AbortSignal) {
  return lamports(await rpc<number>("getMinimumBalanceForRentExemption", [0, { commitment }], signal));
}

function depositAmount(note: Uint8Array): number {
  if (note.length !== 135 || !textBytes("DRGPN5\x01").every((b, i) => note[i] === b) ||
      note.subarray(7, 39).some(Boolean) || !note.subarray(47, 79).some(Boolean) ||
      !note.subarray(79, 111).some(Boolean)) throw Error("Expected a native PayWord channel note.");
  const amount = readU64le(note.subarray(39, 47));
  if (amount < 4n || amount > 16n || amount % 4n !== 0n) throw Error("Expected one to four paid tokens.");
  return Number(amount);
}

// Same key ordering and bytes as the SDK's ix_deposit_pool5_note for native SOL.
// One signer, three unsigned read-only accounts (system, the pool's ledger account, the
// program), no priority fee instruction.
function message(payer: Uint8Array, hash: string, note: Uint8Array) {
  const blockhash = typeof hash === "string" && hash.length <= 44 ? base58ToBytes(hash) : new Uint8Array();
  if (blockhash.length !== 32) throw Error("Invalid Devnet blockhash.");
  return concatBytes(
    Uint8Array.of(1, 0, 3, 6), payer, base58ToBytes(vaultAddress()), base58ToBytes(POOL),
    new Uint8Array(32), base58ToBytes(ledgerAddress()), base58ToBytes(programId()), blockhash,
    Uint8Array.of(1, 5, 5, 0, 2, 1, 3, 4, 0x89, 1), // one instruction, 137 bytes (shortvec)
    Uint8Array.of(97), note, Uint8Array.of(0),
  );
}

export async function depositStatus(signature: string, signal: AbortSignal) {
  if (signature.length > 88 || base58ToBytes(signature).length !== 64) throw Error("Invalid deposit signature.");
  await checkGenesis(signal);
  type Status = { confirmationStatus: string; slot: number; err: unknown };
  const result = await rpc<Context<(Status | null)[]>>("getSignatureStatuses",
    [[signature], { searchTransactionHistory: true }], signal);
  const current = slotOf(result);
  const [status] = result.value;
  if (!status || !["confirmed", "finalized"].includes(status.confirmationStatus)) return undefined;
  if (!Number.isSafeInteger(status.slot) || status.slot < 1 || status.slot > current) throw Error("Invalid deposit slot.");
  return { slot: status.slot, failed: status.err !== null };
}

export async function confirmDeposit(signature: string, signal: AbortSignal): Promise<Receipt> {
  const deadline = AbortSignal.timeout(60_000);
  const polling = AbortSignal.any([signal, deadline]);
  try {
    for (;;) {
      const status = await depositStatus(signature, polling);
      if (status) {
        if (status.failed) throw Error("Deposit failed on Devnet. Check the saved signature.");
        return { signature, slot: status.slot };
      }
      await pause(2_000, polling);
    }
  } catch (error) {
    signal.throwIfAborted();
    if (deadline.aborted) throw Error("Deposit status unknown. Check the saved signature before any further purchase.");
    throw error;
  }
}

// One authorization per note, including concurrent clicks and an uncertain
// response to sendTransaction. Durable protection comes from record() below.
const pending = new Set<string>();
function wallet(publicKey: Uint8Array, sign: (message: Uint8Array) => Promise<Uint8Array>): FundingWallet {
  const payer = Uint8Array.from(publicKey);
  if (payer.length !== 32 || !ed25519.utils.isValidPublicKey(payer, false)) throw Error("Invalid fee payer.");
  const address = base58(payer);
  async function balance(signal: AbortSignal, minContextSlot = 0) {
    // A standalone balance check precedes the first pool observation in the UI.
    if (!minContextSlot) await checkGenesis(signal);
    const result = await rpc<Context<number>>("getBalance", [address, { commitment, minContextSlot }], signal);
    slotOf(result, minContextSlot);
    return lamports(result.value);
  }
  return Object.freeze<FundingWallet>({
    address, balance,
    async deposit(input, signal, record) {
      const note = Uint8Array.from(input);
      const amount = depositAmount(note);
      const key = bytesToHex(sha256(note));
      if (pending.has(key)) throw Error("Deposit already requested. Check its signature.");
      pending.add(key);
      let recorded = false;
      try {
        const { data, slot } = await poolState(signal);
        if (new DataView(data.buffer, data.byteOffset).getUint32(236, true) > 4 ** 12 - 3) {
          throw Error("Insufficient room in the Devnet pool.");
        }
        const [funds, reserve, latest] = await Promise.all([
          balance(signal, slot), walletReserve(signal),
          rpc<Context<{ blockhash: string }>>("getLatestBlockhash", [{ commitment, minContextSlot: slot }], signal),
        ]);
        const minContextSlot = slotOf(latest, slot);
        const bytes = message(payer, latest.value.blockhash, note);
        const fee = await rpc<Context<number>>("getFeeForMessage",
          [bytesToBase64(bytes), { commitment, minContextSlot }], signal);
        slotOf(fee, minContextSlot);
        if (lamports(fee.value) > MAX_FEE) throw Error("Devnet fee exceeds the 5,000 lamport limit.");
        if (funds < reserve + fee.value + amount) throw Error("Add Devnet SOL for the deposit, network fee and wallet reserve.");
        signal.throwIfAborted();
        const sig = await sign(bytes);
        if (sig.length !== 64 || !ed25519.verify(sig, bytes, payer, { zip215: false })) throw Error("Invalid wallet signature.");
        const signature = base58(sig);
        signal.throwIfAborted();
        await record(signature);
        recorded = true;
        // The only point where we know that a saved authorization never left
        // this client. Once fetch starts, even AbortError is ambiguous.
        if (signal.aborted) throw new DepositNotSent();
        const wire = concatBytes(Uint8Array.of(1), sig, bytes);
        try {
          const sent = await rpc<string>("sendTransaction", [bytesToBase64(wire), {
            encoding: "base64", skipPreflight: false, preflightCommitment: commitment, minContextSlot, maxRetries: 3,
          }], signal);
          if (sent !== signature) throw Error("Devnet returned a different signature. Check the saved deposit.");
        } catch (error) {
          if (!(error instanceof UncertainSend)) throw error;
        }
        return await confirmDeposit(signature, signal);
      } finally {
        if (!recorded) pending.delete(key);
      }
    },
  });
}

let session: Promise<FundingWallet> | undefined;
async function newSession() {
  const keys = await crypto.subtle.generateKey("Ed25519", false, ["sign"]) as CryptoKeyPair;
  const publicKey = new Uint8Array(await crypto.subtle.exportKey("raw", keys.publicKey));
  return wallet(publicKey, async bytes => new Uint8Array(
    await crypto.subtle.sign("Ed25519", keys.privateKey, asArrayBuffer(bytes))));
}

// A test-only payer for this page lifetime. Private key stays non-extractable.
export function sessionWallet(): Promise<FundingWallet> {
  return session ??= newSession();
}

// Minimal Wallet Standard discovery. Only signTransaction is supported so
// the exact message can be checked and journaled before any broadcast.
type Account = { address: string; publicKey: Uint8Array; chains: string[]; features: string[] };
type Provider = {
  name: string;
  chains: string[];
  features: {
    "standard:connect": { connect(): Promise<{ accounts: Account[] }> };
    "solana:signTransaction": {
      supportedTransactionVersions: unknown[];
      signTransaction(input: { account: Account; transaction: Uint8Array; chain: string }): Promise<{ signedTransaction: Uint8Array }[]>;
    };
  };
};
const providers = new Set<Provider>();
let listening = false;
function discover() {
  const api = Object.freeze({
    register(...entries: Provider[]) {
      for (const entry of entries) providers.add(entry);
      return () => entries.forEach(e => providers.delete(e));
    },
  });
  window.addEventListener("wallet-standard:register-wallet", event => (event as CustomEvent).detail(api));
  window.dispatchEvent(new CustomEvent("wallet-standard:app-ready", { detail: api }));
  listening = true;
}

export function wallets() {
  if (!listening && typeof window !== "undefined") discover();
  return [...providers].filter(p => typeof p?.name === "string" && Array.isArray(p.chains) && p.chains.includes(chain) &&
    typeof p.features?.["standard:connect"]?.connect === "function" &&
    typeof p.features["solana:signTransaction"]?.signTransaction === "function" &&
    p.features["solana:signTransaction"].supportedTransactionVersions?.includes("legacy")
  ).map(provider => ({
    name: provider.name,
    async connect() {
      const { accounts } = await provider.features["standard:connect"].connect();
      const account = accounts.find(a => a.chains.includes(chain) && a.features.includes("solana:signTransaction"));
      if (!account || account.address !== base58(account.publicKey)) throw Error("Select a Devnet account with transaction signing.");
      return wallet(account.publicKey, async bytes => {
        const transaction = concatBytes(Uint8Array.of(1), new Uint8Array(64), bytes);
        const [result] = await provider.features["solana:signTransaction"].signTransaction({ account, transaction, chain });
        const signed = result?.signedTransaction;
        if (!signed || signed.length !== 65 + bytes.length || signed[0] !== 1 ||
            !bytes.every((b, i) => b === signed[i + 65])) throw Error("Wallet changed the deposit transaction.");
        return Uint8Array.from(signed.subarray(1, 65));
      });
    },
  }));
}
