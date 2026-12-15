import type { DreggFiApi, JsonObject } from "./api";
import { bytesToBase64, bytesToHex } from "./encoding";
import type { NetworkInfo } from "./sync";
import type { ProverInfo, ScopedViewingKeyExport, VaultWasm, WalletDescriptor } from "./vault";

export type CipherclerkEvent = "unlock" | "lock" | "sync" | "status";
export type CipherclerkListener = (detail: JsonObject) => void;

export interface CipherclerkDescriptor {
  format: "drg-pool5-descriptor-v1";
  rawBase64: string;
  pkPrf: string;
  guardianPolicyRoot: string;
  ownerRoot5: string;
  receivePrecommit: string;
  dirId: string;
  ek1024Base64: string;
}

/** Public payment coordinates for one consented lookup. Local aliases stay in the wallet. */
export type SelectedContact = Readonly<Pick<CipherclerkDescriptor, "format" | "rawBase64" | "ownerRoot5"> & {
  poolScope: string;
}>;

export interface CipherclerkCapabilities {
  version: "1.0.0";
  protocol: "dreggos-cipherclerk-v1";
  locked: boolean;
  simd128Active: boolean;
  /** The loaded prover: threaded (`mt`) in a cross-origin-isolated page, else in-page (`st`). */
  prover: ProverInfo | null;
  passkeySupported: boolean;
  apiBaseUrl: string;
  network: string | null;
  poolDepth: number | null;
  routes: readonly string[];
  ontology: {
    home: "Lair";
    instance: "Cell";
    law: "Bushel";
    reactiveVar: "Soonvar";
    downcall: "Anchorcall";
    upcall: "Powercall";
  };
}

export interface CipherclerkBridge {
  readonly version: "1.0.0";
  readonly protocol: "dreggos-cipherclerk-v1";
  capabilities(): CipherclerkCapabilities;
  status(): Promise<JsonObject>;
  inferenceStatus(): Promise<JsonObject>;
  sync(afterLeaf?: number, limit?: number): Promise<JsonObject>;
  getDescriptor(): CipherclerkDescriptor;
  requestSelectedContact(): Promise<SelectedContact>;
  requestDisclosure(scope: ScopedViewingKeyExport["scope"]): Promise<ScopedViewingKeyExport>;
  submitOnion(envelope: JsonObject): Promise<JsonObject>;
  pickupReceipt(token: string): Promise<JsonObject>;
  submitSwap(intent: JsonObject): Promise<JsonObject>;
  submitJoinSplit(request: JsonObject): Promise<JsonObject>;
  readonly wibe: {
    cohort(): Promise<JsonObject>;
    deposit(request: JsonObject): Promise<JsonObject>;
    claim(request: JsonObject): Promise<JsonObject>;
    sweepAndGraduate(request: JsonObject): Promise<JsonObject>;
  };
  readonly rabe: {
    postMemo(request: JsonObject): Promise<JsonObject>;
  };
  lock(): void;
  on(event: CipherclerkEvent, listener: CipherclerkListener): () => void;
  off(event: CipherclerkEvent, listener: CipherclerkListener): void;
}

export interface CipherclerkHostBindings {
  api: DreggFiApi;
  getVault: () => VaultWasm | undefined;
  getProver: () => ProverInfo | undefined;
  getDescriptor: () => WalletDescriptor | undefined;
  getNetwork: () => NetworkInfo | undefined;
  lockVault: () => void;
  getSelectedContact?: () => { name: string; descriptor: WalletDescriptor; revision?: number } | undefined;
  confirmContact?: (name: string, ownerRoot5: string, poolScope: string) => Promise<boolean> | boolean;
  confirmDisclosure?: (scope: ScopedViewingKeyExport["scope"]) => Promise<boolean> | boolean;
}

export interface CipherclerkController {
  bridge: CipherclerkBridge;
  emit(event: CipherclerkEvent, detail?: JsonObject): void;
}

function serializeDescriptor(d: WalletDescriptor): CipherclerkDescriptor {
  return {
    format: "drg-pool5-descriptor-v1",
    rawBase64: bytesToBase64(d.raw),
    pkPrf: bytesToHex(d.pkPrf),
    guardianPolicyRoot: bytesToHex(d.guardianPolicyRoot),
    ownerRoot5: bytesToHex(d.ownerRoot),
    receivePrecommit: bytesToHex(d.receivePrecommit),
    dirId: bytesToHex(d.dirId),
    ek1024Base64: bytesToBase64(d.ek1024),
  };
}

const ROUTES = Object.freeze([
  "status",
  "sync",
  "onion_submit",
  "receipt_pickup",
  "intent_swap",
  "dark_cow",
  "fiat_coreceipt",
  "relay_joinsplit",
  "wibe",
  "rabe",
  "inference_status",
] as const);

const ONTOLOGY = Object.freeze({
  home: "Lair" as const,
  instance: "Cell" as const,
  law: "Bushel" as const,
  reactiveVar: "Soonvar" as const,
  downcall: "Anchorcall" as const,
  upcall: "Powercall" as const,
});

/**
 * Progressive, capability-gated `window.cipherclerk` bridge.
 *
 * Security boundary: never exposes raw WebAuthn PRF secrets, spend keys, or direct
 * WASM linear memory to page scripts. Read-only viewing-key exports require explicit
 * user approval; all cryptographic signing/proving remains confined inside the WASM Lair.
 */
export function installCipherclerkBridge(bindings: CipherclerkHostBindings): CipherclerkController {
  const listeners: Record<CipherclerkEvent, Set<CipherclerkListener>> = {
    unlock: new Set(),
    lock: new Set(),
    sync: new Set(),
    status: new Set(),
  };

  const emit = (event: CipherclerkEvent, detail: JsonObject = {}): void => {
    for (const listener of [...listeners[event]]) {
      try {
        listener({ ...detail });
      } catch {
        // Isolate untrusted listener faults from the wallet runtime.
      }
    }
  };

  const wibe = Object.freeze({
    cohort: () => bindings.api.wibeCohort(),
    deposit: (request: JsonObject) => bindings.api.wibeDeposit(request),
    claim: (request: JsonObject) => bindings.api.wibeClaim(request),
    sweepAndGraduate: (request: JsonObject) => bindings.api.wibeSweepAndGraduate(request),
  });

  const rabe = Object.freeze({
    postMemo: (request: JsonObject) => bindings.api.rabeMemo(request),
  });

  const routes = bindings.getSelectedContact ? Object.freeze([...ROUTES, "selected_contact"]) : ROUTES;
  let confirmingShare = false;
  const bridge: CipherclerkBridge = Object.freeze({
    version: "1.0.0" as const,
    protocol: "dreggos-cipherclerk-v1" as const,

    capabilities(): CipherclerkCapabilities {
      const activeVault = bindings.getVault();
      const activeDescriptor = bindings.getDescriptor();
      const net = bindings.getNetwork();
      return {
        version: "1.0.0",
        protocol: "dreggos-cipherclerk-v1",
        locked: !(activeVault && activeDescriptor),
        simd128Active: activeVault ? activeVault.simd128Active() : false,
        prover: bindings.getProver() ?? null,
        passkeySupported: typeof PublicKeyCredential !== "undefined",
        apiBaseUrl: bindings.api.baseUrl,
        network: net?.network ?? null,
        poolDepth: net?.poolDepth ?? null,
        routes,
        ontology: ONTOLOGY,
      };
    },

    status(): Promise<JsonObject> {
      return bindings.api.status();
    },

    inferenceStatus(): Promise<JsonObject> {
      return bindings.api.inferenceStatus();
    },

    sync(afterLeaf = 0, limit?: number): Promise<JsonObject> {
      return bindings.api.sync(afterLeaf, limit);
    },

    getDescriptor(): CipherclerkDescriptor {
      const active = bindings.getDescriptor();
      if (!active) {
        throw new Error("Cipherclerk vault is locked. Unlock with passkey first.");
      }
      return serializeDescriptor(active);
    },

    async requestSelectedContact(): Promise<SelectedContact> {
      // The page chooses the recipient. A caller cannot probe names or supply the
      // address to be approved. Never publish the selection on the event bus.
      if (arguments.length) throw new Error("Select a contact in the wallet. This method takes no arguments.");
      if (confirmingShare) throw new Error("A sharing approval is already pending.");
      const vault = bindings.getVault();
      const session = bindings.getDescriptor();
      if (!vault || !session) throw new Error("Unlock the wallet before sharing a contact.");
      const selection = bindings.getSelectedContact?.();
      const scope = bindings.getNetwork()?.poolScope;
      if (!selection || !scope || scope.length !== 32) {
        throw new Error("Select a saved contact in an active pool first.");
      }
      const { name, descriptor } = selection;
      const rawBase64 = bytesToBase64(descriptor.raw);
      const ownerRoot5 = bytesToHex(descriptor.ownerRoot);
      const poolScope = bytesToHex(scope);
      const checkSelection = () => {
        const current = bindings.getSelectedContact?.();
        const currentScope = bindings.getNetwork()?.poolScope;
        if (bindings.getVault() !== vault || bindings.getDescriptor() !== session ||
            !currentScope || bytesToHex(currentScope) !== poolScope ||
            current?.name !== name || current.revision !== selection.revision ||
            bytesToBase64(current.descriptor.raw) !== rawBase64 ||
            bytesToHex(current.descriptor.ownerRoot) !== ownerRoot5) {
          throw new Error("Wallet, pool or selected contact changed. Select again.");
        }
      };

      confirmingShare = true;
      try {
        const checked = await vault.validateDescriptor(descriptor.raw.slice());
        if (bytesToBase64(checked.raw) !== rawBase64 || bytesToHex(checked.ownerRoot) !== ownerRoot5) {
          throw new Error("Contact descriptor mismatch.");
        }
        checkSelection();
        const approved = bindings.confirmContact
          ? await bindings.confirmContact(name, ownerRoot5, poolScope)
          : window.confirm(
              `Share the public receiving address for “${name}” with this page?\n\n` +
              `Owner ${ownerRoot5}\nPool ${poolScope}\n\n` +
              "The page can keep this address. This does not authorize a payment.",
            );
        if (approved !== true) throw new Error("Contact sharing declined.");
        checkSelection();
        return Object.freeze({ format: "drg-pool5-descriptor-v1", rawBase64, ownerRoot5, poolScope });
      } finally {
        confirmingShare = false;
      }
    },

    async requestDisclosure(scope: ScopedViewingKeyExport["scope"]): Promise<ScopedViewingKeyExport> {
      if (confirmingShare) throw new Error("A sharing approval is already pending.");
      const activeVault = bindings.getVault();
      const session = bindings.getDescriptor();
      if (!activeVault || !session) throw new Error("Cipherclerk vault is locked. Unlock with passkey first.");
      const checkWallet = () => {
        if (bindings.getVault() !== activeVault || bindings.getDescriptor() !== session) {
          throw new Error("Wallet changed during disclosure. Review the request again.");
        }
      };
      confirmingShare = true;
      try {
        // Review and export the same primitive fields, including across async consent.
        const { scope_id, epoch_start, epoch_end, allow_incoming, allow_outgoing } = scope;
        const epoch = (v: string) => typeof v === "string" && /^[0-9]{1,20}$/.test(v) && BigInt(v) < (1n << 64n);
        if (typeof scope_id !== "string" || !/^[0-9a-f]{64}$/.test(scope_id) || /^0+$/.test(scope_id) ||
            !epoch(epoch_start) || !epoch(epoch_end) || BigInt(epoch_start) > BigInt(epoch_end) ||
            typeof allow_incoming !== "boolean" || typeof allow_outgoing !== "boolean" ||
            !(allow_incoming || allow_outgoing)) {
          throw new Error("Invalid viewing scope, epoch range or access direction.");
        }
        const request = Object.freeze({ scope_id, epoch_start, epoch_end, allow_incoming, allow_outgoing });
        const directions = allow_incoming && allow_outgoing ? "incoming and outgoing" : allow_incoming ? "incoming" : "outgoing";
        checkWallet();
        const approve = bindings.confirmDisclosure
          ? await bindings.confirmDisclosure(request)
          : window.confirm(
              `Share read-only access to ${directions} activity with this page?\n\n` +
              `Scope ${scope_id}\nEpochs ${epoch_start} through ${epoch_end} inclusive\n\n` +
              "The page can keep the viewing key. It cannot use this key to spend.",
            );
        if (approve !== true) throw new Error("User denied scoped viewing-key disclosure request.");
        checkWallet();
        const exported = await activeVault.exportScopedViewingKey(request);
        checkWallet();
        return exported;
      } finally {
        confirmingShare = false;
      }
    },

    submitOnion(envelope: JsonObject): Promise<JsonObject> {
      return bindings.api.submitOnion(envelope);
    },

    pickupReceipt(token: string): Promise<JsonObject> {
      return bindings.api.pickupReceipt(token);
    },

    submitSwap(intent: JsonObject): Promise<JsonObject> {
      return bindings.api.swap(intent);
    },

    submitJoinSplit(request: JsonObject): Promise<JsonObject> {
      return bindings.api.relayJoinSplit(request);
    },

    wibe,
    rabe,

    lock(): void {
      bindings.lockVault();
    },

    on(event: CipherclerkEvent, listener: CipherclerkListener): () => void {
      listeners[event].add(listener);
      return () => {
        listeners[event].delete(listener);
      };
    },

    off(event: CipherclerkEvent, listener: CipherclerkListener): void {
      listeners[event].delete(listener);
    },
  });

  Object.defineProperty(window, "cipherclerk", {
    value: bridge,
    writable: false,
    configurable: true,
    enumerable: true,
  });

  return { bridge, emit };
}

declare global {
  interface Window {
    readonly cipherclerk?: CipherclerkBridge;
  }
}
