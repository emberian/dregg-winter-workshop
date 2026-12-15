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
        routes: ROUTES,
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

    async requestDisclosure(scope: ScopedViewingKeyExport["scope"]): Promise<ScopedViewingKeyExport> {
      const activeVault = bindings.getVault();
      if (!activeVault || !bindings.getDescriptor()) {
        throw new Error("Cipherclerk vault is locked. Unlock with passkey first.");
      }
      const approve = bindings.confirmDisclosure
        ? await bindings.confirmDisclosure(scope)
        : window.confirm(
            `Export read-only Cipherclerk viewing key for scope ${scope.scope_id.slice(0, 12)}… ` +
              `(epochs ${scope.epoch_start}..${scope.epoch_end}, no spend authority)?`,
          );
      if (!approve) {
        throw new Error("User denied scoped viewing-key disclosure request.");
      }
      return activeVault.exportScopedViewingKey(scope);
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
