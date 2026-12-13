import {
  bytesToBase64,
  bytesToHex,
  concatBytes,
  packFields,
  randomBytes,
  readU64le,
  textBytes,
  u32le,
  u64le,
  unpackFields,
  utf8,
} from "./encoding";

const NOTE_MAGIC = textBytes("DRGPN5\x01");
const TICK_MAGIC = textBytes("DTIK0001");

interface WasmFunction {
  (...args: number[]): number;
}

interface VaultExports {
  memory: WebAssembly.Memory;
  [name: string]: WebAssembly.ExportValue;
}

export interface WalletDescriptor {
  raw: Uint8Array;
  pkPrf: Uint8Array;
  guardianPolicyRoot: Uint8Array;
  ownerRoot: Uint8Array;
  receivePrecommit: Uint8Array;
  dirId: Uint8Array;
  ek1024: Uint8Array;
}

export interface ParsedNote {
  preimage: Uint8Array;
  assetId: Uint8Array;
  amount: bigint;
  ownerRoot: Uint8Array;
  appTag: Uint8Array;
  salt: Uint8Array;
}

export interface QuadPathStep {
  position: number;
  siblings: [Uint8Array, Uint8Array, Uint8Array];
}

export interface VaultInput {
  note: Uint8Array;
  isDummy: boolean;
  leafIndex: bigint;
  path: QuadPathStep[];
}

export interface DiscoveredNote extends ParsedNote {
  memoIndex: number;
  leafIndex: bigint;
  commitment: Uint8Array;
  nullifier: Uint8Array;
  appMetadata: Uint8Array;
}

export interface CoReceiptTermsInput {
  sellMint: Uint8Array;
  buyMint: Uint8Array;
  totalSell: bigint;
  startMinBuy: bigint;
  endMinBuy: bigint;
  auctionStartSlot: bigint;
  auctionEndSlot: bigint;
  expirySlot: bigint;
  minLot: bigint;
  receivePrecommit: Uint8Array;
  ownerRoot: Uint8Array;
  nonce: Uint8Array;
}

export interface CoReceiptProveInput {
  depth: number;
  tier: number;
  poolRoot: Uint8Array;
  poolScope: Uint8Array;
  inputs: [VaultInput, VaultInput];
  terms: Uint8Array;
  fillSecret: Uint8Array;
  orderSalt: Uint8Array;
  changeNote: Uint8Array;
  feeNote: Uint8Array;
  binding: Uint8Array;
  entropy: Uint8Array;
}

export interface JoinSplitProveInput {
  depth: number;
  tier: number;
  poolRoot: Uint8Array;
  poolScope: Uint8Array;
  assetId: Uint8Array;
  inputs: [VaultInput, VaultInput];
  busSalts: [Uint8Array, Uint8Array];
  outNotes: [Uint8Array, Uint8Array];
  recipient: Uint8Array;
  relayer: Uint8Array;
  relayerFee: bigint;
  publicWithdrawAmount: bigint;
  targetChainScope: Uint8Array;
  memos: Uint8Array[];
  entropy: Uint8Array;
}

export interface PoiWitnessInput {
  isDummy: boolean;
  noteCommitment: Uint8Array;
  depositLeafIndex: bigint;
  busSalt: Uint8Array;
  associationLeafIndex: bigint;
  cleanPath: QuadPathStep[];
  badGapLow: bigint;
  badGapHigh: bigint;
  gapSlotIndex: bigint;
  gapPath: QuadPathStep[];
}

export interface PoiProveInput {
  depth: number;
  poolScope: Uint8Array;
  cleanAssociationRoot: Uint8Array;
  badGapRoot: Uint8Array;
  mode: "CleanInclusion" | "BadGapExclusion" | "Both";
  witnesses: [PoiWitnessInput, PoiWitnessInput];
  entropy: [Uint8Array, Uint8Array];
}

export interface AssociationProof {
  statement: Record<string, string>;
  proofBytes: Uint8Array;
  depth: number;
  profile: "Qrom128";
}

export interface SpendProof {
  vkDigest: Uint8Array;
  statementsRoot: Uint8Array;
  statement: Record<string, string>;
  proofBytes: Uint8Array;
  batchCount: number;
  tier: number;
}

export interface JoinSplitProof extends SpendProof {
  memoHash: Uint8Array;
}

export interface ScopedViewingKeyExport {
  format: string;
  read_only: boolean;
  vk_audit: string;
  pk_prf: string;
  dir_id: string;
  scope: {
    scope_id: string;
    epoch_start: string;
    epoch_end: string;
    allow_incoming: boolean;
    allow_outgoing: boolean;
  };
}

export interface PaywordTick {
  wire: Uint8Array;
  tabId: Uint8Array;
  allowanceId: Uint8Array;
  tick: number;
  preimage: Uint8Array;
}

function functionExport(exports: VaultExports, name: string): WasmFunction {
  const item = exports[name];
  if (typeof item !== "function") throw new Error(`The vault module does not export ${name}. Rebuild the browser vault.`);
  return item as WasmFunction;
}

function equalBytes(left: Uint8Array, right: Uint8Array): boolean {
  return left.length === right.length && left.every((byte, index) => byte === right[index]);
}

function expectLength(bytes: Uint8Array, length: number, label: string): Uint8Array {
  if (bytes.length !== length) throw new Error(`${label} must be ${length} bytes.`);
  return bytes;
}

function fieldsExactly(bytes: Uint8Array, count: number, label: string): Uint8Array[] {
  const fields = unpackFields(bytes);
  if (fields.length !== count) throw new Error(`${label} returned ${fields.length} fields instead of ${count}.`);
  return fields;
}

function descriptorFromFields(fields: Uint8Array[]): WalletDescriptor {
  if (fields.length !== 6) throw new Error("Malformed wallet descriptor.");
  const [pkPrf, guardianPolicyRoot, ownerRoot, receivePrecommit, dirId, ek1024] = fields;
  expectLength(pkPrf!, 32, "pk_prf");
  expectLength(guardianPolicyRoot!, 32, "guardian policy root");
  expectLength(ownerRoot!, 32, "ownerRoot5");
  expectLength(receivePrecommit!, 32, "receive precommit");
  expectLength(dirId!, 32, "directory ID");
  expectLength(ek1024!, 1568, "ML-KEM-1024 encapsulation key");
  return {
    raw: concatBytes(pkPrf!, guardianPolicyRoot!, ownerRoot!, receivePrecommit!, dirId!, ek1024!),
    pkPrf: pkPrf!, guardianPolicyRoot: guardianPolicyRoot!, ownerRoot: ownerRoot!,
    receivePrecommit: receivePrecommit!, dirId: dirId!, ek1024: ek1024!,
  };
}

export function descriptorFromBytes(raw: Uint8Array): WalletDescriptor {
  expectLength(raw, 1728, "Stealth receiving address");
  return descriptorFromFields([
    raw.slice(0, 32), raw.slice(32, 64), raw.slice(64, 96), raw.slice(96, 128),
    raw.slice(128, 160), raw.slice(160, 1728),
  ]);
}

export function parseNote(preimage: Uint8Array): ParsedNote {
  expectLength(preimage, 135, "Note preimage");
  if (!equalBytes(preimage.slice(0, 7), NOTE_MAGIC)) throw new Error("Invalid DRGPN5 note header.");
  return {
    preimage: preimage.slice(),
    assetId: preimage.slice(7, 39),
    amount: readU64le(preimage.slice(39, 47)),
    ownerRoot: preimage.slice(47, 79),
    appTag: preimage.slice(79, 111),
    salt: preimage.slice(111, 135),
  };
}

export function makeStandardNote(assetId: Uint8Array, amount: bigint, ownerRoot: Uint8Array): Uint8Array {
  expectLength(assetId, 32, "Asset ID");
  expectLength(ownerRoot, 32, "Output owner root");
  return concatBytes(NOTE_MAGIC, assetId, u64le(amount), ownerRoot, new Uint8Array(32), randomBytes(24));
}

export function encodeCoReceiptTerms(input: CoReceiptTermsInput): Uint8Array {
  for (const [name, value] of Object.entries({
    sellMint: input.sellMint, buyMint: input.buyMint, receivePrecommit: input.receivePrecommit,
    ownerRoot: input.ownerRoot, nonce: input.nonce,
  })) expectLength(value, 32, name);
  return concatBytes(
    input.sellMint, input.buyMint, u64le(input.totalSell), u64le(input.startMinBuy),
    u64le(input.endMinBuy), u64le(input.auctionStartSlot), u64le(input.auctionEndSlot),
    u64le(input.expirySlot), u64le(input.minLot), input.receivePrecommit, input.ownerRoot,
    new Uint8Array(64), input.nonce,
  );
}

function encodePath(path: QuadPathStep[], depth: number): Uint8Array {
  if (path.length !== depth) throw new Error(`Expected a depth-${depth} Merkle path, received ${path.length} steps.`);
  return concatBytes(...path.map((step) => {
    if (!Number.isInteger(step.position) || step.position < 0 || step.position > 3) throw new Error("Invalid 4-ary path position.");
    return concatBytes(new Uint8Array([step.position]), ...step.siblings.map((sibling) => expectLength(sibling, 32, "Merkle sibling")));
  }));
}

function encodeInput(input: VaultInput, depth: number, busSalt?: Uint8Array): Uint8Array[] {
  const fields = [
    expectLength(input.note, 135, "Input note"), new Uint8Array([input.isDummy ? 1 : 0]),
    u64le(input.leafIndex), encodePath(input.path, depth),
  ];
  if (busSalt) fields.push(expectLength(busSalt, 32, "PoI bus salt"));
  return fields;
}

function batchCount(bytes: Uint8Array): number {
  expectLength(bytes, 2, "Batch count");
  return new DataView(bytes.buffer, bytes.byteOffset, 2).getUint16(0, true);
}

export function spendProofToJson(proof: SpendProof, depth: number): Record<string, unknown> {
  return {
    depth,
    security_tier: proof.tier === 2 ? "Standard128" : "Everyday80",
    vk_digest: bytesToHex(proof.vkDigest),
    statements_root: bytesToHex(proof.statementsRoot),
    batch_count: proof.batchCount,
    statement: proof.statement,
    proof_bytes: bytesToBase64(proof.proofBytes),
    proof_encoding: "base64",
  };
}

export function associationProofToJson(proof: AssociationProof): Record<string, unknown> {
  return {
    depth: proof.depth,
    profile: proof.profile,
    statement: proof.statement,
    proof_bytes: bytesToBase64(proof.proofBytes),
    proof_encoding: "base64",
    locally_verified: true,
  };
}

export class VaultWasm {
  private constructor(private readonly exports: VaultExports) {}

  static async load(): Promise<VaultWasm> {
    const url = new URL("dreggfi_vault.wasm", document.baseURI);
    const response = await fetch(url, { credentials: "omit", cache: "no-cache" });
    if (!response.ok) throw new Error(`Could not load the browser vault (HTTP ${response.status}).`);
    let instance: WebAssembly.Instance;
    const fallbackResponse = response.clone();
    try {
      const result = await WebAssembly.instantiateStreaming(response, {});
      instance = result.instance;
    } catch {
      const bytes = await fallbackResponse.arrayBuffer();
      const result = await WebAssembly.instantiate(bytes, {});
      instance = result.instance;
    }
    const exports = instance.exports as VaultExports;
    if (!(exports.memory instanceof WebAssembly.Memory)) throw new Error("The vault module has no linear memory export.");
    return new VaultWasm(exports);
  }

  private call(name: string, fields: Uint8Array[], family: "dw" | "pz" = "dw"): Uint8Array {
    const request = packFields(fields);
    const allocate = functionExport(this.exports, `${family}_alloc`);
    const free = functionExport(this.exports, `${family}_free`);
    const resultPointer = functionExport(this.exports, `${family}_result_ptr`);
    const resultLength = functionExport(this.exports, `${family}_result_len`);
    const clearResult = family === "dw" && typeof this.exports.dw_result_clear === "function"
      ? (this.exports.dw_result_clear as WasmFunction)
      : undefined;
    const pointer = allocate(request.length);
    try {
      new Uint8Array(this.exports.memory.buffer, pointer, request.length).set(request);
      const code = functionExport(this.exports, name)(pointer, request.length);
      const length = resultLength();
      const outputPointer = resultPointer();
      const output = new Uint8Array(this.exports.memory.buffer, outputPointer, length).slice();
      if (code !== 0) throw new Error(utf8(output) || `Vault operation ${name} failed with code ${code}.`);
      return output;
    } finally {
      request.fill(0);
      clearResult?.();
      free(pointer, request.length);
    }
  }

  async open(prf: Uint8Array): Promise<WalletDescriptor> {
    expectLength(prf, 32, "WebAuthn PRF output");
    const descriptor = descriptorFromFields(unpackFields(this.call("dw_vault_open", [prf, new Uint8Array(32)])));
    this.call("chan_new", [u64le(1), randomBytes(32)], "pz");
    this.call("session_open", [prf, randomBytes(12)], "pz");
    return descriptor;
  }

  clear(): void {
    this.call("dw_vault_clear", []);
    if (typeof this.exports.dw_result_clear === "function") {
      (this.exports.dw_result_clear as WasmFunction)();
    }
    this.call("chan_clear", [], "pz");
  }

  simd128Active(): boolean {
    if (typeof this.exports.dw_simd128_parity_check !== "function") return false;
    return (this.exports.dw_simd128_parity_check as WasmFunction)() === 1;
  }

  descriptor(): WalletDescriptor {
    return descriptorFromFields(unpackFields(this.call("dw_descriptor", [])));
  }

  validateDescriptor(raw: Uint8Array): WalletDescriptor {
    return descriptorFromFields(fieldsExactly(this.call("dw_validate_descriptor", [raw]), 6, "Validated descriptor"));
  }

  noteCommitment(note: Uint8Array): Uint8Array {
    return expectLength(this.call("dw_note_commitment", [note]), 32, "Note commitment");
  }

  exportScopedViewingKey(scope: ScopedViewingKeyExport["scope"]): ScopedViewingKeyExport {
    const scopeId = new Uint8Array(32);
    const encodedScope = scope.scope_id;
    if (!/^[0-9a-f]{64}$/.test(encodedScope)) throw new Error("Scope ID must be 32 bytes of hexadecimal.");
    for (let i = 0; i < 32; i += 1) scopeId[i] = Number.parseInt(encodedScope.slice(i * 2, i * 2 + 2), 16);
    const [vkAudit, pkPrf, dirId] = fieldsExactly(this.call("dw_export_viewing_key", [
      scopeId, u64le(BigInt(scope.epoch_start)), u64le(BigInt(scope.epoch_end)),
      new Uint8Array([scope.allow_incoming ? 1 : 0]), new Uint8Array([scope.allow_outgoing ? 1 : 0]),
    ]), 3, "Scoped viewing key");
    return {
      format: "DreggFi ScopedViewingKey v1", read_only: true,
      vk_audit: bytesToHex(vkAudit!), pk_prf: bytesToHex(pkPrf!), dir_id: bytesToHex(dirId!), scope,
    };
  }

  sealMemo(recipient: WalletDescriptor, note: Uint8Array, leafIndex: bigint, appMetadata = new Uint8Array()): Uint8Array {
    return this.call("dw_seal_memo", [
      recipient.ek1024, recipient.dirId, note, u64le(leafIndex), appMetadata, randomBytes(32),
    ]);
  }

  scan(poolScope: Uint8Array, envelopes: Uint8Array[]): DiscoveredNote[] {
    const records = unpackFields(this.call("dw_scan", [poolScope, packFields(envelopes)]));
    return records.map((record) => {
      const fields = fieldsExactly(record, 6, "Discovered note");
      const memoIndexBytes = expectLength(fields[0]!, 4, "Memo index");
      const note = parseNote(fields[1]!);
      return {
        ...note,
        memoIndex: new DataView(memoIndexBytes.buffer, memoIndexBytes.byteOffset, 4).getUint32(0, true),
        leafIndex: readU64le(fields[2]!), commitment: fields[3]!, nullifier: fields[4]!, appMetadata: fields[5]!,
      };
    });
  }

  proveCoReceipt(input: CoReceiptProveInput): SpendProof {
    const fields = [
      new Uint8Array([input.depth]), new Uint8Array([input.tier]), input.poolRoot, input.poolScope,
      ...encodeInput(input.inputs[0], input.depth), ...encodeInput(input.inputs[1], input.depth),
      expectLength(input.terms, 280, "CoReceipt terms"), expectLength(input.fillSecret, 32, "Fill secret"),
      expectLength(input.orderSalt, 24, "Order salt"), input.changeNote, input.feeNote,
      expectLength(input.binding, 32, "Binding"), expectLength(input.entropy, 32, "Prover entropy"),
    ];
    const out = fieldsExactly(this.call("dw_prove_coreceipt", fields), 13, "CoReceipt proof");
    return {
      vkDigest: out[0]!, statementsRoot: out[1]!,
      statement: {
        nf0: bytesToHex(out[2]!), nf1: bytesToHex(out[3]!), cm_out0: bytesToHex(out[4]!),
        cm_out1: bytesToHex(out[5]!), cm_out2: bytesToHex(out[6]!), pub_asset: bytesToHex(out[7]!),
        pub_out: readU64le(out[8]!).toString(), binding: bytesToHex(out[9]!),
        pool_root: bytesToHex(input.poolRoot), pool_scope: bytesToHex(input.poolScope),
      },
      batchCount: batchCount(out[10]!), tier: out[11]![0]!, proofBytes: out[12]!,
    };
  }

  proveJoinSplit(input: JoinSplitProveInput): JoinSplitProof {
    const fields = [
      new Uint8Array([input.depth]), new Uint8Array([input.tier]), input.poolRoot, input.poolScope, input.assetId,
      ...encodeInput(input.inputs[0], input.depth, input.busSalts[0]),
      ...encodeInput(input.inputs[1], input.depth, input.busSalts[1]),
      input.outNotes[0], input.outNotes[1], input.recipient, input.relayer,
      u64le(input.relayerFee), u64le(input.publicWithdrawAmount), input.targetChainScope,
      packFields(input.memos), input.entropy,
    ];
    const out = fieldsExactly(this.call("dw_prove_joinsplit", fields), 18, "JoinSplit proof");
    return {
      vkDigest: out[0]!, statementsRoot: out[1]!,
      statement: {
        pool_root: bytesToHex(out[2]!), pool_scope: bytesToHex(out[3]!), nf0: bytesToHex(out[4]!),
        nf1: bytesToHex(out[5]!), cm_out0: bytesToHex(out[6]!), cm_out1: bytesToHex(out[7]!),
        pub_asset: bytesToHex(out[8]!), public_withdraw_amount: readU64le(out[9]!).toString(),
        relayer_fee: readU64le(out[10]!).toString(), relayer_recipient_binding: bytesToHex(out[11]!),
        poi_link_commit0: bytesToHex(out[12]!), poi_link_commit1: bytesToHex(out[13]!),
      },
      memoHash: out[14]!, batchCount: batchCount(out[15]!), tier: out[16]![0]!, proofBytes: out[17]!,
    };
  }

  provePoi(input: PoiProveInput): [AssociationProof, AssociationProof] {
    const mode = { CleanInclusion: 0, BadGapExclusion: 1, Both: 2 }[input.mode];
    const fields: Uint8Array[] = [
      new Uint8Array([input.depth]), input.poolScope, input.cleanAssociationRoot,
      input.badGapRoot, new Uint8Array([mode]),
    ];
    input.witnesses.forEach((witness, index) => {
      fields.push(
        new Uint8Array([witness.isDummy ? 1 : 0]), witness.noteCommitment,
        u64le(witness.depositLeafIndex), witness.busSalt, u64le(witness.associationLeafIndex),
        encodePath(witness.cleanPath, input.depth), u64le(witness.badGapLow), u64le(witness.badGapHigh),
        u64le(witness.gapSlotIndex), encodePath(witness.gapPath, input.depth), input.entropy[index]!,
      );
    });
    const records = unpackFields(this.call("dw_prove_poi", fields));
    if (records.length !== 2) throw new Error("PoI prover did not return exactly two proofs.");
    return records.map((record): AssociationProof => {
      const out = fieldsExactly(record, 7, "Association proof");
      return {
        statement: {
          pool_scope: bytesToHex(out[0]!), bus_schema: readU64le(out[1]!).toString(),
          poi_link_commit: bytesToHex(out[2]!), clean_assoc_root: bytesToHex(out[3]!),
          bad_gap_root: bytesToHex(out[4]!), mode: input.mode,
        },
        proofBytes: out[6]!, depth: input.depth, profile: "Qrom128",
      };
    }) as [AssociationProof, AssociationProof];
  }

  openPaywordTab(tabId: Uint8Array, poolScope: Uint8Array, maxTicks: number, unitPrice: bigint): Uint8Array {
    expectLength(tabId, 32, "PayWord tab ID");
    expectLength(poolScope, 32, "Pool scope");
    return this.call("tab_init", [tabId, poolScope, poolScope, u32le(maxTicks), u64le(unitPrice)], "pz");
  }

  emitPaywordTick(tabId: Uint8Array, tick: number): PaywordTick {
    const wire = this.call("tab_emit_tick", [tabId, u32le(tick)], "pz");
    expectLength(wire, 108, "PayWord tick");
    if (!equalBytes(wire.slice(0, 8), TICK_MAGIC)) throw new Error("Invalid DTIK0001 tick header.");
    return {
      wire, tabId: wire.slice(8, 40), allowanceId: wire.slice(40, 72),
      tick: new DataView(wire.buffer, wire.byteOffset + 72, 4).getUint32(0, true), preimage: wire.slice(76, 108),
    };
  }
}
