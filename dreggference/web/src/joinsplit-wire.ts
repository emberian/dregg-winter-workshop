import { associationProofHeader, associationProofToJson, spendProofHeader, spendProofToJson,
  type AssociationProof, type SpendProof } from "./vault";
import { bytesToBase64, bytesToHex, textBytes, unpackFields } from "./encoding";

export const JOIN_SPLIT_WIRE = "DRGJSB01";
export const PAIR_WIRE = "DRGJSP01";
export const PAIR_PROFILE = "SLB1-D6-Both-Qrom148-Uniform-v1";

// Six little-endian u32 lengths, then compact JSON metadata and five raw
// fields. This transports exactly the same proofs and disclosure frames.
export function encodeJoinSplitWire(metadata: Record<string, unknown>,
  proofs: readonly Uint8Array[], memos: readonly Uint8Array[]): Uint8Array<ArrayBuffer> {
  const json = JSON.stringify(metadata);
  const meta = textBytes(json);
  if (meta.length > 65536 || proofs.length !== 3 || proofs.some(p => !p.length) ||
      memos.length !== 2 || memos.some(m => m.length !== 2136))
    throw new Error("Invalid JoinSplit frame lengths.");
  const body = JSON.parse(json);
  const pair = body?.association_proofs;
  if (!Array.isArray(pair) || pair.length !== 2 || "drgdisc3_memos" in body ||
      [body.joinsplit,...pair].some(p => p?.proof_encoding !== "binary" || "proof_bytes" in p))
    throw new Error("Expected three binary proof headers and separate memos.");
  return frame(JOIN_SPLIT_WIRE,[meta,...proofs,...memos]);
}

function frame(tag: string, fields: Uint8Array[]): Uint8Array<ArrayBuffer> {
  const start = 8 + 4*fields.length;
  const size = fields.reduce((n,f) => n+f.length,start);
  if (size > 16*1024*1024) throw new Error("JoinSplit request exceeds relay limit.");
  const out = new Uint8Array(size);
  out.set(textBytes(tag));
  const data = new DataView(out.buffer);
  let pos = start;
  fields.forEach((f,i) => {
    data.setUint32(8+4*i,f.length,true);
    out.set(f,pos);
    pos+=f.length;
  });
  return out;
}

// A paired request transmits no MVH1 proof, root echo or witness data.
// The receiver gets policy roots from its own snapshot, and links from
// the independently verified JoinSplit. Keep migration out of fallback.
export function pairedPayload(fields: Record<string,unknown>, proof: SpendProof, pair: Uint8Array,
  memos: readonly Uint8Array[], clean: Uint8Array, gap: Uint8Array) {
  const [scope,first,second] = [proof.statement.pool_scope, proof.statement.poi_link_commit0, proof.statement.poi_link_commit1];
  const expected = [scope,bytesToHex(clean),bytesToHex(gap),first,second];
  const parts = unpackFields(pair);
  if (parts.length !== 6 || expected.some((v,i)=>parts[i]!.length !== 32 || bytesToHex(parts[i]!) !== v)
      || first === second || !parts[5]!.length || !proof.proofBytes.length || proof.batchCount !== 1
      || memos.length !== 2 || memos.some(m=>m.length !== 2136))
    throw new Error("The paired proof does not match this payment.");
  const header = {...fields, association_profile:PAIR_PROFILE,
    joinsplit:{...spendProofHeader(proof,12),proof_encoding:"binary"}};
  const json = JSON.stringify(header);
  const meta = textBytes(json);
  const body = JSON.parse(json);
  if (meta.length > 65536 || body.poi_mode !== "Both" || body.settlement_mode !== "direct_l1"
      || body.input_tree !== "pool5_l1" || body.output_tree !== "pool5_l1" ||
      "association_proofs" in body || "drgdisc3_memos" in body)
    throw new Error("The paired proof requires a direct Pool5 payment.");
  return frame(PAIR_WIRE,[meta,proof.proofBytes,parts[5]!,...memos]);
}

/** Select once using the freshly checked status. No retry in a second
 * encoding after releasing the proof. JSON remains the unadvertised default. */
export function joinSplitPayload(advertised: unknown, fields: Record<string, unknown>, depth: number,
  proof: SpendProof, associations: AssociationProof[], memos: readonly Uint8Array[]) {
  if (advertised !== JOIN_SPLIT_WIRE) {
    return {...fields, joinsplit:spendProofToJson(proof,depth),
      association_proofs:associations.map(associationProofToJson), drgdisc3_memos:memos.map(bytesToBase64)};
  }
  const header = {...fields,
    joinsplit:{...spendProofHeader(proof,depth),proof_encoding:"binary"},
    association_proofs:associations.map(p=>({...associationProofHeader(p),locally_verified:true,proof_encoding:"binary"}))};
  return encodeJoinSplitWire(header,[proof.proofBytes,...associations.map(p=>p.proofBytes)],memos);
}
