import { associationProofHeader, associationProofToJson, spendProofHeader, spendProofToJson,
  type AssociationProof, type SpendProof } from "./vault";
import { bytesToBase64, textBytes } from "./encoding";

export const JOIN_SPLIT_WIRE = "DRGJSB01";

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
  const fields = [meta,...proofs,...memos];
  const size = fields.reduce((n,f) => n+f.length,32);
  if (size > 16*1024*1024) throw new Error("JoinSplit request exceeds relay limit.");
  const out = new Uint8Array(size);
  out.set(textBytes(JOIN_SPLIT_WIRE));
  const data = new DataView(out.buffer);
  let pos = 32;
  fields.forEach((f,i) => {
    data.setUint32(8+4*i,f.length,true);
    out.set(f,pos);
    pos+=f.length;
  });
  return out;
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
