import type { EvidenceBundle, ProofEvidence } from "../evidence";

export type PlateProps = {
  bundle: EvidenceBundle;
  proof: ProofEvidence; // stage currently in focus. Primary by default.
  progress:number; // local 0..1 playback, monotonic while this phase is playing; 1 when finished
  playing:boolean;
  selected:string;
  offset:number;
  seek:(progress:number)=>void; // local 0..1; pauses
  select:(objectId:string, byteOffset?:number)=>void; // linked inspector, no reload
  stage:(kind:ProofEvidence["kind"])=>void;
  // publish an additional public inspectable once via offerObject from ../image when useful
};
// Stable graph links (transaction id, proof, statement, key, receipt, stage,
// output, marker, pool) shared between every diagram and the object browser.
export function ids(bundle:EvidenceBundle,p:ProofEvidence) {
  const tx="tx/"+bundle.signature;
  const base=tx+"/"+p.kind;
  return {tx, proof:base+"/proof",statement:base+"/statement",receipt:base+"/receipt",
    key:base+"/key",stage:base+"/stage",pool:tx+"/pool",output:(i:number)=>tx+"/output/"+i,
    marker:(i:number)=>tx+"/marker/"+i}; // output 0,1 · marker 1,2…
}
