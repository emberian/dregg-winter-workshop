import {DreggFiApi, configuredApiBase} from "./api";
import {deployment} from "./pool5-deployment";
import {offerObject,type Inspectable,type Scalar} from "./image";
import pins from "./flows/service-pins.json";
import {loadEvidence} from "./evidence";
import {reflectEvidence} from "./image-evidence";

export function poolObject():Inspectable {
  return {id:"pool",kind:"Live pool",title:"Pool5",fields:{network:"Solana Devnet",address:pins.pool},
    source:"Pinned deployment",actions:[{name:"Refresh pool",run:readPool}]};
}

export async function readPool():Promise<Inspectable>{
  const r=await new DreggFiApi(configuredApiBase()).status();
  const live=deployment(r);
  if(live.address!==pins.pool||r.slot_error||!/^\d+$/.test(String(r.current_slot)))throw Error("Could not confirm the configured pool and current slot.");
  const slot=String(r.current_slot);
  const source="Relay · slot "+slot;
  const refs:Record<string,string>={};
  const txs=Array.isArray(r.recent_txs)?r.recent_txs.slice(-40).reverse():[];
  for(const row of txs){
    const sig=row?.tx_signature;
    if(typeof sig!=="string"||!/^[1-9A-HJ-NP-Za-km-z]{86,88}$/.test(sig)||typeof row?.kind!=="string")continue;
    const id="observed/"+sig;
    const supported=row.kind==="joinsplit_direct_l1"||row.kind==="withdraw_direct_l1"||row.kind.startsWith("flash_swap_");
    const kind=row.kind.replaceAll("_"," ");
    refs["#"+(Object.keys(refs).length+1)+" "+kind]=id;
    offerObject({id,title:kind,kind:"Submission",source,
      fields:{signature:sig,route:row.kind},refs:{"current pool":"pool"},
      actions:[{name:"Load evidence",...(!supported?{disabled:"This instruction has no matching proof decoder."}:{}),
        run:async()=>reflectEvidence(await loadEvidence(sig))}]});
  }
  const fields:Record<string,Scalar>={slot,leaves:Number(r.leaf_count),root:String(r.current_pool_root),
    depth:Number(r.pool_depth),scope:live.scope,"minimum tier":String(r.min_security_tier),
    "atomic swaps":r.atomic_swap_available===true};
  offerObject({id:"live/verifier",title:"SBF verifier",kind:"Program",source,
    fields:{address:String(r.dsig_verifier_program_id),"direct JoinSplit":String(r.direct_joinsplit_vk_digest),
      funding:String(r.coreceipt_funding_vk_digest)},refs:{pool:"pool"}});
  offerObject({id:"live/spine",title:"Spine",kind:"Ledger",source,
    fields:{height:String(r.spine_tip_height),address:String(r.spine_vault_pda)},refs:{pool:"pool"}});
  offerObject({id:"live/queue",title:"Order book",kind:"Market",source,
    fields:{resting:String(r.dark_cow_resting_orders),AMM:String(r.amm_pool_pda)},refs:{pool:"pool"}});
  const item:Inspectable={...poolObject(),fields,source,state:"live",refs:{
    verifier:"live/verifier",spine:"live/spine",market:"live/queue",...refs}};
  return item;
}
