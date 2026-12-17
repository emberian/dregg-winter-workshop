import { DreggFiApi, configuredApiBase, explorerTransactionUrl, type JsonObject } from "./api";
import { PROGRAM, VERIFIER, deployment } from "./pool5-deployment";
import { base58ToBytes } from "./encoding";
import { joinSplitWithdrawal } from "./solana-chain";
import pins from "./flows/service-pins.json";
import { leaseTokens, orderLimit, tokenPrice, watchWorker } from "./inference-offer";
import type { Tx } from "./coreceipt";
import { SITE, ethereumName, solanaAddressUrl, solanaDeployment, solanaName } from "./site";

const rpcEndpoint = solanaDeployment().rpc;
const signature = /^[1-9A-HJ-NP-Za-km-z]{86,88}$/;
const amount = (value: number) => value.toLocaleString("en-US");
const compact = (v: string) => v.slice(0,8) + "…" + v.slice(-7);
type RecordRow = { sig: string; label: string; slot?: number; stamp?: number; failed?: boolean };
type ChainRecord = { signature:string; slot:number; blockTime:number; err:unknown };
const names:Record<string,string> = {
  faucet_usdc:"Deposit · USDC", faucet_wsol:"Deposit · wSOL", faucet_dregg:"Deposit · DREGG",
  joinsplit_direct_l1:"Private transfer", withdraw_direct_l1:"Withdrawal",
  flash_swap:"Atomic swap", coreceipt_flash_swap:"Atomic swap",
  flash_swap_usdc_to_wsol:"Swap · USDC → wSOL", flash_swap_wsol_to_usdc:"Swap · wSOL → USDC",
};
const operations = new Map<number,string>([[96,"Pool registration"],[97,"Deposit"],[98,"Private spend"],[99,"Swap funding"],[100,"Atomic swap"],[102,"PayWord settlement"],[103,"Private transfer"],[115,"RFQ settlement"],[116,"Service close"]]);
// Public references for the installation's first commissioned decode.
// The relationship comes from our release record. Never infer a link simply
// because the amounts or ordering of other private transfers happen to fit.
const installation = new Map([
  ["4PK9JrLAxj9GZBsH2QPDgG7Wh6AFLyEnhEKXfsT9vQ67zNDk4DXq24wCbT2btJqj3i8u81npBJPvSmUtaG4pFgdj","Browser · reservation"],
  ["6pWotjc1so3jzLtd5b7G9TM7s2eMr5Mz2btEBPCVGG8mPcJWLJYbN5wmEe9j5oicmPXga14mp7rgsbmkN3Lq63h","Browser · collection"],
  ["9c1hb5P2CB4Z9dKBJoVcFjeWsrQKVWThVLVuPrwYNbcZJC2vaBhseBy92yE63E1XHj9Wju66JQ4XhSarCDJECCY","Bonsai · reservation"],
  ["3YAK5GhTe5g5rn1T6JqrvUT5ZewM22u7BvyvNKZJ51YZovxorTvsyikt3brj4ymMJ8eC3w7QLzee9bZcx33GvjtK","Bonsai · collection"],
  ["3eDr2QTif2qmMzXAxeQ9kcmjp7sVosvUvginvxJnMNXgbYKL3Hihcyg7t2SZLtkKGq8xTfgrZaJKRaZhQiPCoUNU","Bonsai · reservation"],
  ["3yYZwUmLtzaBH766v7CWXPr2P9tVtyL1pfC3W8ekdThrBoSrqoU8pCDnEWJFwHNU4LhH1jJDNSUWATeM3BFuY5qy","Bonsai · collection"],
  ["4zfkiEtiTcaCkqPrKTavrUrUyFWynpYcv3qv7rW3XMoPYR9tmQJYDycjNjK93PKp241NbmKuduqKwQdGWG25G3dZ","Pool registration"],
]);
function element<K extends keyof HTMLElementTagNameMap>(tag:K, text="", cls="") {
  const e=document.createElement(tag);
  e.textContent=text;
  if(cls) e.className=cls;
  return e;
}
function link(title:string,url:string) {
  const a=element("a",title); a.href=url;
  if(!url.startsWith("#")) {a.target="_blank";a.rel="noopener noreferrer";}
  return a;
}
function values(block:HTMLElement, rows:[string,string][]) {
  const dl=element("dl");
  for(const [k,v] of rows) {
    const line=element("div");
    line.append(element("dt",k),element("dd",v));
    dl.append(line);
  }
  block.append(dl);
}
function addressLine(container:HTMLElement, title:string, value:string, chain=true) {
  const row=element("div","","ac-id");
  const button=element("button","Copy");
  button.setAttribute("aria-label","Copy "+title);
  button.onclick=async()=>{
    try {await navigator.clipboard.writeText(value); button.textContent="Copied";}
    catch {button.textContent="Select"; const r=document.createRange();r.selectNodeContents(row.querySelector("code")!);const s=getSelection();s?.removeAllRanges();s?.addRange(r);}
    setTimeout(()=>button.textContent="Copy",1800);
  };
  const code=element("code");
  if(chain) code.append(link(value,solanaAddressUrl(value)));
  else code.textContent=value;
  row.append(element("span",title),code,button);
  container.append(row);
}

const rowStatus = (row:RecordRow) => row.slot ? (row.failed ? "Failed" : "Finalized") : "Relay";

function usage(tx:Tx) {
  const gauge=element("div","","ac-gauge"), fee=element("strong","Network fee");
  fee.append(element("span",amount(tx.meta.fee)+" lamports"));
  gauge.append(fee);
  const used=tx.meta.computeUnitsConsumed;
  if(!Number.isSafeInteger(used)) return gauge;
  // SetComputeUnitLimit carries a little-endian u32. Display an explicit
  // request only. An omitted limit depends on the instruction mix.
  const msg=tx.transaction.message;
  const limits=msg.instructions.filter(i=>msg.accountKeys[i.programIdIndex]==="ComputeBudget111111111111111111111111111111" &&
    i.data.length>0 && i.data.length<=7).map(i=>base58ToBytes(i.data)).filter(d=>d.length===5 && d[0]===2);
  const [instruction]=limits;
  const limit=instruction && limits.length===1 ? new DataView(instruction.buffer,instruction.byteOffset).getUint32(1,true) : 0;
  gauge.append(element("div","Compute · "+amount(used)+" CU"));
  if(limit>0 && limit>=used) {
    const meter=element("progress");
    meter.setAttribute("aria-label","Compute units used");
    meter.max=limit;
    meter.value=used;
    gauge.append(meter,element("div",amount(limit)+" CU requested · "+(used*100/limit).toFixed(1)+"% used"));
  }
  return gauge;
}

export function mountActivity(root:HTMLElement, network:boolean, target?:string) {
  // A base58 string supplied by the URL could equally be a private key.
  // Match it locally against this pool's public history. Never use the URL
  // as an RPC parameter, cursor, share link or transaction label.
  let requested=!network && target && signature.test(target) ? target : undefined;
  const base=configuredApiBase();
  const api=new DreggFiApi(base);
  const controller=new AbortController();
  const txs=new Map<string,Tx>();
  let seq=0;
  let workerWatch: ReturnType<typeof watchWorker> | undefined;
  const current=()=>!controller.signal.aborted;
  async function rpc<T>(method:string,params:unknown[]) {
    const reply=await fetch(rpcEndpoint,{method:"POST",redirect:"error",credentials:"omit",referrerPolicy:"no-referrer",
      signal:AbortSignal.any([controller.signal, AbortSignal.timeout(10000)]),
      headers:{"content-type":"application/json"},body:JSON.stringify({jsonrpc:"2.0",method,params,id:1})});
    if(!reply.ok) throw Error("Devnet HTTP "+reply.status);
    const data=await reply.json();
    if(data?.id!==1 || data.error || !data.result) throw Error("RPC unavailable");
    return data.result as T;
  }
  root.innerHTML=`
    <div class="ac-title"><div><h1>${network?"Deployment":"Solana pool activity"}</h1>
    <p>${network
      ? "The networks, programs and contracts this page talks to. The relay reports the Solana accounts below; the wallet checks them against the deployment this page was built for."
      : solanaName()+" · Pool5. Rows are read from the public RPC at its finalized commitment: this page trusts that RPC and does not check consensus itself."}</p></div>
    <div>${network?"":'<a href="#verify/finality">Check finality yourself</a>'}<button data-refresh>Refresh</button></div></div>
    <div class="ac-metrics"></div>
    <div class="ac-data"></div>
    <p class="ac-foot" role="status">Reading the relay…</p>`;
  function area(name:string){return root.querySelector<HTMLElement>(".ac-"+name)!;}
  const refresh=root.querySelector<HTMLButtonElement>("[data-refresh]")!;
  const status=area("foot"), details=area("data");
  const metric=(label:string,value:string)=>{
    const box=element("div");
    box.append(element("span",label),element("strong",value));
    return box;
  };
  // The deployment fixed at build time, shown even when the relay is unreachable.
  const built=element("section","","ac-sheet");
  built.append(element("h2","Built for "+(SITE.deployment?.id ? "deployment "+SITE.deployment.id : "network "+SITE.network)));
  const sol=SITE.solana, eth=SITE.ethereum;
  if(sol){
    values(built,[["Solana",solanaName()],["RPC",sol.rpc]]);
    addressLine(built,"Program",sol.program,true);
    addressLine(built,"Verifier",sol.verifier,true);
    addressLine(built,"Pool ID",sol.pool_id,false);
  }
  if(eth){
    values(built,[["Ethereum",ethereumName()],["Reads","Your browser wallet's RPC provider"]]);
    addressLine(built,"Vault",eth.vault,false);
    addressLine(built,"Verifier",eth.verifier,false);
    if(eth.inference_escrow)addressLine(built,"Inference escrow",eth.inference_escrow,false);
  }
  function networkDetails(d:JsonObject){
    const addresses=element("section","","ac-sheet");
    addresses.append(element("h2","Reported by the relay"));
    for (const [name,key] of [["Pool","pool5_pda"],["Root","current_pool_root"],["Scope","pool_scope"],
      ["AMM","amm_pool_pda"],["Program","dreggfi_program_id"],
      ["Verifier","dsig_verifier_program_id"],["Relayer","relayer_pubkey"]] as const){
      if(typeof d[key]==="string") addressLine(addresses,name,d[key],!["Root","Scope"].includes(name));
    }
    const service=element("section","","ac-sheet");
    service.append(element("h2","Settlement"));
    values(service,[["Gateway",base],["Deposit depth",String(d.pool_depth)],["Weakest proof parameters accepted",d.min_security_tier==="Everyday80"||d.min_security_tier===1?"Everyday80 (about 80-bit estimate)":
        d.min_security_tier==="Standard128"||d.min_security_tier===2?"Standard128 (about 128-bit estimate)":String(d.min_security_tier)],
      ["Swap funding",d.atomic_swap_available===true?"Enabled":"Unavailable"]]);
    service.append(element("h2","Computation"));
    const offer=element("p","Checking worker…");
    service.append(offer,link("Bonsai 2B on Devnet","#buy"));
    workerWatch=watchWorker(api,root,reading=>{
      offer.textContent=reading.offer
        ? reading.title+" · "+tokenPrice+" lamports per token · 1–"+orderLimit+" tokens · "+leaseTokens+" per lease"
        : reading.title+" · "+reading.detail;
    });
    details.className="ac-data ac-network";
    details.replaceChildren(built,addresses,service);
  }
  async function showHistory(d:JsonObject){
    const records=new Map<string,RecordRow>();
    if(Array.isArray(d.recent_txs)) for(const rec of [...d.recent_txs].reverse()) {
      if(typeof rec?.tx_signature!=="string" || !signature.test(rec.tx_signature) || typeof rec.kind!=="string")continue;
      records.set(rec.tx_signature,{sig:rec.tx_signature,label:names[rec.kind]??rec.kind.replaceAll("_"," ")});
    }
    const panel=element("section","","ac-sheet ac-records");
    const detail=element("section","","ac-sheet ac-detail");
    details.className="ac-data ac-history";
    details.replaceChildren(panel,detail);
    const tools=element("div","","ac-tools"), search=element("input");
    search.placeholder="Filter by signature, operation or slot";
    search.type="search"; search.setAttribute("aria-label","Filter transactions");
    search.spellcheck=false;
    search.autocomplete="off";
    const order=element("select");
    order.setAttribute("aria-label","Sort transactions");
    for(const name of ["Newest slot","Oldest slot","Relay first"])order.append(element("option",name));
    order.onchange=()=>render();
    tools.append(search,order);
    const total=element("span"), filters=element("div","","ac-filters"), keys=element("div","","ac-keys");
    total.setAttribute("role","status");
    keys.setAttribute("role","group");
    keys.setAttribute("aria-label","Transaction status");
    let scope="All";
    const options=["All","Finalized","Failed","Relay"].map(name=>{
      const button=element("button",name+" "), count=element("b");
      button.append(count);
      button.onclick=()=>{scope=name;render();};
      keys.append(button);
      return {name,button,count};
    });
    filters.append(keys,total);
    const heading=element("div","","ac-row ac-caption");
    for(const name of ["Operation","Signature","Slot","Status"]) heading.append(element("span",name));
    const list=element("div","","ac-rows");
    panel.append(tools,filters,heading,list);
    panel.setAttribute("aria-label","Recent transactions");
    detail.setAttribute("aria-label","Selected transaction");
    let selected="", source="Relay records";
    const pick=async(row:RecordRow)=>{
      const key=++seq;
      selected=row.sig;
      for(const child of list.querySelectorAll("button"))child.setAttribute("aria-pressed",String(child.dataset.sig===selected));
      const summary=element("div"), foot=element("div","","ac-actions");
      detail.replaceChildren(element("h2",row.label),summary);
      const id=element("div");
      addressLine(id,"Signature",row.sig,false);
      const back=element("button","↑ Transactions","ac-back");
      back.onclick=()=>{panel.scrollIntoView({block:"start"});list.querySelector<HTMLButtonElement>("[aria-pressed=true]")?.focus({preventScroll:true});};
      detail.append(foot,id,back);
      foot.append(link("Solana Explorer ↗",explorerTransactionUrl(row.sig)));
      function receipt(slot?:number,stamp?:number,failed?:boolean) {
        summary.replaceChildren();
        values(summary,[["Status",slot?(failed?"Finalized per RPC · failed":"Finalized per RPC · success"):"Reported by relay"],
          ["Slot",slot?amount(slot):"—"],["Time",stamp?new Date(stamp*1000).toISOString().replace("T"," ").slice(0,19)+" UTC":"—"]]);
      }
      receipt(row.slot,row.stamp,row.failed);
      const note=element("p","Loading transaction…");
      summary.append(note);
      try {
        let tx=txs.get(row.sig);
        if(!tx){
          tx=await rpc<Tx>("getTransaction",[row.sig,{encoding:"json",commitment:"finalized",maxSupportedTransactionVersion:1}]);
          if(tx?.transaction?.signatures?.[0]!==row.sig || !tx.meta || !Number.isSafeInteger(tx.slot))throw Error("Mismatched receipt");
        }
        if(key!==seq || !current())return;
        if((row.slot && (tx.slot!==row.slot || !!tx.meta.err!==row.failed)) || !("err" in tx.meta) ||
           !Number.isSafeInteger(tx.meta.fee) || tx.meta.fee<0)throw Error("Inconsistent receipt");
        const msg=tx.transaction.message;
        const loaded=tx.meta.loadedAddresses;
        const keys=loaded ? [...msg.accountKeys, ...loaded.writable, ...loaded.readonly] : msg.accountKeys;
        const pool=msg.instructions.filter(i=>keys[i.programIdIndex]===PROGRAM && i.data.length<=6000 &&
          i.accounts.some(index=>keys[index]===pins.pool)).map(i=>base58ToBytes(i.data));
        const codes=pool.map(data=>data[0]!).filter(i=>operations.has(i));
        const withdrawn=pool.some(data=>joinSplitWithdrawal(data)>0n);
        if((row.sig===target && !codes.length) || !keys.includes(pins.pool))throw Error("No matching pool instruction");
        const budget=usage(tx);
        txs.set(row.sig,tx);
        receipt(tx.slot,tx.blockTime,!!tx.meta.err);
        if(tx.meta.err)summary.append(element("p",JSON.stringify(tx.meta.err),"ac-red"));
        summary.append(budget);
        values(summary,[["Signatures",String(tx.transaction.signatures.length)],
          ["Instructions",String(msg.instructions.length)],["Pool opcodes",codes.join(" · ")||"—"]]);
        summary.append(element("p","This fee covers one transaction. Proof staging is charged separately."));
        if(!tx.meta.err && (codes.includes(103)||codes.includes(100)||codes.includes(102))){
          const proof=link("Inspect proof","#explorer/"+row.sig);proof.className="ac-primary";foot.prepend(proof);
          foot.append(link("Computation","#image/"+encodeURIComponent("tx/"+row.sig)));
        }
        if(installation.has(row.sig)&&codes.includes(102))foot.prepend(link("Service terms","#buy"));
        if(codes.length && row.label==="Pool instruction"){
          row.label=withdrawn ? "Withdrawal" : operations.get(codes[codes.length-1]!)!;
          detail.querySelector("h2")!.textContent=row.label;
          list.querySelector("button[aria-pressed=true] strong")!.textContent=row.label;
        }
      }catch{note.textContent="Transaction details unavailable from the Devnet RPC.";}
    };
    function render(initial=false){
      const q=search.value.trim().toLowerCase();
      const matches=Array.from(records.values()).filter(r=>
        [r.sig,r.label,String(r.slot??""),r.slot?amount(r.slot):""].some(field=>field.toLowerCase().includes(q)));
      for(const {name,button,count} of options){
        button.setAttribute("aria-pressed",String(scope===name));
        count.textContent=String(name==="All"?matches.length:matches.filter(r=>rowStatus(r)===name).length);
      }
      const rows=matches.filter(r=>scope==="All" || rowStatus(r)===scope).sort((a,b)=>{
        if(!a.slot || !b.slot)return (Number(!!b.slot)-Number(!!a.slot))*(order.selectedIndex===2?-1:1);
        return (b.slot-a.slot)*(order.selectedIndex===1?-1:1);
      });
      if(!initial && requested && !rows.some(row=>row.sig===requested)){
        requested=undefined;
        history.replaceState(null,"","#activity");
      }
      total.textContent=rows.length+" of "+records.size;
      list.replaceChildren();
      for(const row of rows){
        const b=element("button","","ac-row");
        b.dataset.sig=row.sig;
        b.setAttribute("aria-pressed",String(row.sig===selected));
        const label=element("strong",row.label);
        if(row.stamp && row.label==="Pool instruction") {
          label.append(element("small",new Date(row.stamp*1000).toISOString().slice(5,19).replace("T"," ")+" UTC"));
        }
        b.append(label,element("code",compact(row.sig)),
          element("span",row.slot?amount(row.slot):"—"),element("span",rowStatus(row),"ac-state "+(row.failed?"ac-red":row.slot?"ac-green":"")));
        b.onclick=()=>{
          // Only a finalized pool row can be restored on Back or reload.
          // Never copy filter text or an unconfirmed relay reference to the URL.
          requested=row.slot ? row.sig : undefined;
          const hash=requested ? "#activity/"+row.sig : "#activity";
          if(location.hash!==hash)history.pushState(null,"",hash);
          void pick(row);
          if(matchMedia("(max-width:1000px)").matches)detail.scrollIntoView({block:"start"});
        };
        list.append(b);
      }
      if(initial && requested && !records.get(requested)?.slot) {
        detail.replaceChildren(element("p","Requested transaction missing from the latest 1,000 finalized pool signatures. Refresh after finalization or select a row."));
      } else if(!rows.length){
        ++seq;selected="";
        list.append(element("p",q || scope!=="All"?"No matching transactions.":"No transactions reported."));
        detail.replaceChildren(element("p","No transaction selected."));
      } else if(!rows.some(v=>v.sig===selected)) {
        const row=initial && requested ? records.get(requested)! : rows[0]!;
        void pick(row);
        if(initial && requested) {
          const active=list.querySelector("button[aria-pressed=true]")!;
          list.scrollTop=active.getBoundingClientRect().top-list.getBoundingClientRect().top;
          if(matchMedia("(max-width:1000px)").matches)detail.scrollIntoView({block:"start"});
        }
      }
    }
    search.oninput=()=>render();
    try{
      const response=await rpc<ChainRecord[]>("getSignaturesForAddress",[pins.pool,{commitment:"finalized",limit:requested?1000:40}]);
      if(!current())return;
      if(!Array.isArray(response))throw Error("No history");
      for(const [index,row] of response.entries()){
        if(index>=40 && row.signature!==requested)continue;
        if(!signature.test(row.signature)||!Number.isSafeInteger(row.slot)||row.slot<=0||!("err" in row))continue;
        records.set(row.signature,{sig:row.signature,
          label:records.get(row.signature)?.label??installation.get(row.signature)??"Pool instruction",
          slot:row.slot, stamp:Number.isSafeInteger(row.blockTime) && row.blockTime>0 && row.blockTime<253402300800 ? row.blockTime : 0,failed:!!row.err});
      }
      source="Latest Devnet signatures and recent relay records. Open a pool instruction to identify its operation";
    } catch{source="Devnet history unavailable · Showing recent relay records";}
    if(current()){render(true);status.textContent=source+" · "+new Date().toLocaleTimeString();}
  }
  async function read(){
    workerWatch?.dispose();
    refresh.disabled=true;
    try{
      const d=await api.status();
      if(!current())return;
      if(deployment(d).address!==pins.pool || d.dsig_verifier_program_id!==VERIFIER)throw Error("Unknown pool");
      area("metrics").replaceChildren(metric("Pool",compact(pins.pool)),metric("Leaves",amount(Number(d.leaf_count))),
        metric("Relay slot",d.slot_error?"Unavailable":amount(Number(d.current_slot))));
      if(network){networkDetails(d);status.textContent="Reported by the relay at "+new Date().toLocaleTimeString();}
      else await showHistory(d);
    }catch{
      if(current()){
        ++seq;
        area("metrics").replaceChildren();
        if(network){details.className="ac-data ac-network";details.replaceChildren(built);}
        else details.replaceChildren();
        status.textContent="The relay did not confirm this deployment. Check the configured relay and refresh.";
      }
    }finally{refresh.disabled=false;}
  }
  refresh.onclick=()=>void read();
  void read();
  return ()=>{workerWatch?.dispose();controller.abort();++seq;root.replaceChildren();};
}
