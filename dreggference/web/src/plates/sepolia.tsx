import {For, createMemo} from "solid-js";
import {bytesToHex,hexToBytes} from "../encoding";
import {journey, paymentRun, proofSections, statementFields, stepId} from "../image-sepolia";
import {codeLinks,repoCode} from "./code-ref";
import type {PlateProps} from "./types";

const cyan="var(--im-cyan)",green="var(--im-green)",violet="var(--im-violet)",gold="var(--im-orange)";
const short=(s:string)=>s.slice(2,7)+"…"+s.slice(-4);
const colorAt=(j:number)=>j<2?cyan:j<6?violet:j<8?gold:green;
const format=(n:number)=>n.toLocaleString("en-US");
function Sources(props:{topic:string}){
  return <span class="eth-sources"><For each={codeLinks(props.topic).slice(0,2)}>{a=>
    <a href={repoCode(a)} target="_blank" rel="noopener" title={a.name+" · "+a.scope}>{a.language}</a>
  }</For></span>;
}

export default function Sepolia(props:Pick<PlateProps,"progress"|"selected"|"offset"|"select">){
  const {trace:{steps},calls}=paymentRun();
  const [deposit,transfer,publish,bob,alice]=steps;
  const clock=()=>props.progress*5;
  const active=createMemo(()=>Math.min(4,Math.floor(clock())));
  const spend=createMemo(()=>active()<3?1:active());
  const packet=()=>steps[spend()]!;
  const id=()=>stepId(spend());
  const proof=()=>id()+"/proof",statement=()=>id()+"/statement";
  const parts=createMemo(()=>proofSections(packet().proof!.bytes));
  const fields=createMemo(()=>{
    const bytes=calls[spend()]!,start=packet().statement!.offset;
    return statementFields.map((label,j)=>{
      const value=bytesToHex(bytes.subarray(start+j*32,start+(j+1)*32));
      const text=j===8?String(BigInt("0x"+value)):j===9?"0x"+value.slice(24):"0x"+value;
      return {label,value:text,at:j*32};
    });
  });
  function node(x:number,y:number,w:number,label:string,digest:string,step:number,color:string,offset?:number){
    const detail=(step===0?"root ":"")+short(digest);
    const raw=hexToBytes(digest);
    const pitch=(w-10)/raw.length;
    const target=stepId(step)+(offset===undefined?"":"/statement");
    const pick=()=>props.select(target,offset);
    return <g transform={"translate("+x+" "+y+")"} role="button" tabindex="0" class="im-hot" aria-label={label+" · "+detail}
        onClick={pick} onKeyDown={e=>{if(e.key==="Enter"||e.key===" "){e.preventDefault();pick();}}}>
      <rect width={w} height="46" rx="4" fill="var(--im-pane)" stroke={color} stroke-width={active()===step?2:1}/>
      <title>{label+" · "+digest}</title>
      <text x={w/2} y="16" fill={color} font-weight="600">{label}</text>
      <text x={w/2} y="32" class="im-label">{detail}</text>
      <g fill={color}>{Array.from(raw,(byte,j)=>
        <rect x={5+j*pitch} y="36" width={pitch-0.9} height="7" opacity={.08+byte/280}/>
      )}</g>
    </g>;
  }
  function wire(d:string,step:number,color:string){
    return <g fill="none" stroke-width="2">
      <path d={d} stroke="var(--im-rule)"/>
      <path d={d} pathLength="1" stroke={color} stroke-dasharray="1" stroke-dashoffset={1-Math.max(0,Math.min(1,clock()-step))}/>
    </g>;
  }
  return <div class="eth-image" id="im-scene-0">
    <div class="im-heading"><span>Ethereum Sepolia / Pool5</span><Sources topic="sepolia"/></div>
    <div class="eth-story">
      <svg viewBox="0 0 420 336" width="100%" text-anchor="middle" role="group" class="im-art" aria-label="Public commitments and wallet test amounts">
        {wire("M210 48 V62 H104 V76 M210 62 H316 V76",0,cyan)}
        <For each={[70,210,350]}>{x=><>
          {wire("M104 122 V136 H"+x+" V150 M316 122 V136 H"+x,1,violet)}
          {wire("M"+x+" 196 V210 H210 V224",2,green)}
        </>}</For>
        {wire("M210 270 V279 H104 V288",3,gold)}
        {wire("M210 270 V279 H316 V288",4,gold)}
        {node(90,2,240,"Deposit · 200 wei",deposit!.root,0,cyan)}
        <For each={transfer!.nullifiers}>{(nf,i)=>node(12+i()*212,76,184,"Nullifier "+(i()+1),nf,1,cyan,64+i()*32)}</For>
        <For each={transfer!.commitments}>{(cm,i)=>node(5+i()*140,150,130,["Bob · 150","Change · 50","Padding · 0"][i()]!,cm,1,violet,128+i()*32)}</For>
        {node(90,224,240,"Bob publishes root",publish!.root,2,green)}
        {node(12,288,184,"Bob · "+bob!.exitWei+" wei",bob!.recipient!,3,gold,256)}
        {node(224,288,184,"Alice · "+alice!.exitWei+" wei",alice!.recipient!,4,gold,256)}
      </svg>
      <div class="eth-ledger">
        <For each={steps}>{(s,i)=><div classList={{current:active()===i()}}>
          <button aria-pressed={active()===i()} onClick={()=>props.select(stepId(i()))}>
            <strong>{journey[i()]}</strong><span>{format(s.gasUsed)} gas</span>
          </button>
          <a href={"https://sepolia.etherscan.io/tx/"+s.tx} target="_blank" rel="noopener" title={s.tx}>#{s.block} ↗</a>
        </div>}</For>
      </div>
    </div>
    <p class="eth-note"><strong>Wallet test.</strong> Bob received 150 wei, Alice kept 50 wei and the third note held zero.
      Only the deposit and exits show amounts in the clear. The transfer records commitments and a public payout of zero.
      One address paid all five fees and received both exits. Timing and linkage remain visible.</p>
    <div class="im-switch">
      <strong>{journey[active()]}</strong>
      <a href={steps[active()]!.receiptUrl} target="_blank" rel="noopener">Receipt</a>
      <a href={steps[active()]!.calldataUrl} download="">Calldata</a>
      <a href="/proofs/sepolia.json" target="_blank" rel="noopener">All five calls</a>
      <button onClick={()=>props.select("sepolia/vault")}>Vault</button>
      <button onClick={()=>props.select("sepolia/router")}>Router</button>
    </div>
    <div class="im-heading">
      <span>{journey[spend()]} / Public statement</span>
      <a href={packet().statement!.url} download="">352 B ↓</a><Sources topic="ethStatement"/>
    </div>
    <div class="eth-fields">
      <For each={fields()}>{({label,value,at})=>
        <button title={value} aria-pressed={props.selected===statement()&&props.offset>=at&&props.offset<at+32}
          onClick={()=>props.select(statement(),at)}>
          {label}<span>{value.length<12?value:short(value)}</span>
        </button>
      }</For>
      {spend()===1?<button class="eth-memo" onClick={()=>props.select(id()+"/memo",8)}>Ciphertext<span>3 × 2,126 B</span></button>:null}
    </div>
    <p class="eth-note">{spend()===1?
      "Each field supplies four 64-bit words. The memo hash binds three encrypted envelopes, one per output. Both nullifiers become spent.":
      "The proof covers three empty-note commitments. After verification the router clears those slots for the Delivery event. No new leaves are inserted."}</p>
    <div class="im-heading">
      <span>{journey[spend()]} / Direct S03</span>
      <a href={packet().proof!.url} download="">{format(packet().proof!.bytes)} B ↓</a><Sources topic="ethProof"/>
    </div>
    <div class="eth-proof">
      <div class="eth-scale">
        <For each={parts()}>{(part,j)=>
          <button style={{flex:String(part.end-part.start),"background-color":colorAt(j())}}
            title={part.label+" · "+format(part.end-part.start)+" B"} aria-label={"Inspect "+part.label}
            onClick={()=>props.select(proof(),part.start)}/>
        }</For>
        <i style={{left:100*(props.selected===proof()&&props.offset>=0?props.offset/packet().proof!.bytes:
          Math.min(1,Math.max(0,clock()-spend())))+"%"}}/>
      </div>
      <div class="eth-parts"><For each={parts()}>{(part,j)=>
        <button style={{"border-left-color":colorAt(j())}} title={part.detail}
          aria-pressed={props.selected===proof()&&part.start<=props.offset&&props.offset<part.end}
          onClick={()=>props.select(proof(),part.start)}>{part.label}<span>{format(part.end-part.start)} B</span></button>
      }</For></div>
    </div>
    <p class="eth-note">One salted proof per spend, without batching. The verifier reduces 22 gate rounds and 23 wiring rounds to one opening.
      This view checks packet and event digests against archived data. It trusts the capture for inclusion. Proof privacy remains experimental.</p>
  </div>;
}
