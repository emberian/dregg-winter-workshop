import {evmSpendDigest} from "../evm-discovery";
import {For, createMemo, createUniqueId} from "solid-js";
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

type Plate=Pick<PlateProps,"progress"|"selected"|"offset"|"select">;

function PoolCircuit(props:Plate & {active:number}){
  const {trace:{steps}}=paymentRun();
  const [deposit,transfer,publish,bob,alice]=steps;
  const uid=createUniqueId();
  const paint=(key:string)=>"url(#"+uid+key+")";
  const clock=()=>props.progress*steps.length;
  const lit=(n:number)=>n===props.active;
  const copper=(d:string,n:number)=> <g fill="none" stroke-linecap="round" stroke-linejoin="round">
    <path d={d} stroke="#031522" stroke-width="7"/>
    <path d={d} stroke={paint("copper")} stroke-width="4.6"/>
    <path d={d} stroke="#ffdfa5" stroke-width="1" transform="translate(0 -1)"/>
    <path d={d} pathLength="100" stroke="#7efddd" stroke-width="3" stroke-dasharray="100"
      stroke-dashoffset={100*(1-Math.max(0,Math.min(1,clock()-n)))}/>
    <path d={d} pathLength="100" stroke="#ffffdb" stroke-width="4" stroke-dasharray="5 100"
      stroke-dashoffset={-95*(clock()-n)} opacity={lit(n)?1:0}/>
  </g>;
  const pad=(x:number,y:number)=> <g transform={`translate(${x} ${y})`}>
    <circle r="7" fill="#402c21" stroke="#bd733c" stroke-width="2"/>
    <circle r="5.7" fill={paint("solder")}/><circle r="2.3" fill="#142733"/>
  </g>;
  function pin(x:number,y:number,w:number,label:string,value:string,step:number,at?:number){
    const target=stepId(step)+(at===undefined?"":"/statement");
    const selected=()=>props.selected===target&&(at===undefined||Math.floor(props.offset/32)===at/32);
    const choose=()=>props.select(target,at);
    const bytes=hexToBytes(value);
    const pitch=(w-20)/bytes.length;
    return <g transform={`translate(${x} ${y})`} role="button" tabindex="0" aria-label={label+" · "+short(value)}
      aria-pressed={selected()} onClick={choose} onKeyDown={e=>{
        if(e.key==="Enter"||e.key===" "){e.preventDefault();choose();}
      }}>
      <title>{label} · {value}</title>
      <rect x="9" y="-5" width={w-18} height="60" fill={paint("pins")}/>
      <rect y="3" width={w} height="51" rx="5" fill="#020c16"/>
      <rect width={w} height="50" rx="5" fill={paint("case")} stroke={selected()?"#fffadc":lit(step)?"#ffbf5e":"#53778b"}
        stroke-width={lit(step)||selected()?2:1}/>
      <circle cx="11" cy="10" r="3.8" fill={lit(step)?"#ffbc50":"#081c30"} classList={{"eth-lit":lit(step)}}/>
      <text x={w/2+3} y="18" fill={lit(step)?"#ffcf78":"#fff4d3"} font-weight="650">{label}</text>
      <text x={w/2} y="33" fill="#aae0ee">{short(value)}</text>
      <g fill="#6bf4ce">{Array.from(bytes,(b,i)=>
        <rect x={10+i*pitch} y="38" width={pitch-.8} height="7" opacity={.12+b/290}/>
      )}</g>
    </g>;
  }
  return <svg viewBox="0 0 448 429" text-anchor="middle" class="eth-circuit" role="group"
    aria-label="Public Pool5 calls. The bars on each chip show the bytes of its root, nullifier, commitment or recipient.">
    <defs>
      <linearGradient id={uid+"copper"} gradientUnits="userSpaceOnUse" x2="448" y2="129">
        <stop stop-color="#f9ce87"/><stop offset=".3" stop-color="#b96837"/>
        <stop offset=".68" stop-color="#efaf67"/><stop offset="1" stop-color="#c36d39"/>
      </linearGradient>
      <linearGradient id={uid+"case"} x2="0" y2="1">
        <stop stop-color="#33576f"/><stop offset=".2" stop-color="#20445d"/><stop offset="1" stop-color="#10283c"/>
      </linearGradient>
      <radialGradient id={uid+"solder"} cx=".3" cy=".25" r=".8">
        <stop stop-color="#fff"/><stop offset=".5" stop-color="#d8cec0"/><stop offset=".9" stop-color="#71746b"/><stop offset="1" stop-color="#efd09e"/>
      </radialGradient>
      <pattern id={uid+"pins"} width="10" height="6" patternUnits="userSpaceOnUse">
        <path d="M4 0V6" stroke="#d6ae72" stroke-width="5"/><path d="M3 0V6" stroke="#fff8cd" stroke-width="1.5"/>
      </pattern>
    </defs>
    {copper("M34 44 H131",0)}
    {copper("M317 44 H387 C422 44 424 86 379 86 H251 Q224 86 224 112",0)}
    {copper("M77 156 C77 195 160 197 160 147",1)}
    {copper("M371 156 C371 195 288 197 288 147",1)}
    {copper("M197 162 C197 223 73 165 73 222",1)}
    {copper("M224 162 V222",1)}
    {copper("M251 162 C251 223 375 165 375 222",1)}
    {copper("M73 265 C73 315 176 259 176 311",2)}
    {copper("M224 265 V312",2)}
    {copper("M375 265 C375 315 272 259 272 311",2)}
    {copper("M125 326 C79 326 109 347 109 366",3)}
    {copper("M323 326 C369 326 339 347 339 366",4)}
    {pad(34,44)}{pad(331,86)}{pad(115,184)}{pad(333,184)}
    {pad(224,194)}{pad(224,288)}{pad(119,287)}{pad(329,287)}
    <path d="M98 39l8 5-8 5m179 32-8 5 8 5M105 189l-8 7 10 2M343 189l8 7-10 2M145 283l8 6-9 4m159-10-8 6 9 4"
      fill="none" stroke="#ffe4a9" stroke-width="2.3" stroke-linecap="round" stroke-linejoin="round"/>
    <g fill="#ffcc87" font-size="12">
      <text x="66" y="32">ETH IN</text><text x="65" y="68">POOL5</text>
      <text x="376" y="31">ROOT 1</text>
      <text x="64" y="330" fill="#70eaca">ROOT 2</text>
      <text x="382" y="330">EXITS</text>
    </g>
    {pin(130,18,188,"Deposit · "+deposit!.valueWei+" wei",deposit!.root,0)}
    {pin(13,106,128,"Nullifier 1",transfer!.nullifiers[0]!,1,64)}
    {pin(307,106,128,"Nullifier 2",transfer!.nullifiers[1]!,1,96)}
    <g role="button" tabindex="0" aria-label="Transfer proof · Direct S03" onClick={()=>props.select(stepId(1)+"/proof",0)}
      onKeyDown={e=>{if(e.key==="Enter"||e.key===" "){e.preventDefault();props.select(stepId(1)+"/proof",0)}}}>
      <rect x="168" y="101" width="112" height="70" fill={paint("pins")}/>
      <rect x="158" y="108" width="132" height="59" rx="7" fill="#041423"/>
      <rect x="158" y="105" width="132" height="58" rx="7" fill="#083b54" stroke={lit(1)?"#ffca6d":"#51dfca"} stroke-width="2"/>
      <text x="224" y="121" fill="#89ffec">DIRECT S03</text>
      <text x="224" y="139" font-weight="700" font-size="16" fill="#fff3ca">Transfer</text>
      <text x="224" y="155" font-size="12" fill="#d4f6ff">0 wei out</text>
    </g>
    <For each={transfer!.commitments}>{(cm,i)=>pin(9+i()*151,216,128,"Output "+(i()+1),cm,1,128+i()*32)}</For>
    {pin(126,302,196,"commitRoot()",publish!.root,2)}
    {pin(14,363,190,"Exit 1 · "+bob!.exitWei+" wei",bob!.recipient!,3,256)}
    {pin(244,363,190,"Exit 2 · "+alice!.exitWei+" wei",alice!.recipient!,4,256)}
  </svg>;
}

export default function Sepolia(props:Plate){
  const {trace:{steps},calls}=paymentRun();
  const clock=()=>props.progress*steps.length;
  const active=createMemo(()=>Math.min(steps.length-1,Math.floor(clock())));
  const spend=createMemo(()=>active()<3?1:active());
  const packet=()=>steps[spend()]!;
  const id=()=>stepId(spend());
  const proof=()=>id()+"/proof",statement=()=>id()+"/statement";
  const parts=createMemo(()=>proofSections(packet().proof!.bytes));
  const raw=createMemo(()=>{
    const slice=packet().statement!;
    return calls[spend()]!.subarray(slice.offset,slice.offset+slice.bytes);
  });
  const fields=createMemo(()=>{
    return statementFields.map((label,j)=>{
      const value=bytesToHex(raw().subarray(j*32,(j+1)*32));
      const text=j===8?String(BigInt("0x"+value)):j===9?"0x"+value.slice(24):"0x"+value;
      return {label,value:text,at:j*32};
    });
  });
  const tx=()=>steps[active()]!;
  const fee=()=>BigInt(tx().gasUsed)*BigInt(tx().effectiveGasPriceWei);
  const paid=createMemo(()=>steps.slice(0,active()+1).reduce((sum,s)=>sum+BigInt(s.exitWei??0),0n));
  const field=createMemo(()=>props.selected===statement()&&props.offset>=0&&props.offset<352?Math.floor(props.offset/32):1);
  const words=createMemo(()=>[0,1,2,3].map(i=>{
    const at=field()*32+i*8;
    const v=raw().subarray(at,at+8);
    const little=new DataView(v.buffer,v.byteOffset,v.byteLength).getBigUint64(0,true);
    return {at,input:bytesToHex(v),hex:little.toString(16).padStart(16,"0")};
  }));
  const digest=createMemo(()=>{
    const delivery=spend()===1?raw():raw().slice().fill(0,128,224);
    return "0x"+bytesToHex(evmSpendDigest(delivery));
  });
  return <div class="eth-image eth-rack" id="im-scene-0">
    <div class="im-heading"><span>Ethereum Sepolia / Pool5</span><Sources topic="sepolia"/></div>
    <div class="eth-story">
      <div class="eth-board"><PoolCircuit {...props} active={active()}/></div>
      <div class="eth-console">
        <div class="eth-ledger">
          <For each={steps}>{(s,i)=><div classList={{current:active()===i()}}>
            <button aria-pressed={active()===i()} onClick={()=>props.select(stepId(i()))}>
              <i aria-hidden="true">{i()+1}</i>
              <strong>{journey[i()]}</strong><span>{format(s.gasUsed)} gas</span>
            </button>
            <a href={"https://sepolia.etherscan.io/tx/"+s.tx} target="_blank" rel="noopener" title={s.tx}>#{s.block} ↗</a>
          </div>}</For>
        </div>
        <div class="eth-meter">
          <strong title={tx().method}>{tx().method.split("(")[0]}{tx().kind==="publish"?"()":"(…)"}</strong>
          <span>{format(tx().gasUsed)} gas × {format(Number(tx().effectiveGasPriceWei))} wei/gas</span>
          <b>= {fee().toLocaleString("en-US")} wei fee</b>
          <output>In − exits so far
            <b>{steps[0]!.valueWei} − {paid().toString()} = {(BigInt(steps[0]!.valueWei)-paid()).toString()} wei</b>
          </output>
        </div>
      </div>
    </div>
    <p class="eth-note"><strong>Wallet test · 200 = 150 + 50 + 0 wei.</strong> Bob received 150, Alice kept 50 and one note was empty.
      The transfer shows two spent nullifiers, three commitments and zero public payout. No slot of the statement carries an amount. The proof bytes are checked and measured for hiding them, not proved to.
      Both exits use the published root. The same address paid all five fees and received both payouts.</p>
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
    <div class="eth-words">
      <div><strong>{statementFields[field()]}</strong> · 32 bytes → 4 little-endian words</div>
      <div class="eth-lanes">
        <For each={words()}>{(w,i)=>
          <button aria-pressed={props.selected===statement()&&props.offset>=w.at&&props.offset<w.at+8}
            onClick={()=>props.select(statement(),w.at)}>
            <span>{w.input}</span><i>↓ W{field()*4+i()}</i><b>{w.hex}</b>
          </button>
        }</For>
      </div>
      <div class="eth-digest">
        <button onClick={()=>props.select(statement(),0)}>11 fields · 352 B</button>
        {spend()!==1?<><i>→</i><button onClick={()=>props.select(statement(),128)}>Zero outputs 1–3</button></>:null}
        <i>→</i><span>Tag + packed fields · 21 + 324 B</span><i>→</i><span>Keccak-256</span><i>→</i>
        <button title={digest()} onClick={()=>props.select(id())}>Delivery · {short(digest())}
          {digest()===packet().deliveryDigest?" ✓":" mismatch"}</button>
      </div>
    </div>
    <p class="eth-note">The circuit reads 44 words.
      {spend()===1?" The memo hash binds three encrypted envelopes, one per output.":
        " The router checks three empty notes, then clears their slots for the event. It appends no new leaves."}
      {" "}For Delivery, strip 16 padding bytes from the amount and 12 from the address.
      Hash <code>DRGPOOL5/EVM/SPEND/v1</code> followed by those packed fields.</p>
    <div class="im-heading">
      <span>{journey[spend()]} / Direct S03</span>
      <a href={packet().proof!.url} download="">{format(packet().proof!.bytes)} B ↓</a><Sources topic="ethProof"/>
    </div>
    <div class="eth-sum">
      <For each={[2,3,4,5,6]}>{(index,i)=>{
        const slice=()=>parts()[index]!;
        return <>
          {i()?<i>→</i>:null}
          <button onClick={()=>props.select(proof(),slice().start)} title={slice().detail}
            aria-pressed={props.selected===proof()&&slice().start<=props.offset&&props.offset<slice().end}>
            {["22 gate rounds","A, B, C","23 wiring rounds","1 value","1 opening"][i()]}
          </button>
        </>;
      }}</For>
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
    <p class="eth-note">Each spend carries one salted proof. The verifier reduces gate and wiring claims to one opening.
      The panel checks archived packet and event digests. It relies on the capture for inclusion and does not rerun the proof verifier. Proof privacy remains experimental.</p>
  </div>;
}
