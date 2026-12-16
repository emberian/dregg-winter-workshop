import {For, createMemo} from "solid-js";
import {readStatement} from "../evidence";
import {bytesToHex} from "../encoding";
import {ids,type PlateProps} from "./types";
import {CodeRef} from "./code-ref";
const fg="var(--im-fg)",line="var(--im-rule)",muted="var(--im-muted)",cyan="var(--im-cyan)",green="var(--im-green)",violet="var(--im-violet)",gold="var(--im-orange)";
const short=(s:string)=>s.slice(0,8)+"…"+s.slice(-6);
export function Operation(props:PlateProps){
  const f=createMemo(()=>readStatement(props.bundle.data,props.bundle.signature));
  const scope=()=>ids(props.bundle,props.proof);
  const title=()=>props.proof.kind==="payword"?"PayWord":props.proof.kind==="fill"?"CoReceipt":props.proof.kind==="funding"?"Funding":"JoinSplit";
  // The fill is the transaction's primary statement. Its earlier funding
  // spend has a different root, two markers and three distinct output slots.
  const funding=createMemo(()=>{
    if(props.proof.kind!=="funding")return;
    const {words}=props.proof;
    if(words.length!==37*8)throw Error("Expected 37 Pool5 funding words");
    const digest=(word:number)=>bytesToHex(words.subarray(word*8,word*8+32));
    return {
      inputs:[digest(8),digest(12)],outputs:[digest(16),digest(20),digest(24)],
      publicOut:new DataView(words.buffer,words.byteOffset,words.byteLength).getBigUint64(32*8,true),
    };
  });
  const inputs=createMemo(()=>{const r=f();return funding()?.inputs??("outputs" in r?[r.nf,r.nf1]:[r.nf]);});
  const outputs=createMemo(()=>{const r=f();return funding()?.outputs??("outputs" in r?r.outputs:[r.proceeds]);});
  const facts=()=>{const r=f();
    const spend=funding();
    if(spend)return ["Public output · "+spend.publicOut,"2 inputs · 3 commitments"];
    if("buy" in r) return ["Sell · "+Number(r.sold)/10**r.sellDecimals,"Get · "+Number(r.buy)/10**r.buyDecimals];
    if("mode" in r)return [r.mode==="ticks"?"Collect earnings":"Refund","Expiry "+r.expiry.toLocaleString("en-US")];
    return ["Withdrawal · "+String(r.withdrawal),"Relay fee · "+String(r.relayerFee)];
  };
  function button(id:string,label:string){
    return {role:"button" as const,tabIndex:0,"aria-label":label,class:"im-hot",onClick:()=>props.select(id),
      onKeyDown:(e:KeyboardEvent)=>{if(e.key==="Enter"||e.key===" "){e.preventDefault();props.select(id)}}};
  }
  return <svg class="im-art im-operation" width="100%" viewBox="0 0 960 256" role="group" aria-label="State transition and public inputs">
    <text class="im-label" x="20" y="23" fill={cyan}>01   SPENT RIGHTS</text>
    <text class="im-label" x="327" y="23" fill={violet}>02   {title().toUpperCase()} · PUBLIC RELATION</text>
    <text class="im-label" x="710" y="23" fill={green}>03   OUTPUTS</text>
    <CodeRef x={890} y={18} topic={props.proof.kind}/>
    <For each={inputs()}>{(nf,i)=>{
      const y=()=>inputs().length===1?116:80+i()*73;
      return <g {...button(scope().marker(i()+(funding()?2:1)),"Inspect nullifier "+(i()+1))}>
        <g transform={"translate(20 "+(y()-17)+")"}>
          <For each={Array.from({length:8},(_,i)=>i)}>{n=><rect x={n*8} y="2" width="6" height="31" rx="1"
            fill={cyan} fill-opacity={.2+parseInt(nf[n]!,16)/21}/>}</For>
          <text x="78" y="12" fill={fg}>Nullifier {i()+1}</text>
          <text class="im-label" x="78" y="31" fill={muted}>{short(nf)}</text>
        </g>
        <path d={`M227 ${y()} C270 ${y()} 262 117 313 117`} fill="none" stroke={cyan}/>
      </g>
    }}</For>
    <g {...button(scope().statement,"Inspect public words")}>
      <rect x="314" y="48" width="304" height="137" rx="3" stroke={violet} fill="var(--im-pane)"/>
      <text x="330" y="73" class="im-title" fill={fg}>{props.proof.words.length/8} indexed words</text>
      <For each={Array.from({length:props.proof.words.length/8},(_,i)=>i)}>{n=>
        <rect x={331+n%25*10.8} y={86+Math.floor(n/25)*23} width="8.3" height="20" fill={n<8?cyan:n<16?violet:n<(funding()?28:24)?green:gold} fill-opacity={n<=props.progress*props.proof.words.length/8 ? .95:.48}
          onClick={e=>{e.stopPropagation();props.select(scope().statement,n*8)}}>
          <title>Word {n} · {new DataView(props.proof.words.buffer,props.proof.words.byteOffset).getBigUint64(n*8,true).toString()}</title>
        </rect>}</For>
      <text x="330" y="153" class="im-label" fill={muted}>{facts()[0]}</text>
      <text x="330" y="171" class="im-label" fill={muted}>{facts()[1]}</text>
    </g>
    <For each={outputs()}>{(cm,i)=>{
      const y=()=>outputs().length===3?63+i()*54:outputs().length===1?116:80+i()*73;
      const id=()=>funding()?scope().tx+"/funding/output/"+i():scope().output(i());
      return <g {...button(id(),"Inspect output "+(i()+1))}>
        <path d={`M618 117 C657 117 668 ${y()} 701 ${y()}`} stroke={green} fill="none"/>
        <g transform={"translate(711 "+y()+")"}>
          <g stroke={green} stroke-width="1.3" fill="var(--im-pane)">
            <path d="M0 -10 20 -21 40 -10 40 12 20 23 0 12ZM0 -10 20 0 40 -10M20 0V23"/>
            <path opacity=".5" d="M10 -16 30 -5V17M30 -16 10 -5V17"/>
          </g>
          <text x="58" y="-2" fill={fg}>Commitment {i()+1}</text>
          <text x="58" y="17" fill={muted} class="im-label">{short(cm)}</text>
        </g>
      </g>
    }}</For>
    <path stroke={line} d="M20 206H940"/>
    <g {...button(scope().pool,"Inspect the pool snapshot")}>
      <text x="20" y="234" fill={muted} class="im-label">POOL5 · {short(f().pool.address)}</text>
    </g>
    <g {...button(scope().receipt,"Inspect the statement root in this receipt")}>
      <text x="330" y="234" fill={violet} class="im-label">STATEMENT ROOT · {short(props.proof.receipt.slice(80,144))}</text>
    </g>
    <text x="710" y="234" class="im-label" fill={green}>SLOT {props.bundle.data.transaction.slot.toLocaleString("en-US")}</text>
    <circle r="4" fill={gold} cx={224+480*props.progress} cy={117} pointer-events="none" opacity={props.playing?1:0}/>
  </svg>
}
