import { For, createMemo, createSignal, onCleanup } from "solid-js";
import tile from "./bonsai-slice.json";
import pins from "../flows/service-pins.json";
import css from "./cpu-tile.css?url";

const q = 288230373735792641n;
const shift = 1n << 31n;
const source = "https://github.com/emberian/dregg-winter-workshop/blob/0391caf345313c1df6e40c75e67f91f3b5b3f55e/";
const scan = source+"dark-pouw/stream-reinspire.cpp";
const range = (n:number)=>Array.from({length:n},(_,i)=>i);
const rows=range(8), banks=range(8);
const two=(n:number)=>String(n).padStart(2,"0");
const columnAt=(bank:number,lane:number)=>16*(bank>>1)+2*lane+bank%2;
const mod=(n:bigint)=>(n%q+q)%q;
const short=(x:bigint)=>x.toString().replace("-","−");

function accumulate(weights:number[],inputs:bigint[],count:number) {
  let high=0n, low=0n, direct=0n;
  for(let r=0;r<count;r++){
    const b=inputs[r]!,w=BigInt(weights[r]!);
    high+=(b>>31n)*w;
    low+=(b&(shift-1n))*w;
    direct+=b*w;
  }
  const total=high*shift+low;
  if(total!==direct) throw Error("The two scan paths disagree.");
  return {high,low,total,residue:mod(total)};
}

export function CpuTile(){
  if(tile.modelSha256!==pins.model_sha256) throw Error("The weight sample does not match the model pin.");
  const [selected,choose]=createSignal(0);
  const [count,step]=createSignal(8);
  const [wide,setWide]=createSignal(false);
  const [raw,edit]=createSignal(rows.map(i=>String(i+1)));
  const [running,run]=createSignal(false);
  const valid=(v:string)=>/^-?\d{1,5}$/.test(v);
  const inputs=createMemo(()=>raw().map(v=>BigInt(valid(v)?v:0)+(wide()?shift:0n)));
  const all=createMemo(()=>tile.columns.map(c=>accumulate(c.weights,inputs(),count())));
  const col=()=>tile.columns[selected()]!;
  const result=()=>all()[selected()]!;
  const bank=()=>Math.floor(selected()/16)*2+selected()%2;
  let timer=0;
  function stop(){clearInterval(timer);run(false)}
  onCleanup(stop);
  function play(){
    if(running()){stop();return;}
    if(count()===8)step(0);
    run(true);
    timer=window.setInterval(()=>{step(n=>n+1);if(count()>=8)stop()},625);
  }
  const lane=(bank:number,slot:number)=>{
    const i=columnAt(bank,slot),value=()=>all()[i]!;
    return <button class="ct-pin" type="button" data-value={String(value().total)}
      aria-label={"Column "+i+", bank "+bank+", lane "+slot+", subtotal "+short(value().total)}
      aria-pressed={selected()===i} title={"Column "+i+" · "+short(value().total)}
      onClick={()=>choose(i)}
      onKeyDown={e=>{
        const next=({ArrowUp:[bank-1,slot],ArrowDown:[bank+1,slot],ArrowLeft:[bank,slot-1],
          ArrowRight:[bank,slot+1]} as Record<string,number[]>)[e.key];
        if(next?.every(n=>n>=0&&n<8)){
          e.preventDefault();choose(columnAt(next[0]!,next[1]!));
          e.currentTarget.closest(".ct-bank")?.querySelectorAll<HTMLButtonElement>(".ct-pin")[next[0]!*8+next[1]!]!.focus();
        }
      }}
      tabindex={selected()===i?0:-1}>
      <i classList={{"ct-plus":value().total>0n,"ct-minus":value().total<0n}}/>
      <span>{two(i)}</span>
    </button>;
  };
  return <section class="ct" aria-label="SIMD scan of real Bonsai weights">
    <link rel="stylesheet" href={css}/>
    <header>
      <div><small>CPU scan · AVX-512F path</small><h3>One broadcast, 64 columns</h3></div>
      <a href={scan+"#L1923-L1983"} target="_blank" rel="noopener">C++ kernel ↗</a>
    </header>
    <p>Each worker task takes a 64-column tile. For every input, four sets of 16 weights split into even and odd columns.
      Eight lanes per vector accumulate independently. Each position below shows one column’s signed subtotal.</p>
    <div class="ct-inputs">
      <strong>Test row B</strong>
      <div class="ct-rack"><For each={rows}>{i=><input aria-label={"Test input "+i}
        inputmode="numeric" maxlength="6" autocomplete="off" spellcheck={false} value={raw()[i]} aria-invalid={!valid(raw()[i]!)}
        classList={{"ct-counted":i<count(),"ct-last":i===count()-1}}
        onInput={e=>{const v=e.currentTarget.value;edit(a=>a.map((prev,j)=>i===j?v:prev))}}
        onBlur={()=>{if(!valid(raw()[i]!))edit(a=>a.map((prev,j)=>i===j?"0":prev))}}/>}</For></div>
      <button onClick={()=>setWide(v=>!v)} aria-pressed={wide()}>Add 2³¹ to each</button>
      <button onClick={()=>{stop();step(8);setWide(false);edit(rows.map(i=>String(i+1)))}}>Reset</button>
    </div>
    <div class="ct-controls">
      <button onClick={play}>{running()?"Pause":"Scan rows"}</button>
      <input type="range" aria-label="Inputs accumulated" min="0" max="8" step="1" value={count()}
        onInput={e=>{stop();step(+e.currentTarget.value)}}/>
      <span>{count()} / 8 accumulated</span>
    </div>
    <div class="ct-pair">
      <div class="ct-bank">
        <div class="ct-bus" aria-label="Current broadcast">
          <b>{count()?"B["+ (count()-1) +"] = "+short(inputs()[count()-1]!):"Register reset"}</b>
          <span>↓ 8 vectors per limb</span>
        </div>
        <div class="ct-slots"><span>Bank</span><For each={rows}>{i=><span>{i}</span>}</For></div>
        <For each={banks}>{b=><div class="ct-strip" classList={{"ct-selected":b===bank()}}>
          <span>{b} · {b%2?"odd":"even"}</span>
          <For each={rows}>{i=>lane(b,i)}</For>
        </div>}</For>
        <div class="ct-legend"><span><i class="ct-plus"/> Positive</span><span><i class="ct-minus"/> Negative</span><span><i/> Zero</span></div>
      </div>
      <div class="ct-math">
        <header><strong>Column {two(selected())}</strong><span>Bank {bank()} · lane {Math.floor((selected()%16)/2)}</span></header>
        <table>
          <thead><tr><th>k</th><th>B[k]</th><th>W[k, j]</th><th>Product</th></tr></thead>
          <tbody><For each={rows}>{i=>
            <tr classList={{"ct-later":i>=count(),"ct-active":i===count()-1}}>
              <td>{i}</td><td>{short(inputs()[i]!)}</td>
              <td>{short(BigInt(col().weights[i]!))}</td>
              <td>{short(inputs()[i]!*BigInt(col().weights[i]!))}</td>
            </tr>}
          </For></tbody>
        </table>
        <div class="ct-sum">
          <span>High · {short(result().high)}</span><span>Low · {short(result().low)}</span>
          <output>2³¹ × high + low = <b>{short(result().total)}</b></output>
          <span>mod q = {short(result().residue)}</span>
        </div>
      </div>
    </div>
    <details>
      <summary>Weight source · layer 1, QKV · file byte {col().offset.toLocaleString("en-US")}</summary>
      <p><code>{tile.tensor}</code> · column {selected()} · PTQ1_0 block 0</p>
      <code class="ct-block">{col().block.match(/../g)?.join(" ")}</code>
      <p>First eight trits [{col().trits.join(", ")}] × {col().scale} from <a href={scan+"#L2009-L2144"} target="_blank" rel="noopener">ColMaxNorm7 ↗</a>.
        The <a href={source.replace("0391caf345313c1df6e40c75e67f91f3b5b3f55e","17e397fa3ba90e662620f4b955cc1fc76cac9208")+"dreggference/web/scripts/bonsai-slice.py"} target="_blank" rel="noopener">extractor ↗</a> pins the whole GGUF before reading 64 public blocks.</p>
    </details>
    <p class="ct-note">This replay uses eight of 2,048 inputs from the first projection. You supply the example row.
      JavaScript checks the split against a direct integer dot product. The worker can also use scalar 128-bit sums.
      The receipt does not identify the CPU instruction set.</p>
  </section>;
}
