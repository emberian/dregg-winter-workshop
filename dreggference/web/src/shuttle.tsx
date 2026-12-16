import { For } from "solid-js";

export const speeds = [.25, .5, .75, 1, 1.5, 2, 4];
export function SpeedDial(p: { step:number; change:(n:number)=>void }) {
  let drag: { x:number; y:number; start:number; moved:boolean } | undefined;
  const choose = (n:number) => p.change(Math.min(speeds.length-1,Math.max(0,n)));
  const angle = (step:number) => -135 + step * 45;
  return <div class="im-speed">
    <div role="slider" tabindex={0} aria-label="Playback speed" class="im-dial"
      aria-valuemin={speeds[0]} aria-valuemax={speeds.at(-1)} aria-valuenow={speeds[p.step]}
      aria-valuetext={speeds[p.step] + " times normal"}
      title="Speed · drag up/down or use arrow keys · double click to reset"
      onKeyDown={e=>{
        const n = {ArrowLeft:p.step-1,ArrowRight:p.step+1,ArrowDown:p.step-1,ArrowUp:p.step+1,
          Home:0,End:speeds.length-1,Enter:3}[e.key];
        if (n !== undefined) {e.preventDefault();choose(n);}
      }}
      onPointerDown={e=>{
        if(!e.isPrimary || e.button!==0)return;
        e.currentTarget.setPointerCapture(e.pointerId);
        drag={x:e.clientX,y:e.clientY,start:p.step,moved:false};
      }}
      onPointerMove={e=>{
        if(!drag || !e.currentTarget.hasPointerCapture(e.pointerId))return;
        const delta=e.clientX-drag.x+drag.y-e.clientY;
        if(Math.abs(delta)>4)drag.moved=true;
        choose(drag.start+Math.round(delta/13));
      }}
      onPointerUp={e=>{
        if(!drag || !e.isPrimary)return;
        if(!drag.moved){
          const r=e.currentTarget.getBoundingClientRect();
          const x=e.clientX-r.left-r.width/2, y=e.clientY-r.top-r.height/2;
          choose(Math.hypot(x,y)<7 ? 3 : Math.round(Math.atan2(x,-y)*4/Math.PI)+3);
        }
        drag=undefined;
      }}
      onDblClick={()=>choose(3)} onLostPointerCapture={()=>{drag=undefined}}>
      <svg viewBox="0 0 48 48" aria-hidden="true">
        <For each={speeds}>{(_,i)=>
          <path transform={"rotate("+angle(i())+" 24 24)"} d="M24 1v5"
            stroke={p.step===i()?"var(--tangerine)":"currentColor"} stroke-width={p.step===i()?3:1.4}/>
        }</For>
      </svg>
      <span style={{transform:"rotate("+angle(p.step)+"deg)"}}/>
    </div>
    <output>{speeds[p.step]}×</output>
  </div>;
}
