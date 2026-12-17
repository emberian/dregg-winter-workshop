import type {Destination} from "./destinations";

const modal=document.querySelector<HTMLDialogElement>("#df-jump")!;
const input=modal.querySelector<HTMLInputElement>("input")!;
const results=modal.querySelector<HTMLElement>("#jump-results")!;
const status=modal.querySelector<HTMLElement>("[role=status]")!;
const trigger=document.querySelector<HTMLButtonElement>("#find-page")!;
let loading:Promise<typeof import("./destinations")>|undefined;
let index: Destination[] = [], visible:Destination[] = [], pos=0;
const normal=(s:string)=>s.normalize("NFKD").toLowerCase().replace(/[^a-z0-9]+/g," ").trim();
function catalog(){
  return loading ??= import("./destinations").then(m=>{
    index=m.destinations;
    return m;
  }).catch(e=>{loading=undefined;throw e});
}
// Fill the section tabs' counts once the directory has loaded.
export function warmWorkshop(){
  void catalog().then(m=>document.querySelectorAll<HTMLElement>("[data-w-count]")
    .forEach(el=>el.textContent=String(m.counts[Number(el.dataset.wCount)]??""))).catch(()=>{});
}
function setPos(i:number){
  if(!visible.length){input.removeAttribute("aria-activedescendant");return;}
  results.children[pos]?.removeAttribute("aria-selected");
  pos=Math.max(0,Math.min(visible.length-1,i));
  const choice=results.children[pos]!;
  choice.setAttribute("aria-selected","true");
  input.setAttribute("aria-activedescendant",choice.id);
  const bottom=choice.getBoundingClientRect().bottom-results.getBoundingClientRect().bottom;
  const top=choice.getBoundingClientRect().top-results.getBoundingClientRect().top;
  if(bottom>0)results.scrollTop+=bottom;
  else if(top<0)results.scrollTop+=top;
}
const defaults=["home","wallet","buy","verify","agent","verify/finality","explorer","image/inference",
  "lab/roles/projection","lab/prover","protocol","protocol/recover"];
function render(){
  const q=normal(input.value);
  const words=q.split(" ");
  const score=(d:Destination)=>{
    const title=normal(d.label), all=normal([d.label,d.kind,d.note,d.terms].join(" "));
    if(!words.every(w=>all.includes(w)))return -1;
    return Number(title===q)*100+Number(title.startsWith(q))*30+Number(title.includes(q))*10+
      words.filter(w=>title.includes(w)).length*3;
  };
  visible=q?index.map(d=>({d,s:score(d)})).filter(o=>o.s>=0).sort((a,b)=>b.s-a.s).map(o=>o.d):
    defaults.map(id=>index.find(d=>d.path===id)!).filter(Boolean);
  status.textContent=!q?"Shortcuts":visible.length===0?"No matches. Try a tool, a network or a proof.":visible.length===1?"1 match":visible.length+" matches";
  const frag=document.createDocumentFragment();
  visible.forEach((d,i)=>{
    const a=document.createElement("a");
    a.id="df-option-"+i;
    a.setAttribute("role","option");a.tabIndex=-1;a.href="#"+d.path;
    // Only icon names from the built-in directory are used in this template.
    a.innerHTML='<svg aria-hidden="true"><use href="#wi-'+d.icon+'"/></svg><span><strong></strong><small></small></span><em></em>';
    a.querySelector("strong")!.textContent=d.label;a.querySelector("small")!.textContent=d.note;
    a.querySelector("em")!.textContent=d.kind;
    a.onmousedown=e=>{if(e.button===0)e.preventDefault()};
    a.onclick=e=>{
      if (e.metaKey||e.ctrlKey||e.altKey||e.shiftKey)return;
      modal.close();
      document.querySelector<HTMLElement>("#desk-page")?.focus({preventScroll:true});
    };
    frag.append(a);
  });
  results.replaceChildren(frag);results.scrollTop=0;pos=0;setPos(0);
}

async function show(){
  if(document.querySelector("dialog[open]"))return;
  modal.showModal();
  input.value="";input.focus();visible=[];results.replaceChildren();
  status.textContent="Opening directory…";
  try {await catalog();if(modal.open)render();}
  catch {status.textContent="Can’t load the directory. Close and reopen to retry.";}
}
trigger.onclick=()=>void show();
modal.querySelector("button")!.onclick=()=>modal.close();
modal.addEventListener("click",e=>{if(e.target===modal)modal.close();});
modal.addEventListener("close",()=>{input.value="";results.replaceChildren();input.removeAttribute("aria-activedescendant");});
window.addEventListener("hashchange",()=>{if(modal.open)modal.close()});
input.oninput=()=>{if(index.length)render()};
input.onkeydown=e=>{
  if(e.key==="Escape"){e.preventDefault();modal.close();return;}
  if(e.key==="ArrowDown"||e.key==="ArrowUp"){
    setPos(pos+(e.key==="ArrowDown"?1:-1));e.preventDefault();
  }else if(e.key==="Enter" && visible[pos]){
    e.preventDefault();
    (results.children[pos] as HTMLAnchorElement|undefined)?.click();
  }
};
window.addEventListener("keydown",e=>{
  if(e.defaultPrevented||e.altKey||e.isComposing||e.repeat||modal.open)return;
  const typing=e.target instanceof HTMLElement && (e.target.isContentEditable || e.target.closest("input,textarea,select,[contenteditable]"));
  if(typing)return;
  if((e.key==="/"&&!e.ctrlKey&&!e.metaKey)||((e.metaKey||e.ctrlKey)&&!e.shiftKey&&e.key.toLowerCase()==="k")){
    e.preventDefault();void show();
  }
});
