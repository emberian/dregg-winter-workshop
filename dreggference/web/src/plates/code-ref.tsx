import {For} from "solid-js";
import index from "../code-index.json";

export type Anchor={path:string;from:number;to:number;name:string;scope:string;revision:string;language:"Rust"|"Lean";excerpt?:string};
const sources=index as Record<string,Anchor[]>;
export function codeLinks(topic:string):Anchor[]{
  return Object.hasOwn(sources,topic)?sources[topic]!: [];
}
export const repoCode=(a:Anchor)=>"https://github.com/emberian/dregg-winter-workshop/blob/"+a.revision+"/"+a.path+"#L"+a.from+"-L"+a.to;
export function CodeRef(props:{x:number;y:number;topic:string}){
  const links=()=>codeLinks(props.topic).filter((a,i,list)=>list.findIndex(b=>b.language===a.language)===i);
  return <g class="im-code" transform={"translate("+props.x+" "+props.y+")"}>
    <For each={links()}>{(a,i)=><g><a href={repoCode(a)} target="_blank" rel="noopener noreferrer"
        aria-label={a.language+" · "+a.name} onClick={e=>e.stopPropagation()}>
      <title>{a.scope+" · "+a.path+" L"+a.from}</title>
      <g transform={"translate("+((i()-(links().length-1)/2)*47)+" 0)"}>
        <rect x="-22" y="-11" width="44" height="22" rx="3"/>
        <text text-anchor="middle" y="4">{a.language}</text>
      </g>
    </a></g>}</For>
  </g>
}
