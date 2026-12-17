import { h } from "../bench";

export function mountAgent(root: HTMLElement, _path: string): () => void {
  root.replaceChildren(h("div", { class: "bn" }, h("header", { class: "bn-head" }, h("div", {}, h("h1", {}, "Agent")))));
  return () => root.replaceChildren();
}
