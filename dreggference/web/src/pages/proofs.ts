import { h } from "../bench";

export function mountProofs(root: HTMLElement, _path: string): () => void {
  root.replaceChildren(h("div", { class: "bn" }, h("header", { class: "bn-head" }, h("div", {}, h("h1", {}, "Proofs")))));
  return () => root.replaceChildren();
}
