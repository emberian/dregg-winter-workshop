import { h } from "../bench";

export function mountGrants(root: HTMLElement, _path: string): () => void {
  root.replaceChildren(h("div", { class: "bn" }, h("header", { class: "bn-head" }, h("div", {}, h("h1", {}, "Grants")))));
  return () => root.replaceChildren();
}
