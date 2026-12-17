// Portable edition. Only the local tools and reference terms run here.
// Online wallet, explorer and lab links always open the hosted application.
import { mountNotice } from "../notice";
import { mountProtocol } from "../protocol";
import { mountNetwork } from "./network";
import { mountService } from "./service";
import { mountNativeR1 } from "./native-r1";

const views = {
  protocol: document.getElementById("protocol-view")!,
  buy: document.getElementById("compute-view")!,
  network: document.getElementById("pool-view")!,
};
let dispose: (() => void) | undefined;
function route() {
  // Same addresses as the hosted application; #activity/receipts is its old name.
  const hash = location.hash.slice(1) === "activity/receipts" ? "verify" : location.hash.slice(1);
  const page = hash === "verify" ? "network" : hash === "buy/native" ? "buy"
    : hash === "buy" || hash === "network" ? hash : "protocol";
  dispose?.();
  dispose = undefined;
  for (const [id, root] of Object.entries(views)) root.hidden = id !== page;
  for (const a of document.querySelectorAll<HTMLAnchorElement>(".df-nav a")) {
    if (a.hash === "#" + (hash === "verify" ? hash : page)) a.setAttribute("aria-current", "page");
    else a.removeAttribute("aria-current");
  }
  if (hash === "verify") dispose = mountNotice(views.network);
  else if (hash === "buy/native") dispose = mountNativeR1(views.buy);
  else if (page === "buy") dispose = mountService(views.buy);
  else if (page === "network") mountNetwork(views.network);
  else {
    // Older portable links used #payments/group-16 etc.
    const path = hash === "protocol" || hash.startsWith("protocol/") ? hash : "protocol/" + hash;
    dispose = mountProtocol(views.protocol, path);
  }
  window.scrollTo(0, 0);
}
window.addEventListener("hashchange", route);
route();
