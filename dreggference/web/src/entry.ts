import instruments from "./instruments.svg?raw";
import {warmWorkshop} from "./finder";
import { DreggFiApi, configuredApiBase } from "./api";
import walletStyle from "./styles.css?url";
import computeStyle from "./compute.css?url";
import ethActivityStyle from "./ethereum-activity.css?url";
import poolStyle from "./activity.css?url";
import receiptStyle from "./explorer.css?url";
import ethStyle from "./settlement.css?url";
import labStyle from "./lab.css?url";
import researchStyle from "./protocol.css?url";
import imageStyle from "./image.css?url";
import ethereumWalletStyle from "./ethereum-wallet.css?url";

document.body.insertAdjacentHTML("afterbegin",instruments);
const manuals = new URL("../../../docs/manual/dregg-manual.pdf", import.meta.url);
const el = (id: string) => document.getElementById(id)!;
(el("book") as HTMLAnchorElement).href = manuals.href;
(el("ws-manual") as HTMLAnchorElement).href = manuals.href;

const styles = new Map<string, Promise<void>>();
function sheet(href: string) {
  if (!styles.has(href)) {
    styles.set(href, new Promise<void>((ok, fail) => {
      const link = document.createElement("link");
      link.rel = "stylesheet";
      link.href = href;
      link.onload = () => ok();
      link.onerror = () => {
        link.remove();
        styles.delete(href);
        fail(new Error("Missing styles"));
      };
      document.head.append(link);
    }));
  }
  return styles.get(href)!;
}

const groups = {
  account: ["Wallet", walletStyle],
  "ethereum-wallet": ["Sepolia wallet", ethereumWalletStyle],
  compute: ["Compute", computeStyle],
  pool: ["Activity", poolStyle],
  explorer: ["Solana explorer", receiptStyle],
  image: ["Image", imageStyle],
  ethereum: ["Ethereum", ethStyle],
  lab: ["Workshop · Tools", labStyle],
  protocol: ["Workshop · Recorded runs", researchStyle],
} as const;
type View = keyof typeof groups;
function page(tab: string): View {
  switch (tab) {
    case "sepolia": return "ethereum-wallet";
    case "buy": case "ai": return "compute";
    case "network": case "activity": return "pool";
    case "explorer": case "image": case "ethereum": case "lab": case "protocol": return tab;
    default: return "account";
  }
}

function current() {
  const query = new URLSearchParams(location.search);
  const hash = location.hash.slice(1);
  const id = hash.split("/")[0]!;
  if (["payments", "market", "inference", "authority", "interchain", "recursion"].includes(id)
      || (id === "swap" && hash.includes("/"))) return "protocol/" + hash;
  if (/^(wallet|sepolia|receive|send|exit|swap|recover|faucet|ai|buy|network|activity|explorer|image|ethereum|lab|protocol)(\/|$)/.test(hash))
    return hash;
  return query.get("lab") === "1" ? "lab" : (query.get("task") || "wallet");
}
const once = new Map<string, Promise<unknown>>();
function setup(view: string, fn: () => Promise<unknown>) {
  if (!once.has(view)) once.set(view, fn().catch(error => {
    once.delete(view);
    throw error;
  }));
  return once.get(view)!;
}
const selector = el("settlement-chain") as HTMLSelectElement;
const native = new Option("Native R1 · Local", "native");
const nav = (label: string) => document.querySelector<HTMLAnchorElement>(label)!;
function chooseNetwork(eth: boolean) {
  selector.value = eth ? "ethereum" : "solana";
  const wallet = eth ? "#sepolia" : "#wallet";
  const activity = eth ? "#activity/ethereum" : "#activity";
  nav(".df-brand").href = nav("[data-view-link=wallet]").href = nav("#account-state").href = wallet;
  nav("[data-view-link=buy]").href = eth ? "#buy/ethereum" : "#buy";
  nav("[data-view-link=activity]").href = activity;
  nav("[data-view-link=explorer]").href = eth ? "#ethereum" : "#explorer";
  nav("[data-view-link=image]").href = eth ? "#image/sepolia" : "#image";
  nav("#network-link").href = eth ? activity : "#network";
}
document.addEventListener("dregg-image-network", e => {
  if (selected !== "image") return;
  chooseNetwork((e as CustomEvent<{network: string}>).detail.network === "ethereum");
});
selector.onchange = () => {
  const eth = selector.value === "ethereum";
  if (selected === "lab" || selected === "protocol") chooseNetwork(eth);
  else if (selected === "compute") location.hash = selector.value === "native" ? "buy/native" : eth ? "buy/ethereum" : "buy";
  else if (selected === "pool") location.hash = eth ? "activity/ethereum" : "activity";
  else if (selected === "explorer" || selected === "ethereum") location.hash = eth ? "ethereum" : "explorer";
  else if (selected === "image") location.hash = eth ? "image/sepolia" : "image/transfer";
  else location.hash = eth ? "sepolia" : "wallet";
};
async function custody() {
  await setup("account", async () => {
    el("account-view").innerHTML = (await import("./wallet.html?raw")).default;
    return import("./main");
  });
  return import("./main");
}

let generation = 0;
let release: (() => void) | undefined;
let selected = "";
let last = "";
const openBuyers = new Set<string>();
function showBuyerSessions() {
  const sessions = document.querySelector<HTMLElement>(".df-sessions")!;
  for (const a of sessions.querySelectorAll<HTMLAnchorElement>("[data-buyer]")) {
    const network = a.dataset.buyer!;
    a.hidden = !openBuyers.has(network) || (selected === "compute" && network === selector.value);
  }
  sessions.hidden = !sessions.querySelector("a:not([hidden])");
}
document.addEventListener("dregg-buyer", e => {
  const {network, unlocked} = (e as CustomEvent<{network: string; unlocked: boolean}>).detail;
  if (unlocked) openBuyers.add(network);
  else openBuyers.delete(network);
  showBuyerSessions();
});
async function route() {
  const token = ++generation;
  const path = current();
  const [tab, id, reference] = path.split("/") as [string, string?, string?];
  const view = page(tab);
  const eth = view === "ethereum-wallet" || view === "ethereum" ||
    ((view === "pool" || view === "compute") && id === "ethereum") ||
    (view === "image" && /^sepolia(?:$|%2f)/i.test(id ?? "")) ||
    (["lab", "protocol"].includes(view) && selector.value === "ethereum");
  chooseNetwork(eth);
  if (view === "compute") {
    selector.add(native);
    if (id === "native") selector.value = "native";
  } else native.remove();
  const root = el(view + "-view");
  const [title, css] = groups[view];
  const workshop = view === "lab" || view === "protocol";
  const recovery = view === "protocol" && id === "recover";
  el("workshop").hidden = !workshop;
  if (workshop) {
    warmWorkshop();
    const section = view === "lab" ? "#lab" : recovery ? "#protocol/recover" : "#protocol";
    for (const tab of document.querySelectorAll<HTMLAnchorElement>(".ws-tabs a")) {
      if(tab.hash===section) tab.setAttribute("aria-current","page");
      else tab.removeAttribute("aria-current");
    }
  }
  document.title = (recovery?"Workshop · Recovery cases":title) + " · DreggFi";
  el("desk-page").setAttribute("aria-label",document.title.split(" · DreggFi")[0]!);
  const same = selected === view;
  if (!same) {
    for (const dialog of document.querySelectorAll<HTMLDialogElement>("#desk-page dialog[open]")) dialog.close();
  }
  selected = view;
  showBuyerSessions();
  const msg = el("desk-message");
  msg.hidden = true;
  release?.();
  release = undefined;
  for (const name of Object.keys(groups)) el(name + "-view").hidden = true;
  document.querySelector<HTMLElement>(".df-subnav")!.hidden = !["explorer", "ethereum"].includes(view);
  for (const a of document.querySelectorAll<HTMLAnchorElement>(".df-nav a,.df-subnav a")) {
    const target = page(a.hash.slice(1).split("/")[0]!);
    if (target === view || (workshop && a.dataset.viewLink === "workshop")) {
      a.setAttribute("aria-current", "page");
      if (!same && a.closest(".df-nav")) a.scrollIntoView({ block: "nearest", inline: "nearest" });
    } else a.removeAttribute("aria-current");
  }
  if (!same || last !== path) window.scrollTo(0, 0);
  last = path;
  const loading = setTimeout(() => {
    if (token === generation) {
      msg.textContent = "Opening " + title + "…";
      msg.hidden = false;
    }
  }, 320);
  try {
    await sheet(css);
    if (view === "pool" && eth) await sheet(ethActivityStyle);
    if (token !== generation) return;
    msg.hidden = true;
    root.hidden = false;
    switch (view) {
      case "account": {
        const api = await custody();
        if (token === generation) api.showSolana(tab === "wallet" && id ? id : tab);
        break;
      }
      case "ethereum-wallet": {
        const [api, { mountEthereumWallet }] = await Promise.all([custody(), import("./ethereum-wallet")]);
        if (token === generation) release = mountEthereumWallet(root, api.accountSession, api.accountControls);
        break;
      }
      case "compute": {
        // Wallet, browser buyer and outbox are session owners. A route
        // change must never abort a funded lease or discard private setup.
        const network = id === "native" ? "native" : eth ? "ethereum" : "solana";
        for (const panel of root.querySelectorAll<HTMLElement>(":scope > [data-chain]")) {
          panel.hidden = panel.dataset.chain !== network;
        }
        if (network === "native") {
          const { mountNativeR1 } = await import("./flows/native-r1");
          if (token !== generation) return;
          const panel = document.createElement("div");
          panel.dataset.chain = network;
          root.append(panel);
          const dispose = mountNativeR1(panel);
          release = () => { dispose(); panel.remove(); };
          break;
        }
        await setup(view + network, async () => {
          const { mountService } = await import("./flows/service");
          const panel = document.createElement("div");
          panel.dataset.chain = network;
          panel.hidden = selector.value !== network;
          root.append(panel);
          try { mountService(panel, network); }
          catch (error) { panel.remove(); throw error; }
        });
        if (token === generation) {
          root.querySelector('[data-chain="' + network + '"]')?.dispatchEvent(new Event("resume"));
        }
        break;
      }
      case "pool": {
        if (tab === "activity" && id === "receipts") {
          const { mountNotice } = await import("./notice");
          if (token === generation) release = mountNotice(root);
          break;
        }
        if (eth) {
          const { mountEthActivity } = await import("./ethereum-activity");
          if (token === generation) release = mountEthActivity(root, reference);
        } else {
          const { mountActivity } = await import("./activity");
          if (token === generation) release = mountActivity(root, tab === "network", id);
        }
        break;
      }
      case "lab": {
        const { mountLab } = await import("./lab");
        if (token === generation) mountLab(root, new DreggFiApi(configuredApiBase()), path);
        break;
      }
      case "protocol": {
        const { mountProtocol } = await import("./protocol");
        if (token === generation) release = mountProtocol(root, path);
        break;
      }
      case "explorer": {
        const { mountExplorer } = await import("./explorer");
        if (token !== generation) return;
        const inspector = mountExplorer(root, id && /^[1-9A-HJ-NP-Za-km-z]{86,88}$/.test(id) ? id : undefined);
        release = () => { inspector.dispose(); root.replaceChildren(); };
        await inspector.ready;
        break;
      }
      case "image": {
        const { mountImage } = await import("./live-image");
        if (token === generation) release = mountImage(root, id);
        break;
      }
      case "ethereum": {
        await setup(view, async () => {
          const [{ default: html }, { mountEthereum }] = await Promise.all([
            import("../explorer/evm/index.html?raw"), import("./evm-capital"),
          ]);
          const fragment = new DOMParser().parseFromString(html, "text/html");
          fragment.querySelectorAll("script").forEach(e => e.remove());
          root.replaceChildren(...fragment.body.childNodes);
          mountEthereum(root);
        });
        break;
      }
    }
    if (token === generation) msg.hidden = true;
  } catch (error) {
    if (token !== generation) return;
    console.error("View initialization failed", error instanceof Error ? error.name : "");
    msg.textContent = title + " could not be opened. Check the connection and reload.";
    const reload = document.createElement("button");
    reload.textContent = "Reload";
    reload.onclick = () => location.reload();
    msg.append(reload);
    msg.hidden = false;
  } finally {
    clearTimeout(loading);
  }
}

document.addEventListener("dregg-wallet", e => {
  const open = (e as CustomEvent<{unlocked: boolean}>).detail.unlocked;
  const node = el("account-state");
  node.toggleAttribute("data-open", open);
  node.querySelector("span")!.textContent = open ? "Wallet unlocked" : "Wallet locked";
  node.setAttribute("aria-label", open ? "Wallet unlocked" : "Wallet locked");
});
document.querySelector<HTMLAnchorElement>(".df-skip")!.onclick = e => {
  e.preventDefault(); el("desk-page").focus();
};
window.addEventListener("hashchange", () => void route());
window.addEventListener("keydown", e => {
  if (e.ctrlKey && e.shiftKey && !e.altKey && !e.metaKey && e.key.toLowerCase() === "l") {
    e.preventDefault(); location.hash = "lab";
  }
});
void route();
