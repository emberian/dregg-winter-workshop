import instruments from "./instruments.svg?raw";
import "./finder";
import { DreggFiApi, configuredApiBase } from "./api";
import { LOCAL, SITE, ethereumName, solanaName } from "./site";
import deskStyle from "./home.css?url";
import namesStyle from "./pages/names.css?url";
import grantsStyle from "./pages/grants.css?url";
import agentStyle from "./pages/agent.css?url";
import interchainStyle from "./pages/interchain.css?url";
import proofsStyle from "./pages/proofs.css?url";
import finalityStyle from "./pages/finality.css?url";
import noticeStyle from "./notice.css?url";
import walletStyle from "./styles.css?url";
import computeStyle from "./compute.css?url";
import nativeStyle from "./native-r1.css?url";
import gateStyle from "./pages/gate.css?url";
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

// Each view is one mounted page. Each section is one object on the bench: an
// entry of the main navigation that owns the tabs shown above its views. The
// experiments, walkthroughs and recorded runs live behind the object they are
// about; there is no separate place for them.
const groups = {
  home: ["Desk", deskStyle],
  account: ["Solana wallet", walletStyle],
  "ethereum-wallet": ["Ethereum wallet", ethereumWalletStyle],
  names: ["Names", namesStyle],
  grants: ["Grants", grantsStyle],
  agent: ["Agent", agentStyle],
  compute: ["Inference", computeStyle],
  gate: ["Action gate", gateStyle],
  interchain: ["Interchain", interchainStyle],
  proofs: ["Proofs", proofsStyle],
  receipt: ["Check a receipt", noticeStyle],
  finality: ["Check chain finality", finalityStyle],
  pool: ["Activity", poolStyle],
  explorer: ["Solana transaction", receiptStyle],
  image: ["Walkthroughs", imageStyle],
  ethereum: ["Ethereum proofs", ethStyle],
  lab: ["Experiments", labStyle],
  protocol: ["Recorded runs", researchStyle],
} as const;
type View = keyof typeof groups;
type Section = "desk" | "wallet" | "names" | "grants" | "agent" | "inference" | "interchain" | "proofs";
type Tab = { hash: string; label: string; hidden?: boolean };

const sol = SITE.solana !== undefined, eth = SITE.ethereum !== undefined;
const sections: Record<Section, Tab[]> = {
  desk: [], agent: [],
  wallet: [
    { hash: "#wallet", label: solanaName(), hidden: !sol },
    { hash: "#sepolia", label: ethereumName(), hidden: !eth },
    { hash: "#activity", label: "Solana activity", hidden: !sol },
    { hash: "#activity/ethereum", label: "Ethereum activity", hidden: !eth },
    { hash: "#lab/exchange", label: "Experiments" },
    { hash: "#protocol/payments", label: "Recorded payments" },
    { hash: "#network", label: "Deployment" },
  ],
  names: [
    { hash: "#names", label: "Directory" },
    { hash: "#lab/ble", label: "Sealed messages" },
  ],
  grants: [
    { hash: "#grants", label: "Grant bench" },
    { hash: "#protocol/authority", label: "Recorded delegation" },
    { hash: "#lab/lair", label: "Blind frames" },
  ],
  inference: [
    { hash: "#buy", label: solanaName(), hidden: !sol },
    { hash: "#buy/ethereum", label: ethereumName(), hidden: !SITE.ethereum?.inference_escrow },
    { hash: "#buy/native", label: "On your machine" },
    { hash: "#gate", label: "Action gate" },
    { hash: "#image/inference", label: "Walkthrough" },
    { hash: "#lab/roles/market", label: "Under the hood" },
    { hash: "#protocol/inference", label: "Recorded purchases" },
  ],
  interchain: [
    { hash: "#interchain", label: "Journeys" },
    { hash: "#verify/finality", label: "Chain finality" },
    { hash: "#protocol/interchain", label: "Recorded events" },
  ],
  proofs: [
    { hash: "#proofs", label: "Gallery" },
    { hash: "#explorer", label: "Solana transaction", hidden: !sol },
    { hash: "#ethereum", label: "Ethereum proofs" },
    { hash: "#verify", label: "Receipt" },
    { hash: "#image", label: "Walkthroughs" },
    { hash: "#lab/zolean", label: "Prove something" },
    { hash: "#protocol", label: "All recorded runs" },
    { hash: "#protocol/recover", label: "Recovery cases" },
  ],
};
// Which object each experiment and each recorded flow is about.
const experiments: Record<string, Section> = {
  exchange: "wallet", vault: "wallet", requests: "wallet", bounty: "wallet",
  ble: "names", lair: "grants",
  roles: "inference", zkml: "inference",
  zolean: "proofs", prover: "proofs",
};
const recorded: Record<string, Section> = {
  swap: "wallet", payments: "wallet", market: "inference", inference: "inference",
  authority: "grants", interchain: "interchain", recursion: "proofs",
};
// A build without a Solana deployment opens what it has where the Solana page would be.
const absent: Record<string, string> = {};
if (!sol && eth) {
  for (const id of ["wallet", "receive", "send", "exit", "swap", "recover", "faucet"]) absent[id] = "sepolia";
  absent.activity = "activity/ethereum";
}
if (!sol) { absent.buy = "buy/native"; absent.explorer = "proofs"; }
// The main navigation returns to the tab last opened in each section.
const lastTab = new Map<Section, string>(!sol && eth ? [["wallet", "#sepolia"], ["inference", "#buy/native"]] : []);

type Place = { view: View; section: Section; tab?: string; eth: boolean };
function place(path: string): Place {
  const [tab, id] = path.split("/") as [string, string?];
  const at = (view: View, section: Section, hash?: string, ethereum = false): Place =>
    ({ view, section, ...(hash && { tab: hash }), eth: ethereum });
  switch (tab) {
    case "desk": return at("home", "desk");
    case "sepolia": return at("ethereum-wallet", "wallet", "#sepolia", true);
    case "names": return at("names", "names", "#names");
    case "grants": return at("grants", "grants", "#grants");
    case "agent": return at("agent", "agent");
    case "buy":
      return id === "native" ? at("compute", "inference", "#buy/native")
        : id === "ethereum" ? at("compute", "inference", "#buy/ethereum", true) : at("compute", "inference", "#buy");
    case "gate": return at("gate", "inference", "#gate");
    case "interchain": return at("interchain", "interchain", "#interchain");
    case "proofs": return at("proofs", "proofs", "#proofs");
    case "verify": return id === "finality" ? at("finality", "interchain", "#verify/finality") : at("receipt", "proofs", "#verify");
    case "explorer": return at("explorer", "proofs", "#explorer");
    case "ethereum": return at("ethereum", "proofs", "#ethereum", true);
    case "network": return at("pool", "wallet", "#network");
    case "activity": return id === "ethereum" ? at("pool", "wallet", "#activity/ethereum", true) : at("pool", "wallet", "#activity");
    case "image": {
      const inference = /^inference(?:$|%2f)/i.test(id ?? "");
      return at("image", inference ? "inference" : "proofs", inference ? "#image/inference" : "#image", /^sepolia(?:$|%2f)/i.test(id ?? ""));
    }
    case "lab": {
      const section = experiments[id ?? ""] ?? "proofs";
      const first = sections[section].find(t => t.hash.startsWith("#lab/"))!.hash;
      return at("lab", section, first);
    }
    case "protocol": {
      if (id === "recover") return at("protocol", "proofs", "#protocol/recover");
      const section = id ? recorded[id] : undefined;
      if (!section) return at("protocol", "proofs", "#protocol");
      const own = sections[section].find(t => t.hash === "#protocol" || (t.hash.startsWith("#protocol/") && t.hash !== "#protocol/recover"));
      return at("protocol", section, own?.hash ?? "#protocol");
    }
    default: return at("account", "wallet", "#wallet");
  }
}

// Old addresses keep working: the address bar shows where they now live.
function canonical(hash: string): string {
  const id = hash.split("/")[0]!;
  if (hash === "home") return "desk";
  if (["payments", "market", "inference", "authority", "recursion"].includes(id)
      || (id === "swap" && hash.includes("/"))) return "protocol/" + hash;
  if (hash === "activity/receipts") return "verify";
  if (hash === "lab" || hash === "lab/naming") return hash === "lab" ? "proofs" : "names";
  if (hash === "lab/poa") return "agent";
  if (id === "ai") return canonical(hash.replace(/^ai/, "buy"));
  if (absent[id] && !(id !== "explorer" && hash.includes("/"))) return absent[id];
  const finality = hash.match(/^protocol\/interchain\/sol-eth-paid\/finality(\/[a-z]+)?$/);
  if (finality) return "verify/finality" + (finality[1] ?? "");
  return hash;
}

function current() {
  const query = new URLSearchParams(location.search);
  const hash = location.hash.slice(1);
  // An address with no hash opens the task its query names, or the Desk.
  const path = hash ? canonical(hash) : canonical(query.get("task") || "desk");
  if (hash && path !== hash) history.replaceState(null, "", "#" + path);
  if (/^(desk|wallet|sepolia|receive|send|exit|swap|recover|faucet|names|grants|agent|buy|gate|interchain|proofs|verify|network|activity|explorer|image|ethereum|lab|protocol)(\/|$)/.test(path))
    return path;
  return "desk";
}
const once = new Map<string, Promise<unknown>>();
function setup(view: string, fn: () => Promise<unknown>) {
  if (!once.has(view)) once.set(view, fn().catch(error => {
    once.delete(view);
    throw error;
  }));
  return once.get(view)!;
}

const chip = el("deployment-chip") as HTMLAnchorElement;
{
  const chains = [SITE.solana && solanaName().replace(/^Solana /, ""), SITE.ethereum && ethereumName().replace(/^Ethereum /, "")]
    .filter(Boolean).join(" and ");
  const id = SITE.deployment?.id;
  chip.innerHTML = "<span></span>";
  chip.querySelector("span")!.textContent = LOCAL ? "Local build" : chains || SITE.network;
  chip.title = (LOCAL ? "Services on this machine" : "Talking to " + (chains || SITE.network)) + (id ? ", deployment " + id : "");
  chip.toggleAttribute("data-local", LOCAL);
  el("df-deployment").textContent = "Test networks, test assets only" + (id ? ". Deployment " + id : "");
}

async function custody() {
  await setup("account", async () => {
    el("account-view").innerHTML = (await import("./wallet.html?raw")).default;
    return import("./main");
  });
  return import("./main");
}

const tabStrip = document.querySelector<HTMLElement>(".df-tabs")!;
function showTabs(section: Section, active?: string) {
  const tabs = sections[section].filter(t => !t.hidden);
  tabStrip.hidden = tabs.length < 2;
  tabStrip.setAttribute("aria-label", section[0]!.toUpperCase() + section.slice(1));
  tabStrip.replaceChildren(...tabs.map(t => {
    const a = document.createElement("a");
    a.href = t.hash;
    a.append(t.label);
    if (t.hash === active) a.setAttribute("aria-current", "page");
    return a;
  }));
  tabStrip.querySelector("[aria-current]")?.scrollIntoView({ block: "nearest", inline: "nearest" });
}

let generation = 0;
let release: (() => void) | undefined;
let selected = "";
let computeNetwork = "";
let last = "";
const openBuyers = new Set<string>();
function showBuyerSessions() {
  const sessions = document.querySelector<HTMLElement>(".df-sessions")!;
  for (const a of sessions.querySelectorAll<HTMLAnchorElement>("[data-buyer]")) {
    const network = a.dataset.buyer!;
    a.hidden = !openBuyers.has(network) || (selected === "compute" && network === computeNetwork);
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
  const { view, section, tab: active, eth } = place(path);
  if (active) lastTab.set(section, active);
  const root = el(view + "-view");
  const [title, css] = groups[view];
  const pageTitle = title;
  document.title = (view === "protocol" && id === "recover" ? "Recovery cases" : pageTitle) + " · DreggFi";
  el("desk-page").setAttribute("aria-label", document.title.split(" · DreggFi")[0]!);
  const same = selected === view;
  if (!same) {
    for (const dialog of document.querySelectorAll<HTMLDialogElement>("#desk-page dialog[open]")) dialog.close();
  }
  selected = view;
  computeNetwork = view === "compute" ? (id === "native" ? "native" : eth ? "ethereum" : "solana") : "";
  showBuyerSessions();
  showTabs(section, active);
  const msg = el("desk-message");
  msg.hidden = true;
  release?.();
  release = undefined;
  for (const name of Object.keys(groups)) el(name + "-view").hidden = true;
  for (const a of document.querySelectorAll<HTMLAnchorElement>(".df-nav a")) {
    const s = a.dataset.section as Section;
    const target = lastTab.get(s);
    if (target) a.href = target;
    if (s === section) {
      a.setAttribute("aria-current", "page");
      if (!same) a.scrollIntoView({ block: "nearest", inline: "nearest" });
    } else a.removeAttribute("aria-current");
  }
  if (!same || last !== path) window.scrollTo(0, 0);
  last = path;
  const loading = setTimeout(() => {
    if (token === generation) {
      msg.textContent = "Opening " + pageTitle + "…";
      msg.hidden = false;
    }
  }, 320);
  try {
    await sheet(css);
    if (view === "pool" && eth) await sheet(ethActivityStyle);
    if (computeNetwork === "native") await sheet(nativeStyle);
    if (token !== generation) return;
    msg.hidden = true;
    root.hidden = false;
    switch (view) {
      case "home": {
        const { mountDesk } = await import("./home");
        if (token === generation) release = mountDesk(root);
        break;
      }
      case "names": {
        const { mountNames } = await import("./pages/names");
        if (token === generation) release = mountNames(root, path);
        break;
      }
      case "grants": {
        const { mountGrants } = await import("./pages/grants");
        if (token === generation) release = mountGrants(root, path);
        break;
      }
      case "agent": {
        const { mountAgent } = await import("./pages/agent");
        if (token === generation) release = mountAgent(root, path);
        break;
      }
      case "gate": {
        const { mountGate } = await import("./pages/gate");
        if (token === generation) release = mountGate(root);
        break;
      }
      case "interchain": {
        const { mountInterchain } = await import("./pages/interchain");
        if (token === generation) release = mountInterchain(root, path);
        break;
      }
      case "proofs": {
        const { mountProofs } = await import("./pages/proofs");
        if (token === generation) release = mountProofs(root, path);
        break;
      }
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
        const network = computeNetwork;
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
          panel.hidden = computeNetwork !== network;
          root.append(panel);
          try { mountService(panel, network as "solana" | "ethereum"); }
          catch (error) { panel.remove(); throw error; }
        });
        if (token === generation) {
          root.querySelector('[data-chain="' + network + '"]')?.dispatchEvent(new Event("resume"));
        }
        break;
      }
      case "receipt": {
        const { mountNotice } = await import("./notice");
        if (token === generation) release = mountNotice(root);
        break;
      }
      case "finality": {
        const { mountFinalityPage } = await import("./finality-page");
        if (token === generation) release = mountFinalityPage(root, reference);
        break;
      }
      case "pool": {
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
        if (token !== generation) break;
        mountLab(root, new DreggFiApi(configuredApiBase()), path,
          Object.entries(experiments).filter(([, s]) => s === section).map(([tool]) => tool));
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
    msg.textContent = pageTitle + " could not be opened. " + (error instanceof Error && /deployment/.test(error.message)
      ? error.message : "Check the connection and reload.");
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
    e.preventDefault(); location.hash = "proofs";
  }
});
void route();
