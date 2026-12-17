import { balancesByTree } from "./pool5-balances";
import { auctionSlot, freshAuctionSlot, SWAP_UNCERTAIN } from "./swap-review";
import { PROGRAM, deployment, fundingBinding, poolScope, routeKey, swapDescriptorNonce, type PoolKeys, type Route } from "./pool5-deployment";
import { readPoolHistory, rebuildFromChain } from "./chain-recovery";
import pins from "./flows/service-pins.json";
import { OperationRecovery } from "./operation-recovery";
import { normalizeContactName, SessionContacts } from "./contacts";
import { swapOutcome, describeSend, relayFailure } from "./settlement";
import { recoveredSends, type RecoveredSend } from "./recovered-sends";
import { serviceSite, tokenPrice, leaseTokens, orderLimit, watchWorker } from "./inference-offer";
import {
  DreggFiApi, configuredApiBase, explorerTransactionUrl, objectBoolean,
  objectString, objectValue, responseSignature,
} from "./api";
import {
  base58ToBytes, bytesToBase64, bytesToBase64Url, bytesToHex, formatUnits,
  asArrayBuffer, hexToBytes, parseDecimal, randomBytes, textBytes,
} from "./encoding";
import { joinSplitPayload, pairedPayload, PAIR_WIRE } from "./joinsplit-wire";
import { associationWitness, readNetworkStatus, scanSyncPages, sealTransfer } from "./sync";
import type { AssetInfo, AssetKey, LeafTree, NetworkInfo, OwnedNote, SendPlacement, SyncInfo, TreeSync } from "./sync";
import {
  VaultWasm, encodeCoReceiptTerms,
  makeStandardNote, spendProofToJson, walletProofTier,
} from "./vault";
import type {
  PoiProveInput, PoiWitnessInput, ProverInfo, QuadPathStep, VaultInput, WalletDescriptor,
} from "./vault";
import { installCipherclerkBridge } from "./cipherclerk";
import { chainPayout, chainPoolAccount, withdrawalRecipient } from "./solana-chain";
import {
  createDemoPasskey, createHardwarePasskey, demoPasskeyAvailable, unlockHardwarePasskey,
} from "./webauthn_prf";

const account = document.getElementById("account-view")!;
function byId<T extends HTMLElement>(id: string): T {
  const element = account.querySelector(`#${id}`);
  if (!element) throw new Error(`Missing application element: ${id}`);
  return element as T;
}

function input(id: string): HTMLInputElement { return byId<HTMLInputElement>(id); }
function select(id: string): HTMLSelectElement { return byId<HTMLSelectElement>(id); }
function textarea(id: string): HTMLTextAreaElement { return byId<HTMLTextAreaElement>(id); }
function button(id: string): HTMLButtonElement { return byId<HTMLButtonElement>(id); }
function setText(id: string, value: string): void { byId(id).textContent = value; }

function shortHash(bytes: Uint8Array): string {
  const hex = bytesToHex(bytes);
  return `${hex.slice(0, 10)}…${hex.slice(-8)}`;
}

function errorMessage(error: unknown): string {
  return error instanceof Error ? error.message : "Unexpected application error.";
}

let toastTimer = 0;
function toast(message: string, error = false): void {
  const element = byId("toast");
  element.textContent = message;
  element.classList.toggle("error", error);
  element.hidden = false;
  window.clearTimeout(toastTimer);
  toastTimer = window.setTimeout(() => { element.hidden = true; }, error ? 9000 : 4500);
}

function setBusy(element: HTMLButtonElement, busy: boolean): void {
  element.disabled = busy;
  element.classList.toggle("is-busy", busy);
  element.setAttribute("aria-busy", String(busy));
}

interface ResultContent {
  title: string;
  fields?: [string, string][];
  signature?: string;
  output?: string;
  error?: boolean;
  pending?: boolean;
}

function showResult(id: string, content: ResultContent): void {
  const container = byId(id);
  const fragment = document.createDocumentFragment();
  const title = document.createElement("div");
  title.className = "result-title";
  title.textContent = `${content.error ? "×" : content.pending ? "…" : "✓"} ${content.title}`;
  fragment.append(title);
  if (content.fields?.length) {
    const list = document.createElement("dl");
    list.className = "result-kv";
    for (const [key, value] of content.fields) {
      const term = document.createElement("dt");
      const detail = document.createElement("dd");
      term.textContent = key;
      detail.textContent = value;
      list.append(term, detail);
    }
    fragment.append(list);
  }
  if (content.signature) {
    const link = document.createElement("a");
    link.className = "explorer-link";
    link.href = explorerTransactionUrl(content.signature);
    link.target = "_blank";
    link.rel = "noopener noreferrer";
    link.textContent = "View Devnet transaction ↗";
    fragment.append(link);
  }
  if (content.output) {
    const output = document.createElement("pre");
    output.textContent = content.output;
    fragment.append(output);
  }
  container.classList.toggle("error", content.error === true);
  container.classList.toggle("success", !content.pending && !content.error);
  container.replaceChildren(fragment);
  container.hidden = false;
}

const api = new DreggFiApi(configuredApiBase());
const modulePromise = VaultWasm.load();
let prover: ProverInfo | undefined;
modulePromise.then((loaded) => {
  prover = loaded.prover;
  setText("prover-label", prover.mode === "mt"
    ? `MT · ${prover.threads} threads`
    : `ST · ${prover.simd128 ? "SIMD128" : "scalar"}`);
  byId("prover-pill").title = prover.mode === "mt"
    ? `Multi-threaded prover: ${prover.threads} threads per stage on ${prover.workers} shared-memory workers.`
    : "Single-threaded prover in this page (multi-threading needs a cross-origin-isolated page).";
  byId("prover-dot").classList.add("online");
}, () => {
  setText("prover-label", "Unavailable");
  byId("prover-dot").classList.add("offline");
});

let network: NetworkInfo | undefined;
let keys: PoolKeys | undefined;
const keysByDepth = new Map<number, Promise<PoolKeys>>();
let online = false;
// A remote status response alone can never change the proof construction.
// Even the opt-in build is restricted to same-origin loopback rehearsals.
const pairBuild = import.meta.env.VITE_POOL5_PAIR_LAB === "1" &&
  ["localhost","127.0.0.1","[::1]"].includes(location.hostname) &&
  new URL(api.baseUrl).origin === location.origin;
function canPair(info: NetworkInfo | undefined) {
  return pairBuild && info?.poolDepth === 12 && info.raw.joinsplit_pair_wire === PAIR_WIRE &&
    syncState?.poiDepth === 6 && input("settlement-direct").checked;
}
function renderRoutes(): void {
  const usable = (route: Route) => !!(online && network && keys && routeKey(network.raw, keys, route));
  const direct = usable("direct_l1"), spine = usable("layerless_spine"), swap = usable("atomic_flash_swap");
  input("settlement-direct").disabled = !direct;
  const offerPair = direct && canPair(network);
  byId("pair-option").hidden = !offerPair;
  if (!offerPair) input("pair-proof").checked = false;
  input("settlement-layerless").disabled = !spine;
  setText("direct-route-status", direct ? "Both notes settle in the Devnet pool." : "The relay has no matching Pool5 registration.");
  setText("spine-route-status", spine ? "Spends Spine notes only. The relay settles them in its own ledger, with no Devnet transaction." : "No matching Spine key available.");
  setText("swap-route-status", swap ? "This order uses Pool5 notes. The relay pays the network fee." :
    "This relay has no available atomic swap route with encrypted change.");
  setText("exit-route-status", direct ? "Opcode 103 pays the public amount from the Devnet pool." : "The relay has no matching Pool5 registration.");
  for (const [id, available] of [["faucet-submit", direct || spine], ["send-submit", input("settlement-direct").checked ? direct : spine], ["exit-submit", direct], ["swap-submit", swap]] as const) {
    const action = button(id);
    action.disabled = !available || action.classList.contains("is-busy");
  }
  byId("next-swap").hidden = !swap;
}

function requireRoute(mode: Route) {
  const expected = online && network && keys && routeKey(network.raw, keys, mode);
  if (!expected) throw new Error("No matching verification key for this route. Scan again to update relay status.");
  return expected;
}

// A relay can be upgraded while an unlocked tab is proving. Refuse to send
// under changed deployment, registration, relayer or minimum tier.
async function confirmRoute(mode: Route, scope: Uint8Array, digest: Uint8Array) {
  const current = readNetworkStatus(await api.status());
  const expected = requireRoute(mode);
  if (!network || !keys || !current.relayer || !network.relayer ||
      deployment(current.raw).scope !== bytesToHex(scope) ||
      current.poolDepth !== network.poolDepth || current.raw.min_security_tier !== network.raw.min_security_tier ||
      bytesToHex(network.relayer) !== bytesToHex(current.relayer) ||
      routeKey(current.raw, keys, mode) !== expected || bytesToHex(digest) !== expected) {
    throw new Error("The pool or proof route changed. Scan again before submitting.");
  }
  return current;
}
let syncState: SyncInfo | undefined;
let vault: VaultWasm | undefined;
let descriptor: WalletDescriptor | undefined;
let credentialId = "";
const notes = new Map<string, OwnedNote>();
let spentNullifiers = new Set<string>();


function updateNetworkPresence(online: boolean): void {
  byId("network-dot").className = `status-dot ${online ? "online" : "offline"}`;
  setText("network-label", online ? "Solana Devnet" : "Devnet unavailable");
  byId("network-error").hidden = online;
}

function spendTier() {
  return walletProofTier(network?.raw.min_security_tier, input("require-standard").checked);
}

function renderTier(): void {
  const label = network ? (spendTier() === 1 ? "Everyday80" : "Standard128") : "Waiting for relay";
  setText("spend-tier", label);
}

function addressLink(id: string, address?: string): void {
  const link = byId<HTMLAnchorElement>(id);
  link.title = address ?? "";
  link.removeAttribute("href");
  if (address && /^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(address)) {
    link.href = `https://explorer.solana.com/address/${address}?cluster=devnet`;
    link.target = "_blank";
    link.rel = "noopener noreferrer";
  }
  const text = address ? `${address.slice(0, 8)}…${address.slice(-6)}` : "—";
  (link.firstElementChild ?? link).textContent = text;
}

function renderNetwork(): void {
  if (!network) return;
  renderTier();
  renderRoutes();
  addressLink("pool-link", objectString(network.raw, "pool5_pda"));
  addressLink("program-link", network.programId);
  setText("network-slot", network.currentSlot?.toLocaleString() ?? "—");
  setText("hero-pool-root", network.poolRoot ? shortHash(network.poolRoot) : "Not initialized");
  byId("hero-pool-root").setAttribute("title", network.poolRoot ? bytesToHex(network.poolRoot) : "");
  setText("hero-leaf-count", network.leafCount.toLocaleString());
  setText("hero-spine-tip", network.spineLeafCount.toLocaleString());
  renderRecentTransactions();
  renderBalances();
}

const transactions = new Map<string, [string, string]>([
  ["faucet_usdc", ["Faucet deposit", "USDC"]],
  ["faucet_wsol", ["Faucet deposit", "wSOL"]],
  ["faucet_dregg", ["Faucet deposit", "DREGG"]],
  ["flash_swap_usdc_to_wsol", ["Atomic swap", "USDC → wSOL"]],
  ["flash_swap_wsol_to_usdc", ["Atomic swap", "wSOL → USDC"]],
  ["joinsplit_direct_l1", ["Private send", "Pool5"]],
  ["withdraw_direct_l1", ["Withdrawal", "Pool5 → wallet"]],
  ["init_pool5", ["Pool creation", "Pool5"]],
  ["init_wsol_usdc_amm", ["Market creation", "wSOL / USDC"]],
]);

function renderRecentTransactions(): void {
  const container = byId("recent-transactions");
  const value = objectValue(network?.raw, "recent_txs");
  const fragment = document.createDocumentFragment();
  for (const entry of Array.isArray(value) ? value.slice(-6).reverse() : []) {
    const signature = responseSignature(entry);
    if (!signature) continue;
    const kind = objectString(entry, "kind", "type", "label") ?? "Transaction";
    const [label, route] = transactions.get(kind) ?? [kind.replaceAll("_", " "), "—"];
    const row = document.createElement("tr");
    row.insertCell().textContent = label;
    row.insertCell().textContent = route;
    const link = document.createElement("a");
    link.title = signature;
    if (kind.startsWith("flash_swap_") || kind === "joinsplit_direct_l1" || kind === "withdraw_direct_l1") {
      link.href = "#explorer/" + signature;
    } else {
      link.href = explorerTransactionUrl(signature);
      link.target = "_blank";
      link.rel = "noopener noreferrer";
    }
    link.textContent = `${signature.slice(0, 8)}…${signature.slice(-6)} ${link.target ? "↗" : "→"}`;
    row.insertCell().append(link);
    fragment.append(row);
  }
  if (!fragment.childElementCount) {
    const row = document.createElement("tr");
    const cell = row.insertCell();
    cell.colSpan = 3;
    cell.textContent = online ? "No recent transactions reported." : "Relay history unavailable.";
    fragment.append(row);
  }
  container.replaceChildren(fragment);
}

let statusGeneration = 0;
async function refreshStatus(): Promise<boolean> {
  const generation = ++statusGeneration;
  try {
    const status = readNetworkStatus(await api.status());
    walletProofTier(status.raw.min_security_tier, false);
    deployment(status.raw);
    if (!keysByDepth.has(status.poolDepth)) {
      keysByDepth.set(status.poolDepth, modulePromise.then(v => v.pool5Keys(status.poolDepth)));
    }
    const localKeys = await keysByDepth.get(status.poolDepth)!;
    if (generation !== statusGeneration) return false;
    if (network && (network.raw.pool_scope !== status.raw.pool_scope || network.poolDepth !== status.poolDepth)) {
      notes.clear();
      spentNullifiers.clear();
      syncState = undefined;
      replaceDeliveries([]);
      byId("faucet-next").hidden = true;
      for (const id of ["faucet-result", "swap-result", "send-result", "exit-result"]) byId(id).hidden = true;
      toast("The Devnet pool changed. Reading its notes now.", true);
    }
    keys = localKeys;
    network = status;
    online = true;
    setText("network-updated", "Updated " + new Date().toLocaleTimeString());
    updateNetworkPresence(true);
    renderNetwork();
    cipherclerk.emit("status", { network: network.network, leafCount: network.leafCount });
    return true;
  } catch (error) {
    if (generation !== statusGeneration) return false;
    online = false;
    renderRoutes();
    updateNetworkPresence(false);
    setText("network-error", errorMessage(error));
    if (!network) {
      setText("network-updated", "No snapshot");
      renderRecentTransactions();
    }
    return false;
  }
}

function requireVault(): { vault: VaultWasm; descriptor: WalletDescriptor } {
  if (!vault || !descriptor) throw new Error("Unlock your passkey vault first.");
  return { vault, descriptor };
}

function requireAsset(key: AssetKey): AssetInfo {
  const asset = network?.assets[key];
  if (!asset) throw new Error(`The daemon has not announced a Devnet ${key} asset.`);
  return asset;
}

function requirePool(): { root: Uint8Array; scope: Uint8Array; depth: number } {
  if (!network?.poolRoot || !network.poolScope) throw new Error("Synchronize first: the daemon must provide current_pool_root and pool_scope.");
  return { root: network.poolRoot, scope: network.poolScope, depth: network.poolDepth };
}

function isZero(bytes: Uint8Array): boolean { return bytes.every((byte) => byte === 0); }

function availableNotes(asset: AssetInfo, trees: readonly LeafTree[] = ["pool5_l1", "layerless_spine"]): OwnedNote[] {
  return [...notes.values()].filter((note) =>
    trees.includes(note.tree) && isZero(note.appTag) && bytesToHex(note.assetId) === bytesToHex(asset.id)
      && !spentNullifiers.has(bytesToHex(note.nullifier)),
  );
}

/** Synchronized openings, roots, and PoI witnesses of `tree`. */
function treeSync(tree: LeafTree): TreeSync {
  if (!syncState) throw new Error("Rescan before spending.");
  if (tree === "pool5_l1") return syncState;
  if (!syncState.spine) throw new Error("The daemon did not return a spine_tree section; spine notes cannot be spent.");
  return syncState.spine;
}

// A proof can spend at most two notes under a single tree root. Keep
// the UI's limits and actual input selection on the same rule.
function spendCandidates(asset: AssetInfo, tree: LeafTree): OwnedNote[] {
  return availableNotes(asset, [tree])
    .sort((a, b) => a.amount > b.amount ? -1 : a.amount === b.amount ? 0 : 1)
    .slice(0, 2);
}

function spendLimit(asset: AssetInfo, tree: LeafTree): bigint {
  return spendCandidates(asset, tree).reduce((sum, note) => sum + note.amount, 0n);
}

function renderSendAvailable(): void {
  const asset = network?.assets[select("send-asset").value as AssetKey];
  if (!asset || !syncState) return setText("send-available", "Available —");
  const l1 = spendLimit(asset, "pool5_l1");
  const spine = input("settlement-layerless").checked ? spendLimit(asset, "layerless_spine") : 0n;
  setText("send-available", `Max incl. fee ${formatUnits(l1 > spine ? l1 : spine, asset.decimals)} ${asset.symbol}`);
}

function renderBalances(): void {
  const spineBalances: string[] = [];
  for (const key of ["wsol", "usdc", "dregg"] as const) {
    const asset = network?.assets[key];
    const owned = asset ? availableNotes(asset) : [];
    const {pool5_l1:direct,layerless_spine:spine} = balancesByTree(owned);
    if (asset && syncState && spine.count) {
      spineBalances.push(`${formatUnits(spine.amount, asset.decimals)} ${asset.symbol} · ${spine.count} ${spine.count === 1 ? "note" : "notes"}`);
    }
    addressLink(`mint-${key}`, asset?.mint);
    setText(`notes-${key}`, asset && syncState ? direct.count.toLocaleString() : "—");
    setText(`balance-${key}`, asset && syncState ? formatUnits(direct.amount, asset.decimals) : "—");
  }
  byId("spine-holdings").hidden = !spineBalances.length;
  setText("spine-amounts", spineBalances.join(" / "));
  renderSendAvailable();
  renderExitAvailable();
  const sellKey = select("swap-sell-asset").value as AssetKey;
  const asset = network?.assets[sellKey];
  const total = asset ? spendLimit(asset, "pool5_l1") : 0n;
  setText("swap-sell-available", asset && syncState ? `Available ${formatUnits(total, asset.decimals)} ${asset.symbol}` : "Available —");
}

let deliveries: RecoveredSend[] = [];
let deliveryOffset = 0;
const deliveryPage = 12;

function renderDeliveries(): void {
  const count = deliveries.length;
  const choices = select("recovered-send");
  byId("recovered-sends").hidden = !count;
  choices.replaceChildren();
  if (!count) return;
  const stop = Math.min(deliveryOffset + deliveryPage, count);
  choices.add(new Option(`Choose a reference · ${deliveryOffset + 1}–${stop} of ${count}`, ""));
  for (let i = deliveryOffset; i < stop; ++i) choices.add(new Option(deliveries[i]!.label, String(i)));
  byId("recovered-pages").hidden = count <= deliveryPage;
  button("recovered-prev").disabled = deliveryOffset === 0;
  button("recovered-next").disabled = stop >= count;
}

function replaceDeliveries(items: RecoveredSend[]): void {
  deliveries = items;
  deliveryOffset = 0;
  renderDeliveries();
}

let recovery: OperationRecovery | undefined;
let recoveryScope = "";
let savedSend: string | null = null;

// Never enumerate storage. Only inspect the slots for the unlocked owner and
// the current pool. No scan (even an empty one) settles a pending swap.
function renderRecovery(placements?: ReadonlyMap<string, SendPlacement>): void {
  const scope = network?.poolScope;
  const current = descriptor && scope ? bytesToHex(scope) : "";
  const field = input("send-reference");
  if (recoveryScope && current !== recoveryScope) {
    field.value = "";
    setText("send-placement", "");
  }
  recoveryScope = current;
  let order: string | null = null;
  let problem = "";
  let matched = false;
  recovery = undefined;
  savedSend = null;
  if (descriptor && scope) {
    try {
      recovery = new OperationRecovery(scope, descriptor.ownerRoot, sessionStorage);
      order = recovery.swap.current();
      savedSend = recovery.pendingSend();
      if (savedSend && !field.value.trim()) field.value = savedSend;
      // Keep the exact match on screen after retiring the tab record. If the
      // user is checking something else, let them return to this one first.
      if (savedSend && field.value.trim().toLowerCase() === savedSend && placements?.has(savedSend)) {
        recovery.forgetSend(savedSend);
        matched = true;
        savedSend = null;
      }
    } catch {
      problem = "Cannot read or update this tab’s saved references. Check with the relay before retrying.";
    }
  } else if (descriptor) {
    problem = "Connect to the original pool to check this tab’s saved references.";
  }
  byId("recovery-unavailable").hidden = !problem;
  setText("recovery-unavailable", problem);
  byId("saved-swap").hidden = !order;
  byId("unsaved-swap").hidden = !!(order || problem);
  setText("saved-order-id", order ?? "");
  setText("saved-swap-warning", order ? SWAP_UNCERTAIN + " Give the relay this order ID." : "");
  byId("saved-send").hidden = !savedSend;
  setText("restore-send", savedSend ? `Load send ${savedSend.slice(0, 8)}…` : "");
  const count = deliveries.length;
  setText("recovery-summary", [
    savedSend && "Send needs review", matched && "Saved send found in scan", order && "Swap needs review",
    problem && "Check unavailable", count && (count === 1 ? "1 paired delivery" : `${count} paired deliveries`),
  ].filter(Boolean).join(" · "));
}

/** The relay's Pool5 root must be a recent or checkpoint root of the pinned pool account on Devnet. */
async function chainRoot(activeVault: VaultWasm, root: Uint8Array | undefined) {
  if (!network) throw new Error("Connect to the Devnet relay before scanning notes.");
  if (!root) throw new Error("The relay snapshot has no Pool5 root.");
  const pool = deployment(network.raw);
  if (pool.address !== pins.pool) throw new Error("The relay announces a pool other than this site's Devnet pool.");
  for (let attempt = 0; ; ++attempt) {
    try {
      return await activeVault.checkPoolRoot(base58ToBytes(PROGRAM), hexToBytes(pool.scope, 32), await chainPoolAccount(pins.pool), root);
    } catch (error) {
      // The public RPC can trail the relay's confirmed view by a few slots.
      if (attempt >= 3) throw error;
      await new Promise(resolve => setTimeout(resolve, 1500));
    }
  }
}

let latestScan = 0;
async function syncNotes(): Promise<ReadonlyMap<string, SendPlacement> | undefined> {
  const { vault: activeVault, descriptor: activeDescriptor } = requireVault();
  const scan = ++latestScan;
  const syncButton = button("refresh-sync");
  setBusy(syncButton, true);
  try {
    const connected = await refreshStatus();
    if (descriptor !== activeDescriptor || scan !== latestScan) return;
    renderRecovery();
    if (!network || !connected) throw new Error("Connect to the Devnet relay before scanning notes.");
    const started = performance.now();
    const { sync: next, found, envelopeCount, sendPlacements } = await scanSyncPages(activeVault, async cursor => {
      const page = await api.sync(cursor);
      if (descriptor !== activeDescriptor || scan !== latestScan) throw new Error("Wallet changed during sync.");
      if (page.pool_scope !== network?.raw.pool_scope || page.pool_depth !== network?.poolDepth) {
        throw new Error("Pool changed during scan. Scan again before spending.");
      }
      return page;
    }, network);
    if (descriptor !== activeDescriptor || scan !== latestScan) return;
    // Every Pool5 path above was checked against the relay's root. Accept that
    // root only if the pool account read from Devnet lists it.
    const chain = await chainRoot(activeVault, next.poolRoot);
    if (descriptor !== activeDescriptor || scan !== latestScan) return;
    // Only publish a completed snapshot. A failed placement check must leave
    // both the old spend witnesses and their original roots intact.
    network = {
      ...network,
      poolRoot: next.poolRoot ?? network.poolRoot,
      poolScope: next.poolScope ?? network.poolScope,
      poolDepth: next.poolDepth ?? network.poolDepth,
      leafCount: next.leafCount ?? network.leafCount,
      spineLeafCount: next.spine?.leafCount ?? network.spineLeafCount,
      cleanAssociationRoot: next.cleanAssociationRoot ?? network.cleanAssociationRoot,
      badGapRoot: next.badGapRoot ?? network.badGapRoot,
    };
    notes.clear();
    for (const note of found) notes.set(`${note.tree}:${note.leafIndex}:${bytesToHex(note.commitment)}`, note);
    spentNullifiers = next.spentNullifiers;
    syncState = next;
    replaceDeliveries(recoveredSends(sendPlacements, found, network.assets));
    renderRecovery(sendPlacements);
    const reference = input("send-reference").value;
    setText("send-placement", reference.trim() ? describeSend(reference, sendPlacements) :
      deliveries.length ? "" : "No paired change found in this scan. A delayed send may still settle.");
    const elapsed = performance.now() - started;
    const behind = chain.leafCount - (next.leafCount ?? 0);
    setText("scan-status-text", `${envelopeCount} envelopes → ${found.length} owned notes · ${elapsed.toFixed(1)} ms · root on Devnet${behind > 0 ? ` · ${behind} newer leaves on chain` : ""}`);
    byId("scan-status").querySelector(".status-dot")?.classList.add("online");
    renderNetwork();
    cipherclerk.emit("sync", { envelopes: envelopeCount, found: found.length, ownedTotal: notes.size });
    return sendPlacements;
  } catch (error) {
    if (descriptor !== activeDescriptor || scan !== latestScan) return;
    setText("scan-status-text", syncState ? "Scan failed · showing previous snapshot" : "Scan unavailable · try again");
    byId("scan-status").querySelector(".status-dot")?.classList.remove("online");
    replaceDeliveries([]);
    renderRecovery();
    setText("send-placement", "Scan failed. The send is still unconfirmed.");
    throw error;
  } finally {
    if (scan === latestScan) setBusy(syncButton, false);
  }
}

let walletEpoch = 0;
let unlocking = false;
let cleanup = Promise.resolve();
let cleanupFailed = false;

function clearCustody(module: VaultWasm, announce: boolean): void {
  let timer: number;
  const deadline = new Promise<never>((_, reject) => {
    timer = window.setTimeout(() => reject(new Error("Vault cleanup timed out.")), 15_000);
  });
  cleanup = Promise.race([module.clear(), deadline]).then(() => {
    if (announce) toast("Vault locked. In-memory spend custody cleared.");
  }, () => {
    cleanupFailed = true;
    module.dispose();
    toast("Wallet locked. Vault cleanup failed. Reload before unlocking again.", true);
  }).finally(() => clearTimeout(timer));
}

async function unlock(kind: "create" | "existing" | "demo"): Promise<void> {
  if (vault || unlocking) return;
  unlocking = true;
  const epoch = ++walletEpoch;
  let opening: VaultWasm | undefined;
  const activeButton = button(kind === "create" ? "create-passkey" : kind === "existing" ? "unlock-passkey" : "demo-passkey");
  setBusy(activeButton, true);
  let secret: ReturnType<typeof createDemoPasskey> | undefined;
  try {
    await cleanup;
    if (epoch !== walletEpoch) return;
    if (cleanupFailed) throw new Error("Vault cleanup failed. Reload before unlocking again.");
    secret = kind === "create" ? await createHardwarePasskey() : kind === "existing" ? await unlockHardwarePasskey() : createDemoPasskey();
    const module = await modulePromise;
    if (epoch !== walletEpoch) return;
    opening = module;
    const opened = await module.open(secret.prf);
    secret.prf.fill(0);
    if (epoch !== walletEpoch) {
      clearCustody(module, false);
      return;
    }
    vault = module;
    descriptor = opened;
    credentialId = secret.credentialId;
    clearContacts();
    replaceDeliveries([]);
    notes.clear();
    spentNullifiers = new Set();
    setText("identity-short", shortHash(opened.ownerRoot));
    setText("custody-badge", secret.demo ? "Temporary" : "Passkey");
    setText("receiving-address", `dreggfi5:${bytesToBase64Url(opened.raw)}`);
    setText("owner-root", bytesToHex(opened.ownerRoot));
    byId("owner-root").setAttribute("title", bytesToHex(opened.ownerRoot));
    setText("credential-id", credentialId);
    if (new URLSearchParams(location.search).get("task") === "recover") {
      byId<HTMLDetailsElement>("send-lookup").open = true;
    }
    renderIdentity();
    cipherclerk.emit("unlock", { ownerRoot5: bytesToHex(opened.ownerRoot), demo: secret.demo });
    // A failed daemon scan does not invalidate a locally opened wallet.
    renderBalances();
    if (!account.hidden && epoch === walletEpoch) void syncNotes().catch(error => {
      if (epoch === walletEpoch) toast(errorMessage(error), true);
    });
  } catch (error) {
    if (opening) clearCustody(opening, false);
    if (epoch !== walletEpoch) return;
    vault = undefined;
    descriptor = undefined;
    clearContacts();
    renderIdentity();
    toast(errorMessage(error), true);
  } finally {
    secret?.prf.fill(0);
    unlocking = false;
    setBusy(activeButton, false);
  }
}

function lockWallet(): void {
  ++walletEpoch;
  const closing = vault;
  vault = undefined;
  descriptor = undefined;
  credentialId = "";
  if (closing) clearCustody(closing, true);
  cipherclerk.emit("lock", {});
  notes.clear();
  spentNullifiers = new Set();
  syncState = undefined;
  byId<HTMLDialogElement>("audit-dialog").close();
  for (const id of ["audit-form", "send-form", "exit-form", "swap-form", "faucet-form"]) byId<HTMLFormElement>(id).reset();
  for (const id of ["identity-short", "custody-badge", "receiving-address", "owner-root", "credential-id"]) setText(id, "");
  byId("owner-root").removeAttribute("title");
  renderIdentity();
  clearContacts();
  input("send-reference").value = "";
  replaceDeliveries([]);
  renderRecovery();
  byId<HTMLDetailsElement>("send-lookup").open = false;
  setText("send-placement", "");
  byId("send-result").replaceChildren();
  byId("send-result").hidden = true;
  setText("poi-status", "NOT SUBMITTED");
  byId("poi-status").className = "badge";
  setText("scan-status-text", "Waiting for scan");
  byId("scan-status").querySelector(".status-dot")?.classList.remove("online");
  renderBalances();
  byId("faucet-next").hidden = true;
  byId("faucet-result").replaceChildren();
  byId("faucet-result").hidden = true;
  byId("swap-result").replaceChildren();
  byId("swap-result").hidden = true;
  byId("exit-result").replaceChildren();
  byId("exit-result").hidden = true;
  renderRoutes();
  if (closing) toast("Wallet locked. Clearing custody…");
}

function zeroPath(depth: number): QuadPathStep[] {
  return Array.from({ length: depth }, () => ({
    position: 0,
    siblings: [new Uint8Array(32), new Uint8Array(32), new Uint8Array(32)] as [Uint8Array, Uint8Array, Uint8Array],
  }));
}

interface SelectedInputs {
  inputs: [VaultInput, VaultInput];
  real: OwnedNote[];
  /** Tree both real inputs come from: a 2x2 proof opens both against one `pool_root`. */
  tree: LeafTree;
  root: Uint8Array;
}

/** Pick up to two notes covering `required` from the first tree in `trees` that can cover it. */
function selectInputs(asset: AssetInfo, required: bigint, trees: readonly LeafTree[]): SelectedInputs {
  const { descriptor: activeDescriptor } = requireVault();
  const { depth } = requirePool();
  for (const tree of trees) {
    const candidates = spendCandidates(asset, tree);
    const real: OwnedNote[] = [];
    let total = 0n;
    for (const note of candidates) {
      if (total >= required) break;
      real.push(note);
      total += note.amount;
    }
    if (total < required) continue;
    const synced = treeSync(tree);
    if (!synced.poolRoot) throw new Error(`The daemon did not return a ${tree} pool_root. Rescan before spending.`);
    const realInputs = real.map((note): VaultInput => {
      const path = synced.paths.get(note.leafIndex.toString());
      if (!path) throw new Error(`No ${tree} Merkle path was returned for leaf ${note.leafIndex}. Rescan before spending.`);
      return { note: note.preimage, isDummy: false, leafIndex: note.leafIndex, path };
    });
    while (realInputs.length < 2) {
      realInputs.push({
        note: makeStandardNote(asset.id, 0n, activeDescriptor.ownerRoot), isDummy: true, leafIndex: 0n, path: zeroPath(depth),
      });
    }
    return { inputs: realInputs as [VaultInput, VaultInput], real, tree, root: synced.poolRoot };
  }
  const scope = trees.length === 1 ? `${trees[0]} ` : "";
  throw new Error(`Insufficient spendable ${scope}${asset.symbol}: a 2×2 proof needs at most two notes from one tree covering the amount and fee.`);
}

async function faucet(event: SubmitEvent): Promise<void> {
  event.preventDefault();
  const submit = button("faucet-submit");
  if (submit.disabled) return;
  setBusy(submit, true);
  const session = descriptor;
  let signature: string | undefined;
  let submitted = false;
  byId("faucet-next").hidden = true;
  try {
    const { vault: activeVault, descriptor: activeDescriptor } = requireVault();
    const key = select("faucet-asset").value as AssetKey;
    const asset = requireAsset(key);
    const amount = parseDecimal(input("faucet-amount").value, asset.decimals, "Faucet amount");
    const { scope } = requirePool();
    // The wallet draws the salt and computes the commitment it expects.
    const salt = randomBytes(24);
    const cm = bytesToHex(await activeVault.noteCommitment(makeStandardNote(asset.id, amount, activeDescriptor.ownerRoot, salt)));
    showResult("faucet-result", { title: "Requesting a shielded Devnet deposit", pending: true });
    submitted = true;
    const response = await api.faucet(bytesToHex(activeDescriptor.ownerRoot), bytesToBase64(activeDescriptor.raw),
      bytesToHex(scope), key, amount.toString(), bytesToHex(salt));
    if (session !== descriptor) return;
    signature = responseSignature(response);
    const leaf = objectString(response, "leaf_index");
    if (response.pool_scope !== bytesToHex(scope) || !signature || !leaf || !/^\d+$/.test(leaf)) {
      throw new Error("Incomplete deposit receipt. Scan before requesting more funds.");
    }
    if (objectString(response, "note_cm") !== cm) {
      throw new Error("The relay deposited a different note than this wallet's opening. Scan before requesting more funds.");
    }
    showResult("faucet-result", { title: "Checking your encrypted delivery and Merkle path", pending: true, signature });
    await syncNotes();
    if (session !== descriptor) return;
    const note = notes.get(`pool5_l1:${leaf}:${cm}`);
    if (!syncState?.poolRoot || !syncState.poolScope || bytesToHex(scope) !== bytesToHex(syncState.poolScope) ||
        !note || note.amount !== amount || bytesToHex(note.assetId) !== bytesToHex(asset.id) ||
        spentNullifiers.has(bytesToHex(note.nullifier))) {
      throw new Error("The matching deposit is missing from this scan. Save the signature and scan again.");
    }
    showResult("faucet-result", {
      title: `${formatUnits(amount, asset.decimals)} ${asset.symbol} found in your wallet`,
      fields: [["Pool5 leaf", leaf], ["Delivery", "Decrypted, opened with this wallet's salt, and checked against the pool root read from Devnet"]],
      signature,
    });
    byId("faucet-next").hidden = false;
    select("send-asset").value = key;
    renderSendAvailable();
    if (amount < 10n ** BigInt(asset.decimals)) input("send-amount").value = formatUnits(amount, asset.decimals);
  } catch (error) {
    if (session !== descriptor) return;
    showResult("faucet-result", {
      ...relayFailure(error, submitted ? "Deposit unconfirmed · scan before retrying" : "Faucet request failed"),
      ...(signature ? { signature } : {}),
    });
  } finally {
    setBusy(submit, false);
    renderRoutes();
  }
}

async function swap(event: SubmitEvent): Promise<void> {
  event.preventDefault();
  const submit = button("swap-submit");
  if (submit.disabled) return;
  const session = descriptor;
  let orderId: string | undefined;
  let signature: string | undefined;
  setBusy(submit, true);
  showResult("swap-result", { title: "Building and self-verifying the CoReceipt proof", pending: true });
  let submitted = false;
  let fillSecret: Uint8Array | undefined;
  let change: Uint8Array | undefined;
  let feeNote: Uint8Array | undefined;
  await new Promise<void>((resolve) => requestAnimationFrame(() => resolve()));
  try {
    const { vault: activeVault, descriptor: activeDescriptor } = requireVault();
    if (session !== activeDescriptor) return;
    const { scope, depth } = requirePool();
    const review = new OperationRecovery(scope, activeDescriptor.ownerRoot, sessionStorage).swap;
    const pending = review.current();
    if (pending !== null && !window.confirm(`Previous order: ${pending}\n\n${SWAP_UNCERTAIN}\n\nHave you confirmed its outcome and want to create another order?`)) {
      showResult("swap-result", { title: "Previous order needs review", fields: [["Order ID", pending]], output: SWAP_UNCERTAIN, error: true });
      return;
    }
    const sell = requireAsset(select("swap-sell-asset").value as AssetKey);
    const buy = requireAsset(select("swap-buy-asset").value as AssetKey);
    if (sell.key === buy.key) throw new Error("Sell and buy assets must differ.");
    const totalSell = parseDecimal(input("swap-sell-amount").value, sell.decimals, "Sell amount");
    const endMinBuy = parseDecimal(input("swap-min-out").value, buy.decimals, "Final minimum buy");
    // The public fill statement includes the floor at the settlement slot.
    // Keep it constant while the relay stages and verifies the proofs.
    const startMinBuy = endMinBuy;
    requireRoute("atomic_flash_swap");
    if (!network?.relayer) throw new Error("Missing Devnet relayer.");
    const pool = deployment(network.raw), relayer = network.relayer;
    // The CoReceipt proof is checked against DRGPOOL5 roots, so only DRGPOOL5 notes can fund it.
    const { inputs, root } = selectInputs(sell, totalSell, ["pool5_l1"]);
    const inputTotal = inputs.reduce((sum, item) => sum + (item.isDummy ? 0n : readNoteAmount(item.note)), 0n);
    const startSlot = await freshAuctionSlot(api, scope);
    if (descriptor !== session) return;
    const expirySlot = startSlot + 1200n;
    const orderSalt = randomBytes(24);
    const terms = encodeCoReceiptTerms({
      sellMint: sell.id, buyMint: buy.id, totalSell, startMinBuy, endMinBuy,
      auctionStartSlot: startSlot, auctionEndSlot: startSlot, expirySlot,
      minLot: 1n, receivePrecommit: activeDescriptor.receivePrecommit,
      ownerRoot: activeDescriptor.ownerRoot, nonce: swapDescriptorNonce(orderSalt, activeDescriptor.raw),
    });
    // Even an exact spend has two encrypted outputs. Bind their ordered
    // frames into the funding proof before sending anything to the relay.
    const changeAmount = inputTotal - totalSell;
    change = makeStandardNote(sell.id, changeAmount, activeDescriptor.ownerRoot);
    feeNote = makeStandardNote(sell.id, 0n, activeDescriptor.ownerRoot);
    const sealed = await activeVault.sealSwapChange(scope, sell.id, changeAmount, change, feeNote);
    if (descriptor !== session) return;
    const binding = fundingBinding(pool, relayer, sealed.memoHash);
    fillSecret = randomBytes(32);
    const proof = await activeVault.proveCoReceipt({
      depth, tier: spendTier(), poolRoot: root, poolScope: scope, inputs, terms, fillSecret,
      orderSalt, changeNote: change, feeNote, binding, entropy: randomBytes(32),
    });
    change.fill(0);
    feeNote.fill(0);
    if (descriptor !== session) return;
    if (proof.statement.binding !== bytesToHex(binding) ||
        proof.statement.cm_out1 !== sealed.commitments[0] || proof.statement.cm_out2 !== sealed.commitments[1]) {
      throw new Error("The funding proof does not match your encrypted change.");
    }
    const current = await confirmRoute("atomic_flash_swap", scope, proof.vkDigest);
    if (descriptor !== session) return;
    if (!current.relayer || bytesToHex(current.relayer) !== bytesToHex(relayer)) throw new Error("The relay changed. Scan again.");
    const slot = auctionSlot(current.raw);
    if (slot < startSlot || slot > expirySlot) throw new Error("The auction slot is outside this order’s window. Rebuild the order.");
    if (proof.tier !== spendTier()) throw new Error("Proof tier changed. Rebuild the order.");
    const request = {
      receive_descriptor: bytesToBase64(activeDescriptor.raw),
      sell_asset: sell.key, buy_asset: buy.key,
      terms_bytes: bytesToBase64(terms), fill_secret: bytesToHex(fillSecret), order_salt: bytesToHex(orderSalt),
      coreceipt_proof: spendProofToJson(proof, depth),
      memo_hash: bytesToHex(sealed.memoHash), drgdisc3_memos: sealed.memos.map(bytesToBase64),
      settlement_mode: "atomic_flash_swap",
    };
    fillSecret.fill(0);
    orderId = proof.statement.cm_out0;
    if (!orderId) throw new Error("Missing order commitment.");
    review.begin(orderId, pending);
    renderRecovery();
    submitted = true;
    showResult("swap-result", { title: "Waiting for the Devnet fill", pending: true, fields: [["Order ID", orderId]] });
    const response = await api.swap(request);
    if (descriptor !== session) return;
    const outcome = swapOutcome(response);
    signature = responseSignature(response);
    if (response.order_id !== orderId || !signature || outcome.kind !== "filled" || outcome.route !== "atomic_flash_swap" ||
        BigInt(outcome.sold) !== totalSell || BigInt(outcome.delivered) < endMinBuy) {
      throw new Error("Missing or inconsistent atomic swap receipt.");
    }
    const { sold: soldAmount, delivered, route } = outcome;
    const proceeds = objectString(response, "buy_proceeds_cm");
    showResult("swap-result", { title: "Checking your proceeds", pending: true, signature });
    await syncNotes();
    if (session !== descriptor) return;
    const contains = (asset: AssetInfo, cm: string | undefined, amount: bigint, pairHash?: string) =>
      availableNotes(asset, ["pool5_l1"]).some(n => bytesToHex(n.commitment) === cm && n.amount === amount &&
        (!pairHash || n.pairHash === pairHash));
    if (!contains(buy, proceeds, BigInt(delivered)) || !contains(sell, proof.statement.cm_out1, changeAmount, request.memo_hash) ||
        !contains(sell, proof.statement.cm_out2, 0n, request.memo_hash)) {
      throw new Error("Unable to find the matching proceeds and change. Save the transaction signature and scan again.");
    }
    review.filled(orderId);
    renderRecovery();
    const price = Number(formatUnits(BigInt(delivered), buy.decimals)) / Number(formatUnits(BigInt(soldAmount), sell.decimals));
    showResult("swap-result", {
      title: "Swap proceeds found in your wallet",
      fields: [
        ["Sold", `${formatUnits(BigInt(soldAmount), sell.decimals)} ${sell.symbol}`],
        ["Buy delivered", `${formatUnits(BigInt(delivered), buy.decimals)} ${buy.symbol}`],
        ["Change", `${formatUnits(changeAmount, sell.decimals)} ${sell.symbol}`],
        ["Execution price", `${Number.isFinite(price) ? price.toFixed(8) : "—"} ${buy.symbol} / ${sell.symbol}`],
        ["BuyProceedsNote", objectString(response, "buy_proceeds_cm") ?? "Pending scan"],
        ["Route", route],
      ],
      ...(signature ? { signature } : {}),
    });

  } catch (error) {
    if (descriptor !== session) return;
    const failure = { ...relayFailure(error, submitted ? "Swap outcome unknown" : "Swap was not submitted"), ...(signature ? { signature } : {}) };
    showResult("swap-result", submitted && orderId
      ? { ...failure, fields: [["Order ID", orderId]], output: `${failure.output}\n${SWAP_UNCERTAIN}` }
      : failure);
  } finally {
    fillSecret?.fill(0);
    change?.fill(0);
    feeNote?.fill(0);
    setBusy(submit, false);
    renderRoutes();
  }
}

function readNoteAmount(preimage: Uint8Array): bigint {
  return u64ToBigInt(preimage.slice(39, 47));
}

function u64ToBigInt(bytes: Uint8Array): bigint {
  return new DataView(bytes.buffer, bytes.byteOffset, 8).getBigUint64(0, true);
}

const contacts = new SessionContacts();
const contactPicker = select("send-contact");
const recipientAddress = textarea("send-recipient");
const contactLabel = input("contact-name");
let recipientRevision = 0;

function reviewContact(): void {
  ++recipientRevision;
  const name = contactPicker.value;
  const destination = contacts.selected(name, recipientAddress.value);
  byId("contact-review").hidden = !name;
  byId("contact-review").classList.toggle("error", !!name && !destination);
  setText("contact-review", !name ? "" : destination
    ? `Pinned · ${name} · owner ${bytesToHex(destination.descriptor.ownerRoot)}`
    : "Descriptor differs from the pinned contact. Restore the pin or switch to manual entry.");
  byId("contact-add").hidden = !!name;
  button("restore-contact").hidden = !name || !!destination;
  button("forget-contact").hidden = !name;
  byId("contact-error").hidden = true;
  setText("contact-error", "");
}

function chooseContact(): void {
  const name = contactPicker.value;
  recipientAddress.value = name ? `dreggfi5:${bytesToBase64Url(contacts.lookup(name).raw)}` : "";
  contactLabel.value = "";
  byId<HTMLDetailsElement>("contact-add").open = false;
  reviewContact();
}

function refreshContacts(name = ""): void {
  contactPicker.replaceChildren(new Option("Enter a descriptor manually", ""),
    ...contacts.names().map(label => new Option(label, label)));
  contactPicker.value = name;
  chooseContact();
}

function clearContacts(): void {
  contacts.clear();
  refreshContacts();
}

async function pinContact(): Promise<void> {
  const pin = button("pin-contact");
  const session = descriptor;
  const revision = recipientRevision;
  const address = recipientAddress.value;
  const label = contactLabel.value;
  setBusy(pin, true);
  try {
    const name = normalizeContactName(label);
    const validated = await requireVault().vault.validateDescriptor(contacts.recipient("", address).raw);
    if (descriptor !== session || revision !== recipientRevision ||
        address !== recipientAddress.value || label !== contactLabel.value || contactPicker.value) return;
    if (!window.confirm(`Pin "${name}" for this session?\n\nCompare this owner fingerprint with the recipient\n${bytesToHex(validated.ownerRoot)}\n\nDirectory ID\n${bytesToHex(validated.dirId)}`)) return;
    refreshContacts(contacts.pin(name, validated));
  } catch (error) {
    if (descriptor !== session || revision !== recipientRevision) return;
    setText("contact-error", errorMessage(error));
    byId("contact-error").hidden = false;
  } finally { setBusy(pin, false); }
}

contactPicker.addEventListener("change", chooseContact);
recipientAddress.addEventListener("input", reviewContact);
contactLabel.addEventListener("keydown", event => {
  if (event.key === "Enter") { event.preventDefault(); button("pin-contact").click(); }
});
button("pin-contact").addEventListener("click", () => void pinContact());
button("restore-contact").addEventListener("click", chooseContact);
button("forget-contact").addEventListener("click", () => {
  const name = contactPicker.value;
  if (name && window.confirm(`Remove the pin for "${name}" from this session?`)) {
    contacts.forget(name);
    refreshContacts();
  }
});

type Settlement = "direct_l1" | "layerless_spine";

/** One 2×2 JoinSplit the wallet proves and hands to the relay. */
interface JoinSplitIntent {
  asset: AssetInfo;
  settlement: Settlement;
  /** Trees the inputs may come from, in order of preference. */
  trees: readonly LeafTree[];
  /** Value the outputs do not keep: amount sent or withdrawn, plus the fee. */
  required: bigint;
  fee: bigint;
  withdrawal: bigint;
  /** Account bound as the opcode 103 recipient. Zero on the Spine. */
  publicRecipient: Uint8Array;
  outputs(inputTotal: bigint): { recipients: [WalletDescriptor, WalletDescriptor]; notes: [Uint8Array, Uint8Array] };
  paired: boolean;
  /** Throws when the form or session changed while the proofs were made. */
  stillCurrent(): void;
}

async function prepareJoinSplit(intent: JoinSplitIntent) {
  const { vault: activeVault } = requireVault();
  const { asset, settlement, fee, withdrawal, publicRecipient, paired } = intent;
  requireRoute(settlement);
  const { inputs, real, tree, root } = selectInputs(asset, intent.required, intent.trees);
  const inputTotal = inputs.reduce((sum, item) => sum + (item.isDummy ? 0n : readNoteAmount(item.note)), 0n);
  const { scope, depth } = requirePool();
  if (!network?.relayer) throw new Error("The daemon status must provide its relayer_pubkey.");
  const relayer = network.relayer;
  const { recipients, notes: outNotes } = intent.outputs(inputTotal);
  const outputTree: LeafTree = settlement === "direct_l1" ? "pool5_l1" : "layerless_spine";
  const { memos, relayFields } = await sealTransfer(activeVault, scope, recipients, outNotes, outputTree);
  const busSalts: [Uint8Array, Uint8Array] = [randomBytes(32), randomBytes(32)];
  try {
    const joinSplitStarted = performance.now();
    const proof = await activeVault.proveJoinSplit({
      depth, tier: spendTier(), poolRoot: root, poolScope: scope, assetId: asset.id, inputs, busSalts,
      settlement, outNotes, recipient: publicRecipient, relayer,
      relayerFee: fee, publicWithdrawAmount: withdrawal, targetChainScope: scope, memos, entropy: randomBytes(32),
    });
    const joinSplitMs = performance.now() - joinSplitStarted;
    const poiStarted = performance.now();
    const poiDepth = syncState?.poiDepth ?? 2;
    const inputTree = treeSync(tree);
    if (!inputTree.poolRoot || bytesToHex(inputTree.poolRoot) !== bytesToHex(root)) {
      throw new Error("Notes changed during proving. Review your balance and try again.");
    }
    const { cleanAssociationRoot, badGapRoot } = inputTree;
    if (!cleanAssociationRoot || !badGapRoot) throw new Error(`The daemon must provide ${tree} clean_assoc_root and bad_gap_root.`);
    const witnesses = await Promise.all(inputs.map(async (item, index): Promise<PoiWitnessInput> => {
      const realNote = real[index];
      if (!realNote) {
        const dummy = associationWitness([], undefined, true, busSalts[index]!, poiDepth);
        return { ...dummy, noteCommitment: await activeVault.noteCommitment(item.note) };
      }
      return associationWitness(inputTree.associationWitnesses, realNote, false, busSalts[index]!, poiDepth);
    })) as [PoiWitnessInput, PoiWitnessInput];
    const poiMode = "Both";
    const policy: PoiProveInput = {
      depth: poiDepth, poolScope: scope, cleanAssociationRoot,
      badGapRoot, mode: poiMode, witnesses, entropy: [randomBytes(32), randomBytes(32)],
    };
    const evidence = paired ? await activeVault.provePoiPairLab(policy, proof) : await activeVault.provePoi(policy);
    if (Array.isArray(evidence)) evidence.forEach((poi, index) => {
      const expected = proof.statement[`poi_link_commit${index}`];
      if (poi.statement.poi_link_commit !== expected) throw new Error(`PoI link ${index} does not match the JoinSplit statement.`);
    });
    const poiMs = performance.now() - poiStarted;
    const confirmed = await confirmRoute(settlement, scope, proof.vkDigest);
    intent.stillCurrent();
    if (proof.tier !== spendTier()) throw new Error("Proof tier changed. Rebuild the request.");
    if (!network.poolScope || bytesToHex(scope) !== bytesToHex(network.poolScope)) throw new Error("Pool changed. Rescan before sending.");
    if (proof.statement.public_withdraw_amount !== withdrawal.toString() || proof.statement.relayer_fee !== fee.toString()) {
      throw new Error("The proof does not state the requested public amounts.");
    }
    const request = {
      memo_hash: bytesToHex(proof.memoHash),
      output_tree: relayFields.output_tree,
      poi_mode: poiMode, settlement_mode: settlement,
      recipient: bytesToHex(publicRecipient), target_chain_scope: bytesToHex(scope),
      relayer_fee: fee.toString(), public_withdraw_amount: withdrawal.toString(),
      input_tree: tree,
    };
    if (paired && (!canPair(confirmed) || !confirmed.cleanAssociationRoot || !confirmed.badGapRoot ||
        bytesToHex(confirmed.cleanAssociationRoot) !== bytesToHex(cleanAssociationRoot) ||
        bytesToHex(confirmed.badGapRoot) !== bytesToHex(badGapRoot)))
      throw new Error("The relay or association roots changed. Scan again before approving a new send.");
    const payload = Array.isArray(evidence)
      ? joinSplitPayload(confirmed.raw.joinsplit_wire, request, depth, proof, evidence, memos)
      : pairedPayload(request, proof, evidence, memos, cleanAssociationRoot, badGapRoot);
    return { request, payload, relayFields, joinSplitMs, poiMs };
  } finally {
    busSalts.forEach((salt) => salt.fill(0));
  }
}

type PreparedJoinSplit = Awaited<ReturnType<typeof prepareJoinSplit>>;

/** Save the reference, submit, and look for both outputs where the relay says it placed them. */
async function relayPrepared(prepared: PreparedJoinSplit, resultId: string, onSubmit: () => void) {
  const { request, payload, relayFields } = prepared;
  const { descriptor: activeDescriptor } = requireVault();
  const { scope } = requirePool();
  new OperationRecovery(scope, activeDescriptor.ownerRoot, sessionStorage).beginSend(request.memo_hash);
  select("recovered-send").value = "";
  input("send-reference").value = request.memo_hash;
  renderRecovery();
  byId<HTMLDetailsElement>("send-lookup").open = true;
  setText("send-placement", "Awaiting the relay. Save the reference before closing this tab.");
  onSubmit();
  showResult(resultId, { title: "Waiting for Devnet settlement", pending: true, fields: [["Reference", request.memo_hash]] });
  const response = await api.relayJoinSplit(payload);
  const signature = responseSignature(response);
  const verified = objectBoolean(response, "poi_verified") === true;
  showResult(resultId, { title: "Checking output placement", pending: true, ...(signature ? { signature } : {}) });
  const placements = await syncNotes().catch(error => {
    toast(`Receipt received. Wallet refresh failed. ${errorMessage(error)}`, true);
    return undefined;
  });
  const placement = placements?.get(request.memo_hash);
  // A Spine send is a relay-ledger append with no transaction.
  const settled = request.settlement_mode === "layerless_spine" ? response.settled_on_chain === false : !!signature;
  const consistent = !!(verified && settled && placement && placement.tree === relayFields.output_tree &&
    objectString(response, "out0_leaf_index") === String(placement.firstIndex) &&
    objectString(response, "out1_leaf_index") === String(placement.firstIndex + 1n) &&
    response.settlement_mode === request.settlement_mode &&
    objectString(response, "public_withdraw_amount") === request.public_withdraw_amount &&
    response.output_tree === relayFields.output_tree && /^[0-9a-f]{64}$/.test(objectString(response, "output_tree_root") ?? ""));
  return { response, signature, verified, consistent };
}

async function send(event: SubmitEvent): Promise<void> {
  event.preventDefault();
  const submit = button("send-submit");
  if (submit.disabled) return;
  if (savedSend) {
    byId<HTMLDetailsElement>("send-lookup").open = true;
    byId("restore-send").focus();
    toast("Review your previous send before starting another.", true);
    return;
  }
  setBusy(submit, true);
  const paired = input("pair-proof").checked;
  input("pair-proof").disabled = true;
  setText("poi-status", "PROVING");
  showResult("send-result", { title: "Sealing memos and proving the 2×2 JoinSplit", pending: true });
  let submitted = false;
  const session = descriptor;
  const revision = recipientRevision;
  const contact = contactPicker.value;
  const address = recipientAddress.value;
  const checkRecipient = () => {
    if (descriptor !== session || revision !== recipientRevision || contactPicker.value !== contact || recipientAddress.value !== address) {
      throw new Error("Recipient changed during preparation. Review the destination and try again.");
    }
  };
  await new Promise<void>((resolve) => requestAnimationFrame(() => resolve()));
  try {
    if (descriptor !== session) return;
    const { vault: activeVault, descriptor: activeDescriptor } = requireVault();
    checkRecipient();
    const recipient = await activeVault.validateDescriptor(contacts.recipient(contact, address).raw);
    checkRecipient();
    const asset = requireAsset(select("send-asset").value as AssetKey);
    const amount = parseDecimal(input("send-amount").value, asset.decimals, "Send amount");
    const fee = parseDecimal(input("send-fee").value, asset.decimals, "Relayer fee", true);
    const settlementMode: Settlement = input("settlement-layerless").checked ? "layerless_spine" : "direct_l1";
    if (!network?.relayer) throw new Error("The daemon status must provide its relayer_pubkey.");
    const prepared = await prepareJoinSplit({
      asset, settlement: settlementMode, required: amount + fee, fee, withdrawal: 0n, paired,
      // Pool5 notes settle on chain (opcode 103). The relay settles Spine-tree
      // notes in its own ledger and refuses Pool5 inputs there.
      trees: settlementMode === "direct_l1" ? ["pool5_l1"] : ["layerless_spine"],
      // The L1 instruction binds the relayer account even when withdrawal is
      // zero. The shielded recipient remains inside the output note.
      publicRecipient: settlementMode === "direct_l1" ? network.relayer : new Uint8Array(32),
      outputs: inputTotal => ({
        recipients: [recipient, activeDescriptor],
        notes: [makeStandardNote(asset.id, amount, recipient.ownerRoot),
          makeStandardNote(asset.id, inputTotal - amount - fee, activeDescriptor.ownerRoot)],
      }),
      stillCurrent: () => {
        if (!input(settlementMode === "direct_l1" ? "settlement-direct" : "settlement-layerless").checked) {
          throw new Error("Settlement route changed. Review the destination and try again.");
        }
        checkRecipient();
        if (paired && !input("pair-proof").checked) throw new Error("The proof option changed. Prepare the send again.");
      },
    });
    if (descriptor !== session) return;
    const { signature, verified, consistent, response } = await relayPrepared(prepared, "send-result", () => { submitted = true; });
    if (descriptor !== session) return;
    setText("poi-status", verified ? "VERIFIED" : "NOT VERIFIED");
    byId("poi-status").className = `badge ${verified ? "success" : "failure"}`;
    showResult("send-result", {
      title: consistent
        ? "Both outputs found in the relay snapshot" : "Send outcome unknown · sync before retrying",
      fields: [
        ["Recipient", `${contact || "Manual"} · ${shortHash(recipient.ownerRoot)}`],
        ["Amount", `${formatUnits(amount, asset.decimals)} ${asset.symbol}`],
        ["JoinSplit wall time", `${prepared.joinSplitMs.toFixed(1)} ms`],
        ["Association proof", paired ? "Paired Qrom148 Uniform · local test" : "Two Qrom128 proofs"],
        ["PoI wall time", `${prepared.poiMs.toFixed(1)} ms · CleanInclusion / BadGapExclusion`],
        ["Proof of Innocence", verified ? "Relay verified" : "Unverified"],
        ["Settlement", objectString(response, "settlement_mode") ?? "Unknown"],
        ["Output tree", objectString(response, "output_tree") ?? "Unknown"],
        ["Output leaves", ["out0_leaf_index", "out1_leaf_index"].map(key => objectString(response, key) ?? "?").join(", ")],
        ["Gas paid by browser", "0 SOL"],
      ],
      ...(signature ? { signature } : {}),
      error: !consistent,
    });
  } catch (error) {
    if (descriptor !== session) return;
    if (submitted) setText("send-placement", "Output placement unknown. Save the reference and check it before sending again.");
    setText("poi-status", submitted ? "UNKNOWN" : "NOT VERIFIED");
    byId("poi-status").className = "badge failure";
    showResult("send-result", relayFailure(error, submitted ? "Send outcome unknown · sync before retrying" : "Send was not submitted"));
  } finally {
    input("pair-proof").checked = false;
    input("pair-proof").disabled = false;
    setBusy(submit, false);
    renderRoutes();
  }
}

function renderExitAvailable(): void {
  const asset = network?.assets[select("exit-asset").value as AssetKey];
  if (!asset || !syncState) return setText("exit-available", "Available —");
  setText("exit-available", `Max incl. fee ${formatUnits(spendLimit(asset, "pool5_l1"), asset.decimals)} ${asset.symbol} · Pool5 notes only`);
}

/**
 * Withdraw Pool5 value to a public Solana wallet with opcode 103. The wallet
 * proves the JoinSplit with `public_withdraw_amount` bound to the recipient;
 * both outputs (a zero note and the change) return to this wallet. After the
 * relay reports a signature, the payout is read back from a public Devnet RPC.
 */
async function exit(event: SubmitEvent): Promise<void> {
  event.preventDefault();
  const submit = button("exit-submit");
  if (submit.disabled) return;
  if (savedSend) {
    byId<HTMLDetailsElement>("send-lookup").open = true;
    byId("restore-send").focus();
    toast("Review your previous send or withdrawal before starting another.", true);
    return;
  }
  setBusy(submit, true);
  showResult("exit-result", { title: "Sealing your change and proving the withdrawal", pending: true });
  let submitted = false;
  const session = descriptor;
  const address = input("exit-recipient").value.trim();
  await new Promise<void>((resolve) => requestAnimationFrame(() => resolve()));
  try {
    if (descriptor !== session) return;
    const { descriptor: activeDescriptor } = requireVault();
    const recipient = withdrawalRecipient(address);
    const asset = requireAsset(select("exit-asset").value as AssetKey);
    const amount = parseDecimal(input("exit-amount").value, asset.decimals, "Withdrawal amount");
    const fee = parseDecimal(input("exit-fee").value, asset.decimals, "Relayer fee", true);
    const owner = activeDescriptor.ownerRoot;
    const prepared = await prepareJoinSplit({
      asset, settlement: "direct_l1", trees: ["pool5_l1"], required: amount + fee, fee, withdrawal: amount,
      publicRecipient: recipient, paired: false,
      outputs: inputTotal => ({
        recipients: [activeDescriptor, activeDescriptor],
        notes: [makeStandardNote(asset.id, 0n, owner), makeStandardNote(asset.id, inputTotal - amount - fee, owner)],
      }),
      stillCurrent: () => {
        if (descriptor !== session || input("exit-recipient").value.trim() !== address) {
          throw new Error("The withdrawal changed during preparation. Review it and try again.");
        }
      },
    });
    if (descriptor !== session) return;
    const { signature, consistent } = await relayPrepared(prepared, "exit-result", () => { submitted = true; });
    if (descriptor !== session) return;
    if (!signature) throw new Error("The relay returned no transaction signature.");
    showResult("exit-result", { title: "Reading the payout from Devnet", pending: true, signature });
    const paid = await chainPayout(signature, address, asset.mint);
    if (descriptor !== session) return;
    const exact = paid.declared === amount && paid.received === amount;
    showResult("exit-result", {
      title: exact && consistent ? "Withdrawal paid on Devnet" : "Withdrawal outcome needs review · scan before retrying",
      fields: [
        ["Paid to", address],
        ["Amount", `${formatUnits(paid.received, asset.decimals)} ${asset.symbol} received · ${formatUnits(paid.declared, asset.decimals)} stated`],
        ["Read from", `Public Devnet RPC · slot ${paid.slot.toLocaleString()}`],
        ["Change", consistent ? "Found in the relay snapshot" : "Not yet found · scan again"],
        ["JoinSplit wall time", `${prepared.joinSplitMs.toFixed(1)} ms`],
        ["Gas paid by browser", "0 SOL"],
      ],
      signature,
      error: !(exact && consistent),
    });
  } catch (error) {
    if (descriptor !== session) return;
    if (submitted) setText("send-placement", "Withdrawal outcome unknown. Save the reference and check it before withdrawing again.");
    showResult("exit-result", relayFailure(error, submitted ? "Withdrawal outcome unknown · scan before retrying" : "Withdrawal was not submitted"));
  } finally {
    setBusy(submit, false);
    renderRoutes();
  }
}

// Keep wallet balances and public service capacity independent. This view
// survives navigation, so the watcher resumes when the wallet reopens.
const workerRefresh = button("ai-refresh");
const liveService = location.origin === serviceSite && !("DREGG_FILES" in window);
const workerWatch = liveService ? watchWorker(new DreggFiApi(serviceSite), account, (reading) => {
  const { title, detail, offer } = reading;
  setText("ai-phase", title);
  setText("ai-tick-state", detail);
  byId("ai-phase").classList.toggle("available", !!offer);
  byId("ai-terms").hidden = !offer;
  if (offer) {
    setText("ai-model", offer.model);
    setText("ai-channel-state", tokenPrice + " lamports per token");
    setText("ai-lease", "1–" + orderLimit + " tokens · " + leaseTokens + " per lease");
  }
}, workerRefresh) : undefined;
if (!liveService) {
  workerRefresh.hidden = true;
  setText("ai-phase", "Service details");
  setText("ai-tick-state", "Live offers are available on fi-demo.dregg.pro.");
}

const actions = new Map([
  ["faucet", "Devnet faucet"], ["send", "Private send"], ["exit", "Withdraw to Solana"],
  ["receive", "Receive"], ["swap", "Atomic swap"],
]);
let walletRoute = "wallet";

// The shell retains this view across navigation. A route selects UI only,
// never payment fields, credentials or operations.
export function showWallet(name: string): void {
  workerWatch?.resume();
  walletRoute = actions.has(name) || name === "recover" || name === "ai" ? name : "wallet";
  const unlocked = !!descriptor;
  const active = walletRoute === "wallet" && unlocked ? "faucet" : walletRoute;
  const title = actions.get(active);
  byId("transaction-panel").hidden = !title;
  byId("close-operation").hidden = walletRoute === "wallet";
  setText("transaction-heading", title ?? "");
  setText("wallet-route", walletRoute === "wallet" ? "" : title ?? (walletRoute === "recover" ? "Recovery" : "Inference"));
  for (const key of actions.keys()) {
    byId(`panel-${key}`).hidden = key !== active;
    const tab = byId(`tab-${key}`);
    if (key === walletRoute) tab.setAttribute("aria-current", "page");
    else tab.removeAttribute("aria-current");
  }
  byId("unlock-hint").hidden = unlocked;
  setText("unlock-hint", active === "receive" ? "Unlock to view and copy your receiving descriptor." :
    "Unlock your wallet to use this form.");
  byId<HTMLFieldSetElement>("transaction-fields").disabled = !unlocked;
  byId("transaction-fields").hidden = !unlocked && active === "receive";
  setText("passkey-help", walletRoute === "recover"
    ? "Unlock with the original passkey to check sends and saved orders."
    : "Each wallet uses a separate passkey with PRF support.");
  if (walletRoute === "recover" && unlocked) byId<HTMLDetailsElement>("send-lookup").open = true;
  if (walletRoute === "ai") byId<HTMLDetailsElement>("panel-ai").open = true;
}

function renderIdentity(): void {
  const unlocked = !!descriptor;
  byId("locked-actions").hidden = unlocked;
  byId("passkey-help").hidden = unlocked;
  byId("balance-lock").hidden = unlocked;
  byId("unlocked-identity").hidden = !unlocked;
  byId("workspace").hidden = !unlocked;
  button("demo-passkey").hidden = unlocked || !demoPasskeyAvailable();
  showWallet(walletRoute);
  document.dispatchEvent(new CustomEvent("dregg-wallet", { detail: { unlocked } }));
}

function reverseSwap(): void {
  const sell = select("swap-sell-asset");
  const buy = select("swap-buy-asset");
  const previous = sell.value;
  sell.value = buy.value;
  buy.value = previous;
  renderBalances();
}

function normalizeSwapAssets(changed: "sell" | "buy"): void {
  const sell = select("swap-sell-asset");
  const buy = select("swap-buy-asset");
  if (sell.value === buy.value) {
    const other = sell.value === "wsol" ? "usdc" : "wsol";
    if (changed === "sell") buy.value = other; else sell.value = other;
  }
  renderBalances();
}

async function exportAuditKey(event: SubmitEvent): Promise<void> {
  event.preventDefault();
  try {
    const { vault: activeVault } = requireVault();
    const label = input("audit-label").value.trim();
    if (!label) throw new Error("Name the auditor or disclosure scope.");
    const scopeDigest = new Uint8Array(await crypto.subtle.digest("SHA-256", asArrayBuffer(textBytes(`DreggFi audit scope: ${label}`))));
    const start = BigInt(input("audit-start").value);
    const end = BigInt(input("audit-end").value);
    const exported = await activeVault.exportScopedViewingKey({
      scope_id: bytesToHex(scopeDigest), epoch_start: start.toString(), epoch_end: end.toString(),
      allow_incoming: input("audit-incoming").checked, allow_outgoing: input("audit-outgoing").checked,
    });
    const blob = new Blob([JSON.stringify(exported, null, 2)], { type: "application/json" });
    const url = URL.createObjectURL(blob);
    const anchor = document.createElement("a");
    anchor.href = url;
    anchor.download = `dreggfi-vk-audit-${label.toLowerCase().replace(/[^a-z0-9]+/g, "-").replace(/^-|-$/g, "") || "scoped"}.json`;
    anchor.click();
    window.setTimeout(() => URL.revokeObjectURL(url), 1000);
    byId<HTMLDialogElement>("audit-dialog").close();
    toast("Scoped read-only viewing key exported. No spend authority included.");
  } catch (error) {
    toast(errorMessage(error), true);
  }
}

input("require-standard").addEventListener("change", renderTier);
for (const id of ["settlement-direct", "settlement-layerless"]) {
  input(id).addEventListener("change", () => { renderRoutes(); renderSendAvailable(); });
}
select("send-asset").addEventListener("change", renderSendAvailable);
button("refresh-network").addEventListener("click", async () => {
  const control = button("refresh-network");
  setBusy(control, true);
  try {
    if (descriptor) await syncNotes();
    else await refreshStatus();
  } catch (error) { toast(errorMessage(error), true); }
  finally { setBusy(control, false); }
});
button("create-passkey").addEventListener("click", () => void unlock("create"));
button("unlock-passkey").addEventListener("click", () => void unlock("existing"));
button("demo-passkey").addEventListener("click", () => void unlock("demo"));
button("demo-passkey").hidden = !demoPasskeyAvailable();
button("lock-wallet").addEventListener("click", lockWallet);
button("refresh-sync").addEventListener("click", () => void syncNotes().catch((error) => toast(errorMessage(error), true)));
button("copy-order-id").addEventListener("click", () => {
  const order = byId("saved-order-id").textContent;
  if (!order) return;
  const manual = () => toast("Select the order ID to copy it manually.", true);
  if (!navigator.clipboard) return manual();
  void navigator.clipboard.writeText(order).then(() => toast("Order ID copied."), manual);
});
button("restore-send").addEventListener("click", () => {
  if (!savedSend) return;
  select("recovered-send").value = "";
  input("send-reference").value = savedSend;
  setText("send-placement", "Checking saved send…");
  button("check-send").click();
});
for (const kind of ["send", "swap"] as const) {
  button(`forget-${kind}`).addEventListener("click", () => {
    const reference = kind === "send" ? savedSend : byId("saved-order-id").textContent;
    if (!recovery || !reference) return;
    if (!window.confirm(`Have you verified this ${kind}’s outcome? Forgetting its reference removes the retry warning. It cannot cancel the ${kind}.`)) return;
    try {
      if (kind === "swap") recovery.swap.filled(reference);
      else {
        recovery.forgetSend(reference);
        if (input("send-reference").value.trim().toLowerCase() === reference) {
          input("send-reference").value = "";
          setText("send-placement", "");
        }
      }
      renderRecovery();
    } catch (error) { toast(errorMessage(error), true); }
  });
}
button("recovered-prev").addEventListener("click", () => {
  deliveryOffset = Math.max(0, deliveryOffset - deliveryPage);
  renderDeliveries();
});
button("recovered-next").addEventListener("click", () => {
  if (deliveryOffset + deliveryPage < deliveries.length) deliveryOffset += deliveryPage;
  renderDeliveries();
});
select("recovered-send").addEventListener("change", () => {
  const value = select("recovered-send").value;
  const entry = value && deliveries[Number(value)];
  if (!entry) return;
  input("send-reference").value = entry.reference;
  setText("send-placement", describeSend(entry.reference, new Map([[entry.reference, entry]])));
});
input("send-reference").addEventListener("input", () => {
  select("recovered-send").value = "";
  setText("send-placement", "");
});
input("send-reference").addEventListener("keydown", event => {
  if (event.key === "Enter") {
    event.preventDefault();
    button("check-send").click();
  }
});
button("check-send").addEventListener("click", async () => {
  if (input("send-reference").value.trim() && !/^[0-9a-f]{64}$/i.test(input("send-reference").value.trim())) {
    setText("send-placement", "Enter the full 64-character send reference.");
    return;
  }
  const check = button("check-send");
  setBusy(check, true);
  try { await syncNotes(); }
  catch (error) { toast(errorMessage(error), true); }
  finally { setBusy(check, false); }
});
/**
 * Find this wallet's notes from the pool's Devnet history alone: every leaf, spent marker,
 * deposit and published frame the program logged, the tree rebuilt in the vault and its root
 * checked against the pool account. The relay is not asked. The result is compared with the
 * relay's last snapshot, so a withheld note shows.
 */
async function rebuildWithoutRelay(): Promise<void> {
  const control = button("chain-rebuild");
  const session = descriptor;
  setBusy(control, true);
  try {
    const { vault: activeVault, descriptor: activeDescriptor } = requireVault();
    setText("chain-rebuild-status", "Reading the pool's Devnet history…");
    const history = await readPoolHistory(pins.pool, read => {
      if (descriptor === session) setText("chain-rebuild-status", `Reading the pool's Devnet history · ${read} transactions`);
    });
    const account = await chainPoolAccount(pins.pool);
    const depth = account[232]!;
    const { notes: found } = await rebuildFromChain(activeVault, history, {
      program: base58ToBytes(PROGRAM), scope: poolScope(account.slice(8, 40)), depth,
      ownerRoot: activeDescriptor.ownerRoot, poolAccount: account,
    });
    if (descriptor !== session) return;
    const unspent = found.filter(note => !note.spent && note.amount > 0n);
    const totals = new Map<string, bigint>();
    for (const note of unspent) totals.set(bytesToHex(note.assetId), (totals.get(bytesToHex(note.assetId)) ?? 0n) + note.amount);
    const label = (id: string) => Object.values(network?.assets ?? {}).find(a => a && bytesToHex(a.id) === id);
    const balances = [...totals].map(([id, amount]) => {
      const asset = label(id);
      return asset ? `${formatUnits(amount, asset.decimals)} ${asset.symbol}` : `${amount} of ${id.slice(0, 8)}…`;
    });
    const missing = unspent.filter(note => ![...notes.values()].some(own =>
      own.tree === "pool5_l1" && own.leafIndex === note.leafIndex && bytesToHex(own.commitment) === bytesToHex(note.commitment)));
    setText("chain-rebuild-status", [
      `${history.transactions} transactions · ${history.leaves.length} leaves · root checked on Devnet`,
      `${unspent.length} unspent ${unspent.length === 1 ? "note" : "notes"}${balances.length ? `: ${balances.join(", ")}` : ""}`,
      syncState ? (missing.length ? `${missing.length} not in the relay's snapshot` : "The relay's snapshot holds all of them") : "No relay snapshot to compare",
    ].join(" · "));
  } catch (error) {
    if (descriptor === session) setText("chain-rebuild-status", errorMessage(error));
  } finally {
    setBusy(control, false);
  }
}

button("chain-rebuild").addEventListener("click", () => void rebuildWithoutRelay());
button("copy-address").addEventListener("click", async () => {
  if (!descriptor) return;
  const address = byId("receiving-address");
  try {
    await navigator.clipboard.writeText(address.textContent ?? "");
    toast("Descriptor copied.");
  } catch {
    window.getSelection()?.selectAllChildren(address);
    toast("Copy the selected descriptor manually.", true);
  }
});
byId("faucet-form").addEventListener("submit", (event) => void faucet(event));
byId("swap-form").addEventListener("submit", (event) => void swap(event));
byId("send-form").addEventListener("submit", (event) => void send(event));
byId("exit-form").addEventListener("submit", (event) => void exit(event));
select("exit-asset").addEventListener("change", renderExitAvailable);
byId("audit-form").addEventListener("submit", (event) => void exportAuditKey(event));
button("open-audit-export").addEventListener("click", () => byId<HTMLDialogElement>("audit-dialog").showModal());
button("close-audit").addEventListener("click", () => byId<HTMLDialogElement>("audit-dialog").close());
button("swap-direction").addEventListener("click", reverseSwap);
select("swap-sell-asset").addEventListener("change", () => normalizeSwapAssets("sell"));
select("swap-buy-asset").addEventListener("change", () => normalizeSwapAssets("buy"));
select("faucet-asset").addEventListener("change", () => {
  const key = select("faucet-asset").value;
  input("faucet-amount").value = key === "usdc" ? "25" : key === "wsol" ? "0.25" : "100";
});
byId("endpoint-form").addEventListener("submit", (event) => {
  event.preventDefault();
  const url = new URL(window.location.href);
  url.searchParams.set("api", input("endpoint-input").value.trim());
  window.location.assign(url);
});
input("endpoint-input").value = api.baseUrl;
const cipherclerk = installCipherclerkBridge({
  api,
  getVault: () => vault,
  getProver: () => prover,
  getDescriptor: () => descriptor,
  getSelectedContact: () => {
    const selected = descriptor && contacts.selected(contactPicker.value, recipientAddress.value);
    return selected && { ...selected, revision: recipientRevision };
  },
  getNetwork: () => network,
  lockVault: lockWallet,
});
export const accountSession = () => vault && descriptor ? { vault, descriptor } : undefined;
export const accountControls = { unlock, lock: lockWallet, demo: demoPasskeyAvailable() };
let started = false;
export function showSolana(name: string) {
  showWallet(name);
  if (!started) {
    started = true;
    renderRoutes();
    if (!descriptor) void refreshStatus();
  }
  if (descriptor && !syncState && !button("refresh-sync").disabled) {
    const current = descriptor;
    void syncNotes().catch(error => {
      if (descriptor === current) toast(errorMessage(error), true);
    });
  }
}
