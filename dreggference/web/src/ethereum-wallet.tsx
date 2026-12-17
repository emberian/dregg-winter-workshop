import { createSignal, For, Index, onCleanup, onMount, Show } from "solid-js";
import { render } from "solid-js/web";
import { sha256 } from "@noble/hashes/sha2.js";
import { SessionContacts } from "./contacts";
import { bytesToBase64Url, bytesToHex, formatUnits, hexToBytes, randomBytes, textBytes } from "./encoding";
import { createEvmWalletScanner, type discoverWalletEvmPayments, evmMemoHash } from "./evm-discovery";
import { inserted, readEvmHeader, type Provider } from "./evm-snapshot";
import { evmLogPages } from "./evm-spent";
import { SCAN_ADDRESS } from "./evm-scan-memo";
import { selectEvmPayment } from "./evm-select";
import { buildEvmSpend, checkExitPDeployment, type EvmRecipient, type EvmSpendDeployment } from "./evm-wallet-spend";
import { readSepoliaActivity, type SepoliaActivity } from "./ethereum-activity";
import { ethDeployment } from "./buyer/eth-pins";
import type { VaultWasm, WalletDescriptor } from "./vault";

type Session = { vault: VaultWasm; descriptor: WalletDescriptor };
type Controls = {
  unlock: (kind: "create" | "existing" | "demo") => Promise<void>;
  lock: () => void;
  demo?: boolean;
};
type BrowserWallet = Provider & {
  on?(name: string, fn: () => void): void;
  removeListener?(name: string, fn: () => void): void;
};
type Deployment = EvmSpendDeployment & {
  deploymentBlock: number; poolId: string; deploymentHash: string;
};
type Payment = Awaited<ReturnType<typeof discoverWalletEvmPayments>>[number];
type Action = "deposit" | "send" | "withdraw" | "publish";
type Review = {
  action: Action; amount: bigint; sender: string; session: Session;
  payment?: Payment; additional?: Payment; recipients?: EvmRecipient[]; scan?: boolean; exitP?: true;
};
const SEPOLIA = 11155111;
const ANVIL = 31337;
const isLocal = ["localhost", "127.0.0.1", "[::1]"].includes(location.hostname);
const hex = (b: Uint8Array) => "0x" + bytesToHex(b);
const word = (n: bigint) => n.toString(16).padStart(64, "0");
const quantity = (n: bigint | number) => "0x" + n.toString(16);
const topic = (name: string) => hex(evmMemoHash(textBytes(name)));
const selector = (name: string) => topic(name).slice(0, 10);
const ether = (n: bigint) => formatUnits(n, 18) + " ETH";
const short = (s: string) => s.slice(0, 10) + "…" + s.slice(-6);
const message = (e: unknown) => e instanceof Error ? e.message : "Ethereum wallet request failed.";
const provider = () => (window as Window & { ethereum?: BrowserWallet }).ethereum;

function checkedHex(value: unknown, n?: number): string {
  if (typeof value !== "string" || !/^0x[0-9a-f]+$/i.test(value) || (n && value.length !== 2 + 2 * n))
    throw new Error("Invalid Ethereum address, hash or RPC value.");
  return value.toLowerCase();
}

function parseEth(raw: string) {
  const m = raw.trim().match(/^(\d+)(?:\.(\d{1,18}))?$/);
  if (!m) throw new Error("Enter an ETH amount with up to 18 decimal places.");
  const wei = BigInt(m[1]! + (m[2] ?? "").padEnd(18, "0"));
  if (wei <= 0n || wei >= 1n << 128n) throw new Error("Enter a positive amount within the vault limit.");
  return wei;
}

// Pin the entire deployment including every linked proof contract.
// User-supplied vaults remain read-only in the Lab.
async function loadDeployment(): Promise<Deployment> {
  const response = await fetch("/ethereum-deployment.json", { cache: "no-store", redirect: "error" });
  if (!response.ok) throw new Error("No Ethereum vault is configured for this site.");
  const raw = new Uint8Array(await response.arrayBuffer());
  const expected = import.meta.env.VITE_ETHEREUM_DEPLOYMENT_SHA256;
  let d: Deployment;
  try { d = JSON.parse(new TextDecoder().decode(raw)); }
  catch { throw new Error("No Ethereum deployment record is available."); }
  const local = isLocal && d.chainId === ANVIL;
  if (!local && d.chainId !== SEPOLIA) throw new Error("This release requires Sepolia.");
  if (bytesToHex(sha256(raw)) !== expected)
    throw new Error("The deployment record does not match this wallet release.");
  if (d.atomicPublication !== undefined && (!local || d.atomicPublication !== true))
    throw new Error("Unsupported root publication mode.");
  if (d.profile !== "DWWP3S03" || d.rate !== 8) throw new Error("This wallet requires the rate-8 S03 deployment.");
  if (!Number.isSafeInteger(d.deploymentBlock) || d.deploymentBlock < 0 || !Array.isArray(d.contracts))
    throw new Error("Incomplete Ethereum deployment record.");
  if (d.exitP !== undefined) checkExitPDeployment(d);
  for (const id of [d.scope, d.spendVkDigest, d.poolId]) checkedHex(id, 32);
  const contracts = new Map(d.contracts.map(c => [c.name, c]));
  for (const name of ["ring", "transcript", "merkle", "fold", "constraints", "pcs", "regular",
    "book", "ordinary", "air", "router", "bootstrap", "vault"]) {
    if (!contracts.has(name)) throw new Error("Missing code hash for " + name + ".");
  }
  if (contracts.size !== d.contracts.length || contracts.get("vault")?.address !== checkedHex(d.vault, 20)
      || contracts.get("router")?.address !== checkedHex(d.verifier, 20))
    throw new Error("The deployment record has inconsistent addresses.");
  return d;
}

const rpc = (p: Provider, method: string, ...params: unknown[]) => p.request({ method, params });
const chain = async (p: Provider) => BigInt(checkedHex(await rpc(p, "eth_chainId")));
async function account(p: Provider) {
  const accounts = await rpc(p, "eth_accounts");
  if (!Array.isArray(accounts)) throw new Error("Could not read your Ethereum account.");
  return accounts.length ? checkedHex(accounts[0], 20) : "";
}

// A forwarded smart-account deposit hides the salt in an internal call.
// Recovery only has standard RPC transaction inputs, not execution traces.
const directAccount = async (p: Provider, address: string) =>
  await rpc(p, "eth_getCode", address, "latest") === "0x";

async function inspect(p: Provider, d: Deployment, discover: ReturnType<typeof createEvmWalletScanner>, session?: Session, previous: Payment[] = []) {
  const first = BigInt(d.deploymentBlock);
  const { status, stable } = await readEvmHeader(p, d.vault, first, d.chainId === SEPOLIA ? d : undefined);
  if (BigInt(status.chainId) !== BigInt(d.chainId) || status.scope !== d.scope)
    throw new Error("The vault scope or chain changed.");
  const deploymentBlock = await rpc(p, "eth_getBlockByNumber", quantity(first), false) as {hash: unknown} | null;
  if (checkedHex(deploymentBlock?.hash, 32) !== checkedHex(d.deploymentHash, 32))
    throw new Error("The vault deployment block changed.");
  const view = async (signature: string, args = "") =>
    checkedHex(await rpc(p, "eth_call", { to: d.vault, data: selector(signature) + args }, status.block), 32);
  if (!status.sepoliaPins && (await view("proofVerifier()") !== "0x" + word(BigInt(d.verifier))
      || await view("spendVkDigest()") !== d.spendVkDigest || BigInt(await view("MAX_LEAVES()")) !== 4n ** 16n))
    throw new Error("The vault configuration differs from its deployment record.");
  if (await view("poolId()") !== d.poolId) throw new Error("Wrong pool ID.");
  await Promise.all(d.contracts.map(async c => {
    const code = checkedHex(await rpc(p, "eth_getCode", checkedHex(c.address, 20), status.block));
    if (hex(evmMemoHash(hexToBytes(code))) !== checkedHex(c.runtimeHash, 32))
      throw new Error("Contract code changed at " + c.name + ".");
  }));
  const liability = BigInt(await view("vaultLiability(bytes32)", word(0n)));
  let payments: Payment[] = [];
  if (session) {
    if (hex(await session.vault.evmProgramKey()) !== d.spendVkDigest)
      throw new Error("This wallet’s proof key differs from the Ethereum vault’s key.");
    // Discovery must read the same block as the code and key checks even if
    // another block arrives. Keep the reader's chain and hash checks live.
    const pinned: Provider = { request: q => q.method === "eth_blockNumber"
      ? Promise.resolve(status.block) : p.request(q) };
    payments = await discover(pinned, session.vault, d.vault, d.verifier, first, liability, previous);
    if (payments.some(({ snapshot: s }) => s.hash !== status.hash || s.current !== status.current || s.scope !== d.scope
      || s.chainId !== status.chainId || s.to !== d.vault))
      throw new Error("The Ethereum snapshot changed. Scan again.");
  }
  await stable();
  return { status, liability, payments };
}

type Scan = Awaited<ReturnType<typeof inspect>>;
const isEth = (payment: Payment) => payment.note.asset.every(b => b === 0);
const ethNotes = (scan?: Scan) => scan?.payments.filter(p => isEth(p) && p.note.amount > 0n) ?? [];
const balance = (scan?: Scan) => ethNotes(scan).reduce((sum, { note }) => sum + note.amount, 0n);
const leaf = (p: Payment) => p.snapshot.indices[0];

async function prepare(review: Review, d: Deployment, fresh: Scan) {
  const { action, amount, session, sender } = review;
  if (action === "deposit") {
    const note = { amount, ownerRoot: session.descriptor.ownerRoot, salt: randomBytes(24) };
    const commitment = hex(await session.vault.evmCommitment(new Uint8Array(32), note));
    const data = selector("depositEthAndCommit(bytes32,bytes32,bytes24)") +
      bytesToHex(note.ownerRoot) + word(0n) + bytesToHex(note.salt).padEnd(64, "0");
    return { to: d.vault, data, value: quantity(amount), match: [
      topic("ShieldedDeposit(bytes32,uint128,uint32,bytes32)"), "0x" + word(0n), "", commitment,
    ] };
  }
  if (action === "publish") {
    if (fresh.status.count === fresh.status.total) throw new Error("The root is already current. Refresh your notes.");
    return { to: d.vault, data: selector("commitRoot()"), value: "0x0",
      match: [topic("RootCommitted(uint64,bytes32,uint64)")] };
  }
  const refind = (original: Payment) => {
    const payment = ethNotes(fresh).find(p => leaf(p) === leaf(original)
      && hex(p.note.commitment) === hex(original.note.commitment));
    if (!payment) throw new Error("A selected note is no longer available. Refresh your notes.");
    return payment;
  };
  const destination = review.recipients ? { recipients: review.recipients, scan: !!review.scan }
    : { address: sender, withdrawal: amount, scan: !!review.scan, ...(review.exitP ? { exitP: d } : {}) };
  const { data, digest } = await buildEvmSpend(session.vault, session.descriptor,
    refind(review.payment!), destination, d.spendVkDigest, review.additional && refind(review.additional));
  return { to: d.verifier, data, value: "0x0", match: [topic("Delivery(bytes32,bytes32,bytes)"), digest] };
}

// Save only public receipt identifiers across reloads. Record the attempt
// before invoking the provider, which can broadcast and lose its reply.
type Pending = {
  action: Action; from: string; to: string; hash: string; match: string[]; block: string;
  value: string; included?: string;
};
const pendingKey = (d: Deployment, s: Session) =>
  "dreggfi.ethereum." + d.chainId + "." + d.vault + "." + bytesToHex(sha256(s.descriptor.ownerRoot));
function recover(d: Deployment, key: string): Pending | undefined {
  const raw = sessionStorage.getItem(key);
  if (!raw) return;
  const tx: Pending = JSON.parse(raw);
  if (tx.hash) checkedHex(tx.hash, 32);
  checkedHex(tx.from, 20);
  checkedHex(tx.value);
  if (tx.included) checkedHex(tx.included, 32);
  if ((tx.to !== d.vault && tx.to !== d.verifier) || !Object.hasOwn(labels, tx.action)
      || BigInt(checkedHex(tx.block)) < BigInt(d.deploymentBlock) || !Array.isArray(tx.match) || !tx.match[0])
    throw new Error("Unknown pending transaction.");
  for (const t of tx.match) if (t) checkedHex(t, 32);
  return tx;
}

function matches(tx: Pending, log: { address: string; topics: string[]; data: string; removed?: boolean }) {
  return !log.removed && checkedHex(log.address, 20) === tx.to &&
    tx.match.every((t, i) => !t || checkedHex(log.topics[i], 32) === t) &&
    (tx.action !== "deposit" || checkedHex(log.data, 32) === "0x" + word(BigInt(tx.value)));
}

// A lost provider reply may still have resulted in a public effect. Search
// by event kind, then compare the unique commitment or spend digest locally.
async function findHash(p: Provider, tx: Pending) {
  if (tx.hash || tx.action === "publish") return tx.hash;
  const block = checkedHex(await rpc(p, "eth_blockNumber"));
  for await (const logs of evmLogPages(p, tx.to, [tx.match[0]!], BigInt(tx.block), block)) {
    const event = logs.find(log => matches(tx, log));
    if (event) return checkedHex(event.transactionHash, 32);
  }
}

async function receipt(p: Provider, tx: Pending, d: Deployment) {
  const hash = await findHash(p, tx);
  if (!hash) return;
  const r = await rpc(p, "eth_getTransactionReceipt", hash) as {
    status: string; transactionHash: string; from: string; to: string; blockNumber: string; blockHash: string;
    logs: { address: string; topics: string[]; data: string; removed?: boolean }[];
  } | null;
  if (!r) return;
  if (checkedHex(r.transactionHash, 32) !== hash || checkedHex(r.from, 20) !== tx.from
      || checkedHex(r.to, 20) !== tx.to || !["0x0", "0x1"].includes(r.status))
    throw new Error("The receipt does not match the submitted transaction.");
  const event = r.logs.find(l => matches(tx, l));
  if (r.status === "0x1" && !event)
    throw new Error("The receipt is missing the expected Dregg event. Check it before retrying.");
  if (d.atomicPublication && tx.to === d.verifier && r.status === "0x1" && event) {
    // The compact cash-out has no leaves. Ordinary sends and payouts with
    // change publish all three insertions before emitting Delivery.
    const cash = tx.action === "withdraw" && event.data.length === 2 + 416*2;
    checkedHex(event.data, cash ? 416 : 6816);
    const events = (kind: string) => r.logs.filter(l => !l.removed &&
      checkedHex(l.address,20) === d.vault && l.topics[0] === kind);
    const leaves = events(inserted), roots = events(topic("RootCommitted(uint64,bytes32,uint64)"));
    if (cash ? leaves.length || roots.length :
        leaves.length !== 3 || roots.length !== 1 ||
        BigInt(checkedHex(roots[0]!.topics[1],32)) !== BigInt(checkedHex(leaves[2]!.topics[1],32))+1n)
      throw new Error("The receipt lacks the expected root publication. Refresh before retrying.");
  }
  const block = BigInt(checkedHex(r.blockNumber));
  const header = await rpc(p, "eth_getBlockByNumber", quantity(block), false) as { hash: unknown } | null;
  const included = checkedHex(r.blockHash, 32);
  if (block < BigInt(tx.block) || checkedHex(header?.hash, 32) !== included)
    throw new Error("The receipt block changed. Refresh before retrying.");
  return { hash, block, included, success: r.status === "0x1" };
}

type Props = { session: () => Session | undefined; controls?: Controls | undefined };
const labels = { deposit: "Deposit", send: "Send", withdraw: "Withdraw", publish: "Publish root" };

function EthCoin() {
  return <svg class="eth-coin" viewBox="0 0 32 32" aria-hidden="true">
    <circle cx="16" cy="16" r="16" fill="#435cc5"/>
    <path fill="white" d="M16 4 9 16l7 4 7-4zM9 17.5 16 28l7-10.5-7 4z"/>
    <path fill="#afc3ff" d="M16 4v16l7-4zM16 21.5V28l7-10.5z"/>
    <path fill="#fff" opacity=".22" d="M1 15a15 15 0 0 1 30 0q-15 6-30 0"/>
  </svg>;
}

// Public activity is independent of the provider and never used for balances.
function RecentSepolia() {
  const [rows, setRows] = createSignal<SepoliaActivity>();
  const [notice, setNotice] = createSignal("Reading public calls…");
  const controller = new AbortController();
  onMount(async () => {
    try {
      const data = await readSepoliaActivity(controller.signal);
      if (controller.signal.aborted) return;
      setRows(data);
      setNotice(data.partial ? "Still checking receipts." : "No calls in these blocks.");
    } catch {
      if (!controller.signal.aborted) setNotice("Sepolia history unavailable.");
    }
  });
  onCleanup(() => controller.abort());
  return <section class="eth-history">
    <header><h2>Recent contract activity</h2><a href="#activity/ethereum">View all →</a></header>
    <Show when={rows()?.transactions.length} fallback={<p role="status">{notice()}</p>}>
      <table>
        <thead><tr><th>Call</th><th>Block</th><th>Status</th><th>Transaction</th></tr></thead>
        <tbody><For each={rows()?.transactions.slice(0,6)}>{tx =>
          <tr><td>{tx.name}</td><td>{tx.block.toLocaleString()}</td>
            <td>{tx.block <= (rows()?.safe ?? -1) ? "Safe" : "Included"}</td>
            <td><a href={"#activity/ethereum/" + tx.hash} title={tx.hash}><code>{short(tx.hash)}</code> →</a></td></tr>
        }</For></tbody>
      </table>
    </Show>
    <footer><p>{rows()?.partial ? "Partial Sepolia history" : "Successful public calls on Sepolia"}</p><a href="#image/sepolia">Trace a sample payment →</a></footer>
  </section>;
}

export function EthereumWallet(props: Props) {
  const p = provider();
  let discover = createEvmWalletScanner();
  const [session, setSession] = createSignal(props.session());
  const [deployment, setDeployment] = createSignal<Deployment>();
  const [unavailable, setUnavailable] = createSignal("");
  const [busy, setBusy] = createSignal("");
  const [error, setError] = createSignal("");
  const [result, setResult] = createSignal("");
  const [hash, setHash] = createSignal("");
  const [pending, setPending] = createSignal<Pending>();
  const [brokenRecord, setBrokenRecord] = createSignal(false);
  const [wrongNetwork, setWrongNetwork] = createSignal(false);
  const [scan, setScan] = createSignal<Scan>();
  const [sender, setSender] = createSignal("");
  const [direct, setDirect] = createSignal(false);
  const [funds, setFunds] = createSignal<bigint>();
  const [action, setAction] = createSignal<Action>();
  const [review, setReview] = createSignal<Review>();
  const [index, setIndex] = createSignal(-1);
  const [secondIndex, setSecondIndex] = createSignal(-1);
  const [amount, setAmount] = createSignal("");
  const [recipients, setRecipients] = createSignal([{code:"", amount:""}]);
  const [scanChange, setScanChange] = createSignal(true);
  const [exitP, setExitP] = createSignal(false);
  const [copied, setCopied] = createSignal(false);
  const notes = () => ethNotes(scan());
  const selected = () => notes().find(item => leaf(item) === index());
  const second = () => notes().find(item => leaf(item) === secondIndex());
  const selectedTotal = () => (selected()?.note.amount ?? 0n) + (second()?.note.amount ?? 0n);
  const canExitP = () => {
    if (!deployment()?.exitP || !selected() || secondIndex() >= 0) return false;
    try { return !amount().trim() || parseEth(amount()) === selectedTotal(); }
    catch { return false; }
  };
  const change = (r: Review) => r.payment ? r.payment.note.amount + (r.additional?.note.amount ?? 0n) - r.amount : 0n;
  const chainId = () => deployment()?.chainId ?? SEPOLIA;
  const sepolia = () => chainId() === SEPOLIA;
  const network = () => sepolia() ? "Ethereum Sepolia" : "Local Anvil";
  const disabled = () => !!busy() || !!pending() || brokenRecord() || !sender() || !direct() || !session() || !scan();
  const ready = () => !!session() && !!scan();
  const needsRoot = () => {
    const s = scan()?.status;
    return s && s.count < s.total;
  };
  let revision = 0, disposed = false, reload = false;
  function reset() {
    setReview(undefined);
    setAction(undefined);
    setExitP(false);
    setAmount("");
    setRecipients([{code:"", amount:""}]);
    setError("");
    setCopied(false);
  }
  function changed() {
    discover = createEvmWalletScanner();
    revision++;
    reset();
    setHash("");
    setResult("");
    setPending(undefined);
    setBrokenRecord(false);
    setScan(undefined);
    setFunds(undefined);
    setSender("");
    if (busy()) reload = true;
    else refresh();
  }
  async function run(label: string, body: (live: () => boolean) => Promise<void>) {
    if (disposed || busy()) return;
    const id = revision;
    const live = () => id === revision && !disposed;
    setBusy(label);
    setError("");
    try { await body(live); }
    catch (e) { if (live()) setError(message(e)); }
    finally {
      setBusy("");
      if (reload && !disposed) { reload = false; refresh(); }
    }
  }
  async function read(live: () => boolean) {
    const previous = scan()?.payments;
    setScan(undefined);
    setFunds(undefined);
    setSender("");
    let d = deployment();
    if (!d) {
      try { d = await loadDeployment(); setDeployment(d); setUnavailable(""); }
      catch (e) { setUnavailable(message(e)); }
    }
    if (!p || !live()) return;
    const wrong = await chain(p) !== BigInt(chainId());
    if (!live()) return;
    setWrongNetwork(wrong);
    if (wrong) return;
    const address = await account(p);
    const value = address ? BigInt(checkedHex(await rpc(p, "eth_getBalance", address, "latest"))) : undefined;
    const plain = address ? await directAccount(p, address) : false;
    if (!live()) return;
    setDirect(plain);
    setSender(address);
    setFunds(value);
    if (!d) return;
    const s = session();
    let tx: Pending | undefined;
    try { tx = s && recover(d, pendingKey(d, s)); setBrokenRecord(false); }
    catch { setBrokenRecord(true); }
    setPending(tx);
    if (tx) {
      setHash(tx.hash);
      setResult("");
      try { await check(d, tx, live); }
      catch (e) { if (live()) setError(message(e)); }
    }
    const snapshot = await inspect(p, d, discover, s, previous);
    if (live() && s?.descriptor === props.session()?.descriptor) setScan(snapshot);
  }
  function refresh() {
    if (busy()) return;
    reset();
    void run("Reading Ethereum…", read);
  }
  function unlock(kind: "existing" | "create" | "demo") {
    void run("Waiting for passkey…", async live => {
      await props.controls?.unlock(kind);
      if (!live()) return;
      const s = props.session();
      if (!s) throw new Error("Wallet remains locked. Try your original passkey.");
      setSession(s);
      setBusy("Scanning Ethereum…");
      await read(live);
    });
  }
  function clearSession() {
    if (!session()) return;
    setSession(undefined);
    changed();
  }
  function lock() {
    props.controls?.lock();
    clearSession();
  }
  function connect() {
    void run("Check your browser wallet…", async live => {
      if (wrongNetwork()) await rpc(p!, "wallet_switchEthereumChain", { chainId: quantity(chainId()) });
      else await rpc(p!, "eth_requestAccounts");
      if (live()) await read(live);
    });
  }
  const events = ["chainChanged", "accountsChanged", "disconnect"];
  onMount(() => {
    const bridge = window.cipherclerk;
    if (bridge) {
      onCleanup(bridge.on("lock", clearSession));
      onCleanup(bridge.on("unlock", () => {
        const next = props.session();
        if (next?.descriptor === session()?.descriptor) return;
        setSession(next);
        changed();
      }));
    }
    for (const e of events) p?.on?.(e, changed);
    refresh();
  });
  onCleanup(() => {
    disposed = true;
    for (const e of events) p?.removeListener?.(e, changed);
  });

  function start(kind: Action) {
    if (disabled()) return;
    reset();
    setResult("");
    setHash("");
    setSecondIndex(-1);
    setScanChange(true);
    setIndex(kind !== "send" && notes()[0] ? leaf(notes()[0]!) : -1);
    setAction(kind);
    if (kind === "publish") void preview();
  }
  async function preview() {
    if (disabled()) return;
    await run("Checking payment…", async live => {
      const s = session()!, kind = action()!;
      const item: Review = { action: kind, sender: sender(), session: s, amount: 0n };
      if (kind === "deposit") {
        item.amount = parseEth(amount());
        if (item.amount >= funds()!) throw new Error("Leave some ETH in the public account for gas.");
      }
      if (kind === "send" || kind === "withdraw") {
        const targets = kind === "send" ? recipients().map(row => ({
          code: row.code.trim(), amount: parseEth(row.amount),
        })) : [];
        const requested = kind === "send" ? targets.reduce((n,t) => n+t.amount,0n)
          : amount().trim() ? parseEth(amount()) : undefined;
        const [payment,other] = kind === "send" && index() < 0
          ? selectEvmPayment(notes(),requested!,targets.length === 3,index() === -2) : [selected(),second()];
        if (!payment) throw new Error("Select a note to spend.");
        item.payment = payment;
        if (other || secondIndex() >= 0) {
          if (!other || leaf(other) === leaf(payment)) throw new Error("Choose a different second note.");
          item.additional = other;
        }
        const total = payment.note.amount + (other?.note.amount ?? 0n);
        if (total >= 1n << 128n) throw new Error("The combined amount exceeds the vault limit.");
        item.amount = requested ?? total;
        if (item.amount > total) throw new Error("The amount exceeds the selected balance.");
        if (kind === "withdraw" && item.amount < total) item.scan = scanChange();
        if (kind === "withdraw" && exitP()) {
          if (!canExitP()) throw new Error("ExitP requires a full withdrawal from one ETH note.");
          item.exitP = true;
        }
        if (kind === "send") {
          if (targets.length === 3 && item.amount !== total)
            throw new Error("Three recipients need an exact total. Leave a slot for change or adjust the amounts.");
          item.scan = targets[0]!.code.startsWith(SCAN_ADDRESS);
          const prefix = SCAN_ADDRESS + dScope() + ":";
          item.recipients = [];
          for (const {code,amount} of targets) {
            if (code.startsWith(SCAN_ADDRESS) !== item.scan)
              throw new Error("Use scan codes for everyone or standard descriptors for everyone.");
            if (item.scan && !code.startsWith(prefix)) throw new Error("This receiving code belongs to a different pool.");
            try {
              const target = new SessionContacts().recipient("", item.scan ? code.slice(prefix.length) : code);
              const descriptor = await s.vault.validateDescriptor(target.raw);
              item.recipients.push({descriptor,amount});
            } catch { throw new Error("Paste the complete Dregg descriptor from each recipient’s wallet."); }
          }
          if (new Set(item.recipients.map(r => hex(r.descriptor.ownerRoot))).size !== targets.length)
            throw new Error("Combine payments to the same recipient into one amount.");
        }
      }
      if (live()) setReview(item);
    });
  }
  async function check(d: Deployment, tx: Pending, live: () => boolean) {
    const status = await receipt(p!, tx, d);
    if (!status || !live() || await chain(p!) !== BigInt(d.chainId) || !live()) return false;
    // Keep the public reference until the next operation. A later scan can
    // then detect a transaction which disappeared in a chain reorganization.
    const key = pendingKey(d, session()!);
    if (recover(d, key)?.hash !== tx.hash) return false;
    sessionStorage.setItem(key, JSON.stringify({ ...tx, hash: status.hash, included: status.included }));
    setHash(status.hash);
    setPending(undefined);
    const label = labels[tx.action] + (status.success ? " included" : " reverted");
    setResult(label + " in block " + status.block + ".");
    return true;
  }
  function forget() {
    const d = deployment()!;
    if (window.confirm("Have you checked the transaction in your browser wallet? Clearing this reminder cannot cancel a transaction.")) {
      try { sessionStorage.removeItem(pendingKey(d, session()!)); }
      catch { setError("Allow storage for this tab before submitting a transaction."); return; }
      setPending(undefined);
      setBrokenRecord(false);
      setResult("");
      setHash("");
      refresh();
    }
  }
  async function submit() {
    const item = review(), d = deployment();
    if (!item || !d || disabled() || !p) return;
    await run("Checking the vault…", async live => {
      const current = () => live() && p === provider() && item.session.descriptor === props.session()?.descriptor;
      const verify = async () => {
        if (!await directAccount(p, item.sender) || await account(p) !== item.sender ||
          await chain(p) !== BigInt(d.chainId) || !current())
          throw new Error("Account or chain changed. Refresh and review again.");
      };
      await verify();
      const fresh = await inspect(p, d, discover, item.session, scan()?.payments);
      if (!current()) return;
      if (item.payment) setBusy("Building the proof in this browser…");
      const { to, data, value, match } = await prepare(item, d, fresh);
      const key = pendingKey(d, item.session);
      const prior = recover(d, key);
      if (prior && (!prior.included || (await receipt(p, prior, d))?.included !== prior.included))
        throw new Error("Refresh to check the previous transaction before continuing.");
      await verify();
      const from = item.sender;
      const tx = { action: item.action, from, to, value, hash: "", match, block: fresh.status.block };
      sessionStorage.setItem(key, JSON.stringify(tx));
      setPending(tx);
      setBusy("Approve in your Ethereum wallet…");
      try {
        const txid = await rpc(p, "eth_sendTransaction", { from, to, data, value, chainId: quantity(d.chainId) });
        tx.hash = checkedHex(txid, 32);
        sessionStorage.setItem(key, JSON.stringify(tx));
        if (!current()) return;
        setPending({ ...tx });
        setHash(tx.hash);
      } catch (e) {
        if ((e as { code?: number })?.code === 4001) {
          if (item.payment) throw new Error("Gas approval declined. Refresh to check the shared spend proof before retrying.");
          sessionStorage.removeItem(key);
          setPending(undefined);
          throw new Error("Transaction declined.");
        }
        throw new Error("No confirmed reply. Check your Ethereum wallet before retrying.");
      } finally {
        if (current()) reset();
      }
      setBusy("Waiting for a receipt…");
      for (let i = 0; i < 15 && current(); i++) {
        if (await check(d, tx, current)) {
          setBusy("Refreshing balances…");
          await read(current);
          return;
        }
        await new Promise(resolve => setTimeout(resolve, 2000));
      }
    });
  }

  function external(kind: "address" | "tx" | "block", id: string) {
    return sepolia() ? "https://sepolia.etherscan.io/" + kind + "/" + id : undefined;
  }
  const dScope = () => deployment()?.scope ?? "";
  function scanAddress() {
    return SCAN_ADDRESS + dScope() + ":" + bytesToBase64Url(session()!.descriptor.raw);
  }
  function receive() {
    return session() ? "dreggfi5:" + bytesToBase64Url(session()!.descriptor.raw) : "";
  }
  async function copy() {
    const local = !!deployment();
    try { await navigator.clipboard.writeText(local ? scanAddress() : receive()); setCopied(true); }
    catch {
      document.querySelector<HTMLTextAreaElement>(local ? "#eth-scan-code" : "#eth-descriptor")?.select();
      setError("Copy the selected receiving code manually.");
    }
  }

  return <div class="eth-wallet">
    <header>
      <div><h1>Portfolio</h1>
        <div class="eth-chain"><EthCoin/>{network()} <a href="#wallet">Open Solana wallet →</a></div>
        <p>Use test ETH and a dedicated test passkey.</p>
      </div>
      <div class="eth-row">
        <Show when={session()} fallback={<Show when={props.controls}>
          <button id="eth-create" disabled={!!busy()} onClick={() => unlock("create")}>Create wallet</button>
          <button id="eth-unlock" disabled={!!busy()} class="eth-primary" onClick={() => unlock("existing")}>
            <svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.75" aria-hidden="true"><circle cx="8" cy="12" r="5"/><path d="M13 12h9m-2 0v4m-4-4v3"/></svg>
            Unlock with passkey
          </button>
          <Show when={props.controls?.demo}>
            <button onClick={() => unlock("demo")} disabled={!!busy()}>Temporary wallet</button>
          </Show>
        </Show>}>{s => <>
          <code>{short(hex(s().descriptor.ownerRoot))}</code>
          <Show when={props.controls}><button id="eth-lock" onClick={lock}>Lock</button></Show>
        </>}</Show>
      </div>
    </header>
    <div class="eth-grid">
      <div class="eth-stack">
        <section>
          <header><h2>Vault balances</h2>
            <Show when={p}><button id="eth-refresh" disabled={!!busy()} onClick={refresh}>Refresh</button></Show>
          </header>
          <div class="eth-amount">
            <EthCoin/>
            <div><strong>ETH</strong><p>{ready() ? notes().length + (notes().length === 1 ? " note" : " notes") : "Dregg vault"}</p></div>
            <strong id="eth-balance">{ready() ? ether(balance(scan())) : "—"}</strong>
          </div>
          <For each={scan()?.payments.filter(item => !isEth(item))}>{({ note }) =>
            <p>{note.amount.toString()} base units · Asset <code>{hex(note.asset)}</code></p>
          }</For>
          <Show when={ready()} fallback={<p>{session() ? "Connect to the vault to find your deposits and payments." : "Unlock your passkey to find your deposits and payments."}</p>}>
            <p>Balances include published deliveries and direct ETH deposits. Deposits forwarded by other contracts may be missing.</p>
            <Show when={notes().length}>
              <details>
                <summary>Unspent notes</summary>
                <For each={notes()}>{item =>
                  <div class="eth-note">
                    <header><strong>{ether(item.note.amount)}</strong>
                      <p>{item.note.slot === -1 ? "Deposit" : "Delivery"} · Leaf {leaf(item)}</p>
                    </header>
                    <code>{hex(item.note.commitment)}</code>
                  </div>
                }</For>
              </details>
            </Show>
            <div class="eth-row">
              <button id="eth-deposit" disabled={disabled()} onClick={() => start("deposit")}>Deposit</button>
              <button id="eth-send" disabled={disabled() || !notes().length} onClick={() => start("send")}>Send</button>
              <button id="eth-withdraw" disabled={disabled() || !notes().length} onClick={() => start("withdraw")}>Withdraw</button>
            </div>
            <Show when={!sender()}><p><a href="#eth-connect" onClick={e => {
              e.preventDefault(); document.getElementById("eth-connect")?.focus();
            }}>Connect your public account</a> to pay gas.</p></Show>
          </Show>
          <Show when={needsRoot()}>
            <p>Only published notes count toward your balance. Publish the root to make pending payments and change available.</p>
            <button id="eth-publish" disabled={disabled()} onClick={() => start("publish")}>Publish root</button>
          </Show>
          <Show when={action()}>{kind =>
            <div class="eth-edit">
              <header><h2>{labels[kind()]}{kind() === "publish" ? "" : " ETH"}</h2>
                <button disabled={!!busy()} onClick={reset}>Cancel</button></header>
              <Show when={review()} fallback={
                <form onSubmit={e => { e.preventDefault(); void preview(); }}>
                  <Show when={kind() !== "deposit"}>
                    <label>Spend from
                      <select id="eth-note" onChange={e => { setIndex(Number(e.currentTarget.value)); setSecondIndex(-1); setExitP(false); }}>
                        <Show when={kind() === "send"}>
                          <option value="-1">Automatic · up to two notes</option>
                          <Show when={notes().length > 1}>
                            <option value="-2">Combine two notes if possible</option>
                          </Show>
                        </Show>
                        <For each={notes()}>{item =>
                          <option value={leaf(item)}>{ether(item.note.amount)} · Leaf {leaf(item)}</option>
                        }</For>
                      </select>
                    </label>
                    <Show when={kind() === "send" && index() === -1}>
                      <p>{index() === -2
                        ? "Combining receipts may reduce future withdrawals. Review both notes and your change before paying."
                        : "Use one note if possible, then minimize change. You’ll review the selection before paying."}</p>
                    </Show>
                    <Show when={index() >= 0 && notes().length > 1}>
                      <label>Second note (optional)
                        <select id="eth-note-extra" value={String(secondIndex())}
                          onChange={e => { setSecondIndex(Number(e.currentTarget.value)); setExitP(false); }}>
                          <option value="-1">Use one note</option>
                          <For each={notes().filter(p => leaf(p) !== index())}>{p =>
                            <option value={leaf(p)}>{ether(p.note.amount)} · Leaf {leaf(p)}</option>
                          }</For>
                        </select>
                      </label>
                      <p id="eth-selected-total">{ether(selectedTotal())} selected</p>
                    </Show>
                  </Show>
                  <Show when={kind() === "send"} fallback={
                    <label>Amount in ETH
                      <input id="eth-amount" inputmode="decimal" required={kind() !== "withdraw"} autocomplete="off"
                        placeholder={kind() === "withdraw" ? "All selected ETH" : "0.00"}
                        maxlength="42" value={amount()} onInput={e => { setAmount(e.currentTarget.value); setExitP(false); }}/>
                    </label>
                  }>
                    <Index each={recipients()}>{(row,i) => {
                      const suffix = i ? "-" + (i+1) : "";
                      const edit = (value: Partial<ReturnType<typeof row>>) =>
                        setRecipients(rs => rs.map((r,j) => j === i ? {...r,...value} : r));
                      return <>
                        <label>Recipient {i+1} · Dregg descriptor or scan code
                          <textarea id={"eth-recipient"+suffix} required rows="2" autocomplete="off" spellcheck={false}
                            placeholder="dreggfi5:…" value={row().code} onInput={e => edit({code:e.currentTarget.value})}/>
                        </label>
                        <label>Amount in ETH
                          <input id={"eth-amount"+suffix} inputmode="decimal" required autocomplete="off" placeholder="0.00"
                            maxlength="42" value={row().amount} onInput={e => edit({amount:e.currentTarget.value})}/>
                        </label>
                        <Show when={i > 0}>
                          <button type="button" onClick={() => setRecipients(rs => rs.filter((_,j) => j !== i))}>Remove recipient {i+1}</button>
                        </Show>
                      </>;
                    }}</Index>
                    <Show when={recipients().length < 3}>
                      <button id="eth-add-recipient" type="button" onClick={() => setRecipients(rs => [...rs,{code:"",amount:""}])}>Add recipient</button>
                    </Show>
                    <Show when={recipients().length > 1}>
                      <p>Everyone is paid together. Use the same receiving format for everyone. Three recipients use every slot, so the amounts must spend the selected notes exactly.</p>
                    </Show>
                  </Show>
                  <Show when={kind() === "withdraw"}>
                    <p>Leave blank to withdraw the selected balance. A smaller withdrawal returns encrypted change {deployment()?.atomicPublication ? "in this transaction" : "after root publication"}.</p>
                    <Show when={canExitP()}>
                      <label class="eth-row">
                        <input id="eth-exitp" type="checkbox" checked={exitP()} onChange={e => setExitP(e.currentTarget.checked)}/>
                        Use the experimental ExitP proof for this full withdrawal
                      </label>
                    </Show>
                    <Show when={amount().trim()}>
                      <label>Delivery for any change
                        <select id="eth-change-mode" value={scanChange() ? "scan" : "standard"}
                          onChange={e => setScanChange(e.currentTarget.value === "scan")}>
                          <option value="scan">Local scan without routing hints</option>
                          <option value="standard">Standard for older wallets</option>
                        </select>
                      </label>
                    </Show>
                  </Show>
                  <button class="eth-primary" id="eth-review" type="submit" disabled={disabled()}>Review {labels[kind()].toLowerCase()}</button>
                </form>
              }>{item => <>
                <dl>
                  <dt>Network</dt><dd>{network()}</dd>
                  <Show when={item().amount > 0n}>
                    <dt>Amount</dt><dd>{ether(item().amount)}</dd>
                  </Show>
                  <dt>Gas payer</dt><dd><code>{item().sender}</code></dd>
                  <dt>Contract</dt><dd><code>{item().payment ? deployment()!.verifier : deployment()!.vault}</code></dd>
                  <Show when={deployment()?.exitP && kind() === "withdraw"}>
                    <dt>Withdrawal proof</dt><dd id="eth-reviewed-proof">{item().exitP ? "ExitP" : "S03"}</dd>
                  </Show>
                  <For each={item().recipients}>{(receiver,i) => <>
                    <dt>Recipient {i()+1}</dt><dd class="eth-review-recipient">{ether(receiver.amount)}<br/><code>{hex(receiver.descriptor.ownerRoot)}</code></dd>
                  </>}</For>
                  <Show when={item().recipients || change(item()) > 0n}>
                    <dt>Delivery</dt><dd id="eth-delivery-mode">{item().scan ? "Local scan without routing hints" : "Standard routing hints"}</dd>
                  </Show>
                  <Show when={item().payment}>{first => <>
                    <dt>Notes to spend</dt><dd>Leaf {leaf(first())}
                      <Show when={item().additional}>{extra => <> and leaf {leaf(extra())}</>}</Show>
                    </dd>
                    <dt>Your change</dt><dd id="eth-reviewed-change">{ether(change(item()))}</dd>
                  </>}</Show>
                </dl>
                <p>{{
                  deposit: "The deposit publishes your amount, Ethereum address and Dregg owner fingerprint together. Submit directly from your account. This wallet cannot recover deposits routed through smart wallets or batchers.",
                  send: "Confirm each owner fingerprint and amount. Your gas payer is public. The statement carries no amounts or owners. Each transfer proof is checked before release so that its bytes do not fix your notes, and the masking has been measured on this prover. It is not yet proved to hide them.",
                  withdraw: "The withdrawal amount and gas payer receiving it are public. Combining notes can make the total recognizable. The withdrawal proof is masked like a transfer, but it has no check before release and no measurement. Nothing yet shows that its bytes hide the rest of the spent note.",
                  publish: "Update the root for all pending notes. You pay only the network fee.",
                }[kind()]}</p>
                <Show when={item().recipients || change(item()) > 0n}>
                  <p id="eth-publication">{deployment()?.atomicPublication
                    ? "This transaction publishes the new notes and any change."
                    : "A second transaction publishes the new notes and any change."}</p>
                </Show>
                <Show when={(item().recipients || change(item()) > 0n) && !item().scan}>
                  <p>Someone who knows a descriptor can check for likely deliveries to it. Local scan codes omit those hints.</p>
                </Show>
                <Show when={item().scan}>
                  <p>This payment uses a visible scan format. Keep a scan-capable wallet to recover the notes. Older wallets cannot read them.</p>
                </Show>
                <Show when={item().payment}>
                  <p>Sharing the proof authorizes this spend. Anyone with the proof can submit it, even if you later decline the gas charge.</p>
                </Show>
                <p>{item().exitP ? "ExitP is experimental. The withdrawal proof has no established privacy guarantee."
                  : "S03 is experimental. Delivery is encrypted, but the payment proof has no established privacy guarantee."} Use test funds only.</p>
                <button class="eth-primary" id="eth-confirm" disabled={disabled()} onClick={submit}>
                  {item().payment ? "Authorize spend and open wallet" : "Open wallet to confirm"}
                </button>
              </>}</Show>
            </div>
          }</Show>
          <p id="eth-error" role="alert">{error()}</p>
          <p role="status" id="eth-result">{[result(), busy()].filter(Boolean).join(" ")}</p>
          <Show when={hash()}><a id="eth-tx" href={external("tx", hash())} target="_blank" rel="noreferrer"><code>{hash()}</code></a></Show>
          <Show when={(pending() || brokenRecord()) && !busy()}>
            <p>{brokenRecord() ? "The saved transaction record is unreadable." : "Outcome unknown."} Check your wallet history and refresh before sending another transaction.</p>
            <button onClick={forget}>Clear after checking</button>
          </Show>
        </section>
        <Show when={session()}>{s =>
          <section>
            <header><h2>Receive a Dregg payment</h2>
              <button id="eth-copy" onClick={copy}>{copied() ? "Copied" : deployment() ? "Copy scan code" : "Copy descriptor"}</button>
            </header>
            <Show when={deployment()}>
              <p>Share this {network()} pool code privately. It omits public routing hints. Recovery scans every encrypted slot and needs a scan-capable wallet. Confirm your owner fingerprint with the sender.</p>
              <textarea id="eth-scan-code" readonly aria-label="Ethereum local scan code" rows="2" value={scanAddress()} />
            </Show>
            <details open={!deployment()}>
              <summary>Standard descriptor for older wallets</summary>
              <p>Someone who knows this descriptor can check public routing hints for likely payments to you.</p>
              <textarea id="eth-descriptor" readonly aria-label="Ethereum Dregg descriptor" rows="2" value={receive()} />
            </details>
            <details>
              <summary>Owner fingerprint</summary>
              <code>{hex(s().descriptor.ownerRoot)}</code>
            </details>
          </section>
        }</Show>
        <Show when={deployment() && sepolia()}><RecentSepolia/></Show>
      </div>
      <div class="eth-stack">
        <section>
          <h2>Public Ethereum account</h2>
          <Show when={p} fallback={<p>Open this page in a browser with an Ethereum wallet and select {network()}. You can still use your passkey to copy a Dregg descriptor.</p>}>
            <Show when={sender()} fallback={<>
              <p>{wrongNetwork() ? "Select " + network() + " in your Ethereum wallet." :
                "Connect a browser wallet to fund deposits, pay gas and receive withdrawals."}</p>
              <button id="eth-connect" class="eth-primary" disabled={!!busy()} onClick={connect}>
                {wrongNetwork() ? "Switch to " + network() : "Connect Ethereum wallet"}
              </button>
            </>}>
              <strong id="eth-account-balance">{funds() === undefined ? "—" : ether(funds()!)}</strong>
              <a href={external("address", sender())} target="_blank" rel="noreferrer"><code>{sender()}</code></a>
              <p>{direct() ? "This account pays for deposits and gas. Withdrawals return here." :
                "Read only. Switch to a regular Ethereum account. This wallet cannot recover deposits forwarded by a smart account."}</p>
              <Show when={direct() && deployment()?.chainId === ethDeployment?.service.chain_id && ethDeployment}>
                <p><a id="eth-compute" href="#buy/ethereum">Open Compute</a> to pay from this public account.
                  Withdraw any notes you want to use first. Compute asks for a separate payment approval.</p>
              </Show>
            </Show>
          </Show>
        </section>
        <section>
          <h2>{network()} vault</h2>
          <Show when={unavailable()}><p>{unavailable()}</p></Show>
          <Show when={deployment()}>{d => <>
            <a href={external("address", d().vault)} target="_blank" rel="noreferrer"><code>{d().vault}</code></a>
            <Show when={scan()}>{state => <>
              <dl>
                <dt>Block</dt><dd>
                  <a href={external("block", BigInt(state().status.block).toString())} target="_blank" rel="noreferrer">{BigInt(state().status.block).toString()}</a>
                </dd>
                <dt>Published notes</dt><dd>{state().status.count.toString()} of {state().status.total.toString()}</dd>
                <dt>Total ETH owed</dt><dd>{ether(state().liability)}</dd>
              </dl>
              <details>
                <summary>Deployment and root</summary>
                <dl>
                  <dt>Verifier</dt><dd><code>{d().verifier}</code></dd>
                  <dt>Scope</dt><dd><code>{d().scope}</code></dd>
                  <dt>Spend key</dt><dd><code>{d().spendVkDigest}</code></dd>
                  <dt>Root</dt><dd><code>{state().status.current}</code></dd>
                </dl>
                <a href="/ethereum-deployment.json" target="_blank" rel="noreferrer">Deployment record ↗</a>
              </details>
            </>}</Show>
          </>}</Show>
          <p>The provider sees requests for public vault history. Your browser checks ownership and spent notes locally.</p>
          <div class="eth-tools"><a href="#lab/vault">Inspect a vault →</a>
            <a href="#lab/prover">Benchmark the prover →</a>
            <Show when={sepolia()}><a href="#ethereum">Ethereum explorer →</a></Show></div>
        </section>
      </div>
    </div>
  </div>;
}

export function mountEthereumWallet(root: HTMLElement, session: Props["session"] = () => undefined,
  controls?: Controls): () => void {
  return render(() => <EthereumWallet session={session} controls={controls}/>, root);
}
