// SPDX-License-Identifier: AGPL-3.0-or-later
// The user's wallet, through its Wallet Standard features alone: the extension where it is installed, and otherwise the same wallet
// in this page. `Ledger` is the wallet's own way of working the network. Here it asks the wallet for signatures and proofs, and the
// module without keys (`chain.ts`) for everything that needs none, so this page never holds a key.
import { getWallets } from "@wallet-standard/core";
import { createSignal } from "solid-js";
import walletStyle from "../wallet-ext/style.css?raw";
import type { Core } from "../wallet-ext/src/core";
import { installEmbedded } from "../wallet-ext/src/embedded";
import { type Crossing, type Entry, Ledger, type Overview, type Party } from "../wallet-ext/src/ledger";
import { inWorker } from "../wallet-ext/src/prover";
import { type SolanaSquaredWallet, WALLET_NAME } from "../wallet-ext/src/provider";
import type { Network } from "../wallet-ext/src/wallet";
import { encode, hex, unhex } from "../wallet-ext/src/wire";
import { type Chain, checker } from "./chain";
import { plainly, said } from "./format";
import walletModule from "./wasm/wallet.wasm?url";

export type Me = { address: string; publicKey: string };

/** What the wallet signs or proves, by the kind of request (`wallet-wasm/src/intent.rs`). */
async function approved(wallet: SolanaSquaredWallet, request: Record<string, unknown>): Promise<Record<string, unknown>> {
  const account = wallet.accounts[0], f = wallet.features;
  if (!account) throw new Error("The wallet is locked.");
  const [kind, body] = Object.entries(request)[0] as [string, never];
  const answer = kind === "shieldedSwap" ? await f["solanasquared:shielded"].swap({ account, ...body as object } as never)
    : kind === "shieldedExit" ? await f["solanasquared:shielded"].exit({ account, ...body as object, to: unhex((body as { to: string }).to) } as never)
    : kind === "update" ? await f["solanasquared:oneTime"].sign({ account, update: body as Record<string, unknown> })
    : kind === "transaction" ? (await f["solana:signTransaction"].signTransaction({ account, transaction: unhex((body as { transaction: string }).transaction) }))[0]
    : (await f["solanasquared:signPqLeg"].signPqLeg({ account, request }))[0];
  return encode(answer) as Record<string, unknown>;
}

/** What the wallet's account is under where the ledger takes one-time keys. The wallet takes a moment to make them. */
async function oneTimeKeyOf(wallet: SolanaSquaredWallet): Promise<string> {
  const account = wallet.accounts[0];
  if (!account) throw new Error("The wallet is locked.");
  return hex(await wallet.features["solanasquared:oneTime"].key(account));
}

const pinsOf = ({ bridge, vault, chain, instance, solana, programs }: Network) => ({ bridge, vault, chain, instance, solana, programs });

/** The ledger as anybody reads it. */
function reader(core: Core, network: Network): Ledger {
  const nobody = async () => { throw new Error("Connect the wallet first."); };
  return new Ledger({ core, account: undefined, store: { get: nobody, set: nobody }, network: async () => network, pins: async () => pinsOf(network), approve: nobody, holdings: nobody, oneTimeKey: nobody, receive: nobody });
}

function party(wallet: SolanaSquaredWallet, core: Core, network: Network, me: Me, shows: () => boolean): Party {
  const at = "solana2/" + network.vault.slice(0, 16) + "/" + me.address + "/";
  let key: Promise<string> | undefined;
  return {
    core, account: me,
    store: { get: async k => JSON.parse(localStorage.getItem(at + k) ?? "null") ?? undefined, set: async (k, v) => localStorage.setItem(at + k, JSON.stringify(v)) },
    network: async () => network,
    pins: async () => pinsOf(network),
    approve: request => approved(wallet, request),
    // A site sees no notes until the user says so in the wallet.
    holdings: async of => shows() ? [...await wallet.features["solanasquared:shielded"].notes(of)] : [],
    oneTimeKey: () => key ??= oneTimeKeyOf(wallet).catch(e => { key = undefined; throw e; }),
    receive: async nonce => hex((await wallet.features["solanasquared:receive"].address(nonce)).address),
  };
}

export function createSession(chain: Chain) {
  const [me, setMe] = createSignal<Me>(), [elsewhere, setElsewhere] = createSignal<string>();
  const [view, setView] = createSignal<Overview>(), [trouble, setTrouble] = createSignal<string>();
  const [showing, setShowing] = createSignal(false), [inPage, setInPage] = createSignal(false);
  let wallet: SolanaSquaredWallet | undefined, ledger: Ledger | undefined, touched = Date.now(), reading: Promise<void> | undefined, seen = "";
  for (const e of ["pointerdown", "keydown"]) addEventListener(e, () => { touched = Date.now(); }, { passive: true });

  function mine(): Ledger {
    if (!ledger) throw new Error(elsewhere() ? "The wallet is pinned to another network." : "Connect the wallet first.");
    return ledger;
  }

  async function connect(): Promise<void> {
    const network = chain.network();
    if (!network) throw new Error("There is no network to connect to yet.");
    if (!wallet) {
      setInPage(!getWallets().get().some(w => w.name === WALLET_NAME));
      wallet = installEmbedded({ wasm: walletModule, style: walletStyle, network,
        prover: inWorker(() => new Worker(new URL("./prover.worker.ts", import.meta.url), { type: "module" })) });
      wallet.features["standard:events"].on("change", ({ accounts }) => { if (!accounts?.length) { ledger = undefined; setMe(undefined); setView(undefined); setShowing(false); } });
    }
    const account = (await wallet.features["standard:connect"].connect()).accounts[0];
    if (!account) throw new Error("The wallet gave no account.");
    const pinned = wallet.features["solanasquared:verifyZodaLight"].network(), of = { address: account.address, publicKey: hex(new Uint8Array(account.publicKey)) };
    setElsewhere(pinned?.vault === network.vault ? undefined : pinned?.name ?? "no network");
    ledger = elsewhere() ? undefined : new Ledger(party(wallet, await checker(), network, of, showing));
    setMe(of);
    await refresh();
  }

  function refresh(): Promise<void> {
    return reading ??= (async () => {
      if (!ledger || !wallet) return;
      // A locked wallet would ask for its passphrase; one that is asked for ever would never lock.
      if (showing() && !(await wallet.features["standard:connect"].connect({ silent: true })).accounts.length) return;
      if (!ledger) return;
      try { setView(await ledger.overview()); setTrouble(undefined); } catch (e) { setTrouble(said(e)); }
    })().finally(() => { reading = undefined; });
  }

  /** Read again what changed: called whenever the node's state or the vault moved. */
  function moved(): void {
    const now = chain.state()?.batches + "/" + chain.status()?.vault?.seq;
    if (!ledger || now === seen || document.visibilityState !== "visible" || Date.now() - touched > 5 * 60_000) return;
    seen = now;
    void refresh();
  }

  const asset = () => chain.state()?.of?.asset ?? null;
  /** Do it, and say what became of it. */
  async function act(run: (l: Ledger) => Promise<Entry>): Promise<string> {
    // The list says what is under way as soon as it is.
    const l = mine(), going = run(l), early = setTimeout(() => void refresh(), 150);
    try { return plainly((await going).detail, asset()); } finally { clearTimeout(early); await refresh(); }
  }

  /** Where a Solana account is. It takes no wallet. */
  async function crossing(address: string): Promise<Crossing> {
    const network = chain.network();
    if (!network) throw new Error("There is no network yet.");
    return reader(await checker(), network).crossing(address);
  }

  /** What is in the account that a link opens: `null` where no batch has made it. It takes no wallet. */
  async function payment(seed: string): Promise<string | null> {
    const network = chain.network();
    if (!network) throw new Error("There is no network yet.");
    return reader(await checker(), network).payment(seed);
  }

  return {
    asset, crossing, payment, me, view, trouble, elsewhere, showing, inPage, connect, refresh, moved, act, ledger: mine,
    async show() { setShowing(true); try { await wallet!.features["solanasquared:shielded"].notes(chain.state()!.of!); await refresh(); } catch (e) { setShowing(false); throw e; } },
    async disconnect() { await wallet?.features["standard:disconnect"].disconnect(); ledger = undefined; setMe(undefined); setView(undefined); setShowing(false); },
    /** An address for one payment to this wallet. */
    address: () => { mine(); return wallet!.features["solanasquared:receive"].address(crypto.getRandomValues(new BigUint64Array(1))[0]!).then(a => hex(a.address)); },
  };
}
export type Session = ReturnType<typeof createSession>;

