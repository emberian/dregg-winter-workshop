// SPDX-License-Identifier: AGPL-3.0-or-later
// The Solana wallets that the visitor has already: Phantom, Solflare, Backpack and whatever else announces itself by the Wallet Standard. One of them
// pays into the network and out of it by ordinary transactions on Devnet, and can stand for the wallet here: from its signature of a text the keys of the
// account are made, so the account is there again wherever that wallet signs that text.
import { type Wallet, type WalletAccount, getWallets } from "@wallet-standard/core";
import type { SolanaSignMessageFeature, SolanaSignTransactionFeature } from "@solana/wallet-standard-features";
import { createSignal } from "solid-js";
import type { Payer } from "../wallet-ext/src/ledger";
import { WALLET_NAME } from "../wallet-ext/src/provider";
import { hex, unhex } from "../wallet-ext/src/wire";

const LAST = "solana2/solana-wallet", CHAIN = "solana:devnet";
type Connect = { "standard:connect": { connect(input?: { silent?: boolean }): Promise<{ accounts: readonly WalletAccount[] }> } };
type Events = { "standard:events"?: { on(event: "change", f: (p: { accounts?: readonly WalletAccount[] }) => void): () => void } };
type Features = Connect & Events & SolanaSignTransactionFeature & Partial<SolanaSignMessageFeature>;
const of = (w: Wallet) => w.features as unknown as Features;
const fits = (w: Wallet) => w.name !== WALLET_NAME && w.chains.some(c => c.startsWith("solana:")) && "standard:connect" in w.features && "solana:signTransaction" in w.features;

export type Outside = Payer & { name: string; icon: string; address: string };

export function solanaWallets() {
  const all = getWallets(), [found, setFound] = createSignal<readonly Wallet[]>([]), [outside, setOutside] = createSignal<Outside>();
  let wallet: Wallet | undefined, account: WalletAccount | undefined;
  const list = () => setFound(all.get().filter(fits));

  function use(w: Wallet, a: WalletAccount | undefined) {
    if (!a) { wallet = account = undefined; setOutside(undefined); return; }
    wallet = w; account = a;
    setOutside({ name: w.name, icon: w.icon, address: a.address, publicKey: hex(new Uint8Array(a.publicKey)), sign: async transaction => {
      const [done] = await of(w)["solana:signTransaction"].signTransaction({ account: a, transaction: unhex(transaction), chain: CHAIN });
      return hex(done!.signedTransaction);
    }, signAll: async transactions => {
      const requests = transactions.map(t => ({ account: a, transaction: unhex(t), chain: CHAIN as typeof CHAIN }));
      const signed = await of(w)["solana:signTransaction"].signTransaction(...requests);
      return signed.map(s => hex(s.signedTransaction));
    } });
  }
  async function connect(w: Wallet, silent = false): Promise<void> {
    const { accounts } = await of(w)["standard:connect"].connect(silent ? { silent } : undefined), a = accounts[0];
    if (!a) { if (silent) return; throw new Error(w.name + " gave no account."); }
    use(w, a);
    localStorage.setItem(LAST, w.name);
    of(w)["standard:events"]?.on("change", ({ accounts }) => { if (accounts && wallet === w) use(w, accounts[0]); });
  }
  let tried = false;
  const again = () => {
    list();
    const w = found().find(w => w.name === localStorage.getItem(LAST));
    if (w && !tried) { tried = true; connect(w, true).catch(() => {}); }
  };
  all.on("register", again); all.on("unregister", list);
  again();

  return {
    found, outside, connect: (w: Wallet) => connect(w),
    leave() { localStorage.removeItem(LAST); use(wallet!, undefined); },
    /** The signature the custody worker uses to open the wallet on this network. */
    async openingSignature(vault: string): Promise<Uint8Array<ArrayBuffer>> {
      const by = wallet && of(wallet)["solana:signMessage"];
      if (!wallet || !account) throw new Error("Connect a Solana wallet first.");
      if (!by) throw new Error(wallet.name + " does not sign texts, so it cannot open an account here. Start without a wallet, and use it to add and withdraw SOL.");
      const text = new TextEncoder().encode(OPENS(vault)), [done] = await by.signMessage({ account, message: text });
      // A wallet may put something before the text. Then the same text would not give the same keys in another.
      if (hex(done!.signedMessage) !== hex(text) || done!.signature.length !== 64) throw new Error(wallet.name + " signed another text than this page asked for.");
      const bytes = new Uint8Array(done!.signature);
      done!.signature.fill(0);
      return bytes;
    },
  };
}
export type SolanaWallets = ReturnType<typeof solanaWallets>;

/** What the Solana wallet signs. It has to be the same for ever: another text is another account. */
const OPENS = (vault: string) => `Open my Solana² account

This signature makes the keys of the account. Whoever has it can spend what the account holds. Sign this only where you mean to use Solana².

It is no transaction, and it moves nothing in this wallet.

Network: ${vault}`;
