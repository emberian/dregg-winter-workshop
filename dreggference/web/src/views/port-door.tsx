// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, Show, createResource, createSignal } from "solid-js";
import { type Kept, type Ports, exitText, readExitText } from "../../wallet-ext/src/port";
import { type Network } from "../../wallet-ext/src/wallet";
import { base58 } from "../../wallet-ext/src/wire";
import type { TxSigner } from "../escape";
import { short, sol } from "../format";
import { type Withdrawal, freeze, inspect, recover, remember, savedExits, withdraw } from "../port-withdrawal";
import { Copy, CopyButton, type Fact, Facts, Field, Go, Panel, doing } from "../ui";

/** Separate from ordinary accounts. No destination input or sequencer is
 * needed to resume, sign or submit another device's withdrawal. */
export function PortDoor(p: {
  ports: Ports; wallets: readonly Kept[]; network: Network; file?: Uint8Array | undefined; light?: string | undefined;
  payer: string; sign: TxSigner;
}) {
  const [text, setText] = createSignal(""), [shown, show] = createSignal<Withdrawal>();
  const [source, choose] = createSignal(""), [progress, setProgress] = createSignal("");
  const [read, { refetch }] = createResource(() => p.ports, ports => savedExits(ports.by.lists()));
  // A record that cannot be read may not take the rest of Frozen exit with it: what failed is said below, and the other ways out stay open.
  const saved = () => read.error ? undefined : read();
  const count = () => shown()?.exit.signatures.filter(Boolean).length ?? 0;
  const open = doing(async () => {
    show(undefined);
    const input = text().trim(), selected = source();
    const kept = p.wallets.find(k => k.address === selected);
    const old = saved()?.[selected];
    const { exit, payer } = input.startsWith("solana2-exit-of-three:") ? readExitText(input)
      : !input && old ? old
      : { exit: await recover(p.network, p.ports, input || kept || "", p.file, p.light?.trim()), payer: p.payer };
    show(await inspect(p.network, p.ports, exit, payer));
  });
  const latch = doing(async () => {
    const x = shown()!;
    await freeze(p.network, x, p.payer, p.sign);
    show(await inspect(p.network, p.ports, x.exit, x.payer));
    if (!shown()?.frozen) return "Solana confirmed the freeze. Inspect again once it is finalized.";
  });
  const sign = doing(async () => {
    const exit = await p.ports.signExit(shown()!.exit, shown()!.payer);
    const x = { ...shown()!, exit };
    show(x);
    await remember(p.ports.by.lists(), x);
    await refetch();
  });
  const pay = doing(async () => {
    const x = shown()!;
    try {
      show(await withdraw(p.network, p.ports, x.exit, p.payer, p.sign, setProgress));
    } catch (error) {
      show(await inspect(p.network, p.ports, x.exit, x.payer).catch(() => x));
      throw error;
    } finally { setProgress(""); await refetch(); }
  });
  const busy = () => [open, latch, sign, pay].some(action => action.state().is === "busy");
  const clear = () => {
    show(undefined);
    for (const a of [open, latch, sign, pay]) a.clear();
  };
  return <div data-escape-devices="true">
    <Panel title="Wallets of three devices" note="Withdraw all that is left to the wallet’s fixed payee. The destination field above has no effect here.">
      <p>Older vault programs cannot pay these wallets. Check that the network supports three-device withdrawals before freezing or signing. While the network runs, pay out through a normal turn.</p>
      <p class="fine">Each device needs its original signing history. A key shared between wallets can withdraw from just one of them. Choose carefully. The terms and state become public on Solana.</p>
      <fieldset class="form" disabled={busy()}>
        <label class="field"><span>Wallet or saved withdrawal</span>
          <select value={source()} onChange={e => { clear(); choose(e.currentTarget.value); setText(""); }}>
            <option value="">Choose a wallet or paste its text below</option>
            <For each={Array.from(new Set([...p.wallets.map(w => w.address), ...Object.keys(saved() ?? {})]))}>{at =>
              <option value={at}>{p.wallets.find(w => w.address === at)?.name || "Wallet"} · {short(base58(at), 6, 6)}{saved()?.[at] ? " · resume" : ""}</option>
            }</For>
          </select>
        </label>
        <Show when={read.error}><p role="alert">Could not read the withdrawals saved in this browser. Open this wallet again before you sign, or paste the withdrawal text.</p></Show>
        <Field name="Wallet text or withdrawal from another device" value={text()} set={v => { clear(); choose(""); setText(v); }} area
          help="To start, use the wallet with its last state and the exit.ssq or light client above. The next device needs only the withdrawal text." />
        <Go of={open} name="Inspect three-device withdrawal" disabled={!text().trim() && !source()} />
      </fieldset>
      <Show when={shown()}>{x => <>
        <Facts of={[
          ["Wallet", <Copy text={base58(x().check.account)} what="wallet" />],
          [x().paid ? "Paid" : "Left to withdraw", sol(x().left)],
          ...(x().left === x().check.lamports ? [] : [["Balance at the freeze", sol(x().check.lamports)] satisfies Fact]),
          ["Fixed payee", <Copy text={base58(x().exit.terms.payee)} what="payee" />],
          ["State root", <Copy text={x().exit.root} what="state root" />],
          ["Account count", x().check.nonce],
          ["Signatures", count() + " of 3"],
        ]} />
        <Show when={!x().frozen}>
          <p>Freezing ends settlement for everyone on this network. After the waiting period, the payer can post and reclaim zero SOL in one transaction. Wait for Solana to finalize the freeze before signing.</p>
          <Go of={latch} name="Permanently freeze this network’s vault" disabled={busy()} quiet />
        </Show>
        <Show when={!x().paid && x().left === "0"}><p role="status">Nothing is left. One or two devices took the whole balance out after the freeze.</p></Show>
        <Show when={x().frozen && !x().paid && x().left !== "0"}>
          <p role="status">Solana has finalized the freeze of this vault. {count() < 3 ? "All three devices can sign now." : "All three devices have signed."}</p>
          <Show when={count() < 3}>
            <Go of={sign} name="Sign with this device" busy="Waiting for your wallet…" disabled={busy()} />
          </Show>
          <Show when={count() > 0}>
            <p>{count() < 3 ? "When this device has signed, give this text to the next one." : "Anyone with this text can submit the withdrawal to the fixed payee."}</p>
            <textarea readonly rows={4} class="mono" aria-label="Three-device withdrawal" value={exitText(x().exit, x().payer)} onFocus={e => e.currentTarget.select()} />
            <CopyButton name="Copy withdrawal" text={exitText(x().exit, x().payer)} />
          </Show>
        </Show>
        <Show when={x().paid}><p role="status">Paid {sol(x().left)} to the fixed payee.</p></Show>
        <Show when={x().frozen && count() === 3 && (!x().paid && x().left !== "0" || x().rent)}>
          <p>The fee payer {short(base58(p.payer), 6, 6)} approves each transaction, pays fees and funds the records. Temporary rent is returned after payment.</p>
          <Go of={pay} name={x().paid ? "Reclaim withdrawal rent" : "Withdraw to the fixed payee"} disabled={busy()} />
          <Show when={progress()}><p role="status">{progress()}</p></Show>
        </Show>
      </>}</Show>
    </Panel>
  </div>;
}
