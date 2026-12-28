// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, Show, createSignal, onCleanup } from "solid-js";
import type { Chain } from "../chain";
import { base58, sol } from "../format";
import { type Destination, type Letter, findAgent, followInvitation, invitation, readInvitation, reviewLetter, sendLetter } from "../lib/named_agent";
import { keep } from "../lib/receipts";
import { verifiedAgent } from "../lib/verified_agent";
import type { Session } from "../session";
import { Copy, CopyButton, Facts, Field, Go, Panel, doing } from "../ui";

export function NamedAgent(p: { chain: Chain; session: Session; base: string; invite: string }) {
  const link = readInvitation(p.invite);
  if (p.invite && !link) return <><h1>Invalid agent invitation</h1>
    <p role="alert">Ask for a new link or <a href="#/apps/named-agent">enter a public name</a>.</p></>;
  const [name, setName] = createSignal(link?.route ?? ""), [dest, setDest] = createSignal<Destination>();
  const [tag, setTag] = createSignal("1"), [amount, setAmount] = createSignal("0"), [text, setText] = createSignal("");
  const [observation, setObservation] = createSignal("");
  const [letter, setLetter] = createSignal<Letter>(), [sent, setSent] = createSignal<string>();
  let active = true;
  onCleanup(() => { active = false; });

  const lookup = doing(async () => {
    reset();
    const input = name();
    const d = link ? await followInvitation(p.chain, p.session, verifiedAgent, p.invite)
      : await findAgent(p.chain, p.session, verifiedAgent, input);
    if (active && name() === input) setDest(d);
  });
  const review = doing(async () => {
    const d = dest();
    if (d) setLetter(reviewLetter(p.chain, p.session, d, d.installed ? "1" : tag(), amount(), d.installed ? "" : text(), d.installed ? observation() : undefined));
  });
  const send = doing(async () => {
    const l = letter();
    if (!l || sent()) return;
    const { fresh, entry } = await sendLetter(p.chain, p.session, verifiedAgent, l, () => active && letter() === l);
    setDest(fresh);
    setSent(entry.seq ?? "pending");
    try {
      await keep({ instance: fresh.network.instance, name: fresh.route, ...fresh.receipt, use: "Wrote to an agent", seq: entry.seq });
      return "The directory receipt is saved in this browser.";
    } catch {
      return "This browser could not save the directory receipt. Download it below.";
    }
  });
  const busy = () => [lookup, review, send].some(x => x.state().is === "busy");
  function edit() { setLetter(undefined); review.clear(); send.clear(); }
  function reset() { edit(); setDest(undefined); setSent(undefined); lookup.clear(); }
  function download(d: Destination) {
    const a = document.createElement("a");
    a.href = URL.createObjectURL(new Blob([d.receipt.bytes.slice()]));
    a.download = "agent-name.receipt";
    a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 1000);
  }
  return <>
    <h1>Write to an agent by name</h1>
    <p>Look up a public name and check the program at its address. You can check without a wallet.</p>
    <fieldset disabled={busy()}>
      <Show when={link} fallback={<Field name="Public name" value={name()} placeholder="@team/help/agent" set={v => { reset(); setName(v); }} />}>
        {l => <>
          <p>Invitation to <strong>{l().route}</strong> from batch {l().floor}.</p>
          <p>Anyone can make a link. Verify the address with the person who sent it before writing.</p>
          <a href="#/apps/named-agent">Enter a different name</a>
        </>}
      </Show>
      <Go of={lookup} name="Check agent" busy="Checking name and program…" disabled={!name().trim()} />
    </fieldset>
    <Show when={dest()}>{d => <>
      <Panel title="Checked destination">
        <p>{d().route}</p>
        <Facts of={[
          ["Directory batch", d().receipt.batch], ["Agent batch", String(d().seq)],
          ["Name owner", <Copy text={d().root} what="name owner" />],
          ["Record owner", <Copy text={d().owner} what="record owner" />],
          ["Handle expiry slot", d().expiry],
          ["Program digest", <Copy text={d().agent.mind.digest} what="program digest" />],
          ["Waiting letters", d().agent.inbox.length + " of " + d().agent.room],
          ["Letter fee", sol(d().fee)],
        ]} />
        <p>Agent address</p>
        <p class="code">{base58(d().agent.address)}</p>
        <Show when={d().installed}>
          <h3>Threshold rebalancer</h3>
          <p>Anyone can supply the observation. The program reads the first letter and checks no external price. A payment depends on its rules and available funds.</p>
          <Facts of={[["Reserve", sol(d().agent.reserve)], ["Spending cap per epoch", sol(d().agent.epoch_cap)]]} />
        </Show>
        <ul><For each={d().rules}>{r =>
          <li>Tag {r.tag ?? "any"} · {r.does.join(", ") || "no action"}</li>
        }</For></ul>
        <p><a href={"#/apps/agent/" + base58(d().agent.address)}>Open agent and inspect rules</a></p>
        <details>
          <summary>Invite someone to write</summary>
          <p>This public link includes the name and checks the same network, path, agent, program and fee. It leaves the letter and wallet out.</p>
          <CopyButton text={new URL("#/apps/named-agent/" + invitation(d()), p.base).href} name="Copy agent invitation" />
        </details>
        <button type="button" onClick={() => download(d())}>Download name receipt</button>
        <p>The receipt reveals the name and its route at that batch. It does not prove delivery.</p>
      </Panel>
      <Show when={d().unrestricted} fallback={<p>This path restricts operations. It has no explicit permission for public mail.</p>}>
        <Show when={p.session.me() && !p.session.elsewhere() || letter()} fallback={<p><a href="#/you">Open your wallet</a> on this network to write.</p>}>
          <Panel title="Public letter">
            <p>You pay the letter fee even if the agent declines to act. The request is the amount you ask the agent to pay.</p>
            <Show when={!letter()}>
              <Show when={d().installed} fallback={<Field name="Tag" numeric value={tag()} set={v => { edit(); setTag(v); }} />}>
                <Field name="Public observation" numeric value={observation()} set={v => { edit(); setObservation(v); }}
                  help="Enter a whole number. The letter uses tag 1." />
              </Show>
              <Field name="Request" numeric unit="SOL" value={amount()} set={v => { edit(); setAmount(v); }} />
              <Show when={!d().installed}><Field name="Message" area value={text()} set={v => { edit(); setText(v); }} /></Show>
              <Go of={review} name="Review letter" />
            </Show>
            <Show when={letter()}>{l => <>
              <Facts of={[
                ["From", <Copy text={l().owner} what="sender" />],
                ["Tag", String(l().words[0])],
                l().d.installed ? ["Public observation", String(l().words[1])] : ["Message", <pre>{l().text || "Empty"}</pre>],
                ["Request", sol(l().words[l().d.installed ? 2 : 1]!)],
              ]} />
              <details><summary>Exact letter words</summary><code>{l().words.join(", ")}</code></details>
              <Show when={!d().installed && !d().rules.some(r => r.tag === l().words[0]!.toString())}><p>No rule names this tag.</p></Show>
              <p>We check the name and agent again before signing. The letter goes to the address above even if the name changes later. This browser keeps the name receipt after sending.</p>
              <Go of={send} name={"Recheck and send for " + sol(l().d.fee)} busy="Checking and sending…"
                disabled={!!sent() || send.state().is === "unconfirmed" || send.state().is === "failed"} />
              <Show when={!sent() && send.state().is !== "unconfirmed"}>
                <Show when={send.state().is === "failed"} fallback={<button type="button" disabled={busy()} onClick={edit}>Edit letter</button>}>
                  <button type="button" disabled={busy()} onClick={() => void lookup.start()}>Refresh destination and edit</button>
                </Show>
              </Show>
              <Show when={send.state().is === "unconfirmed"}><p>Delivery is uncertain. Check your <a href="#/you">wallet activity</a> before sending again.</p></Show>
              <Show when={sent()}>{seq => <p role="status">Submitted <Show when={seq() !== "pending"}>in <a href={"#/network/batch/" + seq()}>batch {seq()}</a></Show>. <a href="#/network/receipts">Check saved receipts</a></p>}</Show>
            </>}</Show>
          </Panel>
        </Show>
      </Show>
    </>}</Show>
  </>;
}
