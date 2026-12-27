// SPDX-License-Identifier: AGPL-3.0-or-later
// Orders between an EVM chain and private notes. Only a pinned private deployment can request a transaction, and the editable preview has no route into that path.
// Both ways the user's own wallets sign, and a contract or an account that no key moves holds the money until the order settles.
import { For, Show, createMemo, createSignal, onCleanup } from "solid-js";
import { address32, hex, unhex } from "../../wallet-ext/src/wire";
import { checker, type Chain } from "../chain";
import { type Eip1193, SHIELD_FEE, maker, read, record, typedData } from "../evm_onboarding";
import { base58, decimal, said, sol, units } from "../format";
import { be, fillRecord } from "../interchain_atomic";
import {
  type BridgeRoute, type DiscoveryRecord, type NamedRoute, type NoteInvoice, type PriceSheet,
  escrowTransaction, fillIntent, intentJSON, noteInvoice, refundCall, routeFor, solverPrice,
} from "../lib/named_invoice";
import { type Seen, checkDeliveryCode, overdue, receipt } from "../lib/outbound";
import { parseNameLocator } from "../lib/zooko_resolver";
import { type Entry, deliverRequest, refundRequest } from "../../wallet-ext/src/ledger";
import type { Session } from "../session";
import { Badge, Choice, Copy, CopyButton, Facts, Field, Go, Panel, Sum, Tabs, doing } from "../ui";
import { InvoiceDrawer } from "./named_invoice";

type Props = { chain?: Chain | undefined; session?: Session | undefined; preview?: boolean };
const networks = [[8453, "Base"], [1, "Ethereum"], [4663, "Robinhood"]] as const;
type Route = Props & { chainId: NamedRoute["chainId"]; name: string; token: boolean; reverse: boolean };
type Price = ReturnType<typeof solverPrice>;
const random = () => crypto.getRandomValues(new Uint8Array(32));
const now = () => BigInt(Math.floor(Date.now() / 1000));
const when = (expiry: bigint) => new Date(Number(expiry) * 1000).toLocaleString(undefined, { month: "short", day: "numeric", hour: "numeric", minute: "2-digit" });
const clean = (text: string) => text.toLowerCase().replace(/^0x/, "");
const wallet = () => (globalThis as { ethereum?: Eip1193 }).ethereum;
const sample = (byte: string, n = 32) => byte.repeat(n);
const money = (n: bigint, token: boolean) => decimal(n, token ? 6 : 18) + (token ? " USDC" : " ETH");

function attempt<T>(fn: () => T) {
  try { return { value: fn(), error: "" }; }
  catch (e) { return { value: undefined, error: said(e) }; }
}

function example(token: boolean): PriceSheet {
  return { buy_per_sol: token ? "100000000" : "50000000000000000", sell_per_sol: token ? "99000000" : "49500000000000000",
    min_spread: token ? 200000 : "100000000000000", extra_cost: 0, max_fee_per_gas: 0,
    max_debit_lamports: "1000000000000", landing_fee: 5000, extra_lamports: 0, max_landing_fee: 5000, expiry: String(now() + 1800n) };
}

export function EvmOnboardingCard(p: Props) {
  const [way, change] = createSignal<"in" | "out">("in");
  const [network, choose] = createSignal<typeof networks[number]>(networks[0]);
  const [asset, select] = createSignal<"ETH" | "USDC">("ETH");
  const [locked, lock] = createSignal(false), [revision, reset] = createSignal(0);
  const route = createMemo(() => ({ revision: revision(), chainId: network()[0], name: network()[1], token: asset() === "USDC", reverse: way() === "out" }));
  return <div class="ia-desk" data-testid="evm-onboarding-card">
    <div class="ia-route" inert={locked()}>
      <Tabs name="Bridge direction" of={[["in", "To Solana"], ["out", "To EVM"]]} value={way()} set={change} />
      <label class="ia-network"><span>{way() === "in" ? "From" : "To"}</span>
        <select value={network()[0]} onChange={e => choose(networks.find(n => n[0] === Number(e.currentTarget.value))!)}>
          <For each={networks}>{n => <option value={n[0]}>{n[1]} ({n[0]})</option>}</For>
        </select>
      </label>
      <Choice name="EVM asset" of={[["ETH", "ETH"], ["USDC", "USDC"]]} value={asset()} set={select} />
    </div>
    <Show when={route()} keyed>{r => <Desk {...p} {...r} lock={lock} />}</Show>
    <Show when={locked()}><details class="settings"><summary>Start another transfer</summary>
      <p>Save the request first. Leaving this order clears its tracking here. It cannot cancel a transfer or recover a deposit.</p>
      <button type="button" onClick={() => { lock(false); reset(v => v + 1); }}>Clear and start again</button>
    </details></Show>
    <Privacy reverse={way() === "out"} />
  </div>;
}

type Order = { bill: NoteInvoice; packet: string; record: DiscoveryRecord; payment: string; who: string; owner: string; url: string; destination: string };
type Status = { submitted?: string; escrow?: bigint; refund?: string; delivered?: boolean; locked?: boolean; back?: boolean; exit?: boolean };

function Desk(p: Route & { lock: (v: boolean) => void }) {
  const { chain, session, token, reverse, chainId } = p;
  const asset = token ? "USDC" : "ETH", places = token ? 6 : 18;
  const pinned = attempt(() => p.preview ? undefined : routeFor(JSON.parse(import.meta.env.VITE_BRIDGE_ROUTES ?? "[]"), chainId, token));
  const route = pinned.value;
  const [clock, tick] = createSignal(now()), timer = setInterval(() => tick(now()), 1000);
  let active = true;
  onCleanup(() => { active = false; clearInterval(timer); });
  const [sheet, setSheet] = createSignal<PriceSheet>(), live = () => !!sheet();
  const [input, setInput] = createSignal(reverse ? "0.5" : token ? "50" : "0.025");
  const [mode, select] = createSignal<"pool" | "name" | "sol">("pool"), [zero, setZero] = createSignal(true);
  const [recipient, setRecipient] = createSignal(""), [back, setBack] = createSignal("");
  const [min, setMin] = createSignal(token ? "48" : "0.024");
  const [exampleAddress, setExampleAddress] = createSignal("0x" + sample("e5", 20));
  const [connected, setConnected] = createSignal(""), [order, setOrder] = createSignal<Order>();
  const [status, setStatus] = createSignal<Status>({});
  const [frozen, freeze] = createSignal(false);
  const pin = (v: boolean) => { freeze(v); p.lock(v); };
  const sampleTerms = example(token), nonce = random();
  const price = createMemo(() => attempt(() => {
    const amount = units(input(), reverse ? 9 : places);
    if (!amount) throw new Error("Enter a positive amount in " + (reverse ? "SOL" : asset) + ".");
    return solverPrice(sheet() ?? sampleTerms, token, reverse, amount);
  }));
  const expired = () => (price().value?.expiry ?? 0n) <= clock();
  const address = () => session?.me()?.address;
  const valid = () => route && chain?.link().is === "up" && !chain.status()?.vault?.frozen &&
    chain.network()?.bridge === clean(route.program) && chain.network()?.vault === clean(route.vault) &&
    chain.state()?.of?.account === clean(route.notes);
  const usable = () => valid() && address() && !session?.elsewhere();
  const rates = doing(async () => {
    if (!route || !valid()) throw new Error("Connect to the deployment’s Solana² network.");
    const url = new URL(route.rates, location.href);
    if (url.origin !== location.origin) throw new Error("The quote source must be on this site.");
    const r = await fetch(url, { credentials: "omit", cache: "no-store", referrerPolicy: "no-referrer", redirect: "error", signal: AbortSignal.timeout(12000) });
    if (!r.ok) throw new Error("The solver’s prices are unavailable.");
    const terms = await r.json() as PriceSheet;
    if (terms.chain_id !== chainId || terms.token !== (route.token ? clean(route.token) : "00".repeat(20))
      || terms.escrow !== clean(route.escrow) || terms.vault !== clean(route.vault)
      || !/^\d{10}$/.test(String(terms.expiry)) || BigInt(String(terms.expiry)) <= now() || BigInt(String(terms.expiry)) > now() + 86400n)
      throw new Error("The rates are stale or belong to another deployment.");
    if (!active || frozen() || !valid()) throw new Error("The route changed.");
    setSheet(terms);
  });
  const destination = () => {
    if (reverse) return recipient().trim();
    if (mode() === "name") {
      const name = recipient().trim(), n = parseNameLocator(name);
      if (n.kind !== "GlobalHandle" && !(n.kind === "ScopedPublic" && n.owner.length < 64 && n.slot === "pay" && n.path.length === 1))
        throw new Error("Use @handle or @org/pay.");
      return name;
    }
    if (mode() === "sol") {
      const to = recipient().trim();
      if (!to || to.length > 44 || /^0+$/.test(address32(to)) || to === address()) throw new Error("Choose a different, fresh Solana wallet.");
      return to;
    }
    return "";
  };
  const connect = doing(async () => {
    const provider = wallet();
    if (!provider) throw new Error("Open this page in an EIP-1193 wallet browser.");
    const e = { chainId: BigInt(chainId), address: new Uint8Array(20), origin: new Uint8Array(32) };
    const who = "0x" + hex(await maker(provider, e));
    setConnected(who);
    return "Connected Ethereum maker " + who;
  });
  const preview = createMemo(() => attempt(() => {
    const q = price().value;
    if (!q || reverse || live()) return;
    const route: NamedRoute = { chainId, gate: sample("ab", 20), escrow: exampleAddress().trim(),
      program: sample("11"), genesis: sample("22"), vault: sample("33"), notes: sample("44"), ...(token && { token: sample("bc", 20) }) };
    return noteInvoice({ route, maker: connected() || sample("a1", 20), amount: q.input, lamports: q.output, fee: q.landing,
      back: sample("55"), expiry: q.expiry, nullifier: hex(nonce) },
      { commitment: sample("88"), ciphertext: sample("99", 1584), body: sample("aa", 40) }, now());
  }));
  const prepare = doing(async () => {
    const q = price().value, me = address(), url = chain?.url(), maker = connected();
    if (!route || !q || !live() || !maker || !url || !me || !usable() || !session || expired()) throw new Error("Check both wallets, network and expiry.");
    const to = destination(), who = mode() === "name" ? to : "";
    const recovery = address32(zero() ? me : back().trim());
    if (mode() === "sol" && (address32(to) === recovery || q.output <= SHIELD_FEE)) throw new Error("Use a separate recovery address and leave enough for the exit fee.");
    pin(true);
    try {
      const person = who ? await session.find(who) : undefined;
      if (who && (!person?.payment || person.warning || person.name !== who.slice(1).split("/")[0]!.toLowerCase()
        || (who.includes("/") && person.slot !== "pay"))) throw new Error("The directory did not verify this payment address.");
      const payment = person?.payment ?? await session.address(), seed = random();
      const rec = (await checker()).call<DiscoveryRecord>({ pay: { address: payment, note: { asset: "0", amount: String(q.output) }, random: hex(seed) } });
      const bill = noteInvoice({ route, maker, amount: q.input, lamports: q.output, fee: q.landing, back: recovery, expiry: q.expiry, nullifier: hex(random()) }, rec, now());
      const packet = intentJSON(fillIntent(bill, payment, seed, rec, q.output));
      if (!active || me !== address() || !usable() || url !== chain?.url() || maker !== connected() || q !== price().value || expired())
        throw new Error("The wallet, network or price changed.");
      setOrder({ bill, packet, record: rec, payment, who, owner: person?.owner ?? "", url, destination: me });
    } finally { if (active && !order()) pin(false); }
  });
  const current = (o: Order) => active && usable() && order() === o && o.destination === address() && chain?.url() === o.url;
  const [sent, confirmSent] = createSignal(false);
  const fund = doing(async () => {
    const o = order(), provider = wallet();
    if (!route || !provider || !o || !current(o) || status().submitted || !sent()) throw new Error("Review the route and deliver the private request first.");
    if (o.who) {
      const who = await session!.find(o.who);
      if (!who || who.warning || who.payment !== o.payment || who.owner !== o.owner) throw new Error("The recipient changed. Start again.");
    }
    const submitted = await escrowTransaction(provider, route, o.bill, () => !!current(o) && sent());
    setStatus(s => ({ ...s, submitted }));
  });
  const landed = () => {
    const o = order();
    return !!o && current(o) && chain?.state()?.of?.records.some(value => {
      const rec = value as DiscoveryRecord;
      return rec.commitment === o.record.commitment && rec.body === o.record.body && rec.ciphertext === o.record.ciphertext;
    });
  };
  const refresh = doing(async () => {
    const o = order(), provider = wallet();
    if (!provider || !o || !current(o) || await provider.request({ method: "eth_chainId" }) !== "0x" + chainId.toString(16))
      throw new Error("Reconnect both wallets on this route.");
    const slot = await provider.request({ method: "eth_getStorageAt", params: [o.bill.transaction.to, "0x" + hex(o.bill.id), "latest"] });
    if (!current(o) || typeof slot !== "string" || !/^0x0*[012]$/.test(slot)) throw new Error("No escrow state available.");
    setStatus(s => ({ ...s, escrow: BigInt(slot) }));
  });
  const [refundData, setRefund] = createSignal("");
  const refund = doing(async () => {
    const o = order(), provider = wallet();
    if (!route || !provider || !o || !expired() || !current(o) || !refundData().trim()) throw new Error("An admitted expiry record is required.");
    const call = refundData().trim();
    const refund = await escrowTransaction(provider, route, o.bill, () => !!current(o) && call === refundData().trim(), call);
    setStatus(s => ({ ...s, refund }));
  });
  const exit = doing(async () => {
    const o = order();
    if (!o || !session || !landed() || mode() !== "sol" || status().exit) throw new Error("Check the published note first.");
    const to = destination(), amount = price().value!.output;
    await session.show();
    if (!current(o) || !session.view()?.notes.some(n => !n.spent && n.commitment === hex(o.bill.plan.note) && n.asset === "0" && BigInt(n.amount) === amount))
      throw new Error("The wallet could not open this unspent note.");
    setStatus(s => ({ ...s, exit: true }));
    return session.act(l => l.exit(to, amount - SHIELD_FEE));
  });
  const bill = () => order()?.bill ?? preview().value;
  const q = () => price().value;
  return <>
    <div class="ia-work">
      <Panel title={reverse ? "Send SOL" : "Send from " + p.name}
        side={<Badge kind={live() ? "live" : "local"}>{live() ? "Solver rates" : "Offline simulation"}</Badge>}>
        <div class="form" inert={frozen()}>
          <div class="ia-amounts">
            <Sum name="You send" of={reverse ? "SOL" : asset} value={input()} set={setInput} places={reverse ? 9 : places} />
            <Sum name={reverse ? "To " + p.name : "Into the shielded pool"} of={reverse ? asset : "SOL"}
              value={q() ? decimal(q()!.output, reverse ? places : 9) : ""} />
          </div>
          <Show when={price().error}>{e => <p role="alert" class="banner">{e()}</p>}</Show>
          <Show when={!reverse} fallback={<>
            <Field name="Fresh EVM recipient" value={recipient()} set={setRecipient} placeholder="0x…" />
            <Field name="Minimum output" unit={asset} numeric value={min()} set={setMin} />
          </>}>
            <label class="field"><span>Destination</span><select value={mode()} onChange={e => {
              select(e.currentTarget.value as ReturnType<typeof mode>); setRecipient(""); prepare.clear();
            }}>
              <option value="pool">My shielded pool</option><option value="name">Pay @handle or @org/pay</option><option value="sol">Fresh Solana wallet</option>
            </select></label>
            <Show when={mode() !== "pool"}>
              <Field name={mode() === "name" ? "Recipient" : "Fresh Solana address"} value={recipient()} set={setRecipient} placeholder={mode() === "name" ? "@org/pay" : "Base58 address"} />
              <Show when={recipient() && attempt(destination).error}>{e => <small role="alert">{e()}</small>}</Show>
              <Show when={mode() === "name" && session && chain}>
                <p class="fine">A direct payment uses the directory’s pay address. For a signed request, check the billing pin separately.</p>
                <InvoiceDrawer session={session!} chain={chain!} />
              </Show>
              <Show when={mode() === "sol"}><small>After the note lands, approve a separate exit to receive {q() && q()!.output > SHIELD_FEE ? sol(q()!.output - SHIELD_FEE) : "SOL after fees"}. Collection follows settlement.</small></Show>
            </Show>
            <label class="with"><input type="checkbox" checked={zero()} onChange={e => setZero(e.currentTarget.checked)} />Start with 0 SOL</label>
            <Show when={zero()} fallback={<Field name="Separate vault recovery address" value={back()} set={setBack} placeholder="Solana address" help="Receives the deposit if the vault freezes." />}>
              <small>The solver funds the deposit and landing fee. Your connected Solana address receives any vault freeze recovery.</small>
            </Show>
          </Show>
        </div>
        <Show when={q()}>{quote => <div class="ia-costs">
          <Facts of={[
            ["Rate per SOL", money(quote().rate, token)],
            ["Solver costs and spread", money(quote().cost, token)],
            reverse ? ["Network fees on top", sol(2n * SHIELD_FEE)] : ["Landing and overhead", sol(quote().landing + quote().extra)],
            [reverse ? "Price valid until" : "Order expires", expired() ? "Expired" : when(quote().expiry)],
          ]} />
        </div>}</Show>
        <Show when={!live()}><p class="fine">{pinned.error || (route ? "Sample rates until you request a quote." : "No solver configured. Sample prices and fees only.")} {!reverse && "Wallet gas is separate."}</p></Show>
        <Show when={route && !frozen()}>
          <Go of={rates} name={live() ? "Refresh solver rates" : "Get solver rates"} disabled={!valid()} />
          <Show when={!valid()}><p class="fine">Connect the matching <a href="#/network/node">Solana² node</a> for this route.</p></Show>
        </Show>
        <Show when={!reverse} fallback={<DeliveryDesk {...p} route={route} price={q()} live={live()} expired={expired()}
          recipient={recipient().trim()} minimum={units(min(), places) ?? 0n} valid={!!valid()} update={setStatus} />}>
          <div class="ia-actions">
            <Show when={!frozen() && (wallet() || live() || p.preview)}><Go of={connect} name={connected() ? "Reconnect wallet" : "Connect EVM wallet"} disabled={!wallet()} quiet /></Show>
            <Show when={live() && !order()}><Go of={prepare} name="Prepare private order" disabled={!connected() || !usable() || expired() || !q() || frozen()} /></Show>
            <Show when={p.preview || order()}>
              <Go of={fund} name={live() ? "Fund with " + asset : "Fund unavailable offline"} disabled={!order() || !sent() || expired() || !!status().submitted || !usable()} />
            </Show>
          </div>
          <Show when={!live() && !p.preview && !expired() && preview().value}>{b => <Rehearsal bill={b()} />}</Show>
          <Show when={live() && !usable()}><p class="fine">Open your <a href="#/you">Solana² wallet</a> on this network.</p></Show>
          <Show when={order()}>{o => <>
            <Facts of={[["Maker", o().bill.transaction.from], ["Escrow", o().bill.transaction.to],
              ["Note", sol(price().value!.output)], ["Recipient", o().who || "My private note"],
              ["Order", <Copy text={hex(o().bill.id)} what="order ID" />]]} />
            <Show when={token}><p>Approve exactly {o().bill.plan.wei.toString()} USDC base units for this escrow. Fund sends 0 ETH.</p></Show>
            <p class="fine">Save the fill request and send it privately to the solver. It includes the note opening. Keep a copy for recovery.</p>
            <CopyButton text={o().packet} name="Copy private fill request" />
            <Show when={!status().submitted} fallback={<>
              <p>Funding submitted <Copy text={status().submitted!} what="funding transaction" /></p>
              <Go of={refresh} name="Check escrow status" quiet />
              <Show when={mode() === "sol" && landed()}><Go of={exit} name="Unshield native SOL" disabled={status().exit === true} /></Show>
            </>}>
              <label class="with"><input type="checkbox" checked={sent()} onChange={e => confirmSent(e.currentTarget.checked)} />The solver has this order and I checked the recipient.</label>
              <button type="button" disabled={fund.state().is === "busy"} onClick={() => { setOrder(); pin(false); confirmSent(false); fund.clear(); }}>Discard draft</button>
            </Show>
          </>}</Show>
          <details class="settings ia-wire" open={p.preview}>
            <summary>Review funding calldata</summary>
            <Show when={!live()}><Field name="Preview escrow address" value={exampleAddress()} set={setExampleAddress} help="Changing this address cannot enable funding." /></Show>
            <Show when={preview().error}>{e => <p role="alert">{e()}</p>}</Show>
            <Show when={bill()}>{b => <Call bill={b()} live={live()} />}</Show>
          </details>
        </Show>
      </Panel>
      <div class="stack">
        <Tracker reverse={reverse} live={live()} status={status()} landed={!!landed()} mode={mode()} />
        <Show when={!reverse}>
          <details class="settings ia-refund">
            <summary>Recover an expired order</summary>
            <p>After the deadline, anyone can record EXPIRE on Solana. The gate must admit that record before the maker can reclaim the funds. A stalled gate can delay refunds indefinitely.</p>
            <Show when={route}>
              <Show when={!order()}><Recovery route={route!} /></Show>
              <Show when={order() && expired()}>
                <Field area name="Expiry settlement calldata" value={refundData()} set={setRefund} />
                <Go of={refund} name="Claim refund" disabled={!refundData().trim() || !!status().refund} />
                <Show when={status().refund}>{id => <p>Refund submitted <Copy text={id()} what="transaction" /></p>}</Show>
              </Show>
            </Show>
            <a href="#/docs/ethereum-orders">Order and gate rules</a>
          </details>
        </Show>
      </div>
    </div>
  </>;
}

/** Exercise both exclusive record outcomes locally. Neither implies admission. */
function Rehearsal(p: { bill: NoteInvoice }) {
  const [checked, setChecked] = createSignal<NoteInvoice>();
  const run = doing(async () => {
    const b = p.bill, program = unhex(sample("11")), genesis = sample("22");
    const filled = fillRecord(b.id, b.plan.expiry, unhex(sample("71")), unhex(sample("72", 20)));
    const expired = new Uint8Array(101);
    expired.set(filled.slice(0, 40));
    expired[40] = 2;
    expired.set(be(b.plan.expiry + 1n, 8), 41);
    expired.set(unhex(sample("71")), 49);
    const proof = hex(new TextEncoder().encode("JSP2REV1/ACCOUNT/v1")) + hex(program) + genesis + sample("73") + hex(expired);
    if (record(b.plan, program, { owner: program, data: filled })?.kind !== "filled") throw new Error("Fill record mismatch.");
    refundCall(b, { program: hex(program), genesis }, "11da60b4" + b.transaction.data.slice(10) + proof);
    setChecked(b);
  });
  return <div class="ia-sample">
    <Go of={run} name="Check example order" />
    <Show when={checked() === p.bill}><p class="fine" role="status">The example order accepts a timely fill or a later expiry. Both record formats checked locally. No funds moved.</p></Show>
  </div>;
}

function Call(p: { bill: NoteInvoice; live: boolean }) {
  return <div class="form">
    <p class="fine">{p.live ? "Wallet invoice" : "Example only"}. The browser decoded the terms and invoice and checked their round trip. {p.live ? "Confirm the deployment before funding." : "Never send these bytes."}</p>
    <Facts of={[
      ["Order ID", <Copy text={hex(p.bill.id)} what="order ID" />],
      ["Note commitment", <Copy text={hex(p.bill.plan.note)} what="note commitment" />],
      ["EIP-712 digest", <Copy text={hex(p.bill.order)} what="digest" />],
      ["ETH value", decimal(BigInt(p.bill.transaction.value), 18)],
    ]} />
    <code>{p.bill.transaction.data}</code>
    <CopyButton text={p.bill.transaction.data} name={p.live ? "Copy verified calldata" : "Copy example calldata"} />
    <details><summary>ERC-7683 typed data</summary>
      <pre>{JSON.stringify(typedData(p.bill.plan, { chainId: BigInt(p.bill.transaction.chainId),
        address: unhex(p.bill.transaction.to.slice(2)), origin: p.bill.plan.origin }), null, 2)}</pre>
    </details>
  </div>;
}

function Tracker(p: { reverse: boolean; live: boolean; status: Status; landed: boolean; mode: string }) {
  const stages = () => p.reverse ? [
    ["Lock the SOL", "Your private note pays an account of the ledger that no key moves. It names the payment, its last time and a refund note of yours."],
    ["Somebody pays on EVM", "A solver, or anyone else, pays the recipient through OrderDelivery. The first to pay has the receipt."],
    ["The payer collects", "A final block with the receipt sends the SOL to whoever paid."],
    ["Or you take it back", "A final block after the last time without a receipt returns the SOL to your note. You can show it yourself."],
  ] : [
    ["Blinded EVM escrow", "The order names a note commitment. No Solana address appears in fund()."],
    ["Mint a private note", "The solver deposits to the NoteBox, then publishes the DRGPOOL5 note and discovery record."],
    ["Prove the fill", "WhirOrderGate admits a batch in two transactions. About 365 gas per fill at 65,536 fills for admission alone."],
    [p.mode === "name" ? "Recipient spends privately" : p.mode === "sol" ? "Unshield native SOL" : "Spend privately or unshield",
      p.mode === "name" ? "Only the payee’s wallet can spend the note." : "Keep the note private or approve a separate exit to a fresh wallet."],
  ];
  const state = (i: number) => {
    if (!p.live) return "";
    const s = p.status;
    if (p.reverse) return [s.locked && "Locked", s.delivered && "Receipt found in a final block", "", s.back && "Returned to your notes"][i];
    return [s.escrow ? "Funding observed by wallet" : s.submitted && "Submitted", p.landed && "Record published",
      s.escrow === 2n ? "Escrow closed by fill or expiry" : s.refund && "Refund submitted", s.exit && "Check wallet activity"][i];
  };
  return <Panel title="Privacy and finality" side={<small>{p.live ? "Order status" : "Route preview"}</small>}>
    <ol class="ia-stages" data-testid="bridge-tracker">
      <For each={stages()}>{(step, i) => <li data-seen={!!state(i())}>
        <span>{i() + 1}</span><div><strong>{step[0]}</strong>
          <Show when={state(i())}>{s => <b role="status">{s()}</b>}</Show><small>{step[1]}</small>
        </div>
      </li>}</For>
    </ol>
    <Show when={p.reverse} fallback={<p class="ia-warning">One authority says which Solana records each batch has. A false record from it could settle your order wrongly. Validators’ certificates cover the bank, not the records.</p>}>
      <p class="ia-warning">The delivery contract’s code and the network’s view of the other chain decide where the SOL goes. If the network stops following that chain, the SOL stays locked.</p>
    </Show>
  </Panel>;
}

function Privacy(p: { reverse: boolean }) {
  return <section class="ia-privacy" aria-label="Bridge privacy">
    <div><h2>What chain observers see</h2>
      <p>{p.reverse ? "An order with both amounts, the EVM recipient and its last time. It does not show which note paid."
        : "Wallet A funds an EVM order. A later Solana exit shows Wallet B and the amount. Neither transfer names the other wallet."}</p></div>
    <div><h2>What you own</h2>
      <p>{p.reverse ? "Your wallet makes the refund note, so locked SOL goes to whoever paid or back to you. No solver holds it."
        : "The note holder controls spending. An exit proves a spend without naming the input note, breaking the direct address link."}</p></div>
    <p class="fine">Matching amounts, timing, address reuse and information shared with a solver can still link activity. <a href="#/docs/ethereum-orders">Read the order rules</a></p>
  </section>;
}

/** Recover from the original private fill request, even after a reload. Only
 * settle is available here. The escrow verifies the admitted record. */
function Recovery(p: { route: BridgeRoute }) {
  const [saved, setSaved] = createSignal(""), [call, setCall] = createSignal(""), [hash, setHash] = createSignal("");
  let active = true;
  onCleanup(() => { active = false; });
  const claim = doing(async () => {
    const provider = wallet(), original = saved().trim(), data = call().trim();
    if (!provider) throw new Error("Open the original EVM wallet.");
    const packet = JSON.parse(original), bytes = unhex(packet.order_data_hex);
    const plan = read(bytes.slice(0, 376), bytes.slice(376, 506), bytes.slice(506));
    if (now() <= plan.expiry) throw new Error("This order has not expired.");
    const rec = packet.record;
    // The headline value of the note is a u64. Recover it from the original
    // JSON integer, without a round trip through floating point.
    const amount = /"amount"\s*:\s*(\d+)/.exec(original)?.[1];
    if (!amount) throw new Error("Missing the original note amount.");
    const bill = noteInvoice({ route: p.route, amount: plan.wei, maker: hex(plan.maker), lamports: BigInt(amount),
      fee: plan.lamports - BigInt(amount), back: hex(plan.back), nullifier: hex(plan.nullifier), expiry: plan.expiry },
      { commitment: rec.commitment_hex, ciphertext: rec.ciphertext_hex, body: rec.body_hex }, 0n);
    if (hex(bill.terms) !== hex(bytes.slice(0, 376))) throw new Error("Original order belongs to another route.");
    setHash(await escrowTransaction(provider, p.route, bill,
      () => active && saved().trim() === original && call().trim() === data, data));
  });
  return <div class="form">
    <Field name="Saved fill request" area value={saved()} set={setSaved} />
    <Field name="Expiry settlement calldata" area value={call()} set={setCall} />
    <Go of={claim} name="Claim refund" disabled={!saved() || !call() || !!hash()} />
    <Show when={hash()}><p>Refund submitted <Copy text={hash()} what="refund transaction" /></p></Show>
  </div>;
}

type DeliveryProps = Route & {
  route: BridgeRoute | undefined; price: Price | undefined; live: boolean; expired: boolean; recipient: string; minimum: bigint; valid: boolean; update: (s: Status) => void;
};
/** How long somebody has to pay. A refund waits for it. */
const TIMES = [["1800", "30 minutes"], ["3600", "1 hour"], ["21600", "6 hours"]] as const;

/** What is asked for on the other chain, or why it cannot be. */
function asks(p: DeliveryProps): bigint {
  if (!/^0x[0-9a-fA-F]{40}$/.test(p.recipient) || /^0x0+$/.test(p.recipient)) throw new Error("Enter a fresh 0x address with 40 hex digits.");
  if (!p.price || p.minimum <= 0n || p.minimum > p.price.output) throw new Error("The quote must cover your minimum output.");
  return p.price.output;
}

function DeliveryDesk(p: DeliveryProps) {
  const [time, setTime] = createSignal<typeof TIMES[number][0]>("3600"), [known, setKnown] = createSignal(false);
  const request = createMemo(() => attempt(() => asks(p)));
  const proved = () => p.chain?.status()?.settled_by === "proof";
  const usable = () => !!p.route && p.live && p.valid && !p.expired && !proved() && !!p.session?.me() && !p.session.elsewhere();
  const lock = doing(async () => {
    const amount = request().value, route = p.route, session = p.session, price = p.price, provider = wallet();
    if (!route || !session || !price || amount === undefined || !usable() || !known()) throw new Error("Check the request, the network and both wallets.");
    if (!provider) throw new Error("Open this page in an EIP-1193 wallet browser. It checks the delivery contract before anything is locked.");
    await checkDeliveryCode(provider, p.chainId, clean(route.delivery), clean(route.deliveryHash));
    if (!usable()) throw new Error("The network or the price changed.");
    const done = await session.act(l => l.payAbroad({ chainId: BigInt(p.chainId), delivery: clean(route.delivery), recipient: clean(p.recipient), asset: route.token ? clean(route.token) : "00".repeat(20),
      amount, expiry: now() + BigInt(time()), lamports: price.input + SHIELD_FEE }));
    setKnown(false);
    p.update({ locked: true });
    return done;
  });
  const orders = () => p.session?.view()?.activity.filter(a => a.outbound && a.status !== "failed" && a.outbound.asked.chainId === String(p.chainId)) ?? [];
  return <div class="form ia-delivery">
    <Show when={p.recipient && request().error}>{e => <p role="alert">{e()}</p>}</Show>
    <Show when={request().value !== undefined}>
      <Show when={p.live && p.route} fallback={<p class="fine">Minimum met in this simulation. Nothing was locked.</p>}>
        <label class="field"><span>Time to pay</span><select value={time()} onChange={e => setTime(e.currentTarget.value as ReturnType<typeof time>)}>
          <For each={TIMES}>{([n, name]) => <option value={n}>{name}</option>}</For></select></label>
        <Show when={!proved()} fallback={<p role="alert">This network settles by proofs, and no proof covers these orders yet. It refuses to lock the SOL.</p>}>
          <label class="with"><input type="checkbox" checked={known()} onChange={e => setKnown(e.currentTarget.checked)} />I checked the recipient. An order cannot be cancelled before its time is over.</label>
          <Go of={lock} name={"Lock " + sol(p.price!.input)} busy="Proving the payment…" disabled={!usable() || !known()} />
          <Show when={!p.session?.me() || !!p.session.elsewhere()}><a href="#/you">Open your Solana² wallet</a></Show>
          <p class="fine">Private notes pay for this. <a href="#/you">Shield SOL</a> first if you have none.</p>
        </Show>
      </Show>
    </Show>
    <For each={orders()}>{e => <Outgoing entry={e} token={p.token} session={p.session!} chain={p.chain!} update={p.update} />}</For>
  </div>;
}

/** One order of this wallet, from what the ledger has and what a block that the network follows shows. It needs no solver to end. */
function Outgoing(p: { entry: Entry; token: boolean; session: Session; chain: Chain; update: (s: Status) => void }) {
  const o = () => p.entry.outbound!, [seen, setSeen] = createSignal<Seen>(), [stage, setStage] = createSignal<"none" | "locked" | "closed">();
  const provider = () => { const w = wallet(); if (!w) throw new Error("Open this page in an EIP-1193 wallet browser."); return w; };
  const look = doing(async () => {
    const ledger = p.session.ledger();
    if (!ledger) throw new Error("Open your wallet first.");
    const at = await ledger.abroad(o());
    setStage(at);
    if (at === "closed") { await ledger.settledAbroad(p.entry.id); return "This order has settled."; }
    if (at === "none") return "No batch has locked the SOL yet.";
    const found = await receipt(provider(), p.chain.node(), o());
    setSeen(found);
    p.update({ locked: true, delivered: found.claimant !== null });
    return found.claimant !== null ? "Paid by block " + found.block + ". The SOL goes to whoever paid." : overdue(o(), found) ? "Nobody paid in time. You can take the SOL back." : "Not paid by block " + found.block + ", the last that the network follows.";
  });
  const back = doing(async () => {
    const found = seen();
    if (!found || !overdue(o(), found)) throw new Error("Check the order again first.");
    const done = await p.session.act(l => l.takeBack(p.entry.id, found.shown));
    setStage("closed");
    p.update({ back: true });
    return done;
  });
  const native = () => /^0+$/.test(o().asked.asset);
  return <section class="ia-order" aria-label="Your order to EVM">
    <Facts of={[
      ["Locked", sol(o().asked.lamports)],
      ["Asks for", native() ? money(BigInt(o().asked.amount), false) : p.token ? money(BigInt(o().asked.amount), true) : o().asked.amount + " base units"],
      ["Recipient", <Copy text={"0x" + o().asked.recipient} what="the recipient" />],
      ["Pay before", when(BigInt(o().asked.expiry))],
      ["Account", <a class="mono" href={"#/network/account/" + base58(o().account)}>{base58(o().account).slice(0, 8)}…</a>],
      ...(seen()?.claimant ? [["Paid by", <Copy text={base58(seen()!.claimant!)} what="the payer’s Solana address" />] as [string, ReturnType<typeof Copy>]] : []),
    ]} />
    <Show when={!o().closed && stage() !== "closed"} fallback={<p class="fine">Settled. A refund is in your private notes.</p>}>
      <div class="actions">
        <CopyButton text={deliverRequest(o())} name="Copy request for a solver" />
        <Go of={look} name="Check this order" quiet />
        <Go of={back} name="Take the SOL back" disabled={!seen() || !overdue(o(), seen()!)} />
      </div>
      <details class="settings"><summary>Refund without this page</summary>
        <p>Anyone running a solver can return the SOL with this request. It opens the refund note’s amount and pays no other address. <a href="#/docs/ethereum-orders">Order rules</a></p>
        <CopyButton text={refundRequest(o())} name="Copy refund request" />
      </details>
    </Show>
  </section>;
}
