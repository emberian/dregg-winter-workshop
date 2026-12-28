// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, Show, createResource, createSignal, onCleanup } from "solid-js";
import { address32, hex, unhex } from "../../wallet-ext/src/wire";
import { checker, type Chain } from "../chain";
import { base58, decimal, sol, units } from "../format";
import { checkBillingSignature, fillIntent, firstLanding, intentJSON, namedInvoice, type DiscoveryRecord, type InvoiceRequest, type NamedCrosschainInvoice } from "../lib/named_invoice";
import { RECENT_BATCHES, checkCredit, owned, remember, reopen, track, tracked, type Tracked } from "../lib/note_box_receipt";
import type { Person } from "../lib/naming_book";
import { parseNameLocator } from "../lib/zooko_resolver";
import type { Session } from "../session";
import { Choice, Copy, CopyButton, Facts, Field, Go, Sheet, doing } from "../ui";

const random = () => hex(crypto.getRandomValues(new Uint8Array(32)));
type Props = { session: Session; chain: Chain; close?: () => void };

export function InvoiceDrawer(p: Props) {
  const [open, setOpen] = createSignal(false);
  return <>
    <button type="button" onClick={() => setOpen(true)}>Build a bridge invoice</button>
    <Sheet title="Request a private note" open={open()} close={() => setOpen(false)}>
      <Builder {...p} close={() => setOpen(false)} />
    </Sheet>
  </>;
}

type Preview = {
  bill: NamedCrosschainInvoice; request: InvoiceRequest; record: DiscoveryRecord; person: Person;
  key: string; sequence: string; owner: string; payment: string; changes: string; packet?: string;
};

function Builder(p: Props) {
  const identity = () => !p.session.elsewhere() && p.session.me()?.address &&
    JSON.stringify([p.session.me()?.address, p.chain.network()?.vault, p.chain.network()?.anchor, p.chain.url()]);
  const [saved, { refetch }] = createResource(identity, async id => {
    const rows = await tracked(p.session.ledger().wallet.lists());
    return { id, rows };
  });
  const [network, choose] = createSignal<"1" | "8453" | "4663">("8453");
  const [asset, setAsset] = createSignal<"ETH" | "USDC">("ETH"), [token, setToken] = createSignal("");
  const [name, setName] = createSignal(""), [pin, setPin] = createSignal(""), [owner, setOwner] = createSignal("");
  const [maker, setMaker] = createSignal(""), [back, setBack] = createSignal("");
  const [eth, setEth] = createSignal(""), [net, setNet] = createSignal(""), [fee, setFee] = createSignal("");
  const [gate, setGate] = createSignal(""), [escrow, setEscrow] = createSignal(""), [genesis, setGenesis] = createSignal("");
  const [until, setUntil] = createSignal("");
  const [source, setSource] = createSignal<"fresh" | "issued">("fresh");
  const [commitment, setCommitment] = createSignal(""), [ciphertext, setCiphertext] = createSignal(""), [body, setBody] = createSignal("");
  const [nonce, setNonce] = createSignal(""), [sequence, setSequence] = createSignal("");
  const [result, setResult] = createSignal<Preview>();
  const key = () => JSON.stringify([network(), asset(), token(), name(), pin(), owner(), maker(), back(), eth(), net(), fee(), gate(), escrow(),
    genesis(), until(), source(), commitment(), ciphertext(), body(), nonce(), sequence(),
    identity(), p.chain.network()?.bridge, p.chain.network()?.vault, p.chain.state()?.of?.account, p.session.me()?.address]);
  const scoped = () => name().trim().toLowerCase().endsWith("/pay");
  const build = doing(async () => {
    const id = key(), previous = result();
    setResult(undefined);
    const mode = parseNameLocator(name()), route = p.chain.network(), notes = p.chain.state()?.of?.account;
    if (!route || !notes || p.session.elsewhere()) throw new Error("Choose the wallet’s network with a notes account.");
    if (mode.kind !== "GlobalHandle" && !(mode.kind === "ScopedPublic" && mode.path.length === 1 && mode.slot === "pay" && mode.owner.length < 64))
      throw new Error("Enter a public @handle or @org/pay.");
    const amount = units(eth(), asset() === "ETH" ? 18 : 6), lamports = units(net(), 9), landing = units(fee(), 0);
    if (!amount || !lamports || landing === undefined || !/^\d{1,10}$/.test(until())) throw new Error("Check both amounts, the landing fee and expiry.");
    const issued = source() === "issued";
    if ((issued || scoped()) && !/^(0|[1-9]\d{0,19})$/.test(sequence()))
      throw new Error("Enter the minimum record sequence for this invoice.");
    const who = await p.session.find(name().trim());
    if (!who?.payment || who.warning || who.name !== (mode.kind === "GlobalHandle" ? mode.handle : mode.owner))
      throw new Error("No verified payment endpoint for that name.");
    if (mode.kind === "ScopedPublic" && who.slot !== "pay") throw new Error("No verified pay slot.");
    if (mode.kind === "ScopedPublic" && owner().trim().toLowerCase() !== who.owner)
      throw new Error("The directory owner differs from the enrolled organization root.");
    if (id !== key() || p.session.elsewhere()) throw new Error("The invoice or network changed.");
    // Resolve every time, but never draw another note for an unchanged request.
    if (previous?.key === id && previous.bill.plan.expiry > BigInt(Math.floor(Date.now() / 1000))) {
      if (previous.payment !== who.payment || previous.owner !== who.owner || previous.changes !== who.changes)
        throw new Error("The directory record changed. Confirm the recipient and billing pin again.");
      setResult(previous);
      return;
    }
    const minimum = issued || scoped() ? sequence() : who.changes;
    if (mode.kind === "GlobalHandle" && BigInt(who.changes) < BigInt(minimum)) throw new Error("This directory record is older than the invoice requires.");
    const seed = random();
    const record = issued ? { commitment: commitment().trim(), ciphertext: ciphertext().trim(), body: body().trim() }
      : (await checker()).call<DiscoveryRecord>({ pay: { address: who.payment, note: { asset: "0", amount: String(lamports) }, random: seed } });
    if (id !== key() || p.session.elsewhere()) throw new Error("The invoice or network changed. Review the fields again.");
    const request: InvoiceRequest = { name: name().trim(), owner: who.owner, principalPin: pin().trim(), minRecordSeq: BigInt(minimum),
      route: { chainId: Number(network()) as 1 | 8453 | 4663, ...(asset() === "USDC" && { token: token().trim() }), gate: gate().trim(), escrow: escrow().trim(), program: route.bridge,
        vault: route.vault, notes, genesis: genesis().trim() },
      amount, lamports, fee: landing, expiry: BigInt(until()), nullifier: issued ? nonce().trim() : random(), maker: maker().trim(), back: address32(back().trim()) };
    const bill = namedInvoice(request, who.payment, record, BigInt(Math.floor(Date.now() / 1000)));
    const fresh = !issued && mode.kind === "GlobalHandle";
    setResult({ key: id, bill, request, record, person: who, sequence: minimum, owner: who.owner, payment: who.payment, changes: who.changes,
      ...(fresh && { packet: intentJSON(fillIntent(bill, who.payment, unhex(seed), record, lamports)) }) });
  });
  return <>
    <Show when={saved.error}><p role="alert">Saved note requests could not be read in this wallet.</p></Show>
    <Show when={!saved.error && saved()?.id === identity() && saved()} keyed>{history =>
      <For each={history.rows}>{row => <Receipt {...p} row={row} />}</For>
    }</Show>
    <p>Preview a request or check a billing signature. Confirm the recipient’s pin and deployment separately. <a href="#/markets/interchain/bridge">Open the private bridge desk</a></p>
    <div class="form" onInput={build.clear}>
      <Choice name="Origin chain" of={[["8453", "Base 8453"], ["1", "Ethereum 1"], ["4663", "Robinhood 4663"]]} value={network()} set={choose} />
      <Choice name="Invoice asset" of={[["ETH", "ETH"], ["USDC", "USDC"]]} value={asset()} set={setAsset} />
      <Show when={asset() === "USDC"}><Field name="USDC contract" value={token()} set={setToken} placeholder="0x…" help="Use the six-decimal token pinned to this escrow." /></Show>
      <Field name="Recipient" value={name()} set={setName} placeholder="@handle or @org/pay" />
      <Show when={scoped()}>
        <Field name="Enrolled organization root (hex)" value={owner()} set={setOwner}
          help="The directory shows the owner’s payment endpoint. Confirm the scoped pay record independently." />
      </Show>
      <Field name="ML-DSA-44 principal pin (hex)" value={pin()} set={setPin} />
      <div class="pair"><Field name="Maker pays" unit={asset()} value={eth()} set={setEth} numeric />
        <Field name="Net note" unit="SOL" value={net()} set={setNet} numeric /></div>
      <div class="pair"><Field name="Landing fee" unit="lamports" value={fee()} set={setFee} numeric />
        <Field name="Expiry" unit="Unix seconds" value={until()} set={setUntil} numeric /></div>
      <Field name="Maker address" value={maker()} set={setMaker} placeholder="0x…" />
      <Field name="Solana refund address" value={back()} set={setBack} help="Receives the deposit if the vault freezes." />
      <Field name="OrderEscrow" value={escrow()} set={setEscrow} placeholder="0x…" />
      <Field name="Settlement gate" value={gate()} set={setGate} placeholder="0x…" />
      <Field name="Solana genesis hash (hex)" value={genesis()} set={setGenesis} help={"Destination · " + (p.chain.network()?.name ?? "Unavailable")} />
      <Choice name="Note source" of={[["fresh", "New preview"], ["issued", "Recipient’s record"]]} value={source()} set={setSource} />
      <Show when={source() === "issued" || scoped()}>
        <Field name="Minimum record sequence" value={sequence()} set={setSequence} numeric
          help={scoped() ? "Use the sequence for the scoped pay record. The organization’s public handle has its own sequence." : "From your agreed invoice request."} />
      </Show>
      <Show when={source() === "issued"}>
        <Field name="Order nullifier (hex)" value={nonce()} set={setNonce} />
        <Field name="Note commitment (hex)" value={commitment()} set={setCommitment} />
        <Field name="Discovery ciphertext (hex)" area value={ciphertext()} set={setCiphertext} />
        <Field name="Discovery body (hex)" area value={body()} set={setBody} help="Never enter the private note opening." />
      </Show>
      <Go of={build} name="Resolve name and preview invoice" busy="Checking the invoice…" />
    </div>
    <Show when={result()?.key === key() && result()}>{v => <>
      <Facts of={[["Directory owner", <Copy text={v().owner} what="owner root" />], ["Minimum record sequence", v().sequence],
        ["Name key", <Copy text={hex(v().bill.nameKey)} what="name key" />]]} />
      <InvoicePreview bill={v().bill} />
      <Show when={!!v().packet && v()} keyed>{preview =>
        <Keep {...p} preview={preview} refresh={() => void refetch()} />
      }</Show>
      <button type="button" onClick={() => setResult(undefined)}>Discard preview and nullifier</button>
    </>}</Show>
  </>;
}

function InvoicePreview(p: { bill: NamedCrosschainInvoice }) {
  const [publicKey, setKey] = createSignal(""), [signature, setSignature] = createSignal("");
  const verify = doing(async () => {
    const bill = p.bill, pk = publicKey().trim(), sig = signature().trim();
    if (!await checkBillingSignature(bill, pk, sig)) throw new Error("Billing pin or signature mismatch.");
    if (bill !== p.bill || pk !== publicKey().trim() || sig !== signature().trim() || bill.plan.expiry <= BigInt(Math.floor(Date.now() / 1000))) throw new Error("Invoice changed or expired.");
    return "The billing signature matches the pin and preview digest. Check the recipient’s note opening separately.";
  });
  return <>
    <Facts of={[["Deposit including fee", sol(p.bill.plan.lamports)], ["NoteBox", <Copy text={base58(hex(p.bill.plan.account))} what="note box" />],
      ["Note commitment", <Copy text={hex(p.bill.plan.note)} what="note commitment" />],
      ["Record digest", <Copy text={hex(p.bill.plan.memo)} what="record digest" />],
      ["Order ID", <Copy text={hex(p.bill.id)} what="order ID" />], ["Nullifier", <Copy text={hex(p.bill.plan.nullifier)} what="order nullifier" />],
      ["Billing digest", <Copy text={hex(p.bill.message)} what="billing digest" />]]} />
    <p class="fine">Keep the same nullifier for retries. Closing discards the preview. Saved requests remain in this wallet. Never fund from a preview alone. The recipient must supply the signed note and its discovery record.</p>
    <details><summary>Review OrderEscrow calldata</summary>
      <p class="fine">Chain {p.bill.transaction.chainId}. {p.bill.transaction.value === "0x0"
        ? `Approve exactly ${decimal(p.bill.plan.wei, 6)} USDC for this escrow and send 0 ETH.`
        : `Send ${decimal(p.bill.plan.wei, 18)} ETH.`}</p>
      <Facts of={[["To", <Copy text={p.bill.transaction.to} what="escrow address" />], ["From", <Copy text={p.bill.transaction.from} what="maker address" />]]} />
      <pre>{p.bill.transaction.data}</pre>
      <div class="actions"><CopyButton text={p.bill.transaction.data} name="Copy calldata" />
        <CopyButton text={hex(p.bill.invoice)} name="Copy vault invoice" /></div>
    </details>
    <details><summary>Check a detached billing signature</summary>
      <div class="form" onInput={verify.clear}>
        <Field area name="Billing public key (hex)" value={publicKey()} set={setKey} />
        <Field area name="Signature (hex)" value={signature()} set={setSignature} />
        <Go of={verify} name="Check signature locally" quiet />
      </div>
    </details>
  </>;
}

function Keep(p: Props & { preview: Preview; refresh: () => void }) {
  let active = true;
  onCleanup(() => { active = false; });
  const save = doing(async () => {
    const { request, bill, record, person, payment } = p.preview;
    const ledger = p.session.ledger(), network = await ledger.wallet.network(), holder = p.session.me()?.address;
    const check = () => {
      if (!active || !network || !holder || p.session.ledger() !== ledger || p.session.elsewhere() ||
          holder !== p.session.me()?.address || p.chain.network()?.vault !== network.vault ||
          request.expiry <= BigInt(Math.floor(Date.now() / 1000))) throw new Error("The invoice expired or the wallet changed.");
    };
    check();
    if (!network || !holder || !person.receipt) throw new Error("Open your wallet and resolve the handle again.");
    const t = track(network, holder, request, record, bill, person);
    const b = await p.chain.batch(Number(person.receipt.batch));
    const receipt = await p.session.checkReceipt(b.raw.header_hex, person.receipt.bytes);
    reopen(t, network, holder, person, receipt, b.digest);
    check();
    await owned(p.session, payment, t, firstLanding(bill, network.instance).scope, "0");
    await navigator.locks.request("solana2/note-box-receipts", async () => {
      check();
      await remember(ledger.wallet.lists(), t);
    });
    check();
    p.refresh();
    return "Saved in this wallet. Open Check saved note to look for the credit.";
  });
  return <div class="form">
    <Facts of={[["Payment address digest", <Copy text={hex(p.preview.bill.addressDigest)} what="payment address digest" />],
      ["Net note", sol(p.preview.bill.lamports)], ["Landing fee", String(p.preview.bill.fee) + " lamports"]]} />
    <p class="fine">For your own handle, let this wallet open the note and keep the request on this device. No funds move.</p>
    <Go of={save} name="Save my note request" quiet />
    <Show when={save.state().is === "done" && p.preview.packet}>{packet =>
      <details><summary>Private solver request</summary>
        <p class="fine">Contains the note opening. Share privately with your chosen solver only after checking the billing signature and route separately. This preview sends nothing.</p>
        <CopyButton text={packet()} name="Copy solver request" />
      </details>
    }</Show>
  </div>;
}

function Receipt(p: Props & { row: Tracked }) {
  const t = p.row, r = t.request;
  const [batch, setBatch] = createSignal(""), [rpc, setRpc] = createSignal("");
  const [verified, setVerified] = createSignal<{ seq: number; tx: string }>();
  let revision = 0;
  onCleanup(() => { revision++; });
  const check = doing(async () => {
    setVerified(undefined);
    const seq = batch().trim(), trusted = rpc().trim(), start = revision;
    if (seq && !/^(0|[1-9]\d*)$/.test(seq)) throw new Error("Enter a batch number or leave it blank to search.");
    const credit = await checkCredit(p.session, p.chain, t, seq ? Number(seq) : undefined, trusted, () => revision === start);
    if (start !== revision) throw new Error("Batch or RPC changed. Check again.");
    setVerified({ seq: credit.seq, tx: credit.tx });
    return "Verified one NoteBox credit of " + r.lamports + " lamports to this wallet. This check does not establish a current balance or any source-chain payment.";
  });
  return <details>
    <summary>{r.name} · {sol(BigInt(r.lamports))} · Check saved note</summary>
    <Facts of={[["Note commitment", <Copy text={t.record.commitment} what="note commitment" />],
      ["Directory owner", <Copy text={r.owner} what="directory owner" />], ["Record sequence", r.minRecordSeq],
      ["Landing fee", r.fee + " lamports"], ["Source request", decimal(BigInt(r.amount), r.route.token ? 6 : 18) + (r.route.token ? " USDC" : " ETH")],
      ["Source expiry", new Date(Number(r.expiry) * 1000).toISOString()], ["Billing digest", <Copy text={t.message} what="billing digest" />],
      ["Vault", <Copy text={base58(t.network.vault)} what="vault" />], ["Program", <Copy text={base58(t.network.bridge)} what="vault program" />]]} />
    <p class="fine">Use the independently trusted Solana RPC for this network. The node sees the box and batches you check. The original name, payment address and note record must still be verifiable.</p>
    <div class="form" onInput={() => { revision++; setVerified(undefined); check.clear(); }}>
      <Field name="Trusted Solana RPC" value={rpc()} set={setRpc} help="Enter the independently verified RPC of your pinned network." />
      <Field name="Landing batch" value={batch()} set={setBatch} numeric
        help={`Optional. Leave blank to search the last ${RECENT_BATCHES} batches since this request.`} />
      <Go of={check} name="Check note credit" busy={batch().trim() ? "Checking the wallet and vault…" : "Searching recent batches…"} />
      <Show when={check.state().is === "done" && verified()}>{credit =>
        <>
          <Facts of={[["Payment", <a href={"#/network/batch/" + credit().seq}>Batch {credit().seq}</a>],
            ["Transaction", <Copy text={credit().tx} what="landing transaction" />]]} />
          <a href="#/you/notes" onClick={event => {
            if (event.button !== 0 || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
            p.session.selectInvoiceNote({ holder: t.holder, vault: t.network.vault, anchor: t.network.anchor,
              commitment: t.record.commitment, amount: r.lamports, landing: credit().seq });
            p.close?.();
          }}>Open in Your notes</a>
        </>
      }</Show>
    </div>
  </details>;
}
