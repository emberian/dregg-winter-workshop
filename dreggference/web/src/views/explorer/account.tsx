// SPDX-License-Identifier: AGPL-3.0-or-later
// One account: what it holds, by a proof that this browser checks; what its key is; on which layer it lives; and its history, by the index.
import { For, type JSX, Match, Show, Switch, createMemo, createResource, mergeProps } from "solid-js";
import { address32, unhex } from "../../../wallet-ext/src/wire";
import { rule } from "../../batch";
import { type Chain, checker } from "../../chain";
import { type AccountAt, live, revive } from "../../explorer";
import { base58, count, money, said, short, size, sol, some } from "../../format";
import { type Thing, venueSettlement, KINDS, PLACES, directory, label } from "../../objects";
import type { Session } from "../../session";
import { Badge, Copy, CopyButton, type Fact, Facts, Metric, MetricStrip, Panel, ProvenanceFooter, TheoremChip } from "../../ui";
import { Seen } from "../links";
import { Above, BookScope, Change, Key, Sent, When, seconds, seenBy } from "./parts";
import { Held, Incomplete, References, What } from "./things";

type Shown = { seq: string; lamports: string; asset: string; tokens: string; nonce: string | null; commitment: string | null; held: { owner: string; data: string; number: string } | null };

export async function verifiedAccount(chain: Chain, key: string, anchor: string) {
  const a = await chain.node().account(key);
  if (a === null) return { key, account: null };
  const e = a.escape, opening = e.self ?? e.signer ?? e.one_time ?? e.owner ?? e.runs ?? e.treasury;
  if (!opening) throw new Error("The node does not open the account.");
  const shown = (await checker()).call<Shown>({ verifyAccount: { anchor, account: { address: key, opening, held: a.owner_hex === null ? null : { owner: a.owner_hex, data: a.data_hex, number: a.number } } } }, unhex(a.package_hex));
  return { key, account: { shown, rule: rule(opening) } };
}

/** The page owns identity, evidence, related accounts and history. Only the action form depends on the family. */
export function ObjectPage(p: { chain: Chain; session: Session; address: string; selected?: Thing | undefined; actions: (t: Thing, available?: () => string | undefined, floor?: () => string | null | undefined) => JSX.Element }) {
  const { chain } = p, key = () => { try { return address32(p.address); } catch { return undefined; } };
  const [got, { refetch }] = createResource(() => chain.network() && key() ? { key: key()!, batches: chain.state()?.batches, anchor: chain.network()!.anchor } : undefined, async ({ key, anchor, batches }) => {
    return { ...await verifiedAccount(chain, key, anchor), anchor, batches };
  });
  const [crossing, { refetch: retrySide }] = createResource(() => chain.network() && key() ? { at: p.address, vault: chain.network()!.vault } : undefined, async ({ at, vault }) => ({ at, vault, value: await p.session.crossing(at) }));
  const side = () => !crossing.error && crossing.latest?.at === p.address && crossing.latest.vault === chain.network()?.vault ? crossing.latest.value : undefined;
  const at = live<AccountAt>(chain, () => key() && "/account/" + key()), pool = () => chain.state()?.of?.asset ?? null;
  const history = () => (at.value()?.history ?? []).map(h => ({ ...h, ...seenBy(revive(h.step), key()!) }));
  const things = directory(chain);
  const item = () => key() ? things.at(key()!) : undefined;
  const selected = () => item() ?? p.selected;
  const identity = () => {
    const t = selected();
    return t && [t.kind, t.address, t.kind === "treasury" ? t.of.descriptor : ""].join("/");
  };
  const latest = () => got.error || got.latest?.anchor !== chain.network()?.anchor || got.latest?.key !== key() ? undefined : got.latest, a = () => latest()?.account ?? undefined;
  /** Who can move it, by what its last update shows. */
  const kind = (): string => {
    const r = a()?.rule, legs = (at.value()?.history ?? []).flatMap(h => h.step.items).filter(i => i.is === "leg").filter(i => i.account === key());
    if (a()?.shown.held) return "Its program, as on Solana";
    if (!r) return "Whoever holds the key of this address on Solana";
    if (item()?.kind === "devices") return "Its devices: one, two or all three sign a turn with one-time keys, and a proof of the wallet’s program shows that the turn keeps the terms";
    if (item()?.kind === "treasury") return "The owner signs each payment under the admitted circuit. Replacing it requires the owner’s consent and the same minimum policy";
    if (r.floor) return "A key that can only be replaced by one that a proof shows to keep the account's minimum rule";
    return legs[0] ? legs[0].signed ? "A tree of one-time signing keys" : "A key whose signatures the network's members check" : "No signature appears in the available history";
  };
  return <>
    <nav class="crumbs" aria-label="Back to list">
      <Show when={item()} fallback={<a href="#/network/accounts">Accounts</a>}>{t => <>
        <a href={"#/" + KINDS[t().kind].place}>{PLACES[KINDS[t().kind].place]}</a>
        <Show when={things.all().filter(x => x.kind === t().kind).length > 1}><a href={KINDS[t().kind].place === "network" ? "#/network/accounts/" + t().kind : "#/" + KINDS[t().kind].place + "/" + t().kind}>{KINDS[t().kind].many}</a></Show>
      </>}</Show>
    </nav>
    <div class="record-title">
      <h1>{selected() ? label(selected()!) : "Account"}</h1>
      <Show when={item() && venueSettlement(item()!)}>{mode => <Badge kind="browser">{mode()}</Badge>}</Show>
      <Show when={a() && !got.loading && latest()?.batches === chain.state()?.batches}>
        <Badge kind="ok">Balance checked</Badge>
      </Show>
    </div>
    <Show when={key()} fallback={<p class="banner" role="alert">Invalid account address. {p.address}</p>}>
      <p class="address-line"><Copy text={p.address} what="the address" head={matchMedia("(max-width: 600px)").matches ? 14 : 44} tail={8} /></p>
      <Show when={key() === things.house()}><p class="lead">The house account supplies the initial liquidity on this network.</p></Show>
      <Incomplete chain={chain} />
      <Show when={item()} fallback={<Show when={a()}>{verified =>
        <MetricStrip label="Checked account state">
          <Metric label="Balance" value={sol(verified().shown.lamports)} />
          <Metric label="Tokens" value={verified().shown.tokens === "0" ? "None" : money(verified().shown.asset, verified().shown.tokens, pool())} />
          <Metric label="After batch" value={<a href={"#/network/batch/" + verified().shown.seq}>#{count(BigInt(verified().shown.seq))}</a>} />
        </MetricStrip>
      }</Show>}>{t => <What chain={chain} of={t()} />}</Show>
      {/* Replacing a snapshot of the same object must not discard an order being typed. */}
      <Show when={identity()} keyed>{_identity => {
        const t = mergeProps(selected) as Thing;
        const checking = () => got.loading || latest()?.batches !== chain.state()?.batches;
        if (t.kind !== "treasury") return <div class="object-actions" inert={!item()}>
          {p.actions(t, undefined, () => checking() ? undefined : a()?.rule?.floor)}
        </div>;
        const matches = () => a()?.rule?.key === t.of.key && a()?.rule?.floor === t.of.floor.slice(0, 64);
        // Never authorize from cached evidence. A transient verification error
        // can preserve an already mounted editor, but not its available funds.
        const editor = createMemo<boolean>(had => got.error ? !!had : matches());
        return <div class="object-actions">
          <Show when={a() && !matches()}><p class="banner" role="alert">The active key has changed. <a href="#/apps/treasury/open">Open the current descriptor</a>.</p></Show>
          <Show when={editor()}>
            <div inert={!!got.error || !matches()}>
              {p.actions(t, () => checking() || !matches() ? undefined : a()?.shown.lamports)}
            </div>
          </Show>
        </div>;
      }}</Show>
      <Show when={!item() && a()?.rule?.floor}><a href={"#/apps/treasury/" + p.address}>Check a treasury descriptor for this account</a></Show>
      <div class="columns account-history"><div class="stack wide">
        <Show when={item()}>{t => <References of={t()} />}</Show>
        <Held chain={chain} address={key()!} />
        <Show when={at.error()}>{error => <p class="banner" role="alert">History unavailable. {error()}</p>}</Show>
        <Show when={at.value() && !history().length}><p class="empty">No transactions in the account history.</p></Show>
        <Show when={history().length}><Panel title="History" side={<small>{some(at.value()!.times, "transaction")}{at.value()!.times > history().length ? `, the newest ${history().length} here` : ""}</small>}>
          <table class="stacks"><thead><tr><th scope="col">When</th><th scope="col">Action</th><th scope="col" class="n">Change</th><th scope="col">Batch</th><th scope="col">Transaction</th></tr></thead>
            <tbody><For each={history()}>{h => <tr><td data-name="When"><When at={h.made_at} /></td><td data-name="Action">{h.what}</td><td class="n" data-name="Change"><Change of={h.lamports} /></td>
              <td class="n" data-name="Batch"><a href={"#/network/batch/" + h.seq}>{count(h.seq)}</a>{!chain.settles(h.seq).done && <span class="waits"> not settled</span>}</td><td data-name="Transaction">{h.step.digest ? <a class="who" href={"#/network/tx/" + h.step.digest}>{h.step.digest.slice(0, 8)}…</a> : "–"}</td></tr>}</For></tbody></table></Panel></Show>
        <Show when={at.value()?.crossed.length}><Panel title="Vault transfers on Solana">
          <table class="stacks"><thead><tr><th scope="col">When</th><th scope="col">Action</th><th scope="col" class="n">Amount</th><th scope="col">Transaction</th></tr></thead>
            <tbody><For each={at.value()!.crossed}>{m => <tr><td data-name="When"><When at={seconds(m.at)} /></td><td data-name="Action">{m.is === "in" ? <>Paid in{m.account && <> for <a class="who" href={"#/network/account/" + base58(m.account)}>{short(base58(m.account), 5, 4)}</a></>}</> : m.is === "out" ? <>Paid out of <a href={"#/network/batch/" + m.batch}>batch {m.batch}</a></> : "Paid by the frozen vault"}</td>
              <td class="n" data-name="Amount">{m.lamports ? sol(m.lamports) : "–"}</td><td data-name="Transaction"><Sent chain={chain} of={m.signature} /></td></tr>}</For></tbody></table></Panel></Show>
      </div>
      <div class="stack">
        <Panel title="Balance" side={<Show when={a()}>{a => <small>after batch <a href={"#/network/batch/" + a().shown.seq}>{count(Number(a().shown.seq))}</a></small>}</Show>}>
          <Switch fallback={<p class="empty">Verifying balance…</p>}>
            <Match when={got.error}><p class="outcome" data-is="failed" role="alert">Could not verify this balance. {said(got.error)}{" "}
              <button type="button" class="text" onClick={() => void refetch()}>Retry</button></p></Match>
            <Match when={a()}>{a => <><p class="amount">{sol(a().shown.lamports)}<Show when={a().shown.tokens !== "0"}> <span>and {money(a().shown.asset, a().shown.tokens, pool())}</span></Show></p>
              <p class="fine">Your browser checked this against the state that {chain.producers() ? "the producers" : "the committee"} signed.</p>
              <Show when={a().shown.held?.data}>{d => <pre class="data">{d().slice(0, 2048).match(/.{1,64}/g)!.join("\n")}{d().length > 2048 ? "\n…" : ""}</pre>}</Show></>}</Match>
            <Match when={latest()}><p class="empty">There is no account at this address on {chain.network()!.name}. The node says so, and this page cannot prove it.{at.value()?.crossed.length ? " It has paid in or been paid from Solana, below." : ""}</p></Match>
          </Switch></Panel>
        <Show when={a()}>{a => <Panel title="Who can move it"><p class="fine first">{kind()}.</p><Facts of={[...(a().rule ? [["Key", <Key of={a().rule!.key} />], ["Updates signed", count(Number(a().shown.nonce ?? 0))]] : []), ...(a().rule?.floor ? [["Minimum rule", <Key of={a().rule!.floor!} />]] : []),
          ...(a().shown.held ? [["Program", <Above chain={chain} of={base58(a().shown.held!.owner)} />], ["Data", size(a().shown.held!.data.length / 2)]] : [])] as Fact[]} />
          <p class="fine"><a href="#/network/vault">What its holder can do if the network stops</a></p></Panel>}</Show>
        <Panel title="Where it lives"><Switch fallback={<p class="empty">Asking Solana…</p>}>
          <Match when={crossing.error}><p class="outcome" data-is="failed" role="alert">Solana did not answer. {said(crossing.error)}{" "}
            <button type="button" class="text" onClick={() => void retrySide()}>Retry</button></p></Match>
          <Match when={side()}>{s => <Facts of={[["On Solana²", a() ? sol(a()!.shown.lamports) : got.error ? "Unverified" : latest() ? "No account reported" : "Checking…", a() ? undefined : "quiet"],
            ["On Solana", <Seen chain={chain} of={p.address} is="address">{s().solana ? sol(s().solana!.lamports) + (s().solana!.bytes ? ", " + size(s().solana!.bytes) + " of data" : "") : "Nothing at this address"}</Seen>],
            ...(s().shell ? [["Crossing", `Departure ${s().shell!.number}: ${s().shell!.phase === "away" ? "it left Solana and has not come back" : "it is back on Solana"}`]] : [])] as Fact[]} />}</Match></Switch>
          <Show when={!crossing.error && side()?.solana && a() && !side()?.shell}><p class="fine">The two are separate accounts that share an address. SOL moves between them only by a deposit or a withdrawal.</p></Show></Panel>
      </div></div>
      <AccountReference item={item()} address={key()!} />
    </Show>
  </>;
}

/** Only guide-backed results go here. A model result is distinct from proof of this particular state. */
type Result = [statement: string, name: string, file: string, guide: string];
const RESULTS: Partial<Record<Thing["kind"] | "account", Result>> = {
  account: ["An account controlled by a verification key can change through its key, a consented key change or a deposit.",
    "vkAccount_needs_its_key", "Zkvm/SolanaSquaredL2", "architecture/what-is-proved"],
  notes: ["For a funded order with a nonempty escrow, owner collection yields the same two payout commitments as keeper settlement, subject to the commitment assumptions. A producer can still leave an order out.",
    "self_settle_payout_eq_keeper_payout", "Pool/FlowSelfSettle", "user-manual/what-a-private-order-is"],
  hall: ["Under the slot cipher’s recovery and reading assumptions, an accepted key share cannot mark an honestly encrypted order void. This does not guarantee inclusion.",
    "honest_never_voided", "Zkvm/SlotEncryption", "architecture"],
  claims: ["For a proved rule, two settled runs using compatible parts of the same history agree on each leg’s payout.",
    "payout_is_of_state", "Zkvm/PartitionMarket", "markets/nobody-says-the-number"],
  "autopoietic-venue": ["Epoch-tagged LP shares and the four reverse-Dutch dependency streams conserve the venue endowment above its reserve floor and within its per-epoch cap.",
    "autopoietic_venue_sound", "Zkvm/AutopoieticSound", "http-api/clearing-venues"],
  kernel: ["A run of kernel bounty moves preserves the circuit’s public statement and the number of given words.",
    "same_statement", "ZkLean/SkewRatchetBounty", "http-api/kernel-bounties"],
  evm: ["For an accepted WETH9 circuit plan and satisfying witness, the transfer batch gives the stated final root for a matching state without empty accounts, subject to the hash assumption. Signatures and transaction fees are separate.",
    "batch_state", "Evm/Weth9BlockCircuit", "http-api/evm-accounts"],
  contract: ["A sequence of accepted circuit improvements preserves the original floor.",
    "keeps_floor", "ZkLean/ParetoBountyAccount", "replaceable-verifiers/paid-improvement"],
  identity: ["Successive replacements preserve a history under the floor, unless the run exposes a bad challenge or a hash collision.",
    "genealogy_chain_sound", "ZkLean/AgileVerifierChain", "replaceable-verifiers"],
  agent: ["Once the input letters are fixed, an agent whose mind gives one answer per prompt has only one episode outcome.",
    "episode_output_unique", "Zkvm/SovereignAgent", "http-api/agents"],
  devices: ["An accepted run of the wallet’s program has the signatures of as many different devices as its turn takes, on one message of the terms, both states, the count, the slot and the transaction. It keeps the caps of one and of two devices, and what leaves is the amount less the fee. This holds under the book’s hash assumption.",
    "walletAuthorityBook_semantics", "Zkvm/WalletAuthorityBookSound", "http-api/a-wallet-of-three-devices"],
  child: ["A child ledger moves its parent account through its own batches, by the amounts each batch takes in and pays out, under the book’s soundness assumptions.",
    "a_ledgers_leg_is_its_own", "Zkvm/SolanaSquaredClosingVenue", "ledgers"],
};

// The command consumes the complete serialized request. A field list is not a
// transaction template: roots and u64s must survive the wallet's own serializer.
type Request = [path: string, instructions: string, guide: string, file?: string];
const order = "Use act = order with venue, owner_key, signer_pubkey_hex, sell, amount, least, fee, until and signature_hex. The optional limit is a decimal string.";
const NOTES: Request = ["/swap", "Send venueId, until, spend, flowCiphertext, flowAdmit, epochKey, payout and any change or admission. Where of.exit.legs in GET /state is true, keeperCap is required, and every producer reads your side, size and limit. Elsewhere omit it for owner collection and later submit the proof and both notes to /flow-settle. Sharing keeperCap reveals your terms.", "trading/a-private-order", "flow-order"];
const REQUESTS: Record<Thing["kind"], Request> = {
  // The pool trades with the orders of private notes alone.
  pool: NOTES,
  proved: ["/state", "Read the one-time-key pool under provedPool if the node advertises it. Public pool orders require a signer.", "http-api/actions"],
  notes: NOTES,
  clmm: ["/market", order + " For liquidity, use mint_range, burn_range or collect_range instead.", "trading/a-whole-trade", "order"],
  book: ["/market", order + " To post or remove an offer use act = quote with book, owner_key, signer_pubkey_hex, slot, ask, price, qty, fee, until and signature_hex.", "trading/the-acts", "order"],
  hall: ["/market", "For a public order use act = basket with signer_pubkey_hex, batch, limit, lots, sell, basket, salt_hex, fee and signatures. Slot sealing uses POST /submit with kind = submit_blind_order, lane_hex and order_wire_hex.", "trading/the-acts", "basket"],
  claims: ["/market", "Use act = claims. For a bid, of contains do = bid, market, batch, limit, lots, basket, salt_hex, owner_hex, payer and fee. An account payer wraps signer_pubkey_hex and signature_hex under account.", "markets/from-a-program", "claim-bid"],
  directory: ["/submit", "For registration submit kind = name with tx_hex. For a mint or transfer use kind = piece with given_hex.", "http-api/actions", "registration"],
  devices: ["/custody/port", "Send a turn with its proof: account_hex, commitment_hex, nonce, debit, fee, payee_hex, salt_hex and proof_hex. POST /custody/port/prove makes the proof of a turn that enough devices signed, and whoever is asked for it reads the wallet’s terms and state.", "http-api/a-wallet-of-three-devices", "turn"],
  treasury: ["/submit", "Send treasury_pay with payouts, vault_proof_wire_hex and wires to a direct node. An upgrade requires consent under the current key.", "http-api/actions", "treasury_pay"],
  contract: ["/improve", "Check address, circuit and certificate at POST /improve/check first. Submit kind = bounty_improve with address_hex, salt, next_circuit_code_hex, zolean_cert_hex, to, to_new_commitment, auth_hex and the signer_pubkey_hex if applicable.", "replaceable-verifiers/paid-improvement", "improvement"],
  "dark-ladder": ["/market", "Use dark_ladder_post, dark_ladder_tap_out or dark_ladder_sweep. A tap-out needs both signatures.", "http-api/clearing-venues", "ladder"],
  "autopoietic-venue": ["/markets/quote", "Use venue = autopoietic_venue with address, opening = true, and optional position or tip. On proof networks quote venue = venue_order and submit act = venue_order (lock, burn, tick, endow, trade, residual).", "http-api/clearing-venues"],
  "scoring-dealer": ["/markets/quote", "Use venue = scoring_dealer with the claim market address, receive and deliver.", "http-api/clearing-venues", "dealer-quote"],
  "polytope-margin": ["/markets", "Read polytopeCovers by escrow address. The margin quote uses venue = portfolio_margin.", "http-api/clearing-venues"],
  evm: ["/evm", "Read the earlier EVM accounts here. A registered EVM circuit has its own program key and address.", "http-api/evm-accounts"],
  kernel: ["/submit", "On a direct node use kind = kernel_bounty_improve with address_hex, salt, slbc_hex, slrn_hex, certificate_hex and finder_hex. For a local payout supply to, to_new_commitment, auth_hex and any signer_pubkey_hex.", "http-api/kernel-bounties", "kernel-improvement"],
  identity: ["/verifier/check", "Check verifier and certificate with this account’s address. Include programs and same to check the proposed translation. This only checks the proposal.", "replaceable-verifiers/who-may-replace-a-verifier", "verifier"],
  agent: ["/submit", "For a letter use kind = agent_move with address_hex, number, what and with. Set what.move to mail with words and fee. Supply account, new_commitment, auth_hex and any signer_pubkey_hex under with.", "http-api/agents", "letter"],
  store: ["/markets", "Read the bundle hall’s stores and goods in their listed order.", "trading/the-acts"],
  child: ["/child", "Read the state of this child by its number.", "ledgers"],
};

function AccountReference(p: { item: Thing | undefined; address: string }) {
  const proof = () => RESULTS[p.item?.kind ?? "account"];
  const request = () => p.item && REQUESTS[p.item.kind];
  const http = () => {
    const r = request();
    if (!r) return `curl -fsS "$NODE/light/account/${p.address}"`;
    const path = p.item?.kind === "child" ? "/child/" + p.item.of.number : r[0];
    return r[3] ? `curl -fsS -H 'Content-Type: application/json' --data-binary @${r[3]}.json "$NODE${path}"` : `curl -fsS "$NODE${path}"`;
  };
  const command = () => {
    switch (p.item?.kind) {
      case "identity": return `solana-squared agile improve --network net/network.toml --address ${p.address} --offers offers --name tree --key me.seed`;
      case "contract": return `solana-squared bounty improve --network net/network.toml --contract ${p.address} --key me.seed --offers offers --name "$CIRCUIT"`;
      case "agent": return `solana-squared agent collect --network net/network.toml --agent ${p.address} --key me.seed`;
    }
  };
  return <ProvenanceFooter paths={["/light/account/" + p.address, "/explore/account/" + p.address]} action={
    <Show when={request()}><details class="chapter">
      <summary>Use this account without the app</summary>
      <p class="mono">{base58(p.address)}</p>
      <Show when={request()}>{r => <>
        <h3><code>{r()[3] ? "POST " : "GET "}{p.item?.kind === "child" ? "/child/" + p.item.of.number : r()[0]}</code></h3>
        <p>{r()[1]} <a href={"#/docs/" + r()[2]}>Request format</a></p>
      </>}</Show>
      <p class="note">Set NODE to your node URL. <Show when={request()?.[3]}>{file => <>Use the complete wallet or client request in <code>{file()}.json</code>. Verify the destination and amounts before sending.</>}</Show></p>
      <div class="snippet"><pre>{http()}</pre><CopyButton text={http()} name="Copy HTTP command" /></div>
      <Show when={command()}>{cmd => <div class="snippet">
        <p class="note">{p.item?.kind === "agent" ? "Collect an outstanding payment using your local account key." :
          "Use your local account key and certified offers. Choose the offer name before running this command."}</p>
        <pre>{cmd()}</pre><CopyButton text={cmd()} name="Copy command" />
      </div>}</Show>
    </details></Show>
  }>
      <Show when={proof()} fallback={<BookScope />}>{r => <>
      <p>{r()[0]}</p>
      <p><TheoremChip name={r()[1]} path={`${p.item?.kind === "evm" ? "dreggference/lean/Dreggference" : "panzk/lean/PanZk"}/${r()[2]}.lean`} /></p>
      <a href={"#/docs/" + r()[3]}>Assumptions and scope</a>
      </>}</Show>
      <p class="fine">This result concerns the model. The balance check above covers the signed state separately from the node’s descriptions.</p>
  </ProvenanceFooter>;
}
