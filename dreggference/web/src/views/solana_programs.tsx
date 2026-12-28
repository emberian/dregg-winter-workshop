// SPDX-License-Identifier: AGPL-3.0-or-later
// Solana programs on the ledger: deploy a .so that somebody has, call one that anybody deployed, and read what its accounts hold. Every node runs a program as Solana does. The deployment is
// signed by the wallet for the bytes of the file, and it is for good.
import { Show, createResource, createSignal } from "solid-js";
import type { Deployment, Deployments, ProgramQuote } from "../../wallet-ext/src/node";
import { MOST_PROGRAM, addressOf, programPrice, readAccounts, readData } from "../../wallet-ext/src/programs";
import { hex, unhex } from "../../wallet-ext/src/wire";
import { supported } from "../../wallet-ext/src/program_queue";
import { QueuedProgram, localQueue } from "./queued_program";
import type { Chain } from "../chain";
import { base58, count, said, short, size, sol, units } from "../format";
import type { Session } from "../session";
import { Copy, type Fact, Facts, Field, Go, Panel, Rows, doing } from "../ui";

type Here = { chain: Chain; session: Session };
const direct = (chain: Chain, view: Deployments) => view.calls === true && chain.network()?.l1Proofs?.room !== "custody-span";
const href = (address: string) => "#/apps/solana/" + address;

/** What nobody finds out before it is too late unless it is said here. */
function Forever() {
  return <ul class="fine">
    <li>Nobody can change a program, take it back or have the payment again. A new version is another program at another address.</li>
    <li>Whoever reads the ledger has the file.</li>
    <li>If the vault of this network ever freezes, SOL in accounts that a program made here, and in the program’s own account, cannot be taken out of it.</li>
    <li>A program sees the rent and no clock. Its accounts live on this ledger and never go to Solana. That nothing is at an address here says nothing of Solana.</li>
  </ul>;
}

const lacks = (l: readonly string[]): Fact[] => l.length ? [["The ledger does not answer", `${l.join(", ")}. A run that comes to one of them fails`, "bad"]] : [];

function Deploy(p: Here & { priced: Deployments; then: () => void }) {
  const { chain, session } = p;
  const callable = (version: number) => direct(chain, p.priced) || (localQueue(p, p.priced) && supported(version));
  const [file, setFile] = createSignal<{ note: string; bytes: Uint8Array<ArrayBuffer> }>(), [number, setNumber] = createSignal("0");
  const [quote, setQuote] = createSignal<ProgramQuote>(), [made, setMade] = createSignal<ProgramQuote>();
  let input: HTMLInputElement | undefined;
  const look = doing(async () => {
    const f = file(), n = number().trim();
    setQuote(undefined);
    if (!f?.bytes.length) return;
    if (!/^[0-9]{1,18}$/.test(n)) throw new Error("The number is a whole number.");
    const q = await chain.node().programCheck(f.bytes, BigInt(n));
    if (f === file() && n === number().trim()) setQuote(q);
  });
  const deploy = doing(async () => {
    const f = file(), q = quote();
    if (!f || !q) return;
    const n = BigInt(number().trim());
    await session.actEntry(l => l.deployProgram(f.bytes, n, q), true);
    setMade(q); setQuote(undefined); setFile(undefined);
    if (input) input.value = "";
    p.then();
  });
  const choose = async (f: File | undefined) => {
    look.clear(); deploy.clear(); setMade(undefined); setQuote(undefined); setFile(undefined);
    if (!f) return;
    if (f.size > MOST_PROGRAM) { setFile({ note: `This file has ${size(f.size)}. A program has ${size(MOST_PROGRAM)} at most.`, bytes: new Uint8Array() }); return; }
    setFile({ note: size(f.size), bytes: new Uint8Array(await f.arrayBuffer()) });
    await look.start();
  };
  return <Panel title="Deploy a program" note="Choose the .so that cargo build-sbf wrote, for sBPF versions 0 to 3. The node reads it as Solana’s loader does and says what it would be here.">
    <form class="form" onSubmit={e => e.preventDefault()}>
      <label class="field"><span>Program file</span>
        <input ref={input} type="file" accept=".so" disabled={deploy.state().is === "busy"} onChange={e => void choose(e.currentTarget.files?.[0])} />
        <small>{file()?.note ?? `${size(MOST_PROGRAM)} at most, ${p.priced.perByte} lamports a byte`}</small>
      </label>
      <Field name="Number" numeric value={number()} set={v => { setNumber(v); setQuote(undefined); look.clear(); }} help="The address is made of the program and this number. Take another number for a second copy." />
      <Show when={file()?.bytes.length && !quote()}><Go of={look} name="Look at the file" busy="Reading the file…" quiet /></Show>
      <Show when={quote()}>{q => <>
        <Facts of={[
          ["It will be at", <Copy text={base58(q().address_hex)} what="the program’s address" />],
          ["Costs", sol(programPrice(q().bytes)) + ", which the ledger keeps"],
          ["The file", `${size(q().bytes)}, sBPF version ${q().version}`],
          ["SHA-256", <Copy text={q().file_hex} what="the file’s hash" />],
          ...lacks(q().lacks),
        ]} />
        <Forever />
        <Show when={session.me()} fallback={<p><a href="#/you">Open your wallet</a> to deploy it.</p>}>
          <Show when={!callable(q().version)}><p class="fine" role="status">Nobody can call a program on this network yet, and the payment is not given back.</p></Show>
          <Go of={deploy} name={`Deploy for ${sol(programPrice(q().bytes))}`} busy="Waiting for its batch…" />
        </Show>
      </>}</Show>
    </form>
    <Show when={made()}>{at => <p class="outcome" data-is="done" role="status">
      The program is in the ledger, and its deployment is final when Solana settles its batch. {callable(at().version) ? <>It runs from the next batch on. <a href={href(at().address_hex)}>Call it</a></> : <>Nobody can call it until this network’s proof takes calls. <a href={href(at().address_hex)}>See it</a></>}
    </p>}</Show>
    <p class="fine">A program that has its own address compiled in (<code>declare_id!</code>, and so every Anchor program) needs its address before it is built. That goes with the command
      line: <code>solana-squared solana-program reserve</code>, then <code>deploy --at</code>.</p>
  </Panel>;
}

/** What is at an address, by the committee's header. */
function ReadAccount(p: Here) {
  const [address, setAddress] = createSignal(""), [found, setFound] = createSignal<{ lamports: string; owner: string | null; data: string }>();
  const read = doing(async () => {
    setFound(undefined);
    const a = await (await p.session.anyLedger()).accountAt(addressOf(address()));
    if (!a) return "Nothing is at that address.";
    setFound({ lamports: a.lamports, owner: a.held?.owner ?? null, data: a.held?.data ?? "" });
  });
  return <Panel title="Read an account" note="Held against the header that the committee signed. A program’s account is its owner, its SOL and its data.">
    <form class="form" onInput={read.clear} onSubmit={e => { e.preventDefault(); void read.start(); }}>
      <Field name="Address" value={address()} set={setAddress} placeholder="base58 or hex" />
      <Go of={read} name="Read it" busy="Reading…" quiet disabled={!address().trim()} />
    </form>
    <Show when={found()}>{f => <>
      <Facts of={[["Holds", sol(f().lamports)], ["Owner", f().owner ? <Copy text={base58(f().owner!)} what="the owning program" /> : "No program: an address with SOL"], ["Data", `${count(f().data.length / 2)} bytes`]]} />
      <Show when={f().data}><pre class="snippet" tabindex="0">{f().data.replace(/(.{64})/g, "$1\n").trimEnd()}</pre></Show>
    </>}</Show>
  </Panel>;
}

/** `Pubkey::find_program_address`: the first of the bumps 255, 254, … whose digest is no point of the curve. */
async function derivedAddress(text: string, program: string, payer: string | undefined): Promise<{ derived: string; bump: number }> {
  const seeds = text.split("\n").map(l => l.trim()).filter(Boolean).map(l => {
    if (l === "payer") { if (!payer) throw new Error("Open your wallet for the seed payer."); return unhex(payer); }
    return l.startsWith("0x") || l.startsWith('"') ? readData(l) : unhex(addressOf(l));
  });
  if (seeds.length > 15 || seeds.some(s => s.length > 32)) throw new Error("A program takes 15 seeds of 32 bytes at most.");
  const { ed25519 } = await import("@noble/curves/ed25519.js");
  const front = seeds.map(hex).join(""), back = program + hex(new TextEncoder().encode("ProgramDerivedAddress"));
  for (let bump = 255; bump >= 0; bump--) {
    const all = new Uint8Array(unhex(front + bump.toString(16).padStart(2, "0") + back));
    const h = hex(new Uint8Array(await crypto.subtle.digest("SHA-256", all)));
    try { ed25519.Point.fromHex(h, true); } catch { return { derived: h, bump }; }
  }
  throw new Error("No address for these seeds.");
}

function OneProgram(p: Here & { address: string }) {
  const { chain, session } = p;
  const mine = () => session.me() && session.ledger().wallet.account?.publicKey;
  const [got] = createResource(() => chain.network() && [p.address, chain.state()?.batches].join(" "),
    async (): Promise<{ of: (Deployment & { elf_hex: string }) | null; all: Deployments } | { error: string }> => { try { const [of, all] = await Promise.all([chain.node().program(p.address), chain.node().programs()]); return { of, all }; } catch (e) { return { error: said(e) }; } });
  const answer = () => { const g = got.latest; return g && "of" in g ? g : undefined; };
  const trouble = () => { const g = got.latest; return g && "error" in g ? g.error : undefined; };
  const [has] = createResource(() => { const me = mine(); return me && [me, chain.state()?.batches].join(" "); },
    async () => { const me = mine(); try { return me ? (await session.ledger().accountAt(me))?.lamports ?? "0" : undefined; } catch { return undefined; } });
  const [accounts, setAccounts] = createSignal(""), [data, setData] = createSignal(""), [seq, setSeq] = createSignal<string>();
  const [seeds, setSeeds] = createSignal(""), [derived, setDerived] = createSignal<string>(), [sum, setSum] = createSignal("");
  const call = doing(async () => {
    setSeq(undefined);
    const me = mine();
    if (!me) throw new Error("Open your wallet first.");
    setSeq((await session.actEntry(l => l.callProgram(p.address, readAccounts(accounts(), me), readData(data())), true)).seq);
  });
  const derive = doing(async () => {
    setDerived(undefined);
    const { derived: at, bump } = await derivedAddress(seeds(), p.address, mine());
    setDerived(base58(at));
    return `Bump ${bump}.`;
  });
  const payIn = doing(async () => {
    const me = mine(), n = units(sum(), 9);
    if (!me || n === undefined || n <= 0n) throw new Error("Enter an amount in SOL.");
    await session.payIn(me, n);
    setSum("");
    return "Solana has the payment. It is at your address here when a batch has taken it in.";
  });
  const save = (elf: string) => {
    const url = URL.createObjectURL(new Blob([new Uint8Array(unhex(elf))], { type: "application/octet-stream" })), a = document.createElement("a");
    a.href = url; a.download = base58(p.address) + ".so"; a.click();
    setTimeout(() => URL.revokeObjectURL(url), 10_000);
  };
  return <>
    <nav class="crumbs"><a href="#/apps">Apps</a> <a href="#/apps/solana">Solana programs</a></nav>
    <h1>Program {short(base58(p.address), 6, 6)}</h1>
    <Show when={trouble()}>{why => <p class="banner" role="alert">{why()}</p>}</Show>
    <Show when={answer()} fallback={<Show when={!trouble()}><p class="empty" role="status">Reading the program…</p></Show>}>{a =>
      <Show when={a().of} fallback={<p class="empty">No program was deployed at this address.</p>}>{d => <div class="columns">
        <Panel title="What it is" side={<button type="button" onClick={() => save(d().elf_hex)}>Download the file</button>}>
          <Facts of={[["Address", <Copy text={base58(p.address)} what="the program’s address" />], ["Size", size(d().bytes)], ["sBPF version", String(d().version)],
            ["Name in the ledger", <Copy text={d().name_hex} what="the program’s name" />], ["Holds", sol(d().lamports)], ...lacks(d().lacks)]} />
          <p class="fine">Nobody can change it. The wallet does not know what it does: read its source, build it, and compare the name that solana-squared solana-program check gives your file with the one above before you give it anything.</p>
        </Panel>
        <Show when={direct(chain, a().all)} fallback={<QueuedProgram chain={chain} session={session} address={p.address} deployed={d()} view={a().all} />}><Panel title="Call it" note="One instruction, which your Solana address signs. It pays 5,000 lamports out of what it has in this ledger.">
          <Show when={mine()} fallback={<p class="empty"><a href="#/you">Open your wallet</a> to call a program.</p>}>{me => <>
            <Facts of={[["Your address", <Copy text={base58(me())} what="your Solana address" />], has.latest === "0" ? ["It has here", "Nothing", "bad"] : ["It has here", has.latest === undefined ? "…" : sol(has.latest)]]} />
            <Show when={has.latest === "0"}><form class="form" onInput={payIn.clear} onSubmit={e => e.preventDefault()}>
              <Field name="Pay in" numeric unit="SOL" value={sum()} set={setSum} help="From a connected Solana wallet to your address in this ledger." />
              <Go of={payIn} name="Pay in" busy="Waiting for Solana…" quiet disabled={!sum().trim()} />
            </form></Show>
            <form class="form" onInput={() => { call.clear(); setSeq(undefined); }} onSubmit={e => e.preventDefault()}>
              <Field name="Accounts" area value={accounts()} set={setAccounts} placeholder={"payer:ws\nsystem"}
                help="One a line, in the order that the program takes them: an address, payer for yours, or system. Then :w where the program may write to it, :s where you sign." />
              <Field name="Data" value={data()} set={setData} placeholder={'0401, or "text"'} help="Bytes in hex, or text between double quotes." />
              <Go of={call} name="Sign and call" busy="Waiting for its batch…" />
            </form>
            <Show when={seq()}>{n => <p class="outcome" data-is="done" role="status">It ran in <a href={"#/network/batch/" + n()}>batch {count(BigInt(n()))}</a>.</p>}</Show>
          </>}</Show>
        </Panel></Show>
        <Panel title="An address of the program" note="Programs keep accounts at addresses made of seeds. Give the seeds as the program has them.">
          <form class="form" onInput={derive.clear} onSubmit={e => e.preventDefault()}>
            <Field name="Seeds" area value={seeds()} set={setSeeds} placeholder={'"counter"\npayer'} help="One a line: text between double quotes, an address, payer, or bytes in hex after 0x." />
            <Go of={derive} name="Find the address" quiet disabled={!seeds().trim()} />
          </form>
          <Show when={derived()}>{x => <Copy text={x()} what="the derived address" />}</Show>
        </Panel>
        <ReadAccount chain={chain} session={session} />
      </div>}</Show>
    }</Show>
  </>;
}

export function SolanaPrograms(p: Here & { at: string }) {
  const { chain, session } = p;
  const [got, { refetch }] = createResource(() => !p.at && chain.network() && "at " + chain.state()?.batches,
    async (): Promise<Deployments | { error: string }> => { try { return await chain.node().programs(); } catch (e) { return { error: said(e) }; } });
  const all = () => { const g = got.latest; return g && !("error" in g) ? g : undefined; };
  const trouble = () => { const g = got.latest; return g && "error" in g ? g.error : undefined; };
  return <Show when={!p.at} fallback={<Show when={p.at} keyed>{a => /^[0-9a-f]{64}$/.test(a) ? <OneProgram chain={chain} session={session} address={a} /> : <h1>Not a program’s address</h1>}</Show>}>
    <nav class="crumbs"><a href="#/apps">Apps</a></nav>
    <h1>Solana programs</h1>
    <Show when={trouble()}>{why => <p class="banner" role="alert">{why()}</p>}</Show>
    <Show when={all()} fallback={<Show when={!trouble()}><p class="empty" role="status">Reading the ledger…</p></Show>}>{l =>
      <Show when={l().runs} fallback={<p class="empty">Nobody deploys programs on this network: its vault is of the older kind, whose ledger runs none.</p>}><div class="columns">
        <Show when={!direct(chain, l()) && !localQueue(p, l())}><p class="banner" role="status">The proof of this network’s batches does not take calls of programs yet. You can deploy one, and nobody can call it until the proof does.</p></Show>
        <Deploy chain={chain} session={session} priced={l()} then={() => void refetch()} />
        <Panel title="Deployed here" note={direct(chain, l()) ? "Anybody deployed these, and anybody calls them." : "Anybody deployed these."}>
          <Show when={l().programs.length} fallback={<p class="empty">None yet.</p>}>
            <Rows each={l().programs} by={(x: Deployment) => x.address_hex}>{x =>
              <p><a href={href(x.address_hex)} class="mono">{short(base58(x.address_hex), 8, 8)}</a> <small>{size(x.bytes)}, sBPF version {x.version}</small></p>}</Rows>
          </Show>
        </Panel>
        <ReadAccount chain={chain} session={session} />
      </div></Show>
    }</Show>
  </Show>;
}
