// SPDX-License-Identifier: AGPL-3.0-or-later
// Interactive Zero-SOL Ethereum / Base OrderEscrow Onboarding card mounting `../evm_onboarding.ts`:
// real EIP-1193 `window.ethereum` detection (`maker`, `offer`, `fund`) + exact 376 B terms / 130 B invoice / 394 B `fund()` calldata / ERC-7683 EIP-712 digest,
// Preview only until worker-backed orderNote, deployment origin, genesis and settlement are wired.
import { Show, createMemo, createSignal } from "solid-js";
import { address32, hex, unhex } from "../../wallet-ext/src/wire";
import type { Chain } from "../chain";
import {
  type Eip1193,
  type Escrow,
  INVOICE,
  type Plan,
  SHIELD_FEE,
  TERMS,
  draft,
  fund,
  fundCall,
  gaslessOrder,
  invoice,
  maker,
  makerOf,
  memoDigest,
  offer,
  orderId,
  read,
  scope,
  terms,
  typedData,
  typedDigest,
} from "../evm_onboarding";
import { decimal, sol, units } from "../format";
import type { Session } from "../session";
import { Badge, Choice, Copy, Facts, Field, Go, Panel, doing } from "../ui";

const PREVIEW_ESCROW_HEX = "0x" + "e5".repeat(20);
const PREVIEW_MAKER = new Uint8Array(20).fill(0xa1);
const PREVIEW_PROGRAM = new Uint8Array(32).fill(0x11);
const PREVIEW_GENESIS = new Uint8Array(32).fill(0x22);
const PREVIEW_VAULT = new Uint8Array(32).fill(0x33);
const PREVIEW_ACCOUNT = new Uint8Array(32).fill(0x44);
const PREVIEW_BACK = new Uint8Array(32).fill(0x55);
const PREVIEW_NULLIFIER = new Uint8Array(32).fill(0x66);
const PREVIEW_ORIGIN_BASE = new Uint8Array(32).fill(0x77);
const PREVIEW_ORIGIN_ETH = new Uint8Array(32).fill(0x78);
const PREVIEW_NOTE = new Uint8Array(32).fill(0x88);
const PREVIEW_MEMO = memoDigest(new Uint8Array(64).fill(0x99), new Uint8Array(40).fill(0xaa));

function eip1193Provider(): Eip1193 | undefined {
  const w = globalThis as { ethereum?: Eip1193 };
  return w.ethereum && typeof w.ethereum.request === "function" ? w.ethereum : undefined;
}

function parseEvmAddress(text: string): Uint8Array | null {
  const clean = text.trim();
  if (!/^0x[0-9a-fA-F]{40}$/.test(clean)) return null;
  return unhex(clean.slice(2).toLowerCase());
}

export function EvmOnboardingCard(p: { chain?: Chain | undefined; session?: Session | undefined }) {
  const hasProvider = () => eip1193Provider() !== undefined;
  const [targetChain, setTargetChain] = createSignal<"base" | "ethereum">("base");
  const [ethAmount, setEthAmount] = createSignal("0.025");
  const [solNoteAmount, setSolNoteAmount] = createSignal("0.5");
  const [escrowHex, setEscrowHex] = createSignal(PREVIEW_ESCROW_HEX);
  const [connectedMaker, setConnectedMaker] = createSignal<Uint8Array | null>(null);
  const [livePlan, setLivePlan] = createSignal<Plan | null>(null);
  const [txHash, setTxHash] = createSignal<string>();
  const [signedOfferHex, setSignedOfferHex] = createSignal<string>();

  // A live order needs the escrow's origin and genesis, a note that the wallet's own module makes, and a reader of the record that settles it.
  const liveOnboarding = false;
  const isPreviewEscrow = () => !liveOnboarding || escrowHex().trim().toLowerCase() === PREVIEW_ESCROW_HEX;

  const escrow = createMemo<Escrow | { error: string }>(() => {
    const addr = parseEvmAddress(escrowHex());
    if (!addr || !addr.some(b => b !== 0)) return { error: "Escrow address must be a non-zero 20-byte 0x hex address." };
    const isBase = targetChain() === "base";
    return {
      chainId: isBase ? 8453n : 1n,
      address: addr,
      origin: isBase ? PREVIEW_ORIGIN_BASE : PREVIEW_ORIGIN_ETH,
    };
  });

  const vaultScope = createMemo(() => {
    const net = p.chain?.network();
    if (net) {
      return scope(unhex(net.bridge), PREVIEW_GENESIS, unhex(net.vault));
    }
    return scope(PREVIEW_PROGRAM, PREVIEW_GENESIS, PREVIEW_VAULT);
  });

  const built = createMemo(() => {
    const e = escrow();
    if ("error" in e) return { error: e.error };
    const wei = units(ethAmount(), 18);
    const noteLamports = units(solNoteAmount(), 9);
    if (!wei || wei <= 0n) return { error: "Enter an ETH amount above zero." };
    if (!noteLamports || noteLamports <= 0n) return { error: "Enter a shielded SOL note amount above zero." };
    const active = livePlan();
    const plan: Plan = active ?? {
      origin: e.origin,
      maker: connectedMaker() ?? PREVIEW_MAKER,
      wei,
      scope: vaultScope(),
      lamports: noteLamports + SHIELD_FEE,
      account: PREVIEW_ACCOUNT,
      back: p.session?.me() ? unhex(address32(p.session.me()!.address)) : PREVIEW_BACK,
      expiry: BigInt(Math.floor(Date.now() / 1000) + 3600),
      nullifier: PREVIEW_NULLIFIER,
      note: PREVIEW_NOTE,
      memo: PREVIEW_MEMO,
    };
    const termsBytes = terms(plan);
    const invoiceBytes = invoice(plan);
    // Round-trip verify canonical decoding (`evm_onboarding.ts:read`)
    read(termsBytes, invoiceBytes, plan.memo);
    const id = orderId(plan);
    const call = fundCall(plan);
    const digest = typedDigest(plan, e);
    const gasless = gaslessOrder(plan, e);
    const eip712 = typedData(plan, e);
    return { escrow: e, plan, termsBytes, invoiceBytes, id, call, digest, gasless, eip712, isWalletDraft: active !== null };
  });

  const connectWallet = doing(async () => {
    const eth = eip1193Provider();
    if (!eth) throw new Error("No EIP-1193 Ethereum wallet (window.ethereum) found in this browser.");
    const e = escrow();
    if ("error" in e) throw new Error(e.error);
    const addr = await maker(eth, e);
    setConnectedMaker(addr);
    setLivePlan(null);
    return `Connected Ethereum maker 0x${hex(addr)} on chain ${String(e.chainId)}.`;
  });

  const draftWithSolana2 = doing(async () => {
    if (isPreviewEscrow()) throw new Error("Wallet drafting is unavailable in preview mode.");
    if (!p.session?.me() || !p.chain?.network()?.oneTime) {
      throw new Error("Open a Solana² wallet on a connected proof-settled network to derive a real orderNote.");
    }
    const e = escrow();
    if ("error" in e) throw new Error(e.error);
    const wei = units(ethAmount(), 18), lamports = units(solNoteAmount(), 9);
    if (!wei || !lamports) throw new Error("Enter positive ETH and SOL amounts.");
    const m = makerOf(p.session.ledger(), unhex(address32(p.session.me()!.address)));
    const next = await draft(m, e, { scope: vaultScope() }, {
      maker: connectedMaker() ?? PREVIEW_MAKER,
      wei,
      lamports,
      now: BigInt(Math.floor(Date.now() / 1000)),
      seconds: 3600n,
    });
    setLivePlan(next);
    return `Drafted a shielded order note (${hex(next.note).slice(0, 12)}…) with 0 SOL needed on Solana.`;
  });

  const signOfferAction = doing(async () => {
    if (isPreviewEscrow()) throw new Error("Signing is unavailable in preview mode.");
    const eth = eip1193Provider();
    if (!eth) throw new Error("No EIP-1193 wallet detected in this browser.");
    const b = built();
    if ("error" in b) throw new Error(b.error);
    if (!connectedMaker()) throw new Error("Connect your Ethereum wallet first so the order names your maker address.");
    const res = await offer(eth, b.escrow, b.plan);
    setSignedOfferHex("0x" + hex(res.signature));
    return `Signed ERC-7683 GaslessCrossChainOrder (${res.order.length} B order, 65 B EIP-712 sig, 0 ETH moved).`;
  });

  const fundEscrowAction = doing(async () => {
    const eth = eip1193Provider();
    if (!eth) throw new Error("No EIP-1193 wallet detected in this browser.");
    if (isPreviewEscrow()) {
      throw new Error("Funding is unavailable in preview mode.");
    }
    const b = built();
    if ("error" in b) throw new Error(b.error);
    const hash = await fund(eth, b.escrow, b.plan);
    setTxHash(hash);
    return `Submitted 1-sig OrderEscrow.fund() transaction ${hash}.`;
  });

  const badge = () => {
    if (hasProvider() && connectedMaker() && !isPreviewEscrow()) return { kind: "ok" as const, text: "EIP-1193 Ready · Live Escrow" };
    if (hasProvider()) return { kind: "wait" as const, text: "EIP-1193 Detected · Preview Escrow" };
    return { kind: "local" as const, text: "Preview Mode · No EIP-1193 Wallet" };
  };

  return (
    <Panel
      title="Zero-SOL Ethereum / Base OrderEscrow Onboarding"
      side={<Badge kind={badge().kind}>{badge().text}</Badge>}
      note="Preview mode. Inspect the order, invoice, funding calldata and EIP-712 digest locally. Wallet drafting, signing, funding and settlement are unavailable here."
    >
      <div class="form" data-testid="evm-onboarding-card">
        <Choice
          name="Origin EVM chain"
          of={[
            ["base", "Base (8453)"],
            ["ethereum", "Ethereum (1)"],
          ]}
          value={targetChain()}
          set={v => {
            setTargetChain(v);
            setLivePlan(null);
          }}
        />
        <div class="pair">
          <Field
            name="Sell ETH on origin"
            unit="ETH"
            value={ethAmount()}
            set={v => {
              setEthAmount(v);
              setLivePlan(null);
            }}
            numeric
          />
          <Field
            name="Target shielded SOL note"
            unit="SOL"
            value={solNoteAmount()}
            set={v => {
              setSolNoteAmount(v);
              setLivePlan(null);
            }}
            numeric
            help={`Order asks for +${sol(SHIELD_FEE)} shield fee`}
          />
        </div>
        <Field
          name="OrderEscrow contract"
          value={escrowHex()}
          set={v => {
            setEscrowHex(v);
            setLivePlan(null);
          }}
          help="Preview only. Enter an address to inspect how the order would be encoded."
        />

        <Show when={"error" in built() ? built().error : undefined}>
          {err => <p class="outcome" data-is="failed" role="alert">{err()}</p>}
        </Show>

        <Show when={!("error" in built()) ? built() : undefined}>
          {b => {
            const ok = () => b() as Exclude<ReturnType<typeof built>, { error: string }>;
            return (
              <>
                <Facts
                  of={[
                    hasProvider()
                      ? connectedMaker()
                        ? ["EIP-1193 wallet", <Copy text={"0x" + hex(connectedMaker()!)} head={10} tail={6} what="connected Ethereum address" />, "good"]
                        : ["EIP-1193 wallet", "Detected (window.ethereum) — click Connect below"]
                      : ["EIP-1193 wallet", "Not detected in this browser (fallback preview mode)", "quiet"],
                    [
                      "Note commitment",
                      <>
                        <Copy text={"0x" + hex(ok().plan.note)} head={12} tail={6} what="the note commitment" />{" "}
                        <small>({ok().isWalletDraft ? "wallet orderNote" : "preview note"})</small>
                      </>,
                    ],
                    [
                      "Order total on Solana",
                      `${sol(ok().plan.lamports)} (${decimal(ok().plan.lamports - SHIELD_FEE, 9)} SOL note + ${sol(SHIELD_FEE)} fee)`,
                    ],
                    ["Order ID (keccak256)", <Copy text={"0x" + hex(ok().id)} head={12} tail={6} what="the order id" />],
                    ["ERC-7683 EIP-712 digest", <Copy text={"0x" + hex(ok().digest)} head={12} tail={6} what="the EIP-712 digest" />],
                    [
                      "Wire packet lengths",
                      `${ok().termsBytes.length} B terms (${TERMS}) · ${ok().invoiceBytes.length} B invoice (${INVOICE}) · ${ok().call.length} B fund()`,
                    ],
                  ]}
                />

                <div class="actions">
                  <Go
                    of={connectWallet}
                    name={connectedMaker() ? "Reconnect EIP-1193 wallet" : "Connect Ethereum wallet"}
                    busy="Requesting eth_requestAccounts…"
                    disabled={!hasProvider()}
                    quiet={!hasProvider() || connectedMaker() !== null}
                  />
                  <Show when={liveOnboarding && p.session?.me() && p.chain?.network()?.oneTime}>
                    <Go of={draftWithSolana2} name="Draft with my Solana² wallet" busy="Deriving orderNote…" quiet />
                  </Show>
                  <Go
                    of={signOfferAction}
                    name="Sign ERC-7683 offer (0 ETH)"
                    busy="Waiting for EIP-712 signature…"
                    disabled={isPreviewEscrow() || !hasProvider() || !connectedMaker()}
                    quiet
                  />
                  <Go
                    of={fundEscrowAction}
                    name={isPreviewEscrow() ? "Fund OrderEscrow (preview only)" : "Fund OrderEscrow (1 tx)"}
                    busy="Waiting for Ethereum tx…"
                    disabled={!hasProvider() || isPreviewEscrow()}
                  />
                </div>

                <Show when={signedOfferHex()}>
                  {sig => <p class="fine">EIP-712 offer signature: <Copy text={sig()} head={14} tail={8} what="the EIP-712 signature" /></p>}
                </Show>
                <Show when={txHash()}>
                  {h => <p class="fine">Origin funding tx: <Copy text={h()} head={14} tail={8} what="the funding tx hash" /></p>}
                </Show>

                <details class="more">
                  <summary>Inspect ERC-7683 typedData &amp; {ok().call.length} B <code>fund()</code> calldata</summary>
                  <Facts
                    of={[
                      ["fund() calldata", <Copy text={"0x" + hex(ok().call)} head={18} tail={8} what="the fund calldata" />],
                      ["Gasless order bytes", `${ok().gasless.length} bytes (ABI-encoded GaslessCrossChainOrder)`],
                    ]}
                  />
                  <pre class="more">{JSON.stringify(ok().eip712, null, 2)}</pre>
                </details>
              </>
            );
          }}
        </Show>
      </div>
    </Panel>
  );
}
