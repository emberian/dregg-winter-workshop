// SPDX-License-Identifier: AGPL-3.0-or-later
// From ether to a private note, by an order (`panzk_zkvm::solana_squared::evm_onboarding`, Lean `Dreggference.Evm.ShieldedIntentOnboarding`).
//
// The maker's wallet here opens an account of the ledger, which costs nothing, and draws a note of its own. The order asks for a deposit to that account, and its
// terms name the note. A solver fills it on Solana and is paid the ether by the escrow. Then this wallet pays what arrived into the note, with the fee out of it.
//
// A fill is of the deposit and not of the note: the last step is this wallet's, and until it is done the lamports are in its public account.
// The maker approves one transaction of its Ethereum wallet, `fund`. The escrow takes an order from the maker's address and from no signature: `typedData` is the same order
// in ERC-7683's words, for whoever offers it to solvers before it is funded, and it moves nothing.
import { keccak_256 } from "@noble/hashes/sha3.js";
import type { Ledger } from "../wallet-ext/src/ledger.ts";
import { concat, hex, unhex } from "../wallet-ext/src/wire.ts";

export const TERMS = 376, INVOICE = 130, OUTCOME = 101;
const ORDER_DATA = TERMS + INVOICE + 32, FUND = "b60d4288";
const text = (s: string) => new TextEncoder().encode(s), keccak = (...parts: Uint8Array[]) => keccak_256(concat(parts));
const TERMS_TAG = text("DRGXC/TERMS/v1"), PLAN_TAG = text("DRGXC/ONBOARD/v1"), MEMO_TAG = text("DRGXC/MEMO/v1"), INVOICE_TAG = text("SSQINV01"), SCOPE_TAG = text("DRGPOOL5/SCOPE/v1"), RECORD_TAG = text("JSP2REV1");

const INTENT_FIELDS = [["uint256", "sellWei"], ["uint64", "lamports"], ["bytes32", "note"], ["bytes32", "memo"], ["bytes32", "order"], ["bytes32", "invoice"]] as const;
const ORDER_FIELDS = [["address", "originSettler"], ["address", "user"], ["uint256", "nonce"], ["uint256", "originChainId"], ["uint32", "openDeadline"], ["uint32", "fillDeadline"],
  ["bytes32", "orderDataType"], ["ShieldedIntent", "orderData"]] as const;
const DOMAIN_FIELDS = [["string", "name"], ["string", "version"], ["uint256", "chainId"], ["address", "verifyingContract"]] as const;
const typed = (name: string, of: readonly (readonly [string, string])[]) => `${name}(${of.map(f => f.join(" ")).join(",")})`;
const INTENT_TYPE = typed("ShieldedIntent", INTENT_FIELDS), INTENT_HASH = keccak(text(INTENT_TYPE));
const DOMAIN = { name: "Solana2 private order", version: "1" };

/** An order for a private note. Bytes are as they are on the wire. */
export type Plan = {
  /** The escrow's own name, which it was deployed with: 32 bytes. */
  origin: Uint8Array;
  /** The Ethereum address that funds the order and has the ether back if it expires. */
  maker: Uint8Array;
  wei: bigint;
  /** The vault by its name (`scope`), and the lamports. */
  scope: Uint8Array;
  lamports: bigint;
  /** The account of the ledger that this wallet opened, and the address on Solana that has the lamports back should the vault freeze before a batch took them. */
  account: Uint8Array;
  back: Uint8Array;
  /** Unix seconds. */
  expiry: bigint;
  /** Drawn for this order. The wallet makes the note of it. */
  nullifier: Uint8Array;
  /** The note's commitment, and the digest of its record (`memoDigest`). */
  note: Uint8Array;
  memo: Uint8Array;
};
/** An escrow that is deployed: there is none to fall back on. */
/** Read and independently pin the epoch gate before funding an epoch order. */
export type Epoch = { gate: Uint8Array; refundDelay: bigint; expiresAt: bigint; escrowCodeHash: Uint8Array; gateCodeHash: Uint8Array };
export type Escrow = { chainId: bigint; address: Uint8Array; origin: Uint8Array; epoch?: Epoch };

function need(ok: boolean, why: string): asserts ok { if (!ok) throw new Error(why); }
const sized = (b: Uint8Array, n: number, what: string) => { need(b.length === n, `${what} has ${b.length} bytes and not ${n}.`); return b; };
const some = (b: Uint8Array) => b.some(x => x !== 0);
const same = (a: Uint8Array, b: Uint8Array) => a.length === b.length && a.every((x, i) => x === b[i]);
function be(n: bigint, bytes: number): Uint8Array {
  need(n >= 0n && n < 1n << BigInt(8 * bytes), "A number is out of its range.");
  return unhex(n.toString(16).padStart(2 * bytes, "0"));
}
const big = (b: Uint8Array) => BigInt("0x" + hex(b)), number = (n: bigint) => be(n, 32), left = (a: Uint8Array) => concat([new Uint8Array(32 - a.length), a]);

/** The name of a vault of `program` on the cluster of `genesis`. */
export const scope = (program: Uint8Array, genesis: Uint8Array, vault: Uint8Array) => keccak(SCOPE_TAG, sized(program, 32, "The program"), sized(genesis, 32, "The genesis hash"), sized(vault, 32, "The vault"));
/** What the terms say of the note's sealed record. */
export const memoDigest = (ciphertext: Uint8Array, body: Uint8Array) => keccak(MEMO_TAG, be(BigInt(ciphertext.length), 4), ciphertext, sized(body, 40, "The record's body"));

export function invoice(p: Plan): Uint8Array {
  return concat([INVOICE_TAG, p.scope, be(p.lamports, 8).reverse(), p.account, new Uint8Array(18), p.back]);
}
const nonce = (p: Plan) => keccak(PLAN_TAG, p.note, p.memo, p.account, new Uint8Array(18), p.nullifier);

/** The 376 bytes. It makes none that the vault's program would not read, or the order could be neither filled nor given back. */
export function terms(p: Plan): Uint8Array {
  for (const [b, what] of [[p.origin, "The escrow's name"], [p.scope, "The vault's name"], [p.account, "The account"], [p.back, "Who has the lamports back"], [p.nullifier, "The order's nullifier"], [p.note, "The note"]] as const) {
    need(some(sized(b, 32, what)), `${what} is zero.`);
  }
  sized(p.memo, 32, "The record's digest"); need(some(sized(p.maker, 20, "The maker's address")), "The maker's address is zero.");
  need(!same(p.origin, p.scope), "The escrow and the vault have one name.");
  need(p.wei > 0n && p.lamports > 0n && p.expiry > 0n, "An order for nothing, or without an end.");
  const pin = keccak(invoice(p));
  return concat([p.origin, p.scope, p.nullifier, new Uint8Array(32), be(p.wei, 16), new Uint8Array(32), be(p.lamports, 16), pin, left(p.maker), pin, be(p.expiry, 8), p.note, new Uint8Array(16), nonce(p)]);
}

/** Read an order for a private note, and refuse terms that are not the ones that this plan makes. */
export function read(t: Uint8Array, i: Uint8Array, memo: Uint8Array): Plan {
  sized(t, TERMS, "An order"); sized(i, INVOICE, "An invoice");
  const p: Plan = { origin: t.slice(0, 32), maker: t.slice(236, 256), wei: big(t.subarray(128, 144)), scope: i.slice(8, 40), lamports: big(i.slice(40, 48).reverse()), account: i.slice(48, 80), back: i.slice(98),
    expiry: big(t.subarray(288, 296)), nullifier: t.slice(64, 96), note: t.slice(296, 328), memo };
  need(same(invoice(p), i) && same(terms(p), t), "This is no order for that note, record and account.");
  return p;
}

export const orderId = (p: Plan) => keccak(TERMS_TAG, terms(p));
/** The maker's call of the escrow, which carries `wei`. */
export const fundCall = (p: Plan) => concat([unhex(FUND), TERMS_TAG, terms(p)]);
export const refundCall = (p: Plan) => concat([keccak(text("refund()")).slice(0, 4), TERMS_TAG, terms(p)]);

export function refundDeadline(e: Escrow, p: Plan): bigint {
  const win = e.epoch;
  need(win !== undefined && win.refundDelay > 0n && win.expiresAt < 1n << 64n, "This escrow has no valid epoch window.");
  const origin = keccak(text("DRGXC/ORIGIN/v1"), number(e.chainId), left(sized(win.gate, 20, "The epoch gate")));
  need(same(p.origin, origin) && same(e.origin, origin), "The epoch gate and order origin disagree.");
  const deadline = p.expiry + win.refundDelay;
  need(deadline < win.expiresAt, "The settlement window would extend past this gate's epoch.");
  return deadline;
}

async function checkEpoch(wallet: Eip1193, e: Escrow, p: Plan): Promise<void> {
  const win = e.epoch;
  if (!win) return;
  refundDeadline(e, p);
  for (const [addr, hash] of [[win.gate, win.gateCodeHash], [e.address, win.escrowCodeHash]] as const) {
    const code = await wallet.request({ method: "eth_getCode", params: [x(addr), "latest"] });
    need(typeof code === "string" && /^0x([0-9a-fA-F]{2})+$/.test(code) && same(keccak(unhex(code.slice(2).toLowerCase())), hash),
      "The epoch deployment differs from the pinned code.");
  }
  const result = await wallet.request({ method: "eth_call", params: [
    { to: x(win.gate), data: x(keccak(text("epochWindow()")).slice(0, 4)) }, "latest"] });
  need(typeof result === "string" && result.toLowerCase() === x(concat([number(win.refundDelay), number(win.expiresAt)])),
    "The on-chain settlement window differs from the pinned epoch.");
}

// --- ERC-7683 and EIP-712 ---

export const orderData = (p: Plan) => concat([terms(p), invoice(p), p.memo]);
const deadline = (p: Plan) => { need(p.expiry < 1n << 32n, "An expiry beyond what ERC-7683 can say."); return number(p.expiry); };
const dynamic = (b: Uint8Array) => concat([number(BigInt(b.length)), b, new Uint8Array((32 - b.length % 32) % 32)]);
/** `abi.encode(OnchainCrossChainOrder)`. */
export const onchainOrder = (p: Plan) => concat([number(0x20n), deadline(p), INTENT_HASH, number(0x60n), dynamic(orderData(p))]);
/** `abi.encode(GaslessCrossChainOrder)`. */
export const gaslessOrder = (p: Plan, e: Escrow) => concat([number(0x20n), left(e.address), left(p.maker), nonce(p), number(e.chainId), deadline(p), deadline(p), INTENT_HASH, number(0x100n), dynamic(orderData(p))]);

const plan = (b: Uint8Array) => read(b.slice(0, TERMS), b.slice(TERMS, TERMS + INVOICE), b.slice(TERMS + INVOICE));
/** Read `onchainOrder`, and refuse any other bytes. */
export function readOnchain(b: Uint8Array): Plan {
  const p = plan(b.slice(160, 160 + ORDER_DATA));
  need(same(onchainOrder(p), b), "This order is not laid out as ours are.");
  return p;
}
/** Read `gaslessOrder`, and refuse any other bytes. */
export function readGasless(b: Uint8Array): { plan: Plan; escrow: Escrow } {
  const p = plan(b.slice(320, 320 + ORDER_DATA)), escrow = { chainId: big(b.slice(128, 160)), address: b.slice(44, 64), origin: p.origin };
  need(same(gaslessOrder(p, escrow), b), "This order is not laid out as ours are.");
  return { plan: p, escrow };
}

const x = (b: Uint8Array) => "0x" + hex(b);
/** The order for `eth_signTypedData_v4`: a wallet shows each field by its name. */
export function typedData(p: Plan, e: Escrow) {
  const fields = (of: readonly (readonly [string, string])[]) => of.map(([type, name]) => ({ name, type }));
  deadline(p);
  return {
    types: { EIP712Domain: fields(DOMAIN_FIELDS), GaslessCrossChainOrder: fields(ORDER_FIELDS), ShieldedIntent: fields(INTENT_FIELDS) },
    primaryType: "GaslessCrossChainOrder" as const,
    domain: { ...DOMAIN, chainId: String(e.chainId), verifyingContract: x(e.address) },
    message: {
      originSettler: x(e.address), user: x(p.maker), nonce: String(big(nonce(p))), originChainId: String(e.chainId), openDeadline: String(p.expiry), fillDeadline: String(p.expiry), orderDataType: x(INTENT_HASH),
      orderData: { sellWei: String(p.wei), lamports: String(p.lamports), note: x(p.note), memo: x(p.memo), order: x(orderId(p)), invoice: x(keccak(invoice(p))) },
    },
  };
}
/** The digest that `typedData` is signed by. */
export function typedDigest(p: Plan, e: Escrow): Uint8Array {
  const domain = keccak(keccak(text(typed("EIP712Domain", DOMAIN_FIELDS))), keccak(text(DOMAIN.name)), keccak(text(DOMAIN.version)), number(e.chainId), left(e.address));
  const intent = keccak(INTENT_HASH, number(p.wei), number(p.lamports), p.note, p.memo, orderId(p), keccak(invoice(p)));
  const order = keccak(keccak(text(typed("GaslessCrossChainOrder", ORDER_FIELDS) + INTENT_TYPE)), left(e.address), left(p.maker), nonce(p), number(e.chainId), deadline(p), deadline(p), INTENT_HASH, intent);
  return keccak(Uint8Array.of(0x19, 0x01), domain, order);
}

// --- The record on Solana ---

export type Outcome = { kind: "filled" | "expired"; at: bigint; payer: Uint8Array; payee: Uint8Array };
/** The order's record, the data of an account that `owner` has. `null` where there is none yet. That the account is in a final bank, at the address that the vault's program derives
 *  from the order's id, is for the caller to know. */
export function record(p: Plan, program: Uint8Array, found: { owner: Uint8Array; data: Uint8Array } | null): Outcome | null {
  if (found === null) return null;
  const { owner, data: d } = found, bad = "This is not the record of that order.";
  need(same(owner, program) && d.length === OUTCOME && same(d.subarray(0, 8), RECORD_TAG) && same(d.subarray(8, 40), orderId(p)), bad);
  const at = big(d.subarray(41, 49)), payer = d.slice(49, 81), payee = d.slice(81);
  need(some(payer), bad);
  if (d[40] === 1 && at <= p.expiry && some(payee)) return { kind: "filled", at, payer, payee };
  need(d[40] === 2 && at > p.expiry && !some(payee), bad);
  return { kind: "expired", at, payer, payee };
}

// --- The maker's Ethereum wallet ---

/** What a page is given by an Ethereum wallet (EIP-1193). */
export interface Eip1193 { request(call: { method: string; params?: unknown[] }): Promise<unknown> }
const address = (v: unknown): Uint8Array => { need(typeof v === "string" && /^0x[0-9a-fA-F]{40}$/.test(v), "The Ethereum wallet gave no address."); return unhex(v.slice(2).toLowerCase()); };
const sameChain = (got: unknown, want: bigint): boolean => typeof got === "string" && /^0x[0-9a-fA-F]+$/.test(got) && BigInt(got) === want;
function checkEscrow(e: Escrow, p: Plan): void {
  need(e.chainId > 0n, "The escrow chain is zero.");
  need(some(sized(e.address, 20, "The escrow's address")), "The escrow's address is zero.");
  need(same(p.origin, e.origin), "The order is another escrow's.");
}

/** Ask for the maker's address, on the escrow's chain. */
export async function maker(wallet: Eip1193, e: Escrow): Promise<Uint8Array> {
  need(e.chainId > 0n, "The escrow chain is zero.");
  const accounts = await wallet.request({ method: "eth_requestAccounts" }), chainId = "0x" + e.chainId.toString(16);
  need(Array.isArray(accounts), "The Ethereum wallet gave no address.");
  if (!sameChain(await wallet.request({ method: "eth_chainId" }), e.chainId)) {
    await wallet.request({ method: "wallet_switchEthereumChain", params: [{ chainId }] });
    need(sameChain(await wallet.request({ method: "eth_chainId" }), e.chainId), "The Ethereum wallet is on another chain.");
  }
  return address(accounts[0]);
}
/** Have the maker's wallet send the order with its ether: the one thing it approves. The transaction's hash. */
export async function fund(wallet: Eip1193, e: Escrow, p: Plan): Promise<string> {
  checkEscrow(e, p);
  need(same(await maker(wallet, e), p.maker), "The Ethereum wallet is at another address than the order's maker. The escrow would refuse it.");
  await checkEpoch(wallet, e, p);
  const hash = await wallet.request({ method: "eth_sendTransaction", params: [{ from: x(p.maker), to: x(e.address), value: "0x" + p.wei.toString(16), data: x(fundCall(p)) }] });
  need(typeof hash === "string" && /^0x[0-9a-fA-F]{64}$/.test(hash), "The Ethereum wallet gave no transaction.");
  return hash;
}
/** The native clock escrow returns the order amount to its maker even after the gate stops. */
export async function refund(wallet: Eip1193, e: Escrow, p: Plan): Promise<string> {
  checkEscrow(e, p);
  const after = refundDeadline(e, p);
  need(same(await maker(wallet, e), p.maker), "Select the order's maker account.");
  const block = await wallet.request({ method: "eth_getBlockByNumber", params: ["latest", false] });
  need(block !== null && typeof block === "object" && "timestamp" in block && typeof block.timestamp === "string" && BigInt(block.timestamp) > after,
    "The settlement window is still open.");
  const hash = await wallet.request({ method: "eth_sendTransaction", params: [
    { from: x(p.maker), to: x(e.address), data: x(refundCall(p)) }] });
  need(typeof hash === "string" && /^0x[0-9a-fA-F]{64}$/.test(hash), "The Ethereum wallet gave no transaction.");
  return hash;
}

/** Have the maker's wallet sign the order for solvers to see before it is funded. It moves nothing. */
export async function offer(wallet: Eip1193, e: Escrow, p: Plan): Promise<{ order: Uint8Array; signature: Uint8Array }> {
  checkEscrow(e, p);
  need(same(await maker(wallet, e), p.maker), "The Ethereum wallet is at another address than the order's maker. The escrow would refuse it.");
  await checkEpoch(wallet, e, p);
  const signature = await wallet.request({ method: "eth_signTypedData_v4", params: [x(p.maker), JSON.stringify(typedData(p, e))] });
  need(typeof signature === "string" && /^0x[0-9a-fA-F]{130}$/.test(signature), "The Ethereum wallet gave no signature.");
  return { order: gaslessOrder(p, e), signature: unhex(signature.slice(2).toLowerCase()) };
}

// --- The whole way ---

/** What this wallet does of it. `shield` is told the order's nullifier, so that it makes the note that the order names. */
export interface Maker {
  /** The account of this wallet, opened if there is none. It needs no SOL. */
  account(): Promise<Uint8Array>;
  /** Its address on Solana. */
  address(): Uint8Array;
  /** The note for an order, and the record by which this wallet finds it. */
  note(nullifier: Uint8Array, lamports: bigint): { commitment: Uint8Array; ciphertext: Uint8Array; body: Uint8Array };
  /** Pay `lamports` of the account into that note, and no other: the wallet makes both of the same secret and nullifier. */
  shield(nullifier: Uint8Array, lamports: bigint): Promise<unknown>;
}
/** The wallet of this page (`session.ledger()`), whose address on Solana is `address`. */
export const makerOf = (l: Pick<Ledger, "opened" | "orderNote" | "shield">, address: Uint8Array): Maker => ({
  account: async () => unhex(await l.opened()), address: () => address, shield: (n, lamports) => l.shield(lamports, hex(n)),
  note: (n, lamports) => { const r = l.orderNote(hex(n), lamports); return { commitment: unhex(r.commitment), ciphertext: unhex(r.ciphertext), body: unhex(r.body) }; },
});
/** What the ledger takes of the account for the payment into the note, which the order asks for besides. */
export const SHIELD_FEE = 5_000n;

/** An order of `wei` for a private note of `lamports`, good for `seconds`. */
export async function draft(m: Maker, e: Escrow, vault: { scope: Uint8Array }, of: { maker: Uint8Array; wei: bigint; lamports: bigint; now: bigint; seconds: bigint }): Promise<Plan> {
  need(of.lamports > 0n && of.seconds > 0n && of.now >= 0n, "An order for nothing, or without an end.");
  need(some(sized(e.address, 20, "The escrow's address")) && e.chainId > 0n, "The escrow is incomplete.");
  const nullifier = crypto.getRandomValues(new Uint8Array(32)), made = m.note(nullifier, of.lamports);
  const p: Plan = { origin: e.origin, maker: of.maker, wei: of.wei, scope: vault.scope, lamports: of.lamports + SHIELD_FEE, account: await m.account(), back: m.address(), expiry: of.now + of.seconds, nullifier,
    note: made.commitment, memo: memoDigest(made.ciphertext, made.body) };
  terms(p);
  return p;
}
/** After a fill: pay what arrived into the note that the order names, and into no other. */
export async function finish(m: Maker, p: Plan, o: Outcome): Promise<void> {
  need(o.kind === "filled", "Nobody filled the order. The escrow gives the ether back to its maker.");
  terms(p);
  need(p.lamports > SHIELD_FEE, "The order does not cover the shield fee.");
  const lamports = p.lamports - SHIELD_FEE, made = m.note(p.nullifier, lamports);
  need(same(made.commitment, p.note) && same(memoDigest(made.ciphertext, made.body), p.memo), "This wallet does not make the note that the order names. Open the wallet that the order was made with.");
  await m.shield(p.nullifier, lamports);
}
