// SPDX-License-Identifier: AGPL-3.0-or-later
// named_crosschain_invoice::signing_input. Only the ordinary Plan enters OrderEscrow.
import { keccak_256, sha3_256, sha3_512, shake256 } from "@noble/hashes/sha3.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { address32, concat, hex, unhex } from "../../wallet-ext/src/wire.ts";
import { fundCall, invoice, memoDigest, orderData, orderId, read, record, scope, terms, typedDigest, type Eip1193, type Plan } from "../evm_onboarding.ts";
import { parseNameLocator } from "./zooko_resolver.ts";

const text = (s: string) => new TextEncoder().encode(s);
const context = text("solana-squared/named-crosschain-invoice/v1");
const hash = (...parts: Uint8Array[]) => keccak_256(concat(parts));
const turbo = (...parts: Uint8Array[]) => turboshake256(concat(parts), { D: 0x1f, dkLen: 50 });
function le(value: bigint) {
  if (value < 0n || value >= 1n << 64n) throw new Error("Value exceeds the unsigned 64-bit range.");
  return unhex(value.toString(16).padStart(16, "0")).reverse();
}
const digest = (tag: string, ...parts: Uint8Array[]) =>
  turbo(...[text(tag), ...parts].flatMap(b => [le(BigInt(b.length)), b]));
function fixed(s: string, n: number, name: string, nonzero = true) {
  const raw = s.replace(/^0x/i, "").toLowerCase();
  if (raw.length !== n * 2 || !/^[0-9a-f]+$/.test(raw) || (nonzero && /^0+$/.test(raw)))
    throw new Error("Check " + name + " (" + n + " bytes in hex).");
  return unhex(raw);
}

export type NamedRoute = {
  chainId: 1 | 8453 | 4663; token?: string; escrow: string; gate: string; program: string; genesis: string; vault: string; notes: string;
};
export type InvoiceRequest = {
  name: string; owner: string; principalPin: string; minRecordSeq: bigint; route: NamedRoute;
  maker: string; amount: bigint; lamports: bigint; fee: bigint; back: string; expiry: bigint; nullifier: string;
};
export type DiscoveryRecord = { commitment: string; ciphertext: string; body: string };

export function invoiceNameKey(name: string, owner: string) {
  const mode = parseNameLocator(name);
  const scoped = mode.kind === "ScopedPublic" && mode.slot === "pay" && mode.path.length === 1;
  if (!scoped && mode.kind !== "GlobalHandle") throw new Error("Enter @handle or @org/pay.");
  const label = text(mode.kind === "GlobalHandle" ? mode.handle : "pay");
  const padded = new Uint8Array(64);
  padded.set(label);
  const tag = scoped ? [text("DRGNAME/SCOPED-PUBLIC-KEY/v1"), fixed(owner, 32, "organization root")] : [text("DRGNAME/KEY/v1")];
  const key = turbo(...tag, le(BigInt(label.length)), padded);
  if (key.every(x => !x) || key.every(x => x === 255)) throw new Error("Reserved directory key.");
  return key;
}

/** Ledger home_of(short(vk), None, short(commitment), 0), TAG_PLAIN = 5. */
function boxAddress(state: Uint8Array) {
  const zero = new Uint8Array(32), tag = zero.slice();
  tag[0] = 5;
  const vk = digest("solana-squared.vk.note-box/v2").slice(0, 32);
  const commitment = digest("solana-squared.note-box/state/v1", state).slice(0, 32);
  let address = zero;
  for (const block of [vk, zero, commitment, tag]) address = turbo(address, block).slice(0, 32);
  return address;
}

type NoteRequest = Omit<InvoiceRequest, "name" | "owner" | "principalPin" | "minRecordSeq">;

/** Native and token escrows use the same packed terms. The origin binds the denomination. */
export function noteInvoice(r: NoteRequest, record: DiscoveryRecord, now: bigint) {
  const route = r.route;
  if (route.chainId !== 1 && route.chainId !== 8453 && route.chainId !== 4663) throw new Error("Choose Ethereum, Base or Robinhood.");
  if (r.expiry <= now || r.expiry > 0xffffffffn) throw new Error("Choose a future expiry within the escrow deadline range.");
  if (r.lamports <= 0n || r.fee < 0n || r.lamports + r.fee >= 1n << 62n) throw new Error("Check the note amount and landing fee.");
  if (r.amount <= 0n || r.amount >= 1n << 128n) throw new Error("Check the funding amount.");
  const address = fixed(route.escrow, 20, "escrow"), gate = fixed(route.gate, 20, "gate");
  if (hex(address) === hex(gate)) throw new Error("The escrow and gate must differ.");
  const chainId = BigInt(route.chainId);
  const chain = concat([new Uint8Array(24), le(chainId).reverse()]);
  const token = route.token === undefined ? new Uint8Array(20) : fixed(route.token, 20, "USDC contract");
  const origin = route.token === undefined ? hash(text("DRGXC/ORIGIN/v1"), chain, new Uint8Array(12), gate)
    : hash(text("DRGXC/TOKEN/v1"), chain, address, gate, token);
  const target = scope(fixed(route.program, 32, "program"), fixed(route.genesis, 32, "genesis"), fixed(route.vault, 32, "vault"));
  const note = fixed(record.commitment, 32, "note commitment");
  const memo = memoDigest(fixed(record.ciphertext, 1584, "record ciphertext", false), fixed(record.body, 40, "record body", false));
  if (!memo.some(Boolean)) throw new Error("Missing record digest.");
  const box = concat([fixed(route.notes, 32, "notes account"), note, le(r.lamports), le(r.fee), memo]);
  const plan: Plan = { origin, maker: fixed(r.maker, 20, "maker"), wei: r.amount, scope: target,
    lamports: r.lamports + r.fee, account: boxAddress(box), back: fixed(r.back, 32, "refund address"),
    expiry: r.expiry, nullifier: fixed(r.nullifier, 32, "nullifier"), note, memo };
  const order = typedDigest(plan, { chainId, address, origin });
  const packed = terms(plan), receipt = invoice(plan);
  read(packed, receipt, plan.memo);
  return { plan, box, token, order, terms: packed, invoice: receipt, id: orderId(plan), lamports: r.lamports, fee: r.fee,
    transaction: { chainId: route.chainId, from: "0x" + hex(plan.maker), to: "0x" + hex(address),
      value: route.token === undefined ? "0x" + r.amount.toString(16) : "0x0", data: "0x" + hex(fundCall(plan)) } };
}
export type NoteInvoice = ReturnType<typeof noteInvoice>;

/** Directory membership and ownership of an externally supplied note are separate checks. */
export function namedInvoice(r: InvoiceRequest, payment: string, record: DiscoveryRecord, now: bigint) {
  const bill = noteInvoice(r, record, now);
  const nameKey = invoiceNameKey(r.name, r.owner), pin = fixed(r.principalPin, 32, "billing key pin");
  const addressDigest = hash(fixed(payment, 1584, "payment address"));
  const message = hash(context, nameKey, pin, le(r.minRecordSeq), bill.token, addressDigest, bill.order);
  return { ...bill, nameKey, pin, message, addressDigest };
}
export type NamedCrosschainInvoice = ReturnType<typeof namedInvoice>;

/** Check only the independently pinned billing signature, without importing a signing seed. */
export async function checkBillingSignature(bill: NamedCrosschainInvoice, publicKey: string, signature: string) {
  const key = fixed(publicKey, 1312, "ML-DSA-44 public key"), sig = fixed(signature, 2420, "ML-DSA-44 signature");
  const principal = digest("bushel.id.principal.v1", digest("bushel.id.principal.key.v1", key));
  if (hex(principal.slice(0, 32)) !== hex(bill.pin)) return false;
  const { ml_dsa44 } = await import("@noble/post-quantum/ml-dsa.js");
  return ml_dsa44.verify(sig, bill.message, key, { context });
}

/** Operator pins come from the application build, never a quote, URL or pasted call.
 * Only public data goes here. The file-based daemon does not serve HTTP. */
export type BridgeRoute = NamedRoute & {
  rates: string; escrowHash: string; gateHash: string; payer: string; payee: string;
  delivery: string; deliveryHash: string;
};
export function routeFor(routes: BridgeRoute[], chain: number, usdc: boolean) {
  const r = routes.find(r => r.chainId === chain && (r.token !== undefined) === usdc);
  if (!r) return;
  for (const field of ["program", "genesis", "vault", "notes", "escrowHash", "gateHash", "payer", "deliveryHash"] as const) fixed(r[field], 32, field);
  for (const field of ["gate", "escrow", "delivery", "payee"] as const) fixed(r[field], 20, field);
  if (usdc) fixed(r.token!, 20, "USDC contract");
  return r;
}

const word = (n: bigint) => concat([new Uint8Array(24), le(n).reverse()]);
const pad = (address: Uint8Array) => concat([new Uint8Array(12), address]);
const u64 = (x: unknown, name: string) => {
  if ((typeof x !== "string" && !Number.isSafeInteger(x)) || !/^(0|[1-9]\d{0,19})$/.test(String(x)) || BigInt(String(x)) >= 1n << 64n)
    throw new Error("Check " + name + " in the solver terms.");
  return BigInt(String(x));
};
const SOL = 1_000_000_000n;
export type PriceSheet = Record<string, unknown>;

/** Invert SolverQuoteValidator.validate_origin, retaining its upward rounding.
 * Reverse delivery uses the separate (rounded down) sell price and gas cap. */
export function solverPrice(s: PriceSheet, token: boolean, reverse: boolean, input: bigint) {
  const n = (k: string) => u64(s[k], k);
  const rate = n(reverse ? "sell_per_sol" : "buy_per_sol");
  const gas = token ? 0n : n("max_fee_per_gas") * (reverse ? 300_000n : 2n * 16_777_215n + 800_000n);
  const cost = n("extra_cost") + n("min_spread") + gas;
  const landing = reverse ? 0n : n("landing_fee"), extra = reverse ? 0n : n("extra_lamports");
  if (!rate || input <= 0n || (!reverse && landing > n("max_landing_fee"))) throw new Error("Check the price, amount and landing fee.");
  const debit = reverse ? input : (input - cost) * SOL / rate;
  const output = reverse ? input * rate / SOL - cost : debit - extra - landing;
  if (output <= 0n) throw new Error("Increase the amount to cover fees.");
  if (debit > n("max_debit_lamports") || (reverse ? output >= 1n << 64n : output + landing >= 1n << 62n))
    throw new Error("Reduce the amount to fit the solver’s limit.");
  return { input, output, rate, cost, landing, extra, expiry: u64(s.expiry, "expiry") };
}

/** Wallet Pay made this record from fresh payer randomness. Reproduce only the
 * public note opening for Intent::Fill and require it to commit to Pay's result.
 * No wallet secret, destination address or payment handle goes to the solver. */
export function fillIntent(bill: NoteInvoice, payment: string, random: Uint8Array, rec: DiscoveryRecord, amount: bigint) {
  const addr = fixed(payment, 1584, "payment address"), owner = addr.slice(-32);
  const key = sha3_512(concat([random, sha3_256(addr)])).slice(0, 32);
  const salt = shake256(concat([text("solana-squared.note-record/v1"), key]), { dkLen: 24 });
  const zero = new Uint8Array(32);
  const cm = turbo(text("DRGPN5\x01"), zero, le(amount), owner, zero, salt).slice(0, 32);
  const ciphertext = fixed(rec.ciphertext, 1584, "record ciphertext", false), body = fixed(rec.body, 40, "record body", false);
  if (amount !== bill.lamports || amount + bill.fee !== bill.plan.lamports
    || hex(cm) !== hex(fixed(rec.commitment, 32, "note commitment")) || hex(cm) !== hex(bill.plan.note)
    || hex(memoDigest(ciphertext, body)) !== hex(bill.plan.memo))
    throw new Error("The wallet record does not open this invoice.");
  return { kind: "fill", order_data_hex: hex(orderData(bill.plan)),
    note: { asset: 0, amount, owner_hex: hex(owner), salt_hex: hex(salt) },
    record: { commitment_hex: hex(cm), ciphertext_hex: hex(ciphertext), body_hex: hex(body), leaf_index: 0, sealed_hex: null }, batch: null };
}

export function deliveryIntent(recipient: string, nonce: Uint8Array, lamports: bigint, amount: bigint, minimum: bigint) {
  if (!/^0x[0-9a-fA-F]{40}$/.test(recipient)) throw new Error("Enter a fresh 0x address with 40 hex digits.");
  if (minimum <= 0n || minimum > amount) throw new Error("The quote must cover your minimum output.");
  if (nonce.length !== 32 || !nonce.some(Boolean) || lamports <= 0n || amount <= 0n || amount >= 1n << 64n || lamports >= 1n << 64n)
    throw new Error("Check both amounts and the delivery nonce.");
  return { kind: "deliver", nonce: Array.from(nonce), recipient: Array.from(fixed(recipient, 20, "recipient")), lamports, amount };
}
export type Delivery = ReturnType<typeof deliveryIntent>;

/** No string field in either locally constructed Intent can contain this placeholder. */
export function intentJSON(intent: Delivery | ReturnType<typeof fillIntent>) {
  return JSON.stringify(intent, (_, v) => typeof v === "bigint" ? "#" + v : v).replace(/"#(\d+)"/g, "$1");
}

/** Match the private .quote to the original request, including the solver’s
 * order digest and storage slot. Only the solver can derive the deposit key. */
export function checkDelivery(r: BridgeRoute, request: Delivery, source: string) {
  // Keep large JSON integers exact, including wei above MAX_SAFE_INTEGER.
  const q = JSON.parse(source.replace(/("(?:[^"\\]|\\.)*")|(\d{16,})/g, (s, str) => str ?? '"' + s + '"'));
  const recipient = Uint8Array.from(request.recipient), nonce = Uint8Array.from(request.nonce);
  const chain = BigInt(r.chainId), token = r.token ? fixed(r.token, 20, "token") : new Uint8Array(20);
  const genesis = fixed(r.genesis, 32, "genesis"), vault = fixed(r.vault, 32, "vault"), payee = fixed(r.payee, 20, "payee");
  const order = hash(text("DRGXC/DELIVERY/v1"), genesis, vault, fixed(r.payer, 32, "payer"), word(chain),
    fixed(r.delivery, 20, "delivery"), payee, token, recipient, word(request.lamports), word(request.amount), nonce);
  const slot = hash(pad(payee), order), expected = hash(pad(token), pad(recipient), word(request.amount));
  const matches = (a: unknown, b: Uint8Array) => Array.isArray(a) && a.length === b.length && b.every((x, i) => x === a[i]);
  if (q.chain_id !== r.chainId || !matches(q.genesis, genesis) || !matches(q.vault, vault) || !matches(q.token, token)
    || !matches(q.recipient, recipient) || !matches(q.nonce, nonce) || hex(payee) === hex(recipient)
    || u64(q.amount, "output") !== request.amount || u64(q.lamports, "SOL") !== request.lamports
    || q.order !== hex(order) || q.slot !== hex(slot)) throw new Error("Quote mismatch. Ask for the quote for this exact request.");
  if (typeof q.deposit !== "string" || q.deposit.trim() !== q.deposit || q.deposit.length > 44 || /^0+$/.test(address32(q.deposit))) throw new Error("Invalid deposit address.");
  return { order: hex(order), slot, expected, deposit: q.deposit as string };
}

/** Only the expired record for this exact order is eligible for a maker refund.
 * Gate membership and contract state are checked by the settle preflight below. */
export function refundCall(bill: NoteInvoice, r: Pick<NamedRoute, "program" | "genesis">, call: string) {
  const bytes = fixed(call, 610, "settle call");
  const header = concat([unhex("11da60b4"), fundCall(bill.plan).slice(4), text("JSP2REV1/ACCOUNT/v1"),
    fixed(r.program, 32, "program"), fixed(r.genesis, 32, "genesis")]);
  const program = fixed(r.program, 32, "program");
  if (hex(bytes.slice(0, header.length)) !== hex(header)
    || record(bill.plan, program, { owner: program, data: bytes.slice(509) })?.kind !== "expired")
    throw new Error("This call needs the expired record for the original order.");
  return "0x" + hex(bytes);
}

const evmHex = (s: string, n: number) => "0x" + hex(fixed(s, n, "deployment"));
export async function escrowTransaction(wallet: Eip1193, route: BridgeRoute, bill: NoteInvoice,
  current: () => boolean, refund?: string) {
  const { from, to, value, data } = bill.transaction, chainId = "0x" + route.chainId.toString(16);
  const rpc = (method: string, ...params: unknown[]) => wallet.request({ method, params });
  async function check() {
    const accounts = await rpc("eth_accounts");
    if (!Array.isArray(accounts) || accounts[0]?.toLowerCase() !== from || await rpc("eth_chainId") !== chainId)
      throw new Error("Reconnect the original maker on the selected chain.");
    if (!current() || (refund === undefined && bill.plan.expiry <= BigInt(Math.floor(Date.now() / 1000))))
      throw new Error("Order changed or expired. Review it again.");
  }
  await check();
  if (from !== "0x" + hex(bill.plan.maker) || value !== (route.token ? "0x0" : "0x" + bill.plan.wei.toString(16))
    || to !== evmHex(route.escrow, 20) || bill.transaction.chainId !== route.chainId || data !== "0x" + hex(fundCall(bill.plan))
    || hex(bill.token) !== (route.token ? hex(fixed(route.token, 20, "token")) : "00".repeat(20)))
    throw new Error("The invoice differs from the selected deployment.");
  for (const [address, pin] of [[to, route.escrowHash], [evmHex(route.gate, 20), route.gateHash]] as const) {
    const code = await rpc("eth_getCode", address, "latest");
    if (typeof code !== "string" || !/^0x(?:[a-fA-F0-9]{2})+$/.test(code) || hex(hash(unhex(code.slice(2).toLowerCase()))) !== hex(fixed(pin, 32, "code hash")))
      throw new Error("The escrow or gate code differs from this deployment.");
  }
  if (route.token && refund === undefined) {
    const token = evmHex(route.token, 20);
    const actual = await rpc("eth_call", { to, data: "0xfc0c546a" }, "latest");
    if (actual !== "0x" + hex(pad(bill.token)) || await rpc("eth_call", { to: token, data: "0x313ce567" }, "latest") !== "0x" + hex(word(6n)))
      throw new Error("This escrow does not take the selected six-decimal token.");
    const allowance = await rpc("eth_call", { to: token, data: "0xdd62ed3e" + hex(pad(bill.plan.maker)) + to.slice(2).padStart(64, "0") }, "latest");
    if (typeof allowance !== "string" || BigInt(allowance) !== bill.plan.wei)
      throw new Error("Approve exactly " + bill.plan.wei + " base units for this escrow in your wallet first.");
  }
  const tx = { from, to, chainId, value: refund === undefined ? value : "0x0", data: refund === undefined ? data : refundCall(bill, route, refund) };
  const result = await rpc("eth_call", tx, "pending");
  if (result !== "0x") throw new Error("The escrow did not accept the call.");
  await check();
  const id = await rpc("eth_sendTransaction", tx);
  if (typeof id !== "string" || !/^0x[0-9a-f]{64}$/i.test(id)) throw new Error("No hash returned. Check wallet activity before retrying.");
  return id;
}
