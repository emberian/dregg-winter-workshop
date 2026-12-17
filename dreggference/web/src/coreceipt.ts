import { VERIFIER as CURRENT_VERIFIER, PROGRAM, DEVNET_GENESIS, fundingBinding, type Deployment } from "./pool5-deployment";
export { PROGRAM } from "./pool5-deployment";
import { sha256 } from "@noble/hashes/sha2.js";
import type { Archive } from "./stage";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import {
  bytesToHex as hex,
  concatBytes as cat,
  hexToBytes,
  utf8ToBytes as text,
} from "@noble/hashes/utils.js";

const TOKEN_2022 = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb";
// Only for the signed historical example. Live fills use the current relay’s PDA.
export const POOL = "2gYTLsbLGVQgEqkcQHNteHWmCDHVAaXJoQvS7pdD2QDS";
export const VERIFIER = "2wdZXyWXYKQuZvhKeUNtx2V1Lxg2qcN6FNQsvU9nGK14";
export const SAMPLE =
  "nUTgn3h6F2ir6XRw1Lr88K6pRnMPqXcS9afhVDuJLsJQfpn8W6gphEe1KYW4njxGiSj9kM2rWaL5egaS5HLLoud";
const abc = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
function check(ok: unknown, msg: string): asserts ok {
  if (!ok) throw new Error(msg);
}
function base58(s: string) {
  check(s.length <= 1800, "Oversize instruction");
  let n = 0n;
  for (const c of s) {
    const i = abc.indexOf(c);
    check(i >= 0, "Invalid base58");
    n = n * 58n + BigInt(i);
  }
  const out: number[] = [];
  while (n) {
    out.unshift(Number(n & 255n));
    n >>= 8n;
  }
  return cat(new Uint8Array(s.match(/^1*/)![0].length), Uint8Array.from(out));
}
function base64(s: string) {
  return Uint8Array.from(atob(s), (c) => c.charCodeAt(0));
}
function word(x: bigint) {
  const b = new Uint8Array(8);
  new DataView(b.buffer).setBigUint64(0, x, true);
  return b;
}
export type Step = { position: number; siblings: string[] };
type Ix = { accounts: number[]; programIdIndex: number; data: string };
type Balance = { accountIndex: number; mint: string; uiTokenAmount: { amount: string; decimals: number } };
export type Tx = {
  slot: number;
  blockTime: number;
  transaction: {
    signatures: string[];
    message: { accountKeys: string[]; instructions: Ix[]; header: { numRequiredSignatures: number } };
  };
  meta: {
    err: unknown;
    logMessages: string[];
    loadedAddresses?: { writable: string[]; readonly: string[] };
    innerInstructions: { index: number; instructions: Ix[] }[];
    preTokenBalances: Balance[];
    postTokenBalances: Balance[];
    fee: number;
    computeUnitsConsumed: number;
    preBalances: number[];
    postBalances: number[];
  };
};
export type Account = { context: { slot: number }; value: { owner: string; data: [string, string] } };
export type Event = { slot: number; signature: string; blockTime: number };
export type Capture = { transaction: Tx; pool: Account; history: Event[]; path: Step[]; leaf: number };

// scripts/rebuild-coreceipt.mjs emits this digest for the featured capture.
// Pin ordered signatures AND all cost fields, separately from the replay proof hash.
const COST_CAPTURE = "83ee6ea9c0682ebc77c4e94f747cd621c7e838ffa7082ea77d20f96a0aa88185";
export function capturedCosts(history: Event[], archive: Archive, finalFee: number): Archive | undefined {
  if (!Array.isArray(archive?.rows) || archive.rows.length !== history.length ||
      archive.rows.at(-1)?.fee !== finalFee ||
      !archive.rows.every(row => Number.isSafeInteger(row?.fee) && row.fee >= 0)) return;
  const evidence = JSON.stringify([history.map(e => e.signature), archive]);
  return hex(sha256(text(evidence))) === COST_CAPTURE ? archive : undefined;
}

export function poolInfo(p: Account, active?: Deployment) {
  const b = base64(p.value.data[0]);
  check(
    p.value.owner === PROGRAM &&
      p.value.data[1] === "base64" &&
      b.length === 10096 &&
      hex(b.slice(0, 8)) === hex(text("DRGPOOL5")) &&
      b[232] === 12 && (b[234] === 1 || b[234] === 2) &&
      hex(b.slice(40, 72)) === hex(base58(DEVNET_GENESIS)) &&
      (!active || hex(b.slice(8, 40)) === hex(active.id)) &&
      hex(b.slice(72, 104)) === hex(base58(active ? CURRENT_VERIFIER : VERIFIER)),
    "Unexpected Pool5 deployment",
  );
  const count = new DataView(b.buffer).getUint32(236, true),
    offset = 1392 + 32 * (count % 208);
  return {
    address: active?.address ?? POOL,
    verifier: active ? CURRENT_VERIFIER : VERIFIER,
    fundingKey: hex(b.slice(104, 136)),
    paywordKey: hex(b.slice(168, 200)),
    transferKey: hex(b.slice(200, 232)),
    id: b.slice(8, 40),
    scope: keccak_256(cat(text("DRGPOOL5/SCOPE/v1"), base58(PROGRAM), b.slice(40, 72), b.slice(8, 40))),
    vk: hex(b.slice(136, 168)),
    root: hex(b.slice(offset, offset + 32)),
    count,
    tier: b[234],
    slot: p.context.slot,
  };
}
export function pathTrace(cm: string, index: number, path: Step[]) {
  const trace: string[] = [];
  check(
    path.length === 12 && Number.isInteger(index) && index >= 0 && index < 4 ** 12,
    "Wrong Pool5 path size",
  );
  for (const step of path) {
    check(step.position === index % 4 && step.siblings.length === 3, "Wrong sibling position");
    const group = step.siblings.slice();
    group.splice(step.position, 0, cm);
    check(
      group.every((s) => /^[0-9a-f]{64}$/.test(s)),
      "Invalid commitment",
    );
    cm = hex(turboshake256(cat(text("DRGPQN1"), ...group.map((s) => hexToBytes(s))), { D: 31, dkLen: 32 }));
    trace.push(cm);
    index = Math.floor(index / 4);
  }
  return trace;
}
export function pathRoot(cm: string, index: number, path: Step[]) {
  return pathTrace(cm,index,path).at(-1)!;
}

// Mirrors coreceipt_flash.rs::CoReceiptFillPublic::public_io, including wire indices.
export function indexedStatement(words: Uint8Array) {
  const count = words.length / 8;
  check(count === 50 || count === 37 || count === 42 || count === 26, "Expected a Pool5 statement");
  const io = new Uint8Array(2 + 10 * count);
  io[0] = count;
  for (let i = 0; i < count; i++) {
    io[2 + 10 * i] = i;
    io.set(words.slice(8 * i, 8 * i + 8), 4 + 10 * i);
  }
  return io;
}

export function statement(words: Uint8Array) {
  return hex(keccak_256(cat(Uint8Array.of(1, 0), keccak_256(indexedStatement(words)))));
}

export function checkedReceipt(log: string, vk: string, pool: ReturnType<typeof poolInfo>) {
    const prefix = "Program return: " + pool.verifier + " ";
    const receipt = base64(log.slice(prefix.length));
    const tier = receipt[74];
    check(receipt.length === 80 && hex(receipt.slice(0, 8)) === hex(text("PQVERF02")) &&
      receipt[72] === 1 && receipt[73] === 0 && receipt[75] === 0 &&
      (tier === 1 || tier === 2) && tier >= pool.tier! &&
      hex(receipt.slice(8, 40)) === vk, "Receipt format, tier or registered key mismatch");
    return receipt;
  }

export function inspect(tx: Tx, p: Account, sig: string, active?: Deployment) {
  check(active || sig === SAMPLE, "Missing live Pool5 deployment");
  const pool = poolInfo(p, active),
    { meta, slot } = tx,
    m = tx.transaction.message,
    l = meta.loadedAddresses;
  check(
    tx.transaction.signatures[0] === sig && meta.err === null,
    "Expected a successful transaction for this signature",
  );
  const keys = [...m.accountKeys, ...(l?.writable ?? []), ...(l?.readonly ?? [])];
  const ix = m.instructions,
    at = ix.findIndex((i) => keys[i.programIdIndex] === PROGRAM && base58(i.data)[0] === 99);
  const begin = ix[at],
    swap = ix[at + 1],
    second = ix[at + 2],
    paired = second && keys[second.programIdIndex] === TOKEN_2022,
    end = ix[at + (paired ? 3 : 2)];
  check(
    at >= 0 && begin && end && swap && keys[end.programIdIndex] === PROGRAM,
    "Expected a CoReceipt begin, single exchange or paired Token-2022 transfers, and settlement",
  );
  check(paired || keys[swap.programIdIndex] !== TOKEN_2022, "Expected both Token-2022 exchange transfers");
  const account = (i: Ix, n: number) => keys[i.accounts[n]!]!;
  const solver = account(begin, 0),
    stage = account(begin, 1);
  check(
    begin.accounts[0]! < m.header.numRequiredSignatures &&
      account(begin, 2) === pool.address &&
      account(begin, 6) === pool.verifier &&
      account(end, 0) === solver &&
      account(end, 1) === pool.address &&
      account(end, 3) === account(begin, 5),
    "Pool, solver or fill lock mismatch",
  );
  const close = meta.innerInstructions
    .find((x) => x.index === at)
    ?.instructions.find((i) => keys[i.programIdIndex] === pool.verifier);
  check(
    close &&
      account(close, 1) === stage &&
      hex(base58(close.data)) === "07" &&
      meta.postBalances[begin.accounts[1]!] === 0,
    "Missing verifier close",
  );
  // A funded fill has two verifier closes in program order. Refuse a
  // second return without the matching funding instruction and statement.
  const previous = ix[at - 1];
  const funding = previous && keys[previous.programIdIndex] === PROGRAM &&
    base58(previous.data)[0] === 98 ? previous : undefined;
  const prefix = "Program return: " + pool.verifier + " ";
  const logs = meta.logMessages.filter(s => s.startsWith(prefix));
  check(logs.length === (funding ? 2 : 1), "Unexpected verifier return count");
  const receipt = checkedReceipt(logs.at(-1)!, pool.vk, pool);
  const tier = receipt[74]!;
  let fundingRoot: string | undefined;
  let fundingStatement: { stage: string; words: Uint8Array; receipt: string } | undefined;
  if (funding) {
    const bytes = base58(funding.data);
    const fundingClose = meta.innerInstructions.find(x => x.index === at - 1)
      ?.instructions.find(i => keys[i.programIdIndex] === pool.verifier);
    check(active && fundingClose && bytes.length === 266 && !bytes.slice(193, 233).some(Boolean) && bytes[265] === 0 &&
      account(funding, 0) === solver && account(funding, 2) === pool.address &&
      account(funding, 6) === solver && account(funding, 7) === pool.verifier &&
      account(funding, 1) !== stage && account(fundingClose, 1) === account(funding, 1) &&
      hex(base58(fundingClose.data)) === "07" && meta.postBalances[funding.accounts[1]!] === 0,
      "Expected a shielded spend with its own verifier close");
    const fundingReceipt = checkedReceipt(logs[0]!, pool.fundingKey, pool);
    const words = cat(bytes.slice(1, 33), pool.scope, bytes.slice(33, 233),
      fundingBinding(active, base58(solver), bytes.slice(233, 265)));
    fundingRoot = statement(words);
    check(hex(fundingReceipt.slice(40, 72)) === fundingRoot, "Incorrect funding statement");
    fundingStatement = { stage: account(funding, 1), words, receipt: hex(fundingReceipt) };
  }
  const b = base58(begin.data),
    settle = base58(end.data);
  check(
    b.length === 467 &&
      b.slice(249, 313).every((x) => !x) &&
      b.slice(433, 465).every((x) => !x) &&
      b[466] === 0 &&
      settle.length === 10 &&
      settle[0] === 100,
    "Only unlinked SPL CoReceipt v1 fills are supported",
  );
  const u = (i: number) => new DataView(b.buffer).getBigUint64(i, true);
  const total = u(129),
    start = u(137),
    finish = u(145),
    from = u(153),
    until = u(161),
    expiry = u(169),
    now = BigInt(slot),
    sold = u(353),
    buy = u(361);
  check(
    from <= until &&
      until <= expiry &&
      now <= expiry &&
      start >= finish &&
      finish > 0n &&
      sold > 0n &&
      sold <= u(345) &&
      u(345) <= total,
    "Inconsistent price schedule",
  );
  const floor =
    now <= from || from === until
      ? start
      : now >= until
        ? finish
        : start - ((start - finish) * (now - from)) / (until - from);
  const minimum = (floor * sold + total - 1n) / total;
  const app = keccak_256(cat(text("DRGCOREC/v1"), b.slice(65, 345)));
  const binding = keccak_256(
    cat(
      text("DRGCOREC/FILL/v1"),
      base58(PROGRAM),
      pool.id,
      pool.scope,
      app,
      b.slice(345, 361),
      b.slice(401, 433),
      b.slice(369, 401),
      b.slice(433, 465),
      base58(solver),
    ),
  );
  const wordsFor = (amount: bigint) =>
    cat(
      b.slice(1, 33),
      pool.scope,
      b.slice(33, 65),
      app,
      b.slice(65, 97),
      word(0n),
      b.slice(345, 361),
      b.slice(401, 433),
      word(0n),
      b.slice(97, 129),
      word(minimum),
      word(amount),
      b.slice(185, 217),
      b.slice(369, 401),
      b.slice(433, 465),
      binding,
    );
  const rootFor = (amount: bigint) => statement(wordsFor(amount));
  const expected = hex(receipt.slice(40, 72));
  check(sold >= u(177) || sold === u(345), "Partial fill below minimum lot");
  check(rootFor(buy) === expected, "Public statement differs from verifier receipt");
  check(buy >= minimum && hex(settle.slice(1, 9)) === hex(word(buy)), "Delivery differs from terms");
  function movement(i: number, mint: string, delta: bigint, decimals: number) {
    const amount = (items: Balance[], before: boolean) => {
      const entries = items.filter((e) => e.accountIndex === i);
      // On a vault's first credit Solana reports no pre-token balance.
      // A genuinely new account has zero pre-lamports, and the same
      // transaction must create the account and credit the expected mint.
      if (before && entries.length === 0 && delta > 0n &&
          balance(i, false) === 0 && balance(i, true) > 0) return 0n;
      check(entries.length === 1, "Missing or duplicate vault token balance");
      const x = entries[0];
      check(x && x.mint === mint && x.uiTokenAmount.decimals === decimals, "Missing vault token balance");
      return BigInt(x.uiTokenAmount.amount);
    };
    check(
      amount(meta.postTokenBalances, false) - amount(meta.preTokenBalances, true) === delta,
      "Vault change differs from fill",
    );
  }
  const sellMint = account(begin, 9),
    buyMint = account(end, 5);
  check(
    hex(base58(sellMint)) === hex(b.slice(65, 97)) && hex(base58(buyMint)) === hex(b.slice(97, 129)),
    "Wrong token mints",
  );
  if (paired) {
    // Support the direct two-transfer exchange only for the unlinked SPL layout
    // checked above. Linked MMR fills have different keys and statement inputs.
    const transfer = (i: Ix, mint: string, amount: bigint, decimals: number) => {
      const data = base58(i.data);
      check(keys[i.programIdIndex] === TOKEN_2022 && i.accounts.length === 4 &&
        account(i, 1) === mint && data.length === 10 && data[0] === 12 &&
        hex(data.slice(1, 9)) === hex(word(amount)) && data[9] === decimals &&
        i.accounts[3]! < m.header.numRequiredSignatures &&
        account(i, 0) && account(i, 2) && account(i, 0) !== account(i, 2),
        "Expected a matching Token-2022 TransferChecked");
    };
    transfer(swap, sellMint, sold, b[465]!);
    transfer(second, buyMint, buy, settle[9]!);
    check(account(begin, 12) === TOKEN_2022 && account(end, 8) === TOKEN_2022 &&
      account(swap, 3) === solver && account(swap, 0) === account(begin, 11) &&
      account(second, 2) === account(end, 6), "Token-2022 exchange account mismatch");
  }
  movement(begin.accounts[10]!, sellMint, -sold, b[465]!);
  movement(end.accounts[7]!, buyMint, buy, settle[9]!);
  // CoReceipt FlashBegin accounts 1, 4 and 5 are the stage, nullifier and flash lock.
  function balance(index: number, after: boolean) {
    const amount = (after ? meta.postBalances : meta.preBalances)[index]!;
    check(Number.isSafeInteger(amount) && amount >= 0, "Invalid lamport balance");
    return amount;
  }
  const marker = account(begin, 4);
  const markerIndex = begin.accounts[4]!;
  const released = balance(begin.accounts[1]!, false);
  // OP98 creates two markers before OP99 consumes the order.
  const fundingMarkers = funding && fundingStatement ? [0, 1].map(i => {
    const index = funding.accounts[4 + i]!;
    return {
      nf: hex(fundingStatement.words.slice(64 + 32*i, 96 + 32*i)),
      marker: keys[index]!,
      retained: balance(index, true) - balance(index, false),
    };
  }) : [];
  const orderRetained = balance(markerIndex, true) - balance(markerIndex, false);
  check(orderRetained >= 0 && fundingMarkers.every(m => m.marker && m.retained >= 0) &&
    new Set([marker, ...fundingMarkers.map(m => m.marker)]).size === 1 + fundingMarkers.length,
    "Invalid nullifier balances");
  const retained = fundingMarkers.reduce((total, m) => total + m.retained, orderRetained);
  check(marker && new Set([solver, stage, marker, account(begin, 5)]).size === 4 &&
    released > 0 && retained >= 0 && Number.isSafeInteger(meta.fee) && meta.fee >= 0,
    "Inconsistent settlement balances");
  return {
    stage,
    solver,
    slot,
    minimum,
    buy,
    sold,
    expected,
    fundingRoot,
    funding: fundingStatement,
    fundingMarkers,
    fundingReleased: funding ? balance(funding.accounts[1]!, false) : 0,
    words: wordsFor(buy),
    rootFor,
    proceeds: hex(b.slice(369, 401)),
    nf: hex(b.slice(33, 65)),
    receipt: hex(receipt),
    sellMint,
    buyMint,
    sellDecimals: b[465]!,
    buyDecimals: settle[9]!,
    tier,
    proofBytes: new DataView(receipt.buffer).getUint32(76, true),
    pool,
    exchange: keys[swap.programIdIndex]!,
    released, retained, marker,
    inputRoot: hex(b.slice(1, 33)),
  };
}

// The public transfer archive contains the opcode 103 instruction, stage
// history and two openings. It intentionally excludes the delivery feed.
export const TRANSFER = "586Yyv9pV68AwdLionnRt9peWxj24L6e9a4tn6C95oWziKWBNV7nCcEkrPiXMvLSPQQzPvx3EF7HeR7WxZEAaohm";

export function inspectTransfer(tx: Tx, p: Account, sig: string, active: Deployment) {
  const { meta } = tx, m = tx.transaction.message, l = meta.loadedAddresses;
  const keys = [...m.accountKeys, ...(l?.writable ?? []), ...(l?.readonly ?? [])];
  const calls = m.instructions.filter(i => keys[i.programIdIndex] === PROGRAM && base58(i.data)[0] === 103);
  if (!calls.length) return;
  const ix = calls[0]!;
  const at = m.instructions.indexOf(ix);
  const b = base58(ix.data);
  const info = poolInfo(p, active);
  const pool = { ...info, vk: info.transferKey };
  const key = (n: number) => keys[ix.accounts[n]!]!;
  check(calls.length === 1 && b.length === 306 && tx.transaction.signatures[0] === sig &&
    meta.err === null && tx.slot <= pool.slot && ix.accounts[0]! < m.header.numRequiredSignatures &&
    key(2) === pool.address && key(7) === pool.verifier && key(6) && base58(key(6)).length === 32 &&
    key(0) && base58(key(0)).length === 32, "Expected a successful Devnet Pool5 JoinSplit");
  const stage = key(1);
  const close = meta.innerInstructions.find(x => x.index === at)?.instructions.find(i => keys[i.programIdIndex] === pool.verifier);
  check(close && keys[close.accounts[1]!] === stage && hex(base58(close.data)) === "07" &&
    meta.postBalances[ix.accounts[1]!] === 0 && new Set([key(0),stage,key(4),key(5),key(2)]).size === 5,
    "Invalid transfer verifier close or marker accounts");
  const prefix = "Program return: " + pool.verifier + " ";
  const logs = meta.logMessages.filter(s => s.startsWith(prefix));
  check(logs.length === 1, "Expected one transfer receipt");
  const receipt = checkedReceipt(logs[0]!, pool.vk, pool);
  const shake = (...parts: Uint8Array[]) => turboshake256(cat(...parts), { D: 31, dkLen: 32 });
  const route = shake(text("DRGJS5/ROUTE/v1"), base58(key(6)), base58(key(0)), pool.scope);
  const binding = shake(text("DRGJS5/BIND/v1"), route, b.slice(201,209), b.slice(193,201), b.slice(273,305));
  const words = cat(b.slice(1,33),pool.scope,b.slice(33,209),binding,b.slice(209,273));
  const rootForEdit = (changed: boolean) => {
    const trial = words.slice();
    if (changed) trial[128] = trial[128]! ^ 1;
    return statement(trial);
  };
  const expected = hex(receipt.slice(40,72));
  check(rootForEdit(false) === expected, "Transfer statement differs from the verifier receipt");
  // sol_log_data fields in emit_joinsplit_discovery. Bind the published
  // positions to the two commitments, both nullifiers and both PoI links.
  const records = meta.logMessages.filter(s => s.startsWith("Program data: RFJHRElTQzI= "));
  check(records.length === 1, "Missing or ambiguous DRGDISC2 transfer event");
  const fields = records[0]!.slice("Program data: ".length).split(" ").map(base64);
  check(fields.length === 9 && fields[4]!.length === 4 &&
    [273,97,129,33,65,209,241].every((offset,i) =>
      hex(b.slice(offset,offset+32)) === hex(fields[i < 3 ? i+1 : i+2]!)), "Transfer event differs from the instruction");
  const first = new DataView(fields[4]!.buffer).getUint32(0,true);
  check(first + 1 < pool.count, "Transfer outputs are outside this snapshot");
  const amount = (n: number, post = false) => {
    const v = (post ? meta.postBalances : meta.preBalances)[ix.accounts[n]!]!;
    check(Number.isSafeInteger(v) && v >= 0, "Invalid transfer account balance");
    return v;
  };
  const retained = amount(4,true) - amount(4) + amount(5,true) - amount(5);
  check(amount(1) > 0 && retained >= 0, "Unexpected transfer stage or marker balance");
  return {
    pool, stage, expected, rootForEdit, first, words,
    nf: hex(b.slice(33,65)), nf1: hex(b.slice(65,97)),
    outputs: [hex(b.slice(97,129)),hex(b.slice(129,161))] as const,
    withdrawal: new DataView(b.buffer).getBigUint64(193,true),
    relayerFee: new DataView(b.buffer).getBigUint64(201,true),
    solver: key(0), marker: key(4), marker1: key(5), inputRoot: hex(b.slice(1,33)),
    released: amount(1), retained, receipt: hex(receipt), tier: receipt[74]!,
    proofBytes: new DataView(receipt.buffer).getUint32(76,true),
  };
}
