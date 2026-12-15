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
export const PROGRAM = "4wrNLFWSEBbQPbPRT6rJYJnd7aULW8V62YgtTBh9UW4a";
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

// scripts/rebuild-coreceipt.py emits this digest for the featured capture.
// Pin ordered signatures AND all cost fields, separately from the replay proof hash.
const COST_CAPTURE = "83ee6ea9c0682ebc77c4e94f747cd621c7e838ffa7082ea77d20f96a0aa88185";
export function capturedCosts(history: Event[], archive: Archive, finalFee: number): Archive | undefined {
  if (!Array.isArray(archive?.rows) || archive.rows.length !== history.length ||
      archive.rows.at(-1)?.fee !== finalFee ||
      !archive.rows.every(row => Number.isSafeInteger(row?.fee) && row.fee >= 0)) return;
  const evidence = JSON.stringify([history.map(e => e.signature), archive]);
  return hex(sha256(text(evidence))) === COST_CAPTURE ? archive : undefined;
}

export function poolInfo(p: Account) {
  const b = base64(p.value.data[0]);
  check(
    p.value.owner === PROGRAM &&
      p.value.data[1] === "base64" &&
      b.length === 10096 &&
      hex(b.slice(0, 8)) === hex(text("DRGPOOL5")) &&
      b[232] === 12 &&
      hex(b.slice(72, 104)) === hex(base58(VERIFIER)),
    "Unexpected Pool5 deployment",
  );
  const count = new DataView(b.buffer).getUint32(236, true),
    offset = 1392 + 32 * (count % 208);
  return {
    id: b.slice(8, 40),
    scope: keccak_256(cat(text("DRGPOOL5/SCOPE/v1"), base58(PROGRAM), b.slice(40, 72), b.slice(8, 40))),
    vk: hex(b.slice(136, 168)),
    root: hex(b.slice(offset, offset + 32)),
    count,
    tier: b[234],
    slot: p.context.slot,
  };
}
export function pathRoot(cm: string, index: number, path: Step[]) {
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
    index = Math.floor(index / 4);
  }
  return cm;
}

// Mirrors coreceipt_flash.rs::CoReceiptFillPublic::public_io, including wire indices.
function statement(words: Uint8Array) {
  check(words.length === 400, "Expected 50 public words");
  const io = new Uint8Array(502);
  io[0] = 50;
  for (let i = 0; i < 50; i++) {
    io[2 + 10 * i] = i;
    io.set(words.slice(8 * i, 8 * i + 8), 4 + 10 * i);
  }
  return hex(keccak_256(cat(Uint8Array.of(1, 0), keccak_256(io))));
}

export function inspect(tx: Tx, p: Account, sig: string) {
  const pool = poolInfo(p),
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
      account(begin, 2) === POOL &&
      account(begin, 6) === VERIFIER &&
      account(end, 0) === solver &&
      account(end, 1) === POOL &&
      account(end, 3) === account(begin, 5),
    "Pool, solver or fill lock mismatch",
  );
  const close = meta.innerInstructions
    .find((x) => x.index === at)
    ?.instructions.find((i) => keys[i.programIdIndex] === VERIFIER);
  check(
    close &&
      account(close, 1) === stage &&
      hex(base58(close.data)) === "07" &&
      meta.postBalances[begin.accounts[1]!] === 0,
    "Missing verifier close",
  );
  const prefix = "Program return: " + VERIFIER + " ",
    logs = meta.logMessages.filter((s) => s.startsWith(prefix));
  check(logs.length === 1, "Expected a single verifier return");
  const receipt = base64(logs[0]!.slice(prefix.length)),
    tier = receipt[74];
  check(
    receipt.length === 80 &&
      hex(receipt.slice(0, 8)) === hex(text("PQVERF02")) &&
      receipt[72] === 1 &&
      receipt[73] === 0 &&
      receipt[75] === 0 &&
      (tier === 1 || tier === 2) &&
      hex(receipt.slice(8, 40)) === pool.vk,
    "Receipt format or registered key mismatch",
  );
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
  const rootFor = (amount: bigint) =>
    statement(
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
      ),
    );
  const expected = hex(receipt.slice(40, 72));
  check(sold >= u(177) || sold === u(345), "Partial fill below minimum lot");
  check(rootFor(buy) === expected, "Public statement differs from verifier receipt");
  check(buy >= minimum && hex(settle.slice(1, 9)) === hex(word(buy)), "Delivery differs from terms");
  function movement(i: number, mint: string, delta: bigint, decimals: number) {
    const amount = (items: Balance[]) => {
      const x = items.find((e) => e.accountIndex === i);
      check(x && x.mint === mint && x.uiTokenAmount.decimals === decimals, "Missing vault token balance");
      return BigInt(x.uiTokenAmount.amount);
    };
    check(
      amount(meta.postTokenBalances) - amount(meta.preTokenBalances) === delta,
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
  const retained = balance(markerIndex, true) - balance(markerIndex, false);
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
