// SPDX-License-Identifier: AGPL-3.0-or-later
// Wire readers for Followed::write, AutopoieticLeg::to_bytes and the public
// prefix of WalletAuthority's anonymous recovery statement. No proof is verified here.
import type { BearerQuote } from "../../wallet-ext/src/ledger.ts";
import { U64, words } from "../../wallet-ext/src/node.ts";
import { Reader, hex } from "../../wallet-ext/src/wire.ts";

function check(valid: boolean) {
  if (!valid) throw new Error("Inconsistent snapshot or unsupported wire version.");
}
function flag(r: Reader) {
  const b = r.u8();
  check(b <= 1);
  return b === 1;
}
function list<T>(r: Reader, max: number, read: () => T) {
  const n = r.u32();
  check(n <= max && n <= r.left);
  return Array.from({ length: n }, read);
}
const blob = (r: Reader) => new Reader(r.hex(r.u32()));
const wide = (r: Reader) => r.u64() + (r.u64() << 64n);

export type ChainHead = { kind: "EVM" | "Solana"; chain: string; height: bigint | null; count: number; /** Of an EVM chain, the hash of that block. */ hash?: string };
export function followedHeads(view: { followed_hex: string }): ChainHead[] {
  const r = new Reader(view.followed_hex);
  const evm = list<ChainHead>(r, r.left, () => {
    const chain = String(r.u64()), blocks = blob(r), count = blocks.u32();
    check(blocks.left === count * 72);
    let height: bigint | null = null, hash = "";
    for (let i = 0; i < count; i++) {
      const h = blocks.u64();
      check(height === null || h > height);
      height = h;
      hash = blocks.hex(32);
      blocks.take(32); // state root
    }
    r.take(40 * r.u32()); // older anchors
    if (flag(r)) {
      r.take(8 + 48 * 513);
      if (flag(r)) r.take(48 * 513);
    }
    return { kind: "EVM", chain, count, height, hash };
  });
  const solana = list<ChainHead>(r, r.left, () => {
    const chain = r.hex(32), slots = blob(r), count = slots.u32();
    let height: bigint | null = null;
    for (let i = 0; i < count; i++) {
      const slot = blob(slots);
      check(slot.hex(8) === "534f4c414e434832"); // SOLANCH2
      const h = slot.u64();
      check(height === null || h === height + 1n);
      height = h;
      slot.take(32); // bank hash, followed by the proof material
    }
    check(!slots.left);
    return { kind: "Solana", chain, count, height };
  });
  check(!r.left);
  return [...evm, ...solana];
}

function feed(r: Reader) {
  switch (r.u8()) {
    case 0: {
      const chain = r.hex(32), account = r.hex(32);
      r.u8();
      r.take(r.u8());
      return { kind: "Ledger", chain, account };
    }
    case 1: return { kind: "Solana", chain: r.hex(32), account: r.hex(32), offset: r.u32() };
    case 2: return { kind: "EVM", chain: String(r.u64()), account: r.hex(20), slot: r.hex(32) };
    default: throw new Error("Unknown feed.");
  }
}
function venueKey(k: Reader) {
  const base = k.u64(), lotSize = k.u64(), quote = k.u64(), reward = k.u64();
  const prices = list(k, 512, () => k.u64());
  check(base !== quote && lotSize > 0n && prices.length > 0 && prices.every((v, i) => v > 0n && (!i || prices[i - 1]! <= v)));
  k.take(16); // dispersion rates
  const hasDealer = flag(k);
  if (hasDealer) {
    const claims = list(k, 32, () => k.u64());
    list(k, 512, () => { check(k.u32() === claims.length); k.take(8 * claims.length); });
    k.u64();
  }
  const compileBps = k.u64(), keeperBps = k.u64(), lpBps = 10_000n - compileBps - keeperBps;
  const reserveFloor = k.u64(), epochCap = k.u64(), epochSlots = k.u64(), target = k.u64(), perSlot = k.u64();
  check(lpBps >= 0n && epochSlots > 0n);
  const feeds = list(k, 8, () => ({
    ...feed(k), grace: k.u64(), perSlot: k.u64(), cap: k.u64(), slotsPerBlock: k.u64(), fromBlock: k.u64(),
  }));
  // Keeper curve, two addresses, nine kernel words, kernel digest and three founding words.
  k.take(24 + 64 + 72 + 50);
  const minShares = k.u64();
  k.take(16);
  check(!k.left && feeds.every(f => f.slotsPerBlock > 0n));
  return { base, lotSize, quote, reward, prices, hasDealer, minShares, compileBps, keeperBps, lpBps, reserveFloor, epochCap, epochSlots, target, perSlot, feeds };
}

/** Read only the terms and pre-move books in an exported venue leg. /chains alone
 * does not say which venues pay to follow those chains, or how much they pay. */
export function venueSnapshot(legHex: string) {
  if (legHex.startsWith("{")) {
    const body = JSON.parse(legHex), v = body.ok ?? body;
    legHex = v.opening ?? v.next_leg_hex ?? v.leg_hex;
    check(typeof legHex === "string");
  }
  const r = new Reader(legHex), key = venueKey(blob(r));
  const cursor = r.u64(), sold = r.u64(), baseLots = r.u64(), quote = r.u64();
  check(cursor <= key.prices.length);
  if (flag(r)) { r.take(16); list(r, 32, () => r.u64()); }
  const cohorts = list(r, 1024, () => ({ epoch: r.u64(), feeStart: wide(r), incStart: wide(r), shares: r.u64() }));
  const depth = cohorts.reduce((s, c) => s + c.shares, 0n);
  const vault = { cursor, sold, baseLots, quote, depth, cohorts, cumFee: wide(r), cumInc: wide(r), feePot: r.u64(), incPot: r.u64() };
  const gauge = { endowment: r.u64(), principal: r.u64(), bounty: r.u64(), keeperPot: r.u64(),
    epoch: r.u64(), spent: r.u64(), lastSlot: r.u64(), lastBatch: r.u64() };
  const heads = list(r, 8, () => ({ block: r.u64(), clock: r.u64(), value: r.hex(32) }));
  check(heads.length === key.feeds.length);
  r.take(r.u32()); r.take(r.u32()); // kernel and run
  const action = r.u8();
  check(action <= 7 && (action !== 7 || !r.left));
  return { key, vault, gauge, heads, action };
}
export type AutopoieticVenue = ReturnType<typeof venueSnapshot>;
const min = (a: bigint, b: bigint) => a < b ? a : b;
const sub = (a: bigint, b: bigint) => a > b ? a - b : 0n;
/** AutopoieticVenue::quote, before any move. This caps the quote for a full refresh. */
export function gaugeAt({ key, gauge, heads, vault }: AutopoieticVenue, slot: bigint) {
  if (slot < gauge.lastSlot) throw new Error("The venue snapshot is ahead of this node.");
  const room = min(sub(key.epochCap, gauge.spent), sub(gauge.endowment, key.reserveFloor));
  const liquidity = key.target ? min(room, key.perSlot * sub(key.target, vault.depth) / key.target) : 0n;
  const feeds = key.feeds.map((f, i) => {
    const h = heads[i]!, stale = sub(slot, h.clock);
    return { ...f, ...h, stale, bounty: min(room, min(f.cap, f.perSlot * sub(stale, f.grace))) };
  });
  return { room, liquidity, feeds };
}

/** Only the public fields of AnonymousRecoveryStatement, in Wire::list order.
 * Reject trailing data so a recovery witness can never be included by accident. */
export function recoveryStatement(input: string) {
  const r = new Reader(input), charterDigest = r.hex(50), guardianPolicyRoot = r.hex(50), attempt = r.u64(), n = r.u64();
  check(n > 0n && n <= 16n && BigInt(r.left) === 32n * n);
  const nullifiers = Array.from({ length: Number(n) }, () => r.hex(32));
  if (new Set(nullifiers).size !== nullifiers.length) throw new Error("Duplicate guardian nullifier.");
  return { charterDigest, guardianPolicyRoot, attempt, nullifiers };
}

/** Public, aggregate data only. The caller chooses a number of bearer shares,
 * never a wallet or note. The venue is committed at slot, rewards at quoteSlot. */
export type GaugeRequest = {
  position?: { epoch: bigint; shares: bigint };
  tip?: { feed: number; block: bigint };
};
type GaugeSummary = import("../../wallet-ext/src/node.ts").VenueSummary;
export type GaugeReply = {
  opening?: string | null;
  venue: GaugeSummary; slot: string; quoteSlot: string; epoch: string; epochSlots: string;
  rewardPerShareQ62: string; reward_per_share_x64: string; feePot: string; rewardPot: string;
  endowment: string; spent: string; epochCap: string; reserveFloor: string; room: string;
  target: string; liquidityPerSlot: string; proverPerWeight: string; proverPot: string; keeperCap: string; keeperPot: string;
  compileBps: string; keeperBps: string;
  cohorts: { epoch: string; shares: string; asset: string; feeStartQ62: string; rewardStartQ62: string }[];
  feeds: { source: { kind: "Ledger" | "EVM" | "Solana"; chain: string; account: string };
    block: string; clock: string; stale: string; grace: string; perSlot: string; cap: string; slotsPerBlock: string;
    fullRefresh: string; finalizedTip: string | null; claimable: string | null }[];
  position: null | { epoch: string; shares: string; unlocked: boolean; baseLots: string; quote: string; fees: string;
    patronage: string; claimableFees: string; claimableReward: string; claims: { asset: string; amount: string }[] };
  relayer: null | { feed: number; block: string; amount: string };
};

// All monetary values on the wire are decimal strings, including small values.
// Never accept an already rounded JSON number as an accumulator or payout.
function natural(value: string, bits = 64) {
  check(typeof value === "string" && /^(0|[1-9]\d{0,39})$/.test(value));
  const n = BigInt(value);
  check(n < 1n << BigInt(bits));
  return n;
}

export function readGauge(reply: unknown, address: string, request: GaugeRequest = {}) {
  const g = reply as GaugeReply;
  check(!!g?.venue && g.venue.address === address);
  const v = g.venue, slot = natural(g.slot), next = natural(g.quoteSlot), epoch = natural(g.epoch);
  check(slot >= natural(v.lastSlot) && next === slot + 1n && natural(g.epochSlots) > 0n && epoch === next / BigInt(g.epochSlots));
  const fee = natural(v.feePerShareQ62, 128), inc = natural(g.rewardPerShareQ62, 128);
  check(natural(v.rewardPerShareQ62, 128) <= inc && natural(v.reward_per_share_x64, 130) === BigInt(v.rewardPerShareQ62) * 4n);
  check(natural(g.reward_per_share_x64, 130) === inc * 4n);
  for (const value of [v.reward, v.quote, v.base, v.lotSize, v.dreggAsset, g.feePot, g.rewardPot, g.target,
    g.proverPot, g.proverPerWeight, g.keeperCap, g.keeperPot, g.compileBps, g.keeperBps]) natural(value);
  check(BigInt(g.compileBps) + BigInt(g.keeperBps) <= 10000n);
  natural(v.lockedReward, 128);
  natural(v.lockedDregg, 128);
  const room = min(sub(natural(g.epochCap), natural(g.spent)), sub(natural(g.endowment), natural(g.reserveFloor)));
  check(natural(g.room) === room && natural(g.liquidityPerSlot) <= room);
  check(Array.isArray(g.cohorts) && g.cohorts.length <= 1024 && new Set(g.cohorts.map(c => c.epoch)).size === g.cohorts.length);
  let depth = 0n;
  for (const c of g.cohorts) {
    check(natural(c.epoch) <= epoch && natural(c.shares) > 0n);
    natural(c.asset);
    check(natural(c.feeStartQ62, 128) <= fee && natural(c.rewardStartQ62, 128) <= inc);
    depth += BigInt(c.shares);
  }
  check(depth === natural(v.totalShares));
  check(Array.isArray(g.feeds) && g.feeds.length <= 8);
  for (const f of g.feeds) {
    check(["Ledger", "EVM", "Solana"].includes(f.source.kind) && typeof f.source.chain === "string" && typeof f.source.account === "string");
    const stale = natural(f.stale), block = natural(f.block), tip = f.finalizedTip === null ? null : natural(f.finalizedTip);
    const grace = natural(f.grace), rate = natural(f.perSlot), cap = natural(f.cap), scale = natural(f.slotsPerBlock);
    const price = (age: bigint) => min(cap, rate * sub(age, grace));
    check(stale === sub(next, natural(f.clock)) && scale > 0n && natural(f.fullRefresh) === min(room, price(stale)));
    if (f.claimable !== null) check(tip !== null && tip > block &&
      natural(f.claimable) === min(room, price(stale) - price(sub(stale, (tip - block) * scale))));
  }
  const { position: p, relayer: r } = g;
  if (p) {
    const n = natural(p.shares), c = g.cohorts.find(c => c.epoch === p.epoch);
    check(!!c && n > 0n && n <= BigInt(c.shares) && request.position?.shares === n && request.position.epoch === natural(p.epoch));
    check(p.unlocked === (BigInt(p.epoch) < epoch));
    check(natural(p.fees) === n * (fee - BigInt(c!.feeStartQ62)) >> 62n);
    check(natural(p.patronage) === n * (inc - BigInt(c!.rewardStartQ62)) >> 62n);
    check(p.claimableFees === (p.unlocked ? p.fees : "0") && p.claimableReward === (p.unlocked ? p.patronage : "0"));
    natural(p.baseLots); natural(p.quote);
    for (const claim of p.claims) { natural(claim.asset); natural(claim.amount); }
  } else check(p === null && !request.position);
  if (r) {
    const f = g.feeds[r.feed];
    check(!!f && request.tip?.feed === r.feed && request.tip.block === natural(r.block) &&
      r.block === f.finalizedTip && f.claimable !== null && r.amount === f.claimable);
  } else check(r === null && !request.tip);
  return g;
}

/** Only a complete TickGauge opening may supply the key and pre-move books.
 * The next slot changes cumulative rewards, never ladder reserves or depth. */
export function liveOpening(g: GaugeReply) {
  if (!g.opening) throw new Error("This node does not publish LP openings.");
  const v = venueSnapshot(g.opening), { key, vault } = v;
  check(v.action === 7 && g.opening.endsWith("07") && key.minShares > 0n &&
    key.base === BigInt(g.venue.base) && key.lotSize === BigInt(g.venue.lotSize) &&
    key.quote === BigInt(g.venue.quote) && key.reward === BigInt(g.venue.reward) &&
    key.epochSlots === BigInt(g.epochSlots) && v.gauge.lastSlot === BigInt(g.venue.lastSlot) &&
    vault.depth === BigInt(g.venue.totalShares) && vault.cumFee === BigInt(g.venue.feePerShareQ62) &&
    vault.cumInc === BigInt(g.venue.rewardPerShareQ62));
  return { ...v, books: g.opening.slice(0, -2) };
}

const Q = 1n << 62n;
const up = (n: bigint, d: bigint) => (n + d - 1n) / d;
function word(n: bigint) {
  check(n >= 0n && n < 1n << 64n);
  const bytes = new Uint8Array(8);
  new DataView(bytes.buffer).setBigUint64(0, n, true);
  return hex(bytes);
}

export type { BearerQuote };
export type BearerOrder = {
  home: string; slot: string; changes: { kind: bigint; delta: bigint }[];
  cash: bigint; token?: { asset: string; amount: bigint };
  action: Record<string, unknown>;
};

/** AutopoieticVenue::lock rounds each reserve and accumulator buy-in up.
 * Burn uses the node's checked next-slot position (rounded down). */
export function lpOrder(g: GaugeReply, opening: ReturnType<typeof liveOpening>, shares: bigint,
    exit: boolean, cursor = 0) {
  const { key, vault, books } = opening;
  const { depth } = vault;
  if (shares <= 0n || shares >= Q) throw new Error("Enter a positive share count within the ledger limit.");
  const position = exit ? g.position : null;
  if (exit && (!position?.unlocked || BigInt(position.shares) !== shares))
    throw new Error("Only unlocked shares with a current quote can exit.");
  if (!exit && shares < key.minShares) throw new Error("Minimum deposit is " + key.minShares + " shares.");
  if (!exit && key.hasDealer) throw new Error("Use the venue client to deposit the additional dealer assets.");
  if (position?.claims.some(c => c.amount !== "0")) throw new Error("This exit also pays claims. Use the venue client.");
  check(Number.isInteger(cursor) && cursor >= 0 && cursor <= key.prices.length);
  const epoch = BigInt(position?.epoch ?? g.epoch);
  const cohort = g.cohorts.find(c => BigInt(c.epoch) === epoch);
  const baseLots = position ? BigInt(position.baseLots) : depth ? up(shares * vault.baseLots, depth)
    : shares * BigInt(key.prices.length - cursor);
  const quote = position ? BigInt(position.quote) : depth ? up(shares * vault.quote, depth)
    : shares * key.prices.slice(0, cursor).reduce((s, x) => s + x, 0n);
  const fees = position ? BigInt(position.fees) : cohort ? up(shares * (vault.cumFee - BigInt(cohort.feeStartQ62)), Q) : 0n;
  const patronage = position ? BigInt(position.patronage) : cohort
    ? up(shares * (BigInt(g.rewardPerShareQ62) - BigInt(cohort.rewardStartQ62)), Q) : 0n;
  const direction = exit ? 1n : -1n;
  const moves = new Map<bigint, bigint>();
  for (const [asset, n] of [[key.base, baseLots * key.lotSize], [key.quote, quote + fees], [key.reward, patronage]] as const)
    if (n) moves.set(asset, (moves.get(asset) ?? 0n) + direction * n);
  const tokens = [...moves.keys()].filter(x => x !== 0n);
  if (tokens.length > 1) throw new Error("This move needs more than one ordinary token reserve.");
  const asset = tokens[0];
  const leg = position ? "02" + word(epoch) + word(shares)
    : "01" + word(shares) + (depth ? "00" : "01" + word(BigInt(cursor)));
  const order: BearerOrder = {
    home: g.venue.address, slot: g.quoteSlot, cash: moves.get(0n) ?? 0n,
    ...(asset !== undefined && { token: { asset: String(asset), amount: moves.get(asset)! } }),
    changes: [{ kind: BigInt.asUintN(64, Q + epoch), delta: -direction * shares }],
    action: { do: "autopoietic_venue", leg_hex: books + leg },
  };
  return { order, baseLots, quote, fees, patronage, epoch };
}

function u32le(n: number) {
  check(Number.isInteger(n) && n >= 0 && n <= 0xffffffff);
  const bytes = new Uint8Array(4);
  new DataView(bytes.buffer).setUint32(0, n, true);
  return hex(bytes);
}

function blobHex(h: string) {
  const clean = h.trim().toLowerCase();
  check(clean.length % 2 === 0 && /^(?:[0-9a-f]{2})*$/.test(clean));
  return u32le(clean.length / 2) + clean;
}

/** AutopoieticMove::TickGauge (tag 7): flush thin-LP patronage stream and advance epoch when due. */
export function tickGaugeOrder(g: GaugeReply, opening: ReturnType<typeof liveOpening>): BearerOrder {
  return {
    home: g.venue.address,
    slot: g.quoteSlot,
    cash: 0n,
    changes: [],
    action: { do: "autopoietic_venue", leg_hex: opening.books + "07" },
  };
}

/** AutopoieticMove::Endow (tag 0): add reward endowment to fund the thin-LP and finality-relayer streams. */
export function endowOrder(g: GaugeReply, opening: ReturnType<typeof liveOpening>, amount: bigint): BearerOrder {
  if (amount <= 0n || amount >= Q) throw new Error("Enter a positive endowment amount within the ledger limit.");
  const reward = opening.key.reward;
  return {
    home: g.venue.address,
    slot: g.quoteSlot,
    cash: reward === 0n ? -amount : 0n,
    ...(reward !== 0n && { token: { asset: String(reward), amount: -amount } }),
    changes: [],
    action: { do: "autopoietic_venue", leg_hex: opening.books + "00" + word(amount) },
  };
}

/** AutopoieticMove::ClaimRelayerBounty (tag 5): submit finalized chain evidence (`Shown` bytes) to claim the staleness bounty. */
export function relayerBountyOrder(
  g: GaugeReply,
  opening: ReturnType<typeof liveOpening>,
  feed: number,
  block: bigint,
  shownHex: string,
): BearerOrder {
  const clean = shownHex.trim().toLowerCase();
  if (!/^(?:[0-9a-f]{2})+$/.test(clean)) throw new Error("Enter valid hex bytes for the chain state opening (Shown).");
  const rel = g.relayer;
  if (!rel || rel.feed !== feed || BigInt(rel.block) !== block) {
    throw new Error("Quote this feed tip first before building a relayer bounty claim.");
  }
  const pay = BigInt(rel.amount);
  if (pay <= 0n) throw new Error("This feed tip currently pays zero relayer bounty.");
  const reward = opening.key.reward;
  return {
    home: g.venue.address,
    slot: g.quoteSlot,
    cash: reward === 0n ? pay : 0n,
    ...(reward !== 0n && { token: { asset: String(reward), amount: pay } }),
    changes: [],
    action: { do: "autopoietic_venue", leg_hex: opening.books + "05" + word(BigInt(feed)) + word(block) + clean },
  };
}

/** AutopoieticMove::ClaimSupercompileUpgrade (tag 6) with `KernelPayout::Above` (`Act::VenuePrize`, permissionless L1 payout). */
export function venuePrizeAction(
  opening: ReturnType<typeof liveOpening>,
  slbcHex: string,
  slrnHex: string,
  certificateHex: string,
  finderHex: string,
  saltHex: string,
) {
  const finder = finderHex.trim().toLowerCase(), salt = saltHex.trim().toLowerCase();
  if (!/^[0-9a-f]{64}$/.test(finder)) throw new Error("Enter a 32-byte finder public key in hex.");
  if (!/^[0-9a-f]{64}$/.test(salt)) throw new Error("Enter a 32-byte salt in hex.");
  if (!slbcHex.trim() || !slrnHex.trim() || !certificateHex.trim()) {
    throw new Error("Provide SLBC circuit bytes, SLRN schedule bytes, and upgrade certificate bytes.");
  }
  return {
    act: "claims",
    of: {
      do: "venue_prize",
      leg_hex: opening.books + "06" + blobHex(slbcHex) + blobHex(slrnHex) + blobHex(certificateHex) + finder + salt + "00",
    },
  };
}

export const actionFee = 5000n;
export function bearerAction(order: BearerOrder, signer: string, salt: string, signature = "") {
  check(/^[a-f0-9]{64}$/.test(signer) && /^[a-f0-9]{64}$/.test(salt));
  if (signature && !/^[a-f0-9]{128}$/.test(signature)) throw new Error("Check the detached account signature.");
  return { ...order.action, fee: new U64(actionFee), salt: words(salt),
    payer: { account: { signer_pubkey_hex: signer, signature_hex: signature } } };
}


/** Check every displayed credit and debit against the local draft. The external
 * signer must independently derive the message from the reviewed action. */
export function checkBearer(q: BearerQuote, order: BearerOrder) {
  check(q.home === order.home && q.slot === order.slot && q.lamports === String(order.cash - actionFee) &&
    q.amount === String(order.token?.amount ?? 0n) && (!order.token || q.asset === order.token.asset) &&
    /^[a-f0-9]{64}$/.test(q.tx) && /^[a-f0-9]{64}$/.test(q.holder) && /^(?:[a-f0-9]{2})+$/.test(q.message_hex));
  const changes = order.changes.filter(c => c.delta);
  check(q.rights.length === changes.length && changes.every(c =>
    q.rights.some(r => r.kind === String(c.kind) && r.change === String(c.delta))));
  for (const r of q.rights) if (natural(r.balance) + BigInt(r.change) < 0n)
    throw new Error("This account does not hold enough bearer units.");
  return q;
}
