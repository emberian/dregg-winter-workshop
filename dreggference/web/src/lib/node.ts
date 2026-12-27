// SPDX-License-Identifier: AGPL-3.0-or-later
// JSON adapters for solana-squared-node::{claims,markets}. Root is four little-endian u64s.
import { Node, U64, actionJson, words, type DarkLadder, type LadderClear, type PolytopeCover, type ScoringDealer } from "../../wallet-ext/src/node.ts";
import { readGauge, type GaugeRequest } from "./venue.ts";
import { type DealerQuote, type Fill, Q62, uint } from "./q3_protocols.ts";

type Receiver = { account: string } | { note: string };
export type Opening = { coef: bigint[][]; prompt: boolean; salt: string };
export type Portfolio = Opening & { markets: string[]; destinations?: { claimant: Receiver; refund: Receiver } };
export type SettlementShare = "claim" | "refund";
export type SettlementQuote = {
  escrow: string; slot: string; txHex: string; liabilityOwed: string; excessCollateralRefund: string;
  extraLamportsReturned: string; notes: string[]; closes?: boolean;
  accounts: { address: string; lamports: string; nonce: string; messageHex: string }[];
};
export type ClaimHallQuote = { prices: string[]; filled: string; orders: number };
export type VenueOrderQuote = {
  tx: string; holder: string; home: string; message_hex: string; nonce: string;
  slot: string; until: string; keys: string[]; lamports: string; asset: string; amount: string;
  rights: { kind: string; asset: string; balance: string; change: string }[];
  proofMode?: string;
};
type Receipt = { publicKey: string; signature: string };
export type MarginQuote = Pick<PolytopeCover, "posted" | "separableCollateral" | "savings" | "bandsSets" | "bands4Proven"> & {
  unit: string; certHex: string; bindingHex: string; positionHex: string; bandsProofHex: string | null;
  marginProof?: { instance: string; facets: number; thresholds: number; proofHex: string };
};
type TradeResult = Pick<DealerQuote, "dealer" | "debit" | "fee" | "netLamportsIntoDealer"> & {
  inventory: string[]; potential: string; view: ScoringDealer;
};
type Depth = Pick<DarkLadder, "cursor" | "totalLots">;
type PostResult = Depth & { postedLots: string; price: string; quoteDeposited: string; tokensDeposited: string };
type TapResult = Depth & { quoteOut: string; tokensOut: string };

export type MarketOrder =
  | { kind: "seed_dealer"; market: string; b: bigint; subsidy: bigint; kappa: bigint; kappaPrime: bigint }
  | { kind: "dealer_trade"; market: string; fill: Fill; net: bigint }
  | { kind: "polytope_cover"; portfolio: Portfolio; quote: MarginQuote }
  | { kind: "dark_ladder_post"; price: bigint; lots: bigint }
  | { kind: "dark_ladder_tap_out"; price: bigint | null }
  | { kind: "dark_ladder_sweep"; delta: bigint; net: bigint };

export type Account = { owner: string; publicKey: string; salt: string; fee: bigint };
export type Approval = { account: string; lp?: string };
type Receipts = {
  seed_dealer: ScoringDealer; dealer_trade: TradeResult; polytope_cover: PolytopeCover;
  dark_ladder_post: PostResult; dark_ladder_tap_out: TapResult; dark_ladder_sweep: LadderClear;
};

function bytes(s: string, size?: number) {
  if ((size !== undefined && s.length !== size * 2) || !/^(?:[0-9a-fA-F]{2})+$/.test(s)) throw new Error("Invalid hex length or digits.");
  return s.toLowerCase();
}
const root = (s: string) => words(bytes(s, 32));
const u = (n: bigint | string) => new U64(uint(n));
function signed(n: bigint) {
  if (n < -(1n << 63n) || n >= 1n << 63n) throw new Error("Signed quantity exceeds 64 bits.");
  return new U64(n);
}
const receiver = (who: Receiver) => "account" in who ? { account: { signer_pubkey_hex: bytes(who.account, 32) } }
  : { note: { payment_address_hex: bytes(who.note, 1584) } };
const opening = (p: Opening) => ({ coef: p.coef.map(row => row.map(signed)), prompt: p.prompt, salt: root(p.salt) });
const settlement = (escrow: string, legacy?: Opening, only?: SettlementShare) => ({
  escrow_hex: bytes(escrow, 32), ...(legacy && { legacy: opening(legacy) }), ...(only && { only }),
});
function portfolioBody(p: Portfolio) {
  const n = p.markets.length;
  if (!n || n > 8 || n !== p.coef.length || p.coef.some(row => !row.length) ||
      new Set(p.markets.map(m => bytes(m, 32))).size !== n) throw new Error("Use one coefficient row per distinct market, up to eight.");
  const pay = p.destinations;
  return { markets: p.markets.map(root), ...opening(p),
    ...(pay && { destinations: { claimant: receiver(pay.claimant), refund: receiver(pay.refund) } }) };
}
function quantities({ receive, deliver }: Fill) {
  if (!receive.length || receive.length > 32 || receive.length !== deliver.length) throw new Error("Missing trade legs.");
  return { receive: receive.map(u), deliver: deliver.map(u) };
}

// Omit signatures in a signing request. A submitted tap-out requires both signatures.
function body(order: MarketOrder, a: Account, approval?: Approval) {
  const signer_pubkey_hex = bytes(a.publicKey, 32), fee = u(uint(a.fee, Q62 - 1n)), salt = root(a.salt);
  const signer = { signer_pubkey_hex, ...(approval && { signature_hex: bytes(approval.account, 64) }) };
  const payer = { account: signer };
  const claims = (fields: Record<string, unknown>) => ({ act: "claims", of: { do: order.kind, ...fields, payer, salt, fee } });
  switch (order.kind) {
    case "seed_dealer":
      if (!uint(order.b, Q62) || !uint(order.subsidy, Q62 - 1n - a.fee)) throw new Error("Enter positive liquidity and subsidy.");
      return claims({ market: root(order.market), config: { b: u(order.b), subsidy: u(order.subsidy),
        kappa_bps: u(order.kappa), kappa_prime_bps: u(order.kappaPrime) } });
    case "dealer_trade": {
      const amounts = quantities(order.fill);
      if (order.fill.receive.filter((x, i) => x !== order.fill.deliver[i]).length !== 1)
        throw new Error("A trade moves one claim at a time.");
      return claims({ market: root(order.market), ...amounts, max_cost: u(order.net > 0n ? order.net : 0n),
        min_payout: u(order.net < 0n ? -order.net : 0n) });
    }
    case "polytope_cover": {
      const q = order.quote, refund = order.portfolio.destinations?.refund;
      if (refund && (!("account" in refund) || bytes(refund.account, 32) !== signer_pubkey_hex))
        throw new Error("Refunds must go to the funding account.");
      uint(q.posted, Q62 - 1n - a.fee);
      if (a.salt !== order.portfolio.salt || (q.bandsProofHex !== null) !== q.bands4Proven || (q.bandsSets !== null) !== q.bands4Proven)
        throw new Error("The proof and quote must share the same terms and salt.");
      return claims({ ...portfolioBody(order.portfolio), posted: u(q.posted), cert_hex: bytes(q.certHex),
        bands_proof_hex: q.bandsProofHex === null ? null : bytes(q.bandsProofHex), bands_sets: q.bandsSets === null ? null : u(q.bandsSets) });
    }
    case "dark_ladder_post":
      return { act: order.kind, owner_key: root(a.owner), ...signer, price: u(order.price), lots: u(order.lots), salt, fee };
    case "dark_ladder_tap_out":
      if (approval && !approval.lp) throw new Error("The liquidity owner must also sign the tap-out.");
      return { act: order.kind, owner_key: root(a.owner), signer_pubkey_hex, price: order.price === null ? null : u(order.price), salt, fee,
        ...(approval && { account_signature_hex: bytes(approval.account, 64), lp_signature_hex: bytes(approval.lp!, 64) }) };
    case "dark_ladder_sweep":
      return { act: order.kind, owner_key: root(a.owner), ...signer, delta_lots: signed(order.delta), salt, fee,
        max_quote: u(order.net > 0n ? order.net : 0n), min_quote: u(order.net < 0n ? -order.net : 0n) };
  }
}
export const signingRequest = (order: MarketOrder, account: Account) => actionJson(body(order, account));

export class MarketClient {
  readonly node: Node;
  constructor(node: Node) { this.node = node; }
  markets() { return this.node.markets(); }
  claims() { return this.node.claims(); }
  chains() { return this.node.chains(); }
  async gauge(address: string, request: GaugeRequest = {}) {
    address = bytes(address, 32);
    const { position, tip } = request;
    if (position && !uint(position.shares)) throw new Error("Enter a positive share count.");
    if (tip && (!Number.isInteger(tip.feed) || tip.feed < 0 || tip.feed >= 8)) throw new Error("Unknown feed.");
    const reply = await this.node.marketQuote<unknown>({
      venue: "autopoietic_venue", address,
      ...(position && { position: { epoch: u(position.epoch), shares: u(position.shares) } }),
      ...(tip && { tip: { feed: tip.feed, block: u(tip.block) } }),
    });
    return readGauge(reply, address, request);
  }
  dealer(address: string, fill: Fill) {
    return this.node.marketQuote<DealerQuote>({ venue: "scoring_dealer", address: bytes(address, 32), ...quantities(fill) });
  }
  claimHall(address: string, basket: [number, number], sell: boolean, limit: bigint, lots: bigint) {
    return this.node.marketQuote<ClaimHallQuote>({
      venue: "claim_hall", address: bytes(address, 32), basket, sell, limit: u(limit), lots: u(lots),
    });
  }
  venueOrderQuote(order: { address: string; owner_key: readonly U64[]; number: U64; fee: U64; until: U64; action: Record<string, unknown> }) {
    return this.node.marketQuote<VenueOrderQuote>({ venue: "venue_order", order });
  }
  ladder(delta: bigint) {
    return this.node.marketQuote<LadderClear & { current: DarkLadder }>({ venue: "dark_ladder", delta_lots: signed(delta) });
  }
  margin(p: Portfolio, proveBands = false) {
    return this.node.marketQuote<MarginQuote>({ venue: "portfolio_margin", ...portfolioBody(p), prove_bands: proveBands });
  }
  settlement(escrow: string, legacy?: Opening | undefined, only?: SettlementShare | undefined) {
    return this.node.marketQuote<SettlementQuote>({ venue: "polytope_settle", ...settlement(escrow, legacy, only) });
  }
  settle(quote: SettlementQuote, receipts: Receipt[], legacy?: Opening | undefined, only?: SettlementShare | undefined) {
    if (receipts.length !== quote.accounts.length) throw new Error("One receipt per account credit is required.");
    return this.node.market<PolytopeCover>({ act: "claims", of: { do: "polytope_settle",
      ...settlement(quote.escrow, legacy, only), receipts: receipts.map(r => ({
        signer_pubkey_hex: bytes(r.publicKey, 32), signature_hex: bytes(r.signature, 64),
      })) } });
  }
  submit<T extends MarketOrder>(order: T, account: Account, approval: Approval) {
    if (!approval) throw new Error("Missing account signature.");
    return this.node.market<Receipts[T["kind"]]>(body(order, account, approval));
  }
}
