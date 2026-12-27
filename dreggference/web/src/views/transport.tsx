// SPDX-License-Identifier: AGPL-3.0-or-later
// Honest transport readout for `#/you` and `#/network`. Never claims onion privacy when
// requests go directly to the node over HTTP/HTTPS (including single-node local dev instances).
import { Show } from "solid-js";
import type { Chain } from "../chain";
import { Badge, type Fact } from "../ui";

export function transportSummary(chain: Chain): {
  kind: "ok" | "wait" | "local";
  tone: "good" | "quiet";
  label: string;
  detail: string;
} {
  const tx = chain.transport();
  const net = chain.network();
  const mirrors = net?.syncMirrors?.length ?? 0;
  if (!tx) {
    return {
      kind: "local",
      tone: "quiet",
      label: "Checking transport…",
      detail: "Checking whether a local dregg-onion gateway is active for this node.",
    };
  }
  if (tx.mode === "onion") {
    const syncSuffix = mirrors >= 2 ? ` · ${mirrors} FMD mirrors + vPIR` : " · active vPIR buckets";
    return {
      kind: "ok",
      tone: "good",
      label: `${tx.hops}-hop dregg-onion${syncSuffix}`,
      detail: `Private wallet sync, directory vPIR lookups, and shielded submissions route through ${tx.hops} ML-KEM/Decaf448 relays via ${tx.gateway} so the node never sees your IP.`,
    };
  }
  const proto = tx.local ? "Direct HTTP" : "Direct HTTPS";
  if (tx.advertisedHops >= 2) {
    const first = net?.relays?.first.seat;
    const second = net?.relays?.second.seat;
    const seats = first !== undefined && second !== undefined ? ` (seats ${first} and ${second})` : "";
    return {
      kind: "wait",
      tone: "quiet",
      label: `${proto} · ${tx.advertisedHops} relays available`,
      detail: `No onion privacy active: your browser connects directly to the node${tx.local ? "" : " over HTTPS"} and exposes your IP. This network advertises ${tx.advertisedHops} seat-vouched dregg-onion relays${seats}; run \`solana-squared onion-gateway --network ${chain.url()} --bind-addr 127.0.0.1:18990\` and connect to http://127.0.0.1:18990 for ${tx.advertisedHops}-hop onion routing.`,
    };
  }
  return {
    kind: "local",
    tone: "quiet",
    label: tx.local ? "Direct HTTP (local dev) · no onion relays" : "Direct HTTPS · no onion relays",
    detail: "No onion privacy active: this node advertises 0 dregg-onion relays, so requests go directly to the node.",
  };
}

export function TransportBadge(p: { chain: Chain }) {
  const info = () => transportSummary(p.chain);
  return <Badge kind={info().kind}>{info().label}</Badge>;
}

export function transportFact(chain: Chain): Fact {
  const info = transportSummary(chain);
  return ["Transport", <TransportBadge chain={chain} />, info.tone];
}

export function TransportNote(p: { chain: Chain }) {
  const info = () => transportSummary(p.chain);
  return <Show when={p.chain.network()}><p class="fine" role="status">{info().detail} <a href="#/docs/private-note-sync">Onion &amp; split-key sync</a></p></Show>;
}
