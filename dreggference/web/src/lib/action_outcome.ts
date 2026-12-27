// SPDX-License-Identifier: AGPL-3.0-or-later
import { actionJson, type Node } from "../../wallet-ext/src/node";
import { contractPair } from "./contract_pair";
import { postWire } from "./kernel_evm";
import type { Chain } from "../chain";
import type { Action } from "./protocol_actions";

/** The node serves actions at its root. A front mounts its public subset
 * under /node, including /play/node. Unknown mounts get downloads only
 * for the actions that the public front does not forward. */
export function directNode(chain: Chain): boolean {
  return new URL(chain.url()).pathname === "/" && !chain.networks().some(p => p.url === chain.url());
}

export function appEnabled(chain: Chain, feature: "agents" | "contracts" | "programCalls"): boolean {
  return !!chain.network() && chain.runs().proved && chain.status()?.settled_by === "proof" &&
    (chain.runs()[feature] || (feature === "contracts" && (chain.runs().provenContracts || chain.runs().provenTreasuries)));
}

export function available(chain: Chain, action: Action): boolean {
  if (!chain.network() || !chain.runs().proved || chain.status()?.settled_by !== "proof") return false;
  if (action === "agent_create") return chain.runs().agents;
  if (action === "settle_child") return !!chain.network()?.solana;
  if (action === "treasury_open") return chain.runs().provenTreasuries;
  if (action === "across_instances") return appEnabled(chain, "contracts");
  if (chain.runs().provenTreasuries && action.startsWith("treasury_")) return false;
  if (chain.runs().provenContracts && (action.startsWith("bounty_") || action === "agile_create")) return false;
  return chain.runs().contracts;
}

type Wire = { kind: string } | { act: string };
function dispatchPath(req: Wire) {
  if ("act" in req) return "/market";
  if (req.kind === "evm_account_create") return "/evm/create";
  if (req.kind === "evm_account_step") return "/evm/step";
  return "/submit";
}
export function blocked(chain: Chain, req: Wire) {
  if ("act" in req) return chain.runs().markets ? "" : "This network does not run markets.";
  if (!appEnabled(chain, "contracts")) return "This network does not settle contract actions by proof.";
  if (directNode(chain)) return "";
  const open = req.kind === "treasury_open" && chain.runs().provenTreasuries;
  const across = req.kind === "across_instances" && chain.runs().provenContracts && contractPair(req);
  if (dispatchPath(req) === "/submit" && !open && !across) return "This gateway does not forward this action.";
  const limit = open ? 2 : 16;
  if (new TextEncoder().encode(actionJson(req)).length > limit << 20) return `This request exceeds the public gateway’s ${limit} MiB limit.`;
  return "";
}

export async function dispatch(node: Node, req: Wire): Promise<unknown> {
  if ("act" in req) return node.market(req);
  const path = dispatchPath(req);
  if (path === "/evm/create" || path === "/evm/step") {
    const { kind, ...body } = req;
    return postWire(node, path, body);
  }
  if (req.kind === "across_instances" && contractPair(req)) return node.reviewed("/improve", actionJson(req));
  return node.submit(req);
}
