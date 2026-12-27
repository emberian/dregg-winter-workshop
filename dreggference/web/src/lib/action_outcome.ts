// SPDX-License-Identifier: AGPL-3.0-or-later
import { actionJson, type Node } from "../../wallet-ext/src/node";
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
  return !!chain.network() && chain.runs().proved && chain.status()?.settled_by === "proof" && chain.runs()[feature];
}

export function available(chain: Chain, action: Action): boolean {
  if (!chain.network() || !chain.runs().proved || chain.status()?.settled_by !== "proof") return false;
  if (action === "agent_create") return chain.runs().agents;
  if (action === "settle_child") return !!chain.network()?.solana;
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
  if (dispatchPath(req) === "/submit") return "Kernel actions require a direct node. The public gateway does not forward them.";
  if (actionJson(req).length > 2 << 20) return "This request exceeds the public gateway’s 2 MiB limit.";
  return "";
}

export async function dispatch(node: Node, req: Wire): Promise<unknown> {
  if ("act" in req) return node.market(req);
  const path = dispatchPath(req);
  if (path === "/evm/create" || path === "/evm/step") {
    const { kind, ...body } = req;
    return postWire(node, path, body);
  }
  return node.submit(req);
}
