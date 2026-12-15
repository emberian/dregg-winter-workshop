import { ApiError, objectString, responseSignature } from "./api";

/** Preserve the lookup key even for non-2xx responses. Only the explicit
 * relay report distinguishes a mirror error from unknown inclusion. */
export function relayFailure(error: unknown, fallbackTitle: string) {
  const details = error instanceof ApiError ? error.details : undefined;
  const signature = responseSignature(details);
  const output = error instanceof Error ? error.message : "Unexpected application error.";
  if (!signature) return { error: true, title: fallbackTitle, output };
  const reconcile = objectString(details, "tx_status") === "confirmed" &&
    objectString(details, "mirror_status") === "reconciliation_required";
  return {
    error: true, signature,
    title: reconcile
      ? "Relay reports confirmation · wallet sync incomplete"
      : "Confirmation unknown · check the transaction before retrying",
    output: `${output}\nTransaction signature: ${signature}\nSave this signature. Check finality and sync your wallet. Do not resend while the outcome is unresolved.`,
  };
}

export function swapOutcome(response: unknown) {
  const route = objectString(response, "settlement_route");
  const id = objectString(response, "order_id");
  if (route === "dark_cow_queued" && id) return { kind: "queued", id } as const;
  const sold = objectString(response, "sold_amount");
  const delivered = objectString(response, "buy_delivered");
  if ((route === "atomic_flash_swap" || route === "dark_cow_netted") &&
      sold && /^[1-9]\d*$/.test(sold) && delivered && /^[1-9]\d*$/.test(delivered)) {
    return { kind: "filled", route, sold, delivered } as const;
  }
  return { kind: "unknown" } as const;
}

export async function refreshAfterReceipt(refresh: () => Promise<unknown>, scan: () => Promise<unknown>,
                                          warn: (err: unknown) => void) {
  try {
    await refresh();
    await scan();
  } catch (error) { warn(error); }
}

/** A matched pair establishes placement relative to the supplied snapshot only. */
export function describeSend(reference: string, placements: ReadonlyMap<string, import("./sync").SendPlacement>): string {
  const key = reference.trim().toLowerCase();
  if (!key) return "";
  if (!/^[0-9a-f]{64}$/.test(key)) return "Enter the full 64-character send reference.";
  const match = placements.get(key);
  if (!match) return "No matching change memo in this scan. The send may still settle. Check again before retrying.";
  const tree = match.tree === "pool5_l1" ? "Pool5" : "Layerless Spine";
  return `Found both outputs at leaves ${match.firstIndex} and ${match.firstIndex + 1n} in the relay’s ${tree} snapshot. This does not establish chain finality.`;
}
