import { objectString } from "./api";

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
