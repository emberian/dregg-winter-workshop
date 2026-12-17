// The route carries no data. A reload, departure or failed navigation
// discards this in-memory transfer, and Activity checks the signature again.
import type { Envelope } from "./native-r1-receipt";

export type R1Handoff = {
  envelope: Envelope;
  expected?: string;
  source: "local" | "example" | "import";
};

const destination = "#activity/receipts";
let pending: R1Handoff | undefined;
let deadline: number | undefined;

function clear() {
  pending = undefined;
  window.clearTimeout(deadline);
  window.removeEventListener("pagehide", clear);
  window.removeEventListener("hashchange", checkRoute);
}

function checkRoute() {
  if (location.hash !== destination) clear();
}

export function viewR1InActivity(receipt: R1Handoff) {
  clear();
  const { payload, public_key, signature } = receipt.envelope;
  pending = {
    envelope: { payload, public_key, signature },
    source: receipt.source,
    // Never promote the envelope's own key to an independent issuer pin.
    ...(receipt.expected === undefined ? {} : { expected: receipt.expected }),
  };
  window.addEventListener("pagehide", clear);
  window.addEventListener("hashchange", checkRoute);
  deadline = window.setTimeout(clear, 60_000);
  location.hash = destination;
}

export function takeR1Handoff(): R1Handoff | undefined {
  const value = location.hash === destination ? pending : undefined;
  clear();
  return value;
}
