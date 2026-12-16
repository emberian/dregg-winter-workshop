import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { bytesToHex, concatBytes, randomBytes, textBytes, u32le, u64le } from "../encoding";

// docs/notes/compute-log.md, funded continuation. Resume stops here at
// the interruption, before the second session earns two more vouchers.
const boundaries = new Map<string, [number, string]>([
  ["full", [4, "The worker saved each voucher despite two lost replies per voucher."]],
  ["resume", [2, "The worker saved voucher 2 before the disconnect. Work resumed from there."]],
  ["endwithhold", [4, "The buyer withheld voucher 4. Try sending it and compare the payout."]],
  ["stranded", [2, "Voucher 2 stayed in the buyer’s outbox. Try delivering that saved copy."]],
]);

const capacity = 5,
  jobLimit = 4,
  price = 2,
  expiry = 500;

function hash(tag: string, ...parts: Uint8Array[]) {
  return turboshake256(concatBytes(textBytes(tag), ...parts), { D: 0x1f, dkLen: 32 });
}

function same(a: Uint8Array, b: Uint8Array) {
  return a.length === b.length && a.every((v, i) => v === b[i]);
}

// dreggference-wire/src/pool5_payword.rs, ShieldedPayWordPayer and
// ShieldedPayWordVerifier. The local channel has fresh participant IDs,
// scope and seed. No private files or recorded vouchers enter the page.
function openChannel() {
  const domain = hash(
    "DRGPWDOM/1",
    u64le(capacity),
    u64le(price),
    u64le(expiry),
    randomBytes(32),
    randomBytes(32),
  );
  function chain(start: Uint8Array, count: number) {
    let value = start;
    for (let i = 0; i < count; i++) value = hash("DRGPW12\x01", domain, value);
    return value;
  }
  const seed = randomBytes(32);
  const root = chain(seed, capacity);
  const header = concatBytes(textBytes("DTIK0001"), hash("DRGPAYW/v1", root, domain), randomBytes(32));
  function issue(tick: number) {
    return concatBytes(header, u32le(tick), chain(seed, capacity - tick));
  }

  // private_purchase.rs::receive checks each wire from the original root.
  // Only an exact duplicate or the immediate successor is accepted.
  let saved: Uint8Array | undefined;
  const earned = () => (saved ? new DataView(saved.buffer, saved.byteOffset).getUint32(72, true) : 0);
  function receive(wire: Uint8Array) {
    if (wire.length !== 108 || !same(header, wire.subarray(0, 72)))
      throw new Error("Wrong voucher format or channel");
    const tick = new DataView(wire.buffer, wire.byteOffset).getUint32(72, true);
    if (!tick || tick > jobLimit) throw new Error("Outside job limit");
    const reached = chain(wire.subarray(76), tick);
    if (!same(root, reached)) return { status: "damaged", reached };
    if (saved && same(wire, saved)) return { status: "duplicate", reached };
    if (tick !== earned() + 1) throw new Error("Voucher out of order");
    saved = wire.slice();
    return { status: "accepted", reached };
  }
  return { root, issue, receive, earned };
}

export function mountComputeCheck(container: HTMLElement, run: string): void {
  const boundary = boundaries.get(run);
  if (!boundary) {
    container.replaceChildren();
    return;
  }
  const [tick, observation] = boundary;
  let channel = openChannel();
  let pending: Uint8Array;
  const heading = document.createElement("h3");
  heading.textContent = "Try the payment yourself";
  const intro = document.createElement("p");
  intro.textContent = observation + " Start just before delivery, after " + tick * 24 + " checked answers.";
  const total = document.createElement("output");
  const feedback = document.createElement("p");
  feedback.setAttribute("role", "status");
  const controls = document.createElement("div");
  function button(label: string, onClick: () => void) {
    const button = document.createElement("button");
    button.type = "button";
    button.textContent = label;
    button.onclick = onClick;
    controls.append(button);
    return button;
  }
  const send = button("", () => deliver(false));
  button("Send with one bit flipped", () => deliver(true));
  button("Reset", () => {
    channel = openChannel();
    prepare();
  });
  const limit = document.createElement("small");
  limit.textContent =
    "Your browser checks fresh 108-byte PayWord vouchers at 2 units per group. This checks payment authorization only. No model runs or funds move.";

  function show(message: string) {
    const paid = price * channel.earned();
    total.value = "Your test   ·   Worker " + paid + " units   ·   Buyer " + (140 - paid) + " units";
    feedback.textContent = message;
    send.textContent =
      channel.earned() === tick ? "Retry the same voucher" : "Send voucher " + tick + " and lose the reply";
  }
  function prepare() {
    for (let i = 1; i < tick; i++) {
      if (channel.receive(channel.issue(i)).status !== "accepted")
        throw new Error("Failed to verify prior voucher");
    }
    pending = channel.issue(tick);
    show("The worker has voucher " + channel.earned() + ". Another 24 answers await payment.");
  }
  function deliver(flip: boolean) {
    const wire = pending.slice();
    if (flip) wire[107] = wire[107]! ^ 1;
    const { status, reached } = channel.receive(wire);
    const prefix = (hash: Uint8Array) => bytesToHex(hash.subarray(0, 6)) + "…";
    if (status === "damaged") {
      show(
        "Rejected. The changed voucher hashes to " +
          prefix(reached) +
          " instead of " +
          prefix(channel.root) +
          ". The last valid voucher still counts.",
      );
    } else if (status === "duplicate") {
      show("Already saved. The worker confirms the same 108 bytes without charging another 2 units.");
    } else {
      show(
        "Voucher " +
          tick +
          " verified and saved. The buyer missed the reply, but the worker can still claim payment. Try sending it again.",
      );
    }
    feedback.scrollIntoView({ block: "nearest" });
  }
  prepare();
  container.replaceChildren(heading, intro, total, controls, feedback, limit);
}
