import { sha256 } from "@noble/hashes/sha2.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { bytesToHex, concatBytes, hexToBytes, textBytes, u64le } from "../encoding";
import { frames, number } from "./records";
import bookUrl from "../../../../panzk/crates/panzk-zkvm/tests/sem_payment/payment.sembook?url";
import frameUrl from "./payment-32.ssp1?url";

// The complete public 'tip' of lair::tests::journal::induction::independent_processes
// with DWW_IVC_BLOCKS=8, commit 5817ee797. The key and frame pins are external
// to the statement. The frame fingerprint identifies this specific capture.
const key =
  "17bbfcbafc658af56469576d7dbfab2cb93193b3e6f40491e329cf52bcf84dcdb91de6cec85b20bf3e9d2693cdfb7913a902";
const frameHash = "953ccf80397683168058723be68eb1ec2ffff6d1a99cdce111a95771d2a5eaa5";
const words = (...args: (bigint | number)[]) => concatBytes(...args.map(u64le));
const hash = (...parts: Uint8Array[]) => turboshake256(concatBytes(...parts), { D: 31, dkLen: 32 });

// dsig-binfield::merkle::bin_canopy_root. The registered PCS trees have
// heights 19 and 15. Each canopy supplies 256 digests eight levels down.
function canopyRoot(tree: number, height: number, nodes: Uint8Array) {
  const levels = [nodes];
  for (let level = height - 7; level <= height; level++) {
    const parents = new Uint8Array(nodes.length / 2);
    for (let pos = 0; pos < nodes.length; pos += 96) {
      const input = concatBytes(nodes.subarray(pos, pos + 96), words(tree, level, pos / 96));
      parents.set(turboshake256(input, { D: 0x1b, dkLen: 48 }), pos / 2);
    }
    nodes = parents;
    levels.push(nodes);
  }
  return { root: bytesToHex(nodes), levels };
}

function inspectFrame(frame: Uint8Array) {
  // EndpointIvc::unframe and the SSP1 StepStmt wire layout.
  const view = new DataView(frame.buffer, frame.byteOffset, frame.length);
  const count = (at: number) => Number(view.getBigUint64(at, true));
  const hex = (at: number, n: number) => bytesToHex(frame.subarray(at, at + n));
  if (frame.length !== 616960 || count(0) !== frames[7] || frame.subarray(8 + count(0)).some(Boolean))
    throw Error("Unexpected frame size or nonzero padding");
  if (hex(8, 8) !== "5353503100000000" || frame.subarray(146, 152).some(Boolean))
    throw Error("Invalid SSP1 header");
  if (hex(16, 50) !== key) throw Error("The frame names a different verification key");
  // Transition::statement counts 64 physical slots per block, four live calls.
  if (count(130) !== 7 || count(138) !== 512) throw Error("Expected eight blocks");

  // Inspect the two roots in SlabOpening and BinPcsProof. This exact key
  // uses no claim batch, one 64-element lane and 40-byte extension elements.
  if (hex(160, 8) !== "53504f3200000000" || count(216) !== 0 || count(224) !== 1)
    throw Error("Unexpected opening layout");
  let cursor = 232 + 64 * 40;
  for (const pairs of [22, 10]) {
    if (count(cursor) !== pairs) throw Error("Unexpected opening rounds");
    cursor += 8 + pairs * 2 * 40;
  }
  if (count(cursor) !== 1) throw Error("Missing second tree root");
  const roots = [hex(168, 48), hex(cursor + 8, 48)];
  const layout = [
    { start: 0, end: 8, label: "Proof length", detail: count(0) + " bytes · little endian" },
    { start: 8, end: 16, label: "Format", detail: "SSP1" },
    { start: 16, end: 66, label: "Key digest", detail: key },
    { start: 66, end: 98, label: "Genesis", detail: hex(66, 32) },
    { start: 98, end: 130, label: "Final commitment", detail: hex(98, 32) },
    { start: 130, end: 152, label: "Block and slots", detail: "Block index 7 · 512 physical slots · six padding bytes" },
  ];
  // dsig-sheetpan/src/step.rs · SheetpanStepProof::to_bytes
  cursor = 152;
  for (const label of ["Slab opening", "SIMD batch", "Keccak GKR", "Canopy proof", "Unified proof"]) {
    const length = count(cursor);
    const end = cursor + 8 + length;
    layout.push({ start: cursor, end, label, detail: "Eight-byte length and " + length + " payload bytes" });
    cursor = end;
  }
  const canopies = [];
  for (const [tree, height] of [19, 15].entries()) {
    if (count(cursor) !== 256) throw Error("Missing Merkle canopy");
    const nodes = frame.subarray(cursor + 8, cursor + 8 + 256 * 48);
    const canopy = canopyRoot(tree, height, nodes);
    if (canopy.root !== roots[tree]) throw Error("Merkle canopy mismatch");
    canopies.push({ ...canopy, height, offset: cursor + 8 });
    layout.push({ start: cursor, end: cursor + 8 + nodes.length, label: "Merkle canopy " + tree,
      detail: "256 digests · root " + roots[tree] });
    cursor += 8 + nodes.length;
  }
  if (cursor !== count(0) + 8 || bytesToHex(sha256(frame)) !== frameHash)
    throw Error("This frame differs from the archived run");
  layout.push({ start: cursor, end: frame.length, label: "Padding", detail: "Zero bytes up to frame capacity" });
  return { genesis: hex(66, 32), tip: hex(98, 32), size: count(0), frameHash, key, roots, layout, canopies };
}

type Change = "original" | "swap";
export type PaymentStep = {
  a: number; b: number; payer: number; received: number; fees: number;
  input: string; command: Uint8Array; account: Uint8Array; history: Uint8Array; output: string;
};

function replay(book: Uint8Array, change: Change) {
  // Public fixture in journal.rs::induction::block. These amounts are
  // bounded by 28, so every debit fits in the pinned initial balance.
  const calls = Array.from({ length: 32 }, (_, i) => ({
    a: 17 + ((i * 3) % 11),
    b: i % 3 === 1 ? 23 : 0,
  }));
  if (change === "swap") [calls[0], calls[1]] = [calls[1]!, calls[0]!];
  let payer = 1_000_000,
    received = 0,
    fees = 0;
  const account = () => hash(words(0x4452475041590001n, payer, received, fees, 17, 19, 23, 29));

  // fp_checkpoint.rs::register, inductive mode, no channels. The book's
  // original bytes are hashed before applying the TurboSHAKE12 override.
  const registration = concatBytes(
    textBytes("PanZK/endpoint/registration/v1"),
    new Uint8Array(32).fill(7),
    new Uint8Array(36),
    account(),
    Uint8Array.of(2),
    hexToBytes(key),
    turboshake256(book, { D: 0x2f, dkLen: 48 }),
    Uint8Array.of(31),
    u64le(12),
  );
  const initialHistory = turboshake256(registration, { D: 0x2e, dkLen: 32 });
  const initialAccount = account();
  let history = initialHistory;
  let endpoint = hash(initialAccount, history);
  const genesis = bytesToHex(endpoint);
  const blocks = [];
  const steps: PaymentStep[] = [];
  for (const [i, { a, b }] of calls.entries()) {
    // EndpointIvc::extend binds entry, arguments and fuel to the prior
    // frontier. PaymentBook.lean charges one unit per actual transfer.
    const input = bytesToHex(endpoint);
    const command = words(b ? 1 : 0, a, b, 2);
    history = hash(endpoint, command);
    for (const amount of b ? [a, b] : [a]) {
      payer -= amount + 1;
      received += amount;
      fees++;
    }
    const root = account();
    endpoint = hash(root, history);
    steps.push({ a, b, payer, received, fees, input, command, account: root, history, output: bytesToHex(endpoint) });
    if (i % 4 === 3) blocks.push({ payer, received, fees });
  }
  return { genesis, tip: bytesToHex(endpoint), frontier: concatBytes(steps.at(-1)!.account, history), blocks, payer, received, fees, calls,
    registration, initialAccount, initialHistory, steps };
}

async function load(url: string) {
  const response = await fetch(url);
  if (!response.ok) throw Error("Missing payment history data");
  return new Uint8Array(await response.arrayBuffer());
}

export async function paymentHistory() {
  const [book, frame] = await Promise.all([load(bookUrl), load(frameUrl)]);
  const statement = inspectFrame(frame);
  const check = (change: Change) => {
    const result = replay(book, change);
    const match = result.tip === statement.tip;
    if (result.genesis !== statement.genesis || (change === "original" && !match))
      throw Error("The payment book or replay disagrees with the archived statement");
    return { ...result, match };
  };
  return { book, frame, statement, check };
}

export function mountHistoryCheck(root: HTMLElement): void {
  root.innerHTML = `<h3>Payment history</h3>
    <p>The first call pays 17 units. The second pays 20 and 23. Their order contributes to the final commitment.</p>
    <div><button disabled>Replay 32 calls</button><button disabled>Swap calls 1 and 2</button></div>
    <output aria-live="polite">Reading the payment book and final frame…</output>
    <small>This browser checks the public statement, frame fingerprint and two Merkle roots. It does not verify the recursive proof.</small>
    <details hidden><summary>Inspect the eight handoffs</summary>
      <label>Issuer <input type="range" min="1" max="8" step="1" value="8"></label>
      <p></p><p></p><p></p>
      <code></code><code></code><code></code>
      <a download="payment-32.ssp1">Download the original frame ↓</a>
    </details>`;
  const output = root.querySelector("output")!;
  const details = root.querySelector("details")!;
  const slider = root.querySelector("input")!;
  const rows = details.querySelectorAll("p");
  const codes = details.querySelectorAll("code");
  details.querySelector("a")!.href = frameUrl;
  void paymentHistory()
    .then(({ statement, check }) => {
      function run(change: Change) {
        const result = check(change);
        const { match } = result;
        const totals = `Payer ${number(result.payer)}, recipient ${result.received}, fees ${result.fees}.`;
        output.dataset.status = match ? "ok" : "comparison";
        output.textContent =
          (match
            ? `Both endpoints match the ${number(statement.size)}-byte proof’s statement. `
            : "Same balances, different history. The final commitment changed. ") + totals;
        function handoff() {
          const i = slider.valueAsNumber;
          const step = result.blocks[i - 1]!;
          const amounts = result.calls.slice(4 * i - 4, 4 * i).map((c) => (c.b ? `(${c.a} + ${c.b})` : c.a));
          rows[0]!.textContent = `Issuer ${i} certified calls ${4 * i - 3} to ${4 * i}: ${amounts.join(", ")}.`;
          rows[1]!.textContent = `After ${4 * i} calls: payer ${number(step.payer)}, recipient ${step.received}, fees ${step.fees}.`;
          rows[2]!.textContent = `The original run used ${number(frames[i - 1]!)} proof bytes inside a 616,960-byte frame.`;
        }
        slider.oninput = handoff;
        handoff();
        codes[0]!.textContent = "Replayed final commitment: " + result.tip;
        codes[1]!.textContent = "Original final commitment: " + statement.tip;
        codes[2]!.textContent = "Pinned key digest: " + key;
        details.hidden = false;
      }
      run("original");
      const choices = ["original", "swap"] as const;
      root.querySelectorAll("button").forEach((button, index) => {
        button.disabled = false;
        button.onclick = () => run(choices[index]!);
      });
    })
    .catch((error) => {
      output.dataset.status = "error";
      output.textContent = error instanceof Error ? error.message : "Could not read the payment history";
    });
}
