import { sha256 } from "@noble/hashes/sha2.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { bytesToHex, concatBytes, hexToBytes, textBytes, u64le } from "../encoding";
import { frames, number } from "./records";
import bookUrl from "../../../../panzk/crates/panzk-zkvm/tests/sem_payment/payment.sembook?url";
import frameUrl from "./payment-32.ssp1?url";

// The complete public 'tip' of lair::tests::journal::induction::independent_processes
// with DWW_IVC_BLOCKS=8, commit 963a97265. The key and frame pins are external
// to the statement. The frame fingerprint identifies this specific capture.
const key =
  "17bbfcbafc658af56469576d7dbfab2cb93193b3e6f40491e329cf52bcf84dcdb91de6cec85b20bf3e9d2693cdfb7913a902";
const frameHash = "953ccf80397683168058723be68eb1ec2ffff6d1a99cdce111a95771d2a5eaa5";
const words = (...args: (bigint | number)[]) => concatBytes(...args.map(u64le));
const hash = (...parts: Uint8Array[]) => turboshake256(concatBytes(...parts), { D: 31, dkLen: 32 });

// dsig-binfield::merkle::bin_canopy_root. The registered PCS trees have
// heights 19 and 15. Each canopy supplies 256 digests eight levels down.
function canopyRoot(tree: number, height: number, nodes: Uint8Array) {
  for (let level = height - 7; level <= height; level++) {
    const parents = new Uint8Array(nodes.length / 2);
    for (let pos = 0; pos < nodes.length; pos += 96) {
      const input = concatBytes(nodes.subarray(pos, pos + 96), words(tree, level, pos / 96));
      parents.set(turboshake256(input, { D: 0x1b, dkLen: 48 }), pos / 2);
    }
    nodes = parents;
  }
  return bytesToHex(nodes);
}

function inspect(frame: Uint8Array) {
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
  cursor = 152;
  for (let part = 0; part < 5; part++) cursor += 8 + count(cursor);
  for (const [tree, height] of [19, 15].entries()) {
    if (count(cursor) !== 256) throw Error("Missing Merkle canopy");
    const nodes = frame.subarray(cursor + 8, cursor + 8 + 256 * 48);
    if (canopyRoot(tree, height, nodes) !== roots[tree]) throw Error("Merkle canopy mismatch");
    cursor += 8 + nodes.length;
  }
  if (cursor !== count(0) + 8 || bytesToHex(sha256(frame)) !== frameHash)
    throw Error("This frame differs from the archived run");
  return { genesis: hex(66, 32), tip: hex(98, 32), size: count(0) };
}

type Change = "original" | "swap" | "add";
function replay(book: Uint8Array, change: Change) {
  // Public fixture in journal.rs::induction::block. These amounts are
  // bounded by 28, so every debit fits in the pinned initial balance.
  const calls = Array.from({ length: 32 }, (_, i) => ({
    a: 17 + ((i * 3) % 11),
    b: i % 3 === 1 ? 23 : 0,
  }));
  if (change === "swap") [calls[0], calls[1]] = [calls[1]!, calls[0]!];
  if (change === "add") calls[0]!.a++;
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
  let history = turboshake256(registration, { D: 0x2e, dkLen: 32 });
  let endpoint = hash(account(), history);
  const genesis = bytesToHex(endpoint);
  const blocks = [];
  for (const [i, { a, b }] of calls.entries()) {
    // EndpointIvc::extend binds entry, arguments and fuel to the prior
    // frontier. PaymentBook.lean charges one unit per actual transfer.
    history = hash(endpoint, words(b ? 1 : 0, a, b, 2));
    for (const amount of b ? [a, b] : [a]) {
      payer -= amount + 1;
      received += amount;
      fees++;
    }
    endpoint = hash(account(), history);
    if (i % 4 === 3) blocks.push({ payer, received, fees });
  }
  return { genesis, tip: bytesToHex(endpoint), blocks, payer, received, fees, calls };
}

async function load(url: string) {
  const response = await fetch(url);
  if (!response.ok) throw Error("Missing payment history data");
  return new Uint8Array(await response.arrayBuffer());
}

export function mountHistoryCheck(root: HTMLElement): void {
  root.innerHTML = `<h3>Does the order matter?</h3>
    <p>The first call pays 17. The second pays 20 and 23. Swap them and see what the receiver can still detect.</p>
    <div><button disabled>Replay 32 calls</button><button disabled>Swap calls 1 and 2</button><button disabled>Add 1 to call 1</button></div>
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
  void Promise.all([load(bookUrl), load(frameUrl)])
    .then(([book, frame]) => {
      const statement = inspect(frame);
      function run(change: Change) {
        const result = replay(book, change);
        const match = result.tip === statement.tip;
        if (result.genesis !== statement.genesis || (change === "original" && !match))
          throw Error("The payment book or replay disagrees with the archived statement");
        const totals = `Payer ${number(result.payer)} · Recipient ${result.received} · Fees ${result.fees}`;
        output.dataset.status = match ? "ok" : "refused";
        output.textContent =
          (match
            ? `Both endpoints match the ${number(statement.size)}-byte proof’s statement. `
            : change === "swap"
              ? "Same balances, different history. The final commitment changed. "
              : "The recipient gained one extra unit. The final commitment changed. ") + totals;
        function handoff() {
          const i = slider.valueAsNumber;
          const step = result.blocks[i - 1]!;
          const amounts = result.calls.slice(4 * i - 4, 4 * i).map((c) => (c.b ? `(${c.a} + ${c.b})` : c.a));
          rows[0]!.textContent = `Issuer ${i} · Calls ${4 * i - 3}–${4 * i} · ${amounts.join(", ")}`;
          rows[1]!.textContent = `After ${4 * i} calls · Payer ${number(step.payer)} · Recipient ${step.received} · Fees ${step.fees}`;
          rows[2]!.textContent = `Original run · ${number(frames[i - 1]!)} proof bytes inside a 616,960-byte frame`;
        }
        slider.oninput = handoff;
        handoff();
        codes[0]!.textContent = "Replayed final commitment · " + result.tip;
        codes[1]!.textContent = "Original final commitment · " + statement.tip;
        codes[2]!.textContent = "Pinned key digest · " + key;
        details.hidden = false;
      }
      run("original");
      const choices = ["original", "swap", "add"] as const;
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
