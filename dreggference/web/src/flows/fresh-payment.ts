import { keccak_256 } from "@noble/hashes/sha3.js";
import { bytesToBase64, bytesToHex, concatBytes, randomBytes, textBytes } from "../encoding";
import type { EvmJoinSplit, EvmNote, VaultWasm } from "../vault";
import { inlineVault } from "../vault-urls";
import { encodeObjects, inspectObject, offerObject, type Inspectable } from "../image";

const balance = 100n;
const fields = [
  "Pool scope",
  "Pool root",
  "Input nullifier",
  "Padding nullifier",
  "Payment commitment",
  "Change commitment",
  "Padding commitment",
  "Public asset",
  "Public withdrawal",
  "Withdrawal address",
  "Memo hash",
];

function vaultUrl() {
  const name = "dreggfi_vault.wasm";
  const packed = window.DREGG_FILES?.[name];
  if (packed) return new URL("data:application/wasm;base64," + packed);
  if (location.protocol === "file:") throw Error("This file does not include the browser vault.");
  return new URL(inlineVault, document.baseURI);
}

async function freshOwner(vault: VaultWasm) {
  const seed = randomBytes(32);
  try {
    return (await vault.open(seed)).ownerRoot;
  } finally {
    seed.fill(0);
  }
}

// Rebuild the DRGPN5K preimage separately from the vault. The local balance fits in u64,
// in the low half of the 16-byte, big-endian amount.
function commitment(asset: Uint8Array, note: EvmNote) {
  const amount = new Uint8Array(16);
  new DataView(amount.buffer).setBigUint64(8, note.amount);
  return keccak_256(
    concatBytes(
      textBytes("DRGPN5K"),
      asset,
      amount,
      note.ownerRoot,
      note.appTag ?? new Uint8Array(32),
      note.salt,
    ),
  );
}

// DreggFiVault packs the uint128 and address without their high ABI padding.
function spendDigest(statement: Uint8Array) {
  return keccak_256(concatBytes(
    textBytes("DRGPOOL5/EVM/SPEND/v1"), statement.slice(0, 256), statement.slice(272, 288), statement.slice(300),
  ));
}

async function prove(amount: bigint, redeem: boolean, active: () => boolean) {
  const { VaultWasm } = await import("../vault");
  const vault = await VaultWasm.load({ threads: 1, singleThreadUrl: vaultUrl() });
  try {
    if (!active()) return;
    // Generate the recipient first, then discard its credentials before opening the sender.
    const payee = await freshOwner(vault);
    await vault.clear();
    const sender = await freshOwner(vault);
    const note = (amount: bigint, ownerRoot = sender): EvmNote => ({
      amount,
      ownerRoot,
      salt: randomBytes(24),
    });
    const asset = new Uint8Array(32);
    const first = note(redeem ? 60n : balance);
    const second = note(redeem ? 40n : 0n);
    const leaf = await vault.evmCommitment(asset, first);
    const leaves = redeem ? concatBytes(leaf, await vault.evmCommitment(asset, second)) : leaf;
    const { root, paths } = await vault.evmPaths(leaves, 0, redeem ? 1 : 0);
    const payment: EvmJoinSplit = {
      asset,
      root,
      poolScope: randomBytes(32),
      inputs: [
        { note: first, index: 0, path: paths[0] },
        { note: second, index: redeem ? 1 : 0, path: paths[1], dummy: !redeem },
      ],
      outputs: [redeem ? note(0n) : note(amount, payee), note(balance - amount), note(0n)],
      withdrawal: redeem ? amount : 0n,
      recipient: redeem ? randomBytes(20) : new Uint8Array(20),
      memoHash: new Uint8Array(32),
    };
    const preview = await vault.previewEvm(payment);
    // The ordinary JSPE prover calls verify_with_schedule before returning the proof.
    const result = await vault.proveEvm(payment, "quarter-everyday");
    const { statement, digest } = result;
    const publicFields = new Uint8Array(128);
    new DataView(publicFields.buffer).setBigUint64(56, payment.withdrawal);
    publicFields.set(payment.recipient, 76);
    const expected = concatBytes(
      payment.poolScope,
      root,
      preview.slice(64, 128),
      ...payment.outputs.map((output) => commitment(asset, output)),
      publicFields,
    );
    if (bytesToHex(preview) !== bytesToHex(expected) || bytesToHex(statement) !== bytesToHex(expected))
      throw Error("The public statement disagrees with this payment.");
    if (bytesToHex(spendDigest(statement)) !== bytesToHex(digest)) throw Error("The spend digest disagrees with the statement.");
    return result;
  } finally {
    try {
      await vault.clear();
    } finally {
      vault.dispose();
    }
  }
}

function inspect(root: HTMLElement, redeem: boolean, result: Awaited<ReturnType<VaultWasm["proveEvm"]>>) {
  const { proofBytes, statement, digest } = result;
  const details = document.createElement("details");
  details.innerHTML = `<summary>Inspect the proof and public statement</summary>
    <p>${redeem ? "Two nullifiers consume the notes. The withdrawal amount and synthetic destination are public. Any remaining balance becomes private change." : "The payment and change appear as commitments. The last four fields are zero because there’s no public withdrawal or memo."}</p>
    <dl></dl>`;
  const list = details.querySelector("dl")!;
  const add = (name: string, bytes: Uint8Array) => {
    const title = document.createElement("dt");
    const value = document.createElement("dd");
    title.textContent = name;
    const hex = document.createElement("code");
    hex.textContent = bytesToHex(bytes);
    value.append(hex);
    list.append(title, value);
  };
  add("Proof · first 32 bytes", proofBytes.slice(0, 32));
  add("Proof · Keccak-256", keccak_256(proofBytes));
  add("Spend digest", digest);
  const labels = fields.slice();
  if (redeem) {
    labels[3] = "Second input nullifier";
    labels[4] = "First padding commitment";
  }
  labels.forEach((name, i) => add(name, statement.slice(i * 32, (i + 1) * 32)));
  const download = (name: string, bytes: Uint8Array) => {
    const link = document.createElement("a");
    link.href = "data:application/octet-stream;base64," + bytesToBase64(bytes);
    link.download = "local-jspe-" + name + ".bin";
    link.textContent = "Download " + name + " · " + bytes.length.toLocaleString("en-US") + " bytes ↓";
    return link;
  };
  // A newly generated local payment is independent of the archived batch.
  // The wire proof and public statement may leave the vault. The inputs,
  // private amounts, credentials and note openings never enter the image.
  const source = "New local JSPE example · Everyday80 · No settlement";
  const id = "jspe/" + bytesToHex(digest);
  const layout = labels.map((label, i) => ({
    label, start: i * 32, end: i * 32 + 32, detail: bytesToHex(statement.slice(i * 32, (i + 1) * 32)),
  }));
  const words: Inspectable = {
    id: id + "/statement", kind: "JoinSplitStatement", title: "Public spend statement", source,
    bytes: statement, state: "live", refs: { proof: id }, layout: () => layout,
    fields: { ...Object.fromEntries(layout.map(part => [part.label, part.detail])), spendDigest: bytesToHex(digest) },
    actions: [{ name: "Recalculate spend digest", run: () => ({
      id: id + "/digest", kind: "SpendDigest", title: "Public spend digest", source, refs: { statement: words.id },
      fields: { keccak256: bytesToHex(spendDigest(statement)), scope: "Public statement only" },
    }) }],
  };
  const proof: Inspectable = {
    id, kind: "JoinSplitProof", title: redeem ? "Local withdrawal" : "Local payment", source, bytes: proofBytes,
    fields: { format: "JSPE", spendDigest: bytesToHex(digest), keccak256: bytesToHex(keccak_256(proofBytes)) },
    refs: { statement: words.id }, state: "accepted",
  };
  const json = document.createElement("a");
  json.href = "data:application/json;charset=utf-8," + encodeURIComponent(encodeObjects([proof, words]));
  json.download = "local-jspe.json";
  json.textContent = "Save JSON with proof and statement ↓";
  root.replaceChildren(download("proof", proofBytes), download("statement", statement), json, details);
  if (document.getElementById("image-view")) {
    offerObject(words);
    offerObject(proof);
    const button = document.createElement("button");
    button.type = "button";
    button.textContent = "Inspect local proof";
    button.onclick = () => inspectObject(proof);
    root.insertBefore(button, details);
  }
}

export function mountFreshPayment(root: HTMLElement): void {
  root.innerHTML = `<form data-fresh-payment>
    <h2>Prove a private payment</h2>
    <label>Action<select><option value="send">Send from one note</option>
      <option value="redeem">Withdraw from two notes</option></select></label>
    <p data-example></p>
    <label>Amount · 1 to 100 units<input type="text" inputmode="numeric" autocomplete="off" value="35"></label>
    <button class="primary" type="submit">Generate proof</button>
    <output aria-live="polite"></output>
    <div data-files></div>
    <small>EVM JoinSplit · JSPE · Everyday80. The vault checks its own proof. This example has no chain state, delivery or settlement.</small>
  </form>`;
  const form = root.querySelector("form")!;
  const input = form.querySelector("input")!;
  const action = form.querySelector("select")!;
  const button = form.querySelector("button")!;
  const output = form.querySelector("output")!;
  const files = form.querySelector<HTMLElement>("[data-files]")!;
  const show = (message: string, status = "") => {
    output.value = message;
    output.dataset.status = status;
  };
  const parse = () => (/^(?:[1-9]\d?|100)$/.test(input.value) ? BigInt(input.value) : null);
  const split = (n: bigint) => action.value === "redeem"
    ? `${n} withdrawn · ${balance - n} in change`
    : `${n} to the recipient · ${balance - n} in change`;
  function edit() {
    form.querySelector("[data-example]")!.textContent = action.value === "redeem"
      ? "Combine two test notes worth 60 and 40 units. Withdraw to a fresh synthetic address and keep any change. This creates a local proof only."
      : "Split a synthetic 100-unit note between a recipient and your change. Each run uses fresh keys in this tab. No wallet, real funds or network transaction.";
    const amount = parse();
    files.replaceChildren();
    button.disabled = amount === null;
    input.setAttribute("aria-invalid", String(button.disabled));
    if (amount === null) show("Enter a whole number from 1 to 100.", "refused");
    else show(split(amount) + ". Proving may pause this tab for a few seconds.");
  }
  action.onchange = input.oninput = edit;
  edit();
  form.onsubmit = async (event) => {
    event.preventDefault();
    const amount = parse();
    if (amount === null || input.disabled) return;
    const redeem = action.value === "redeem";
    action.disabled = input.disabled = button.disabled = true;
    files.replaceChildren();
    show("Preparing the local note and checking the proof…");
    // Give the browser time to paint before the synchronous single-threaded proof.
    await new Promise((resolve) => setTimeout(resolve, 35));
    const active = () => form.isConnected && root.contains(form) && parse() === amount && (action.value === "redeem") === redeem;
    try {
      if (!active()) return;
      const result = await prove(amount, redeem, active);
      if (!result || !active()) return;
      inspect(files, redeem, result);
      show(
        split(amount) + ". Proof verified locally.",
        "ok",
      );
    } catch (error) {
      show(
        "Couldn’t produce a checked proof. " + (error instanceof Error ? error.message : "Try again."),
        "error",
      );
    } finally {
      action.disabled = input.disabled = false;
      button.disabled = parse() === null;
    }
  };
}
