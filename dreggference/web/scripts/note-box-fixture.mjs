// SPDX-License-Identifier: AGPL-3.0-or-later
// Same synthetic request, payment legs and wallet opening for Node and Chromium.
import { base58 } from "../wallet-ext/src/wire.ts";
import { firstLanding, namedInvoice } from "../src/lib/named_invoice.ts";
import { track } from "../src/lib/note_box_receipt.ts";

const h = (n, len = 32) => n.toString(16).padStart(2, "0").repeat(len);
const network = { instance: h(1), vault: h(2), bridge: h(3), anchor: h(4, 156), chain: h(5, 50), proved: true,
  rpc: "https://rpc.invalid", sequencer: "https://ledger.invalid" };
const holder = base58(h(6)), payment = h(7, 1584), notes = h(8);
const place = { key: h(9, 50), mode: 2, owner: h(10), sequence: "45", expiry: "700", payment,
  slots: [{ slot: "pay", allowed: "1", address: payment, pool: notes }] };
const person = { place, name: "orchard", owner: place.owner, changes: place.sequence, payment, receipt: { batch: "9" } };
const receipt = { place, name: { handle: person.name }, instance: network.instance, batch: "9", header: h(11), slot: "", path: [] };
const route = { vault: network.vault, program: network.bridge, genesis: h(12), notes, gate: h(13, 20), escrow: h(14, 20), chainId: 8453, token: h(15, 20) };
const request = { route, name: "@orchard", owner: person.owner, principalPin: h(16), minRecordSeq: 45n, maker: h(17, 20),
  amount: 9007199254740993n, lamports: 8000001n, fee: 5000n, expiry: 1900000000n, nullifier: h(18), back: h(19) };
const record = { commitment: h(20), ciphertext: h(21, 1584), body: h(22, 40) };
const bill = namedInvoice(request, payment, record, 1800000000n);
const saved = track(network, holder, request, record, bill, person);
const expected = firstLanding(bill, network.instance);
const leg = { is: "leg", signed: false, asset: "0", amount: 0n, floor: null };
const tx = { digest: expected.tx, salt: expected.salt, items: [
  { ...leg, account: expected.box, key: expected.vk, nonce: 0n, lamports: -8005001n },
  { ...leg, account: notes, nonce: 13n, lamports: 8000001n }, { is: "fee", lamports: 5000n },
] };
const box = { nonce: "1", under: expected.vk, commitment: expected.state.padEnd(100, "0"), lamports: "0" };
const row = { ...record, leafIndex: "1", sealed: null };
const of = { account: notes, records: [row], leaves: [h(23), record.commitment] };
const opened = { commitment: record.commitment, ownerRoot: payment.slice(-64), amount: "8000001", asset: h(0), leafIndex: "1" };

export const owner = base58(network.bridge);
export { h, network, holder, payment, notes, place, person, receipt, route, request, record, bill, saved, expected, leg, tx, box, row, of, opened };
