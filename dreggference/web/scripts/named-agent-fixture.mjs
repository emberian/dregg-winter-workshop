// SPDX-License-Identifier: AGPL-3.0-or-later
// Directory, agent opener and wallet doubles for exercising the review boundary.
import { mask, OPERATIONS } from "../wallet-ext/src/name-tree.ts";

export function receiptBytes(n) {
  const bytes = new Uint8Array(48);
  new DataView(bytes.buffer).setBigUint64(40, BigInt(n), true);
  return bytes;
}

export function fixture() {
  const agent = { address: "a1".repeat(32), terms: "e1".repeat(50), least_fee: "5000", next_mind: null,
    room: 2, words: 16, inbox: [], mind: { is: "reflex", digest: "b1".repeat(32) + "00".repeat(18),
      rules: [{ tag: "1", does: ["pay whoever wrote 10 lamports"] }] } };
  const network = { name: "Test", vault: "v", instance: "i", anchor: "a", sequencer: "s", settledBy: "proof" };
  const state = { l1Proved: true, commitment: "ab".repeat(50), batches: "8",
    venueProofs: [{ venue: "agent", address: agent.address, proofMode: "l1_proof", l1Proved: true }] };
  const status = { settled_by: "proof", certified_seq: 7 };
  const head = { seq: "7", postState: state.commitment };
  const chain = { state: () => state, status: () => status, network: () => network, url: () => "local",
    runs: () => ({ agents: true, proved: true, names: true }), link: () => ({ is: "up" }), light: () => head,
    batch: async seq => ({ seq, raw: { header_hex: "ab" }, digest: "digest" + seq,
      header: { seq: BigInt(seq), instance: network.vault, postState: head.postState } }) };
  const end = { slot: "agent", agent: agent.address, verifier: agent.mind.digest, operations: String(OPERATIONS), allowed: String(OPERATIONS) };
  const place = { key: "cd".repeat(32), owner: "aa".repeat(32), sequence: "1", expiry: "0", authority: mask(["agent"]), slots: [end] };
  const mount = { owner: "bb".repeat(32), key: "11".repeat(50), sequence: "1", expiry: "1000",
    segment: "team", authority: "18446744073709551615", operations: place.authority, child: place.owner, path: "org/help" };
  const checked = { mounts: [mount], instance: network.instance, batch: "7", header: "digest7", state: state.commitment.slice(0, 64),
    name: { handle: "org" }, path: ["team"], slot: "agent", directorySlot: "2", place, end };
  const of = { via: "DirectoryName", name: "org/team", owner: place.owner, changes: place.sequence, warning: null,
    root: "bb".repeat(32), slot: "agent", place, end, receipt: { batch: checked.batch, bytes: receiptBytes(7) } };
  const reads = [], writes = [], me = { address: "bc".repeat(32) };
  const ledger = { mail: async (...args) => { writes.push(args); return { status: "done", seq: "9" }; } };
  const session = { me: () => me, elsewhere: () => false, ledger: () => ledger,
    resolve: async route => { reads.push(route); return { kind: "Lookup", of }; },
    checkReceipt: async () => checked, actEntry: run => run(ledger) };
  const opened = { agent, seq: 7, digest: "digest7" };
  const open = async () => opened;
  return { chain, session, open, mount, ledger, reads, writes, checked, of, agent, state, status, end, place, me, opened };
}
