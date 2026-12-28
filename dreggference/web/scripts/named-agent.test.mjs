// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { agentPath, findAgent, followInvitation, invitation, readInvitation, reviewLetter, sendLetter } from "../src/lib/named_agent.ts";
import { fixture, receiptBytes } from "./named-agent-fixture.mjs";

const find = x => findAgent(x.chain, x.session, x.open, "@Org/team");
const review = async x => reviewLetter(x.chain, x.session, await find(x), "18446744073709551615", "9007199.254740993", "ab");
const send = (x, l) => sendLetter(x.chain, x.session, x.open, l, () => true);

test("explicit public handles only, no accidental lookups", async () => {
  assert.equal(agentPath(" @Org "), "org");
  assert.equal(agentPath("@org/HELP/agent"), "org/help");
  const x = fixture();
  for (const name of ["@org/pay", "@org/agent/agent", "@org/account", "web:example.org/alice", "secret:" + "aa".repeat(32) + "/x",
    "~org", "@org//x", "org", "@" + "ab".repeat(32) + "/x", "@org/\u200bx"])
    await assert.rejects(findAgent(x.chain, x.session, x.open, name));
  assert.deepEqual(x.reads, []);
});

test("guest lookup, no writes during review, fresh receipt and exact u64 words on consent", async () => {
  const x = fixture();
  const guest = { ...x.session, me: () => undefined, ledger: () => assert.fail("guest signer") };
  await find({ ...x, session: guest });
  await assert.rejects(review({ ...x, session: guest }));
  const l = await review(x);
  assert.equal(x.writes.length, 0);
  Object.assign(x.of.receipt, { batch: "8", bytes: receiptBytes(8) });
  Object.assign(x.checked, { batch: "8", header: "digest8" });
  Object.assign(x.opened, { seq: 8, digest: "digest8" });
  const result = await send(x, l);
  assert.deepEqual(result.fresh.receipt.bytes, receiptBytes(8));
  assert.deepEqual(l.d.receipt.bytes, receiptBytes(7));
  assert.deepEqual(x.reads, Array(4).fill("@org/team/agent"));
  assert.deepEqual(x.writes, [[x.agent.address, [(1n << 64n) - 1n, 9007199254740993n, 0x6261n], 5000n]]);
});

test("a receipt for another path, agent, network or batch never enables mail", async () => {
  for (const change of [
    x => x.session.resolve = async () => ({ kind: "Lookup", of: null }),
    x => x.place.slots = [], x => x.of.warning = "shadow", x => x.of.name = "org", x => x.checked.instance = "other",
    x => x.checked.name = { origin: "x", handle: "org" }, x => x.checked.path = ["other"],
    x => x.checked.state = "different", x => x.checked.header = "fork", x => x.checked.slot = "pay",
    x => x.mount.expiry = "1", x => x.checked.mounts = [], x => x.mount.child = "99".repeat(32), x => x.end.allowed = "0", x => x.of.receipt.batch = "6",
    x => x.opened.seq = 6, x => x.opened.digest = "fork", x => x.agent.mind.digest = "cc".repeat(50),
    x => x.agent.address = "44".repeat(32), x => x.state.venueProofs = [],
    x => x.checked.end = { ...x.end, agent: "66".repeat(32) }, x => x.status.settled_by = "committee",
  ]) {
    const x = fixture();
    change(x);
    await assert.rejects(find(x), undefined, String(change));
    assert.deepEqual(x.writes, []);
  }
});

test("a limited grant permits inspection only, even if a tag equals a granted bit", async () => {
  const x = fixture();
  x.end.operations = x.end.allowed = "1";
  const d = await find(x);
  assert.throws(() => reviewLetter(x.chain, x.session, d, "1", "0", ""), /restricts/);
});

test("recheck changes, interrupted navigation and wallet replacement abort before signing", async () => {
  for (const change of [
    x => x.chain.network().anchor = "other", x => x.mount.path = "different/path", x => x.mount.sequence = "2", x => x.mount.operations = "1",
    x => x.of.root = "cf".repeat(32), x => x.place.expiry = "2000", x => x.place.key = "ef".repeat(32),
    x => x.of.changes = x.place.sequence = "2", x => x.of.owner = x.place.owner = "cc".repeat(32),
    x => x.agent.least_fee = "5001", x => x.agent.terms = "66".repeat(50), x => x.agent.words = 2,
    x => x.agent.inbox = [{}, {}], x => x.chain.url = () => "different",
    x => x.agent.address = x.end.agent = x.state.venueProofs[0].address = "77".repeat(32),
    x => x.open = async () => { x.me.address = "aa".repeat(32); return x.opened; },
    x => x.session.actEntry = run => run({ ...x.ledger }),
  ]) {
    const x = fixture(), l = await review(x);
    change(x);
    await assert.rejects(send(x, l), undefined, String(change));
    assert.deepEqual(x.writes, []);
  }
  const x = fixture(), l = await review(x);
  await assert.rejects(sendLetter(x.chain, x.session, x.open, l, () => false));
  assert.deepEqual(x.writes, []);
});


test("a top-level agent needs no delegated path and checks the handle lease", async () => {
  const x = fixture();
  Object.assign(x.checked, { path: [], mounts: undefined });
  Object.assign(x.of, { name: "org", root: x.place.owner });
  x.place.expiry = "3";
  const d = await findAgent(x.chain, x.session, x.open, "@org");
  assert.equal(d.expiry, "3");
  assert.deepEqual(x.reads, ["@org/agent"]);
  x.place.expiry = "2";
  await assert.rejects(findAgent(x.chain, x.session, x.open, "@org"), /expired/);
});

test("an invitation commits to the deployment, path, rights and terms, with no draft or sender", async () => {
  const x = fixture(), link = invitation(await find(x));
  assert.equal(readInvitation(link).route, "@org/team/agent");
  assert.ok(!link.includes(x.me.address) && !link.includes(x.of.root));
  const use = y => followInvitation(y.chain, y.session, y.open, link);
  const y = fixture();
  y.me.address = "ce".repeat(32);
  Object.assign(y.of.receipt, { batch: "8", bytes: receiptBytes(8) });
  Object.assign(y.checked, { batch: "8", header: "digest8" });
  Object.assign(y.opened, { seq: 8, digest: "digest8" });
  assert.equal((await use(y)).seq, 8);
  await assert.rejects(followInvitation(x.chain, x.session, x.open, invitation(await find(y))), /behind/);
  for (const edit of [
    a => a.mount.sequence = "2", a => a.place.expiry = "42", a => a.agent.least_fee = "1",
    a => a.agent.mind.digest = a.end.verifier = "cc".repeat(50),
    a => a.agent.address = a.end.agent = a.state.venueProofs[0].address = "99".repeat(32),
    a => a.end.operations = a.end.allowed = "1",
  ]) {
    const changed = fixture();
    edit(changed);
    await assert.rejects(use(changed), /no longer matches/);
    assert.equal(changed.writes.length, 0);
  }
  const other = fixture();
  other.chain.network().vault = "elsewhere";
  await assert.rejects(use(other), /different network/);
  for (const path of [link + "/extra", link + "?tag=2", link.replace("@org", "@Org"), link.replace("/7/", "/07/"),
    link.replace("@org", "secret:" + "09".repeat(32)), link.replace("team", "%74eam"), link.repeat(12)])
    assert.equal(readInvitation(path), undefined);
  assert.deepEqual(other.reads, []);
});

function installed() {
  const x = fixture();
  x.chain.agentBrainPin = () => "a0".repeat(32);
  x.chain.agentBrainShape = () => "e0".repeat(32);
  x.agent.mind = { is: "brain", key: x.chain.agentBrainPin() + "00".repeat(18), digest: x.end.verifier, name: null };
  x.state.agents = [{ address: x.agent.address, mind: { ...x.agent.mind,
    determinism: "checked_unique", obs_scope: "summary_and_first_letter" } }];
  return x;
}

test("a delegated rebalancer invitation takes exactly three words, with an independently entered observation", async () => {
  const x = installed(), first = await find(x), link = invitation(first);
  const y = installed();
  const d = await followInvitation(y.chain, y.session, y.open, link);
  assert.equal(d.installed.pin, x.chain.agentBrainPin());
  const check = (...args) => reviewLetter(y.chain, y.session, d, ...args);
  for (const input of [["1","0",""], ["1","1","letter","23"], ["2","0","","3"],
    ["1","0","","-1"], ["1","0","","18446744073709551616"], ["1","4611686018.427387904","","1"]])
    assert.throws(() => check(...input));
  const l = check("1", "0.0001", "", "18446744073709551615");
  assert.deepEqual(y.writes, []);
  await send(y, l);
  assert.deepEqual(y.writes, [[y.agent.address, [1n, (1n << 64n) - 1n, 100000n], 5000n]]);
  assert.equal(invitation(d), link);
  assert.throws(() => reviewLetter(x.chain, x.session, { ...first, installed: undefined }, "1", "0", "", "4"));
});

test("changed installation, unrelated program, ambiguous policy or short inbox cannot authorize a named observation", async () => {
  for (const change of [
    x => x.chain.agentBrainPin = () => undefined, x => x.chain.agentBrainShape = () => "b3".repeat(32),
    x => x.agent.mind.name = "letters", x => x.agent.words = 2,
    x => x.state.agents.push(x.state.agents[0]), x => x.state.agents[0].mind.determinism = undefined,
    x => x.state.agents[0].mind.obs_scope = "other", x => x.state.agents[0].mind.digest = "ee".repeat(50),
    x => x.agent.mind.key = "ee".repeat(50),
  ]) {
    const x = installed(), d = await find(x), l = reviewLetter(x.chain, x.session, d, "1", "0.0001", "", "187420000");
    change(x);
    await assert.rejects(send(x, l), undefined, String(change));
    assert.deepEqual(x.writes, []);
  }
});
