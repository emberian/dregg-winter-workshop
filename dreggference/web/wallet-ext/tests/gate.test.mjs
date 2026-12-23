// Who may answer the wallet's questions, what a permission is, rates, and the sealed vault. No browser: node --test wallet-ext/tests
import assert from "node:assert/strict";
import { test } from "node:test";
import { Decisions, LASTS, PAGES, Rate, allowed, isOwnPage, readPermissions } from "../src/gate.ts";
import { ITERATIONS, backupOf, open, seal, seedOf } from "../src/vault.ts";

const EXT = "abcdefghijklmnop", BASE = `chrome-extension://${EXT}`;
function setup() {
  const opened = [], closed = [];
  const windows = { extensionId: EXT, url: p => BASE + "/" + p, open: async url => (opened.push(url), { window: 100 + opened.length, tab: 200 + opened.length }), close: w => closed.push(w) };
  return { decisions: new Decisions(windows), windows, opened, closed };
}
const settle = () => new Promise(r => setTimeout(r));
/** The browser's description of the window opened for the `n`th question. */
const windowOf = (url, n = 1) => ({ id: EXT, url, origin: BASE, frameId: 0, tab: { id: 200 + n, windowId: 100 + n } });
const requestOf = url => new URL(url).searchParams.get("request");

for (const kind of Object.keys(PAGES)) test(`a content script cannot answer "${kind}"`, async () => {
  const { decisions, opened } = setup();
  let answered = "nothing";
  const asked = decisions.ask(kind, { secret: "alice@example.org" }).then(a => { answered = a; return a; });
  await settle();
  const url = opened[0], request = requestOf(url), own = windowOf(url);
  assert.match(request, /^[0-9a-f]{64}$/);
  assert.equal(url, `${BASE}/${PAGES[kind]}?request=${request}`, "the URL has the number and nothing else");
  const { token, details } = await decisions.claim(request, own);
  assert.equal(details.secret, "alice@example.org");
  // The worst case: the attacker knows the number and even the token.
  const page = { id: EXT, url: "https://evil.example/", origin: "https://evil.example", frameId: 0, tab: { id: 7, windowId: 1 } };
  const forgers = { "a content script": page, "one that says it has no tab": { ...page, tab: undefined },
    "one in the window's own tab": { ...page, tab: own.tab }, "another extension": { ...own, id: "ponmlkjihgfedcba" },
    "the wallet's page in another tab": { ...own, tab: { id: 9 } }, "a frame": { ...own, frameId: 3 }, "no tab at all": { ...own, tab: undefined },
    "a page whose URL begins the same": { ...own, url: url + "&x=1" }, "another page of the wallet": { ...own, url: `${BASE}/popup.html?request=${request}` } };
  for (const [who, sender] of Object.entries(forgers)) {
    assert.equal(decisions.decide({ request, token, answer: true }, sender), false, who);
    await assert.rejects(decisions.claim(request, sender), /no longer waiting/, who);
    await assert.rejects(decisions.attempt({ request, token, attempt: {} }, sender), /no longer waiting/, who);
  }
  // The right window with the wrong token, or none.
  for (const bad of [undefined, "", "0".repeat(64), [token], { token }]) assert.equal(decisions.decide({ request, token: bad, answer: true }, own), false);
  await assert.rejects(decisions.claim(request, own), /no longer waiting/, "the token is given once");
  await settle();
  assert.equal(answered, "nothing");
  assert.equal(decisions.decide({ request, token, answer: "yes" }, own), true);
  assert.equal(await asked, "yes");
  assert.equal(decisions.decide({ request, token, answer: "again" }, own), false);
});

test("a window that was not shown its question answers nothing, and one that closes says no", async () => {
  const { decisions, opened } = setup(), asked = decisions.ask("intent", {});
  await settle();
  assert.equal(decisions.decide({ request: requestOf(opened[0]), token: undefined, answer: true }, windowOf(opened[0])), false);
  decisions.closed(101);
  assert.equal(await asked, undefined);
});

test("a window stays in sight after a yes until the work it allowed ends, and not after a no", async () => {
  const { decisions, opened, closed } = setup();
  let end;
  for (const [n, answer] of [[1, "yes"], [2, null]]) {
    const work = new Promise(r => { end = r; }), asked = decisions.ask("intent", {}, undefined, work);
    await settle();
    const request = requestOf(opened[n - 1]), own = windowOf(opened[n - 1], n), { token } = await decisions.claim(request, own);
    assert(decisions.decide({ request, token, answer }, own));
    assert.equal(await asked, answer);
    assert.equal(closed.includes(100 + n), answer === null);
    assert.equal(decisions.decide({ request, token, answer: "again" }, own), false, "it has nothing more to say");
    end();
    await settle();
    assert(closed.includes(100 + n));
  }
});

test("one window's token does not answer another's question", async () => {
  const { decisions, opened } = setup(), first = decisions.ask("intent", 1), second = decisions.ask("intent", 2);
  await settle();
  const a = await decisions.claim(requestOf(opened[0]), windowOf(opened[0], 1)), b = await decisions.claim(requestOf(opened[1]), windowOf(opened[1], 2));
  assert.equal(decisions.decide({ request: requestOf(opened[1]), token: a.token, answer: true }, windowOf(opened[1], 2)), false);
  assert.equal(decisions.decide({ request: requestOf(opened[1]), token: b.token, answer: true }, windowOf(opened[0], 1)), false);
  decisions.dismiss();
  assert.deepEqual(await Promise.all([first, second]), [undefined, undefined]);
});

test("the toolbar's page is the wallet's own page and no other", () => {
  const { windows } = setup(), own = p => isOwnPage(p, windows, "popup.html");
  assert(own({ id: EXT, url: BASE + "/popup.html" }) && own({ id: EXT, url: BASE + "/popup.html#x", origin: BASE, frameId: 0, tab: { id: 1 } }));
  for (const p of [{ id: EXT, url: "https://evil.example/popup.html" }, { id: "x", url: BASE + "/popup.html" }, { id: EXT, url: BASE + "/popup.html.evil" },
    { id: EXT, url: BASE + "/unlock.html" }, { id: EXT, url: BASE + "/popup.html", frameId: 2 }, { id: EXT }]) assert(!own(p), JSON.stringify(p));
});

test("no stored permission is a wildcard", () => {
  const p = readPermissions({ "https://a.example": { "*": 1, connect: 1 }, "https://b.example": ["*"], "https://c.example": { methods: ["*"] },
    "*": { connect: 1 }, "https://*": { connect: 1 }, "https://d.example": { connect: "*" }, "https://e.example": { "*": 1 } });
  assert.deepEqual(p, { "https://a.example": { connect: 1 } });
  assert(allowed(p, "https://a.example", "connect", 2) && !allowed(p, "https://a.example", "signPqLeg", 2));
  assert(!allowed(p, "https://a.example", "connect", 1 + LASTS), "it ends");
  assert(!allowed(p, "constructor", "connect", 2) && !allowed(p, "http://a.example", "connect", 2));
});

test("a rate counts by tab, whatever the tab calls itself", () => {
  const r = new Rate(5, 1000);
  assert.deepEqual(Array.from({ length: 7 }, () => r.take(1, "https://a.example", 0)), [true, true, true, true, true, false, false]);
  assert(r.take(2, "https://a.example", 0), "another tab");
  assert(r.take(1, "https://a.example", 1001), "later");
  const origins = Array.from({ length: 30 }, (_, i) => r.take(3, `https://${i}.example`, 0));
  assert.equal(origins.filter(Boolean).length, 15, "one tab under thirty names");
});

test("the vault opens to its passphrase and its passkey, and to nothing changed", async () => {
  const seed = crypto.getRandomValues(new Uint8Array(32)), pass = "correct horse battery", prf = new Uint8Array(32).fill(3);
  const v = await seal(seed, pass), text = JSON.stringify(v);
  assert.equal(v.iterations, 600_000);
  assert(!text.includes(Buffer.from(seed).toString("hex")) && !text.includes(Buffer.from(seed).toString("base64").slice(0, 40)));
  assert.deepEqual(await open(v, pass), seed);
  const k = await seal(seed, pass, { id: new Uint8Array(8), salt: new Uint8Array(32), prf });
  assert.deepEqual(await open(k, pass, prf), seed);
  await Promise.all([[v, pass + "!"], [{ ...v, salt: k.salt }, pass], [{ ...v, iv: k.iv }, pass], [k, pass, new Uint8Array(32)], [{ ...k, passkey: undefined }, pass]]
    .map(([s, p, q]) => assert.rejects(open(s, p, q), /Wrong passphrase/)));
  await assert.rejects(open(k, pass), /passkey/);
  await assert.rejects(open({ ...v, iterations: 1 }, pass), /damaged/);
  await assert.rejects(seal(seed, "short"), /at least/);
  assert.equal(ITERATIONS, 600_000);
  const backup = await backupOf(seed);
  assert.deepEqual(await seedOf(backup.toUpperCase().replaceAll("-", " ")), seed);
  await assert.rejects(seedOf((backup[0] === "0" ? "1" : "0") + backup.slice(1)), /mistake/);
});
