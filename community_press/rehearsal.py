"""Three processes, one ordering host and a fixed local allocation.

Only for disposable workshop identities. The test supervisor can access the
surviving roles. The founding editor key exists only in the first process.
"""
import json
import os
from pathlib import Path
import secrets
import shutil
import sys

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey as Signer
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey as Library

from . import archive, debugger, delta, deputy, desk, edition, fleet, interview, repair, treasury
from .kernel import Node, canonical, digest, key_id, require

NAME = "The Lower Reach"
APPS = {m.__name__.split(".")[-1]: m for m in
        (archive, delta, deputy, desk, edition, fleet, interview, treasury)}
ROLES = "c1 c2 c3 c4 c5 c6 printer binder musician narrator west east worker deputy writer".split()
DEFAULT = [0, 30, 45, 60, 105, 120, 180, 195, 225, 240, 270, 315, 330, 360, 420, 450]
STORIES = [
    ("Soundings", "The children lowered a bell from the ferry and drew a map by the length of its echo."),
    ("Night shift", "The lock keeper knows which boats are coming by the change in the reeds."),
    ("High water", "At noon we painted the high mark on the schoolhouse steps. By tea it was an island."),
    ("Last run", "Our printer set the last line by hand and left two copies drying on the windowsill."),
    ("The river keeps the beat", "By morning the print shop had a new editor. She opened the window "
     "and counted seven drops from the gutter. The boatmen answered on the west bank. "
     "We have left a few beats empty for you."),
]


def save(path, data):
    with path.open("xb") as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    fd = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def load(path):
    return json.loads(path.read_bytes())


def refused(fn):
    try:
        fn()
    except ValueError:
        return
    raise AssertionError("expected refusal")


def reader(root, expected_head):
    require(not (root / "press.db").exists(), "unexpected ordering store")
    packet = (root / "actions").read_bytes()
    final, receipts = Node.verify_packet(APPS, packet, expected_head)
    issues = final["apps"]["edition"]
    require(len(issues) == 5 and final["epoch"] == 2, "missing issue or handoff")
    pages = [r["result"] for r in receipts if r["app"] == "edition"]
    first, last = pages[0], pages[-1]
    require(first["page"]["editor"] != last["page"]["editor"], "founder still editor")
    original = load(root / "subscriber")
    renewed = repair.renew(original, first["pin"], last["pin"],
                           [root / "unavailable", root / "replica-b"])
    require(repair.verify(renewed, last["pin"]) == first["page"]["edition"], "opening")
    play = next(r for r in receipts if r["app"] == "delta"
                and r["result"].get("issue") == 5)
    purchase = next(r for r in receipts if r["app"] == "archive" and r["result"]["issue"] == 5)
    stores = {who: root / who for who in purchase["result"]["providers"]}
    content, patch = archive.read_pair(stores, purchase, (root / "reader-key").read_bytes())
    require(content == canonical(last["page"]), "archive differs from edition")
    require(repair.renew_packet(original, first["pin"], last["pin"], patch) == renewed,
            "maintenance block mismatch")
    require(sum(final["balances"].values()) == 100 and
            sum(final["apps"]["delta"]["ponds"].values()) == 35, "accounting")
    out = root / "public"
    out.mkdir()
    save(out / "issue.json", content)
    save(out / "river.wav", delta.wav(play))
    print(json.dumps(dict(revision=final["revision"], issues=len(issues),
                          repair_bytes=len(patch), test_units=sum(final["balances"].values()),
                          drops=35, archive_bytes=9 * archive.BLOCK_BYTES,
                          audit_bytes=len(packet), reader_replay=True,
                          head=final["head"], edition=last["page"]["edition"])))


class Press:
    def __init__(self, root, opening):
        self.root = root
        self.node = Node(root / "press.db", APPS)
        if opening:
            for role in ROLES:
                save(root / role, Signer.generate().private_bytes_raw())
            save(root / "reader-key", secrets.token_bytes(32))
            save(root / "library-key", Library.generate().private_bytes_raw())
        self.keys = {role: Signer.from_private_bytes((root / role).read_bytes()) for role in ROLES}
        self.editor = Signer.generate() if opening else self.keys["printer"]
        if opening:
            self.node.create(NAME, key_id(self.editor), [self.id(c) for c in ("c1", "c2", "c3")],
                             {key_id(self.editor): 100})
        self.vault = interview.Custodian(root / "custodian")
        self.inbox = interview.Inbox(root / "library", Library.from_private_bytes(
            (root / "library-key").read_bytes()))
        self.stores = {self.id(k): root / self.id(k) for k in ("east", "west")}
        self.reader_key = (root / "reader-key").read_bytes()

    def id(self, role):
        return key_id(self.keys[role])

    def send(self, app, cmd, *keys):
        return self.node.submit(self.node.prepare(app, cmd, keys or [self.editor]))

    def release(self, number):
        # Local text fixture for an oral history transcript. Never copied to the public page.
        cut = f"Unabridged library transcript {number}. A boat called Iris came upriver.".encode()
        cmd = self.vault.draft(NAME, number, cut, self.id("narrator"), self.inbox.key_id)
        self.send("interview", cmd)
        head = self.node.state()["head"]
        signatures = [self.vault.approve(self.node, head, cmd, signer)
                      for signer in (self.editor, self.keys["narrator"])]
        receipt = self.node.submit(interview.joint(*signatures))
        if number != 4:
            require(self.vault.dispatch(self.node, receipt["revision"], self.inbox), "new release")
            require(self.inbox.read(NAME, number) == cut, "bad transcript")

    def publish(self, number):
        self.release(number)
        musician = self.keys["musician"]
        taps = load(self.root / "taps") if number == 5 else DEFAULT[:number + 4]
        choices = [delta.play(number, key_id(musician), side, taps) for side in ("east", "west")]
        if number == 5:
            branches = [[("delta", c, [key_id(self.editor), key_id(musician)])] for c in choices]
            require(debugger.compare(self.node, *branches)["first_difference"] == 1, "preview")
        play = self.send("delta", choices[number % 2], self.editor, musician)
        title, text = STORIES[number - 1]
        published = self.send("edition", dict(title=title, text=text, performance=play))["result"]
        self.send("delta", delta.land(play["result"]["parcel"]), musician)
        book = edition.book(self.node.state()["apps"]["edition"])
        if number == 1:
            save(self.root / "subscriber", canonical(book.receipt(0, published["page"]["edition"])))
            save(self.root / "first-pin", book.pin.encode())
        first = (self.root / "first-pin").read_text()
        patch = book.packet(first) if number > 1 else b""
        if number == 5:
            book.publish(first, [self.root / "replica-a", self.root / "replica-b"])
        payload = canonical(published["page"])
        purchase, blocks = archive.pack(NAME, number, sorted(self.stores),
                                        [True, False, True, True][:number-1],
                                        self.reader_key, payload, patch)
        archive.stage(self.root / "outbox", purchase, blocks)
        envelope = self.node.prepare("archive", purchase, [self.editor])
        if number == 4:
            # Crash inside submit after durable commit, before returning the receipt.
            from panzk.research.public_agent import publication
            save(self.root / "submitted", canonical(envelope))
            save(self.root / "obsolete", canonical(self.node.prepare(
                "desk", dict(op="explain", issue=4, text="obsolete"), [self.editor])))
            publish = publication.publish

            def crash(*args, **kwargs):
                require(publish(*args, **kwargs) == "won", "expected new order")
                os._exit(74)

            publication.publish = crash
        receipt = self.node.submit(envelope)
        archive.resume(self.stores, receipt, self.root / "outbox")
        require(archive.read(self.stores, receipt, self.reader_key) == payload, "bad published bytes")

    def grant(self, slot):
        result = self.send("deputy", dict(op="grant", slot=slot, holder=self.id("deputy"),
                                         payee=self.id("writer"), amount=3, until=500))
        snapshot = deputy.snapshot(self.node.state(), slot)
        require(deputy.rehearse(snapshot, [key_id(self.editor)])["forecast"] == "possible", "forecast")
        return dict(op="finish", slot=slot, grant=result["result"]["grant"])

    def found(self):
        # Protect the uncommitted balance against loss of the founder key.
        self.send("treasury", dict(deposit=key_id(self.editor), amount=56))
        for number in range(1, 4):
            self.publish(number)
        self.send("desk", dict(op="open", issue=4, printer=self.id("printer"), copies=2, limit=32))
        self.send("desk", dict(op="quote", issue=4, unit=16), self.keys["printer"])
        save(self.root / "stale-grant", canonical(self.grant("four")))
        rows = [secrets.randbelow(fleet.P) for _ in range(32)]
        save(self.root / "rows", canonical(rows))
        self.send("fleet", fleet.assign("typeset", "first", self.id("worker"), "school", rows),
                  self.editor, self.keys["worker"])
        self.publish(4)
        raise AssertionError("missing interruption")

    def succeed(self):
        order = load(self.root / "submitted")
        r = self.node.submit(order)
        archive.resume(self.stores, r, self.root / "outbox")
        state = self.node.replay()
        require(archive.read(self.stores, r, self.reader_key) ==
                canonical(state["apps"]["edition"]["4"]), "lost delivery")
        rotate = {"editor": key_id(self.editor)}
        refused(lambda: self.send("system", rotate, self.keys["c1"]))
        self.send("system", rotate, self.keys["c1"], self.keys["c2"])
        incoming = [self.keys[k] for k in ("c4", "c5", "c6")]
        council = {"council": list(map(key_id, incoming))}
        outgoing = [self.keys["c1"], self.keys["c2"]]
        refused(lambda: self.send("system", council, *outgoing))
        self.send("system", council, *outgoing, *incoming)
        fee = dict(invoice="library-5", payee=self.id("narrator"), amount=1)
        refused(lambda: self.send("treasury", fee, *outgoing))
        self.send("treasury", fee, *incoming[:2])
        refused(lambda: self.send("treasury", fee, *incoming[1:]))
        refused(lambda: self.node.submit(load(self.root / "obsolete")))
        refused(lambda: self.send("deputy", load(self.root / "stale-grant"), self.keys["deputy"]))
        require(self.node.submit(order) == r, "late retry")
        release = state["apps"]["interview"]["4"]["revision"]
        require(self.vault.dispatch(self.node, release, self.inbox), "missing private cut")
        require(not self.vault.dispatch(self.node, release, self.inbox), "duplicate delivery")
        assignment = state["apps"]["fleet"]["typeset"]["assignment"]
        self.send("fleet", fleet.finish(assignment, load(self.root / "rows")), self.keys["worker"])
        require(self.node.state()["balances"].get(key_id(self.editor), 0) == 0, "new allocation")
        earned = self.send("desk", dict(op="finish", issue=4))
        require(earned["result"]["amount"] == 32, "legacy price")
        self.send("desk", dict(op="open", issue=5, printer=self.id("binder"), copies=2,
                               limit=16, rule="per_pair"))
        self.send("desk", dict(op="quote", issue=5, unit=16), self.keys["binder"])
        self.send("desk", dict(op="finish", issue=5), self.keys["binder"])
        self.send("deputy", self.grant("five"), self.keys["deputy"])
        self.publish(5)
        final = self.node.replay()
        require(final["balances"][key_id(self.editor)] == 10, "unexpected spend")
        require(final["balances"][state["editor"]] == 0 and
                final["balances"][digest(["press/treasury/v1", NAME])] == 55,
                "stranded funds")
        # Supply the reader with a private audit copy and just the final
        # issue's two paid blocks. Omit replica A and every issuing key.
        dest = self.root / "reader"
        dest.mkdir()
        save(dest / "actions", self.node.packet())
        for name in ("subscriber", "reader-key", "replica-b"):
            shutil.copyfile(self.root / name, dest / name)
        for offer in self.node.receipt(final["revision"])["effects"]:
            who, h = offer["provider"], offer["hash"]
            (dest / who).mkdir()
            shutil.copyfile(self.stores[who] / h, dest / who / h)
        save(self.root / "pin", final["head"].encode())


if __name__ == "__main__":
    root, phase = Path(sys.argv[1]), sys.argv[2]
    if phase == "found":
        Press(root, True).found()
    elif phase == "succeed":
        Press(root, False).succeed()
    elif phase == "read":
        reader(root, sys.argv[3])
    else:
        raise ValueError(phase)
