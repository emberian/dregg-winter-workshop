"""A trusted custodian holds private cuts. Only a committed joint release can
send one to the library. Both endpoints pin the same trusted ordering host.
The library can copy the recording after release. No recall is promised.
"""
import hashlib
import json
import os
import sqlite3
from contextlib import closing
from pathlib import Path

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.hkdf import HKDF

from .kernel import canonical, key_id


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _hex(value):
    return (isinstance(value, str) and len(value) == 64
            and all(c in "0123456789abcdef" for c in value))


def decide(state, command, signers):
    _require(isinstance(command, dict), "bad command")
    issue = command.get("issue")
    _require(type(issue) is int and issue > 0, "invalid issue")
    slot = str(issue)
    records = state["apps"].setdefault("interview", {})
    prior = records.get(slot)
    _require(not prior or prior["status"] != "released", "already released")
    editor, op = state["editor"], command.get("op")
    if op == "draft":
        _require(set(command) == {"op", "issue", "narrator", "library", "cut"}
                 and all(_hex(command[k]) for k in ("narrator", "library", "cut")),
                 "invalid draft")
        _require(editor in signers and editor != command["narrator"], "need distinct editor")
        records[slot] = {**command, "epoch": state["epoch"], "status": "pending"}
    else:
        _require(set(command) == {"op", "issue"} and prior and prior["status"] == "pending",
                 "need pending interview")
        roles = {editor, prior["narrator"]}
        if op == "withdraw":
            _require(roles & signers, "cannot withdraw")
            prior["status"] = "withdrawn"
        else:
            _require(op == "release" and prior["epoch"] == state["epoch"]
                     and len(roles) == 2 and roles <= signers, "need joint release in current epoch")
            prior.update(status="released", revision=state["revision"] + 1)
    result = dict(records[slot])
    effects = [_effect(state["name"], result)] if op == "release" else []
    return result, effects, []


def _effect(name, record):
    return {"type": "interview/v1", "name": name, "record": dict(record)}


def _committed(node, revision):
    state = node.replay()
    _require(type(revision) is int and 0 < revision <= state["revision"], "no decision")
    receipt = node.receipt(revision)
    _require(receipt["app"] == "interview", "wrong application")
    record = state["apps"]["interview"].get(str(receipt["result"]["issue"]))
    _require(record and record.get("revision") == revision and record["status"] == "released",
             "no release")
    effect = _effect(state["name"], record)
    _require(receipt["effects"] == [effect], "wrong release")
    return effect


def _commit(name, record, body):
    context = ["cut/v1", name, record["issue"], record["narrator"], record["library"]]
    return hashlib.sha256(canonical(context) + body).hexdigest()


def _cipher(shared, aad):
    key = HKDF(algorithm=hashes.SHA256(), length=32, salt=None, info=aad).derive(shared)
    return AESGCM(key)


def joint(first, second):
    """Combine independent signatures. Node.submit verifies both against the action."""
    _require(canonical(first["action"]) == canonical(second["action"]), "different decisions")
    signatures = first["signatures"] | second["signatures"]
    _require(len(signatures) == 2, "need two approvals")
    return {"action": first["action"], "signatures": signatures}


class Custodian:
    """Trusted local draft store. Protect its directory and backups as plaintext."""
    def __init__(self, path):
        self.path = Path(path)
        self.path.mkdir(mode=0o700, parents=True, exist_ok=True)

    def draft(self, name, issue, audio, narrator_id, library_id):
        _require(type(issue) is int and issue > 0 and isinstance(audio, bytes)
                 and 0 < len(audio) <= 16 << 20 and _hex(narrator_id) and _hex(library_id),
                 "invalid cut")
        # Check for an unusable recipient before seeking consent.
        X25519PrivateKey.generate().exchange(X25519PublicKey.from_public_bytes(bytes.fromhex(library_id)))
        cmd = dict(op="draft", issue=issue, narrator=narrator_id, library=library_id)
        body = os.urandom(32) + audio
        cmd["cut"] = _commit(name, cmd, body)
        with (self.path / cmd["cut"]).open("xb") as f:
            f.write(body)
            f.flush()
            os.fsync(f.fileno())
        directory = os.open(self.path, os.O_RDONLY)
        try:
            os.fsync(directory)
        finally:
            os.close(directory)
        return cmd

    def _body(self, name, record):
        _require(_hex(record["cut"]), "invalid cut")
        body = (self.path / record["cut"]).read_bytes()
        _require(_commit(name, record, body) == record["cut"], "cut does not match approval")
        return body

    def review(self, name, cmd):
        return self._body(name, cmd)[32:]

    def approve(self, node, head, cmd, signer):
        """Run on each reviewer's private copy after hearing the cut at this head."""
        state = node.replay(expected_head=head)
        self.review(state["name"], cmd)
        pending = state["apps"].get("interview", {}).get(str(cmd["issue"]))
        expected = {**cmd, "status": "pending", "epoch": state["epoch"]}
        _require(canonical(pending) == canonical(expected)
                 and key_id(signer) in {state["editor"], cmd["narrator"]}, "wrong review")
        action = {"op": "release", "issue": cmd["issue"]}
        envelope = node.prepare("interview", action, [signer])
        _require(envelope["action"]["head"] == head, "review expired")
        return envelope

    def dispatch(self, node, revision, inbox):
        effect = _committed(node, revision)
        record = effect["record"]
        _require(inbox.key_id == record["library"], "wrong library")
        body = self._body(effect["name"], record)
        ephemeral = X25519PrivateKey.generate()
        recipient = X25519PublicKey.from_public_bytes(bytes.fromhex(record["library"]))
        aad, nonce = canonical(effect), os.urandom(12)
        ciphertext = _cipher(ephemeral.exchange(recipient), aad).encrypt(nonce, body, aad)
        package = ephemeral.public_key().public_bytes_raw() + nonce + ciphertext
        return inbox.deliver(node, revision, package)


class Inbox:
    """Independent encrypted storage. Retries can use fresh transport randomness."""
    def __init__(self, path, library):
        path = Path(path)
        path.mkdir(mode=0o700, parents=True, exist_ok=True)
        self.db = path / "inbox.sqlite"
        self.library = library
        self.key_id = library.public_key().public_bytes_raw().hex()
        with closing(sqlite3.connect(self.db)) as db:
            db.execute("CREATE TABLE IF NOT EXISTS cuts "
                       "(name TEXT, issue TEXT, aad BLOB, package BLOB, PRIMARY KEY(name,issue))")

    def _open(self, aad, package):
        public = X25519PublicKey.from_public_bytes(package[:32])
        try:
            return _cipher(self.library.exchange(public), aad).decrypt(
                package[32:44], package[44:], aad)
        except InvalidTag as exc:
            raise ValueError("invalid sealed edition") from exc

    def deliver(self, node, revision, package):
        effect = _committed(node, revision)
        name, record, aad = effect["name"], effect["record"], canonical(effect)
        _require(record["library"] == self.key_id, "wrong recipient")
        body = self._open(aad, package)
        _require(_commit(name, record, body) == record["cut"], "wrong cut")
        key = (name, str(record["issue"]))
        with closing(sqlite3.connect(self.db)) as db, db:
            added = db.execute("INSERT INTO cuts VALUES (?,?,?,?) ON CONFLICT DO NOTHING",
                               (*key, aad, package)).rowcount
            if not added:
                old, saved = db.execute("SELECT aad,package FROM cuts WHERE name=? AND issue=?", key).fetchone()
                _require(old == aad and self._open(old, saved) == body, "conflicting delivery")
            return bool(added)

    def read(self, name, issue):
        _require(type(issue) is int and issue > 0, "invalid issue")
        with closing(sqlite3.connect(self.db)) as db:
            row = db.execute("SELECT aad,package FROM cuts WHERE name=? AND issue=?", (name, str(issue))).fetchone()
        if not row:
            raise KeyError(issue)
        body = self._open(*row)
        effect = json.loads(row[0])
        _require(effect["name"] == name and str(effect["record"]["issue"]) == str(issue), "wrong edition")
        return body[32:]
