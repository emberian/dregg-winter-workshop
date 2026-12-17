"""Small signed application host over public_agent's single ordered store.

The trusted host installs application code. An independent reader must pin
the installation, genesis and a recent head. An editor change fences commands
in this store, not a writer running against a different copy of the store.
"""
from copy import deepcopy
from hashlib import sha256
import inspect
import json
from pathlib import Path

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
from panzk.research.public_agent import publication as pub

SCOPE = "community-press/v1"
DOMAIN = b"community-press/action/v1\0"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def _value(obj):
    if type(obj) is dict:
        for k, v in obj.items():
            require(type(k) is str, "non-text key")
            _value(v)
    elif type(obj) is list:
        for v in obj:
            _value(v)
    else:
        require(obj is None or type(obj) in (str, int, bool), "noncanonical field")


def canonical(obj):
    _value(obj)
    return json.dumps(obj, sort_keys=True, ensure_ascii=True, separators=(",", ":")).encode()


def digest(obj):
    return sha256(canonical(obj)).hexdigest()


def key_id(private):
    return private.public_key().public_bytes_raw().hex()


def _hex(text, size):
    require(type(text) is str and len(text) == 2 * size and bytes.fromhex(text).hex() == text,
            "invalid hex")
    return bytes.fromhex(text)


def _genesis(name, editor, council, balances, installation):
    require(type(name) is str and name, "missing name")
    require(type(council) is list and len(council) == len(set(council)) == 3, "council")
    for who in [editor, *council, *balances]:
        _hex(who, 32)
    require(all(type(n) is int and n >= 0 for n in balances.values()), "invalid allocation")
    return dict(name=name, editor=editor, council=council, balances=balances,
                installation=installation)


def _start(genesis):
    return dict(deepcopy(genesis), apps={}, epoch=0, revision=0, head=digest([SCOPE, genesis]))


def _action(state, app, command):
    return {k: state[k] for k in ("name", "head", "revision", "epoch")} | {
        "app": app, "command": deepcopy(command)}


def _verify(envelope):
    require(type(envelope) is dict and set(envelope) == {"action", "signatures"}, "envelope")
    action, sigs = envelope["action"], envelope["signatures"]
    require(type(action) is dict and type(sigs) is dict and 1 <= len(sigs) <= 16, "signer count")
    require(set(action) == {"name", "head", "epoch", "revision", "app", "command"}
            and type(action["revision"]) is int and action["revision"] >= 0, "action")
    wire = DOMAIN + canonical(action)
    require(len(wire) <= 65536, "action too large")
    for who, signature in sigs.items():
        try:
            Ed25519PublicKey.from_public_bytes(_hex(who, 32)).verify(_hex(signature, 64), wire)
        except InvalidSignature as exc:
            raise ValueError("invalid signature") from exc
    return action, frozenset(sigs)


class Node:
    def __init__(self, path, apps):
        self.path = Path(path)
        self.apps = dict(apps)
        # Detect code drift before accepting commands. This assumes the
        # trusted deployment loads those files and pins its dependencies.
        sources = {name: [app.__name__, sha256(Path(inspect.getfile(app)).read_bytes()).hexdigest()]
                   for name, app in self.apps.items()}
        self.installation = digest([sha256(Path(__file__).read_bytes()).hexdigest(), sources])

    def create(self, name, editor, council, balances):
        g = _genesis(name, editor, council, balances, self.installation)
        pub.initialize(self.path, SCOPE, canonical([g, _start(g)]))

    def _read(self):
        revision, pin, raw = pub.read(self.path, SCOPE)
        genesis, state = json.loads(raw)
        require(genesis["installation"] == self.installation, "different installation")
        require(state["revision"] == revision, "inconsistent revision")
        return genesis, state, pin

    def state(self):
        return self._read()[1]

    def prepare(self, app, command, keys):
        action = _action(self.state(), app, command)
        wire = DOMAIN + canonical(action)
        return {"action": action, "signatures": {key_id(k): k.sign(wire).hex() for k in keys}}

    def _step(self, state, action, signers):
        require(state["installation"] == self.installation, "different installation")
        app, command = action["app"], action["command"]
        require(type(app) is str and type(command) is dict, "bad application request")
        require(canonical(action) == canonical(_action(state, app, command)), "stale action")
        if app == "system":
            require(len(set(state["council"]) & signers) >= 2, "two councillors required")
            if set(command) == {"council"}:
                new = command["council"]
                require(type(new) is list and len(new) == len(set(new)) == 3, "council")
                for who in new:
                    _hex(who, 32)
                require(set(new) <= signers, "incoming council must accept")
                state["council"] = new
            else:
                require(set(command) == {"editor"} and command["editor"] != state["editor"], "editor")
                _hex(command["editor"], 32)
                state["editor"] = command["editor"]
            state["epoch"] += 1
            result, effects, transfers = dict(editor=state["editor"], epoch=state["epoch"],
                                               council=state["council"]), [], []
        else:
            require(app in self.apps, "uninstalled application")
            scratch = deepcopy(state)
            try:
                result, effects, transfers = self.apps[app].decide(scratch, deepcopy(command), signers)
            except (KeyError, TypeError, IndexError, AttributeError) as exc:
                raise ValueError("invalid request") from exc
            if app in scratch["apps"]:
                state["apps"][app] = scratch["apps"][app]
            require(canonical(state) == canonical(scratch), "application crossed state boundary")
        require(type(result) is dict and type(effects) is list and type(transfers) is list,
                "invalid app output")
        for payer, recipient, amount in transfers:
            _hex(payer, 32)
            _hex(recipient, 32)
            funds = state["balances"]
            require(type(amount) is int and 0 < amount <= funds.get(payer, 0), "insufficient funds")
            funds[payer] -= amount
            funds[recipient] = funds.get(recipient, 0) + amount
        state["revision"] += 1
        receipt = dict(revision=state["revision"], app=app, result=result,
                       effects=effects, transfers=transfers)
        state["head"] = digest([SCOPE, action, sorted(signers), receipt, state])
        return deepcopy(receipt)

    def preview_step(self, state, app, command, signers):
        scratch = deepcopy(state)
        require(signers, "unsigned preview")
        for who in signers:
            _hex(who, 32)
        result = self._step(scratch, _action(scratch, app, command), frozenset(signers))
        state.update(scratch)
        return deepcopy(result)

    def preview(self, app, command, signers):
        return self.preview_step(self.state(), app, command, signers)

    def _history(self):
        # Use the same snapshot for the current revision and its archive.
        # This is the only adapter to public_agent's internal SQLite layout.
        with pub._store(self.path, SCOPE) as db:
            db.execute("BEGIN")
            revision, _, raw, _, _ = pub._current(db, SCOPE)
            genesis, state = json.loads(raw)
            require(genesis["installation"] == self.installation, "different installation")
            require(state["revision"] == revision, "inconsistent revision")
            records = dict(db.execute("SELECT id,record FROM replies WHERE scope=?",
                                      (SCOPE,))) if revision else {}
            require(len(records) == revision, "incomplete history")
            return genesis, state, records

    def _event(self, revision):
        with pub._store(self.path, SCOPE) as db:
            db.execute("BEGIN")
            require(type(revision) is int and 0 < revision <= pub._current(db, SCOPE)[0],
                    "unknown revision")
            row = db.execute("SELECT record FROM replies WHERE scope=? AND id=?",
                             (SCOPE, revision)).fetchone()
            require(row is not None, "missing revision")
            return json.loads(row[0])

    def receipt(self, revision):
        return self._event(revision)[1]

    def submit(self, envelope):
        envelope = deepcopy(envelope)
        action, signers = _verify(envelope)
        g, state, pin = self._read()
        target = action["revision"] + 1
        if target > state["revision"]:
            receipt = self._step(state, action, signers)
            outcome = pub.publish(self.path, SCOPE, target - 1, pin, canonical([g, state]),
                                  replies_by_id={target: canonical([envelope, receipt])})
            if outcome in ("won", "retry"):
                return receipt
        old, receipt = self._event(target)
        require(canonical(old) == canonical(envelope), "decision conflict")
        return receipt

    def replay(self, expected_head=None):
        genesis, final, events = self._history()
        state = _start(_genesis(**genesis))
        require(len(events) == final["revision"], "incomplete history")
        for i in range(1, len(events) + 1):
            require(i in events, "missing revision")
            envelope, expected = json.loads(events[i])
            actual = self._step(state, *_verify(envelope))
            require(canonical(actual) == canonical(expected), "receipt mismatch")
        require(canonical(state) == canonical(final), "head mismatch")
        if expected_head is not None:
            require(state["head"] == expected_head, "unexpected head")
        return state

    def packet(self):
        """Private audit copy, without any supplied effects or replay verdicts."""
        genesis, state, events = self._history()
        return canonical([genesis, [json.loads(events[i])[0]
                                    for i in range(1, state["revision"] + 1)]])

    @classmethod
    def verify_packet(cls, apps, packet, expected_head):
        """Recompute every effect independently. No host database or signer."""
        genesis, actions = json.loads(packet)
        require(canonical([genesis, actions]) == packet, "noncanonical packet")
        require(type(genesis) is dict and set(genesis) == {"editor", "name", "balances", "council", "installation"}
                and type(actions) is list, "invalid packet")
        state = _start(_genesis(**genesis))
        interpreter = cls(".", apps)
        require(state["installation"] == interpreter.installation, "different installation")
        receipts = [interpreter._step(state, *_verify(envelope)) for envelope in actions]
        require(state["head"] == expected_head, "unexpected head")
        return state, receipts
