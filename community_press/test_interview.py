import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey

from . import interview
from .kernel import Node, canonical, key_id


class ConsentTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.editor, self.narrator, self.new = [Ed25519PrivateKey.generate() for _ in range(3)]
        self.council = [Ed25519PrivateKey.generate() for _ in range(3)]
        self.library = X25519PrivateKey.generate()
        self.restart()
        self.node.create("local", key_id(self.editor), list(map(key_id, self.council)),
                         {key_id(self.editor): 1, key_id(self.new): 1})
        self.audio = b"private interview cut for the neighborhood library"
        self.cmd = self.draft(self.audio)
        self.release = {"op": "release", "issue": 1}
        self.withdraw = {"op": "withdraw", "issue": 1}
        self.do(self.cmd, self.editor)

    def restart(self):
        self.node = Node(self.root / "press", {"interview": interview})
        self.vault = interview.Custodian(self.root / "private")
        self.inbox = interview.Inbox(self.root / "reading", self.library)

    def draft(self, audio):
        return self.vault.draft("local", 1, audio, key_id(self.narrator), self.inbox.key_id)

    def do(self, cmd, *keys):
        return self.node.submit(self.node.prepare("interview", cmd, list(keys)))

    def rotate(self):
        self.node.submit(self.node.prepare("system", {"editor": key_id(self.new)}, self.council[:2]))

    def test_preview_and_withdrawal_do_not_release(self):
        pair = [self.editor, self.narrator]
        pending = self.node.prepare("interview", self.release, pair)
        preview = self.node.preview("interview", self.release, list(map(key_id, pair)))
        self.assertRaises(ValueError, self.vault.dispatch, self.node, preview["revision"], self.inbox)
        self.do(self.withdraw, self.narrator)
        self.assertRaises(ValueError, self.node.submit, pending)
        self.assertRaises(ValueError, self.vault.dispatch, self.node, preview["revision"], self.inbox)
        self.assertRaises(KeyError, self.inbox.read, "local", 1)

    def test_identical_reverted_cut_and_editor_rotation_require_fresh_consent(self):
        pending = self.node.prepare("interview", self.release, [self.editor, self.narrator])
        self.do(self.draft(b"splice"), self.editor)
        self.do(self.cmd, self.editor)
        self.assertRaises(ValueError, self.node.submit, pending)
        for key in (self.narrator, self.editor):
            self.assertRaises(ValueError, self.do, self.release, key)
        self.rotate()
        self.assertRaises(ValueError, self.do, self.release, self.new, self.narrator)
        self.do(self.cmd, self.new)
        self.do(self.release, self.new, self.narrator)

    def test_release_before_withdrawal_and_uncertain_delivery(self):
        self.assertEqual(self.vault.review("local", self.cmd), self.audio)
        withdrawal = self.node.prepare("interview", self.withdraw, [self.narrator])
        receipt = self.do(self.release, self.editor, self.narrator)
        rev = receipt["revision"]
        self.assertRaises(ValueError, self.node.submit, withdrawal)
        self.assertRaises(ValueError, self.do, self.withdraw, self.editor)
        self.assertNotIn(self.audio, canonical([receipt, self.node.replay()]))
        self.rotate()
        self.restart()
        other = interview.Inbox(self.root / "other", X25519PrivateKey.generate())
        self.assertRaises(ValueError, self.vault.dispatch, self.node, rev, other)
        with patch.object(self.inbox, "deliver", wraps=self.inbox.deliver) as sink:
            self.assertTrue(self.vault.dispatch(self.node, rev, self.inbox))
            package = sink.call_args.args[2]
        self.assertNotIn(self.audio, package)
        self.restart()
        self.assertFalse(self.vault.dispatch(self.node, rev, self.inbox))
        damaged = package[:-1] + bytes([package[-1] ^ 1])
        self.assertRaises(ValueError, self.inbox.deliver, self.node, rev, damaged)
        self.assertEqual(self.inbox.read("local", 1), self.audio)
        self.assertNotIn(self.audio, self.inbox.db.read_bytes())

    def test_private_substitution(self):
        rev = self.do(self.release, self.editor, self.narrator)["revision"]
        (self.root / "private" / self.cmd["cut"]).write_bytes(b"x" * 64)
        self.assertRaises(ValueError, self.vault.dispatch, self.node, rev, self.inbox)
        self.assertRaises(KeyError, self.inbox.read, "local", 1)

    def test_independent_reviewers_must_sign_the_same_edition(self):
        head = self.node.state()["head"]
        first = self.vault.approve(self.node, head, self.cmd, self.narrator)
        self.assertRaises(ValueError, interview.joint, first, first)
        self.do(self.draft(b"replacement"), self.editor)
        self.do(self.cmd, self.editor)
        self.assertRaises(ValueError, self.vault.approve, self.node, head, self.cmd, self.editor)
        fresh = self.node.state()["head"]
        editor = self.vault.approve(self.node, fresh, self.cmd, self.editor)
        self.assertRaises(ValueError, interview.joint, first, editor)
        narrator = self.vault.approve(self.node, fresh, self.cmd, self.narrator)
        result = self.node.submit(interview.joint(editor, narrator))
        self.assertEqual(result["result"]["status"], "released")
