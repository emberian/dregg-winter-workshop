"""Participant predictions made against CONTRACT.md. Use only public calls."""
import shutil
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from threading import Barrier

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

from . import delta, desk
from .kernel import Node, key_id


class Tickets:
    """Repeatable purchase. Each signed order buys another run of tickets."""

    @staticmethod
    def decide(state, command, signers):
        payer, artist = command["payer"], command["artist"]
        copies = command["copies"]
        if (type(copies) is not int or copies <= 0 or payer not in signers
                or state["editor"] not in signers):
            raise ValueError("missing order or authorization")
        app = state["apps"].setdefault("tickets", {})
        app["sold"] = app.get("sold", 0) + copies
        effect = {"send": command["design"], "copies": copies}
        return ({"through": app["sold"]}, [effect],
                [[payer, artist, copies], [payer, state["editor"], copies]])


class Predictions(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "press"
        self.editor, self.buyer, self.artist, self.next = (
            Ed25519PrivateKey.generate() for _ in range(4)
        )
        self.council = [Ed25519PrivateKey.generate() for _ in range(3)]
        self.apps = {"tickets": Tickets, "delta": delta, "desk": desk}
        self.node = Node(self.path, self.apps)
        self.node.create("press", key_id(self.editor), list(map(key_id, self.council)),
                         {key_id(self.buyer): 6, key_id(self.artist): 0,
                          key_id(self.editor): 0, key_id(self.next): 0})

    def order(self, design="dawn", copies=1, editor=None):
        return self.node.prepare("tickets", {
            "payer": key_id(self.buyer), "artist": key_id(self.artist),
            "copies": copies, "design": design,
        }, [self.buyer, editor or self.editor])

    def check_store(self, revision, sold, balances):
        cold = Node(self.path, self.apps)
        state = cold.state()
        self.assertEqual(state, cold.replay())
        self.assertEqual(state["revision"], revision)
        self.assertEqual(state["apps"]["tickets"]["sold"], sold)
        people = (self.buyer, self.artist, self.editor, self.next)
        self.assertEqual(tuple(state["balances"][key_id(p)] for p in people), balances)

    def test_second_leg_fails_after_first_leg_would_fit(self):
        before = self.node.state()
        fits = self.order(copies=3)
        with self.assertRaises(ValueError):
            self.node.submit(self.order(copies=4))
        self.assertEqual(before, Node(self.path, self.apps).state())
        receipt = self.node.submit(fits)
        self.assertEqual(receipt["effects"], [{"send": "dawn", "copies": 3}])
        self.check_store(1, 3, (0, 3, 3, 0))

    def test_lost_reply_recovered_after_succession_then_repurchase(self):
        lost = self.order()
        self.node.submit(lost)  # caller drops receipt
        obsolete = self.order()
        self.node.submit(self.node.prepare(
            "system", {"editor": key_id(self.next)}, self.council[:2]))
        self.node = Node(self.path, self.apps)
        self.assertEqual(self.node.submit(lost), self.node.receipt(1))
        with self.assertRaises(ValueError):
            self.node.submit(obsolete)
        self.check_store(2, 1, (4, 1, 1, 0))
        another = self.node.submit(self.order(editor=self.next))
        self.assertEqual(another["effects"], self.node.receipt(1)["effects"])
        self.assertEqual(another["result"], {"through": 2})
        self.check_store(3, 2, (2, 2, 1, 1))

    def test_race_distinct_and_duplicate(self):
        barrier = Barrier(4, timeout=15)

        def send(envelope):
            node = Node(self.path, self.apps)
            barrier.wait()
            try:
                return node.submit(envelope)
            except ValueError:
                return None

        orders = [self.order("dawn"), self.order("dusk")]
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = list(pool.map(send, orders * 2))
        winner = self.node.receipt(1)
        design = winner["effects"][0]["send"]
        self.assertIn(design, ("dawn", "dusk"))
        expected = [winner if d == design else None for d in ("dawn", "dusk")]
        self.assertEqual(results, expected * 2)
        self.check_store(1, 1, (4, 1, 1, 0))

    def test_ticket_income_commissions_music_but_cannot_buy_issue_one_twice(self):
        def play(issue):
            return self.node.prepare("delta", delta.play(
                issue, key_id(self.artist), "east", [0, 30]), [self.editor, self.artist])

        self.node.submit(self.order(copies=2))
        first = play(1)
        self.node.submit(first)
        self.node.submit(self.order())
        self.node = Node(self.path, self.apps)
        prior = self.node.submit(first)
        self.assertEqual(prior, self.node.receipt(2))
        # The editor can afford a second commission. The issue number matters.
        with self.assertRaises(ValueError):
            self.node.submit(play(1))
        self.check_store(3, 3, (0, 4, 2, 0))
        self.node.submit(play(2))
        land = delta.land(prior["result"]["parcel"])
        self.node.submit(self.node.prepare("delta", land, [self.artist]))
        self.assertEqual(self.node.state()["apps"]["delta"]["ponds"]["east"], 7)
        self.check_store(5, 3, (0, 5, 1, 0))

    def test_two_successful_previews_compete_for_one_unit(self):
        printer = self.next
        def print_step(command, signer):
            return self.node.submit(self.node.prepare("desk", command, [signer]))

        self.node.submit(self.order())  # editor earns exactly one
        print_step(dict(op="open", issue=1, printer=key_id(printer),
                        copies=1, limit=1), self.editor)
        print_step(dict(op="quote", issue=1, unit=1), printer)
        finish = dict(op="finish", issue=1)
        music = delta.play(1, key_id(self.artist), "east", [0])
        before = self.node.state()
        self.node.preview("desk", finish, [key_id(printer)])
        self.node.preview("delta", music, [key_id(self.editor), key_id(self.artist)])
        self.assertEqual(self.node.state(), before)
        self.node.submit(self.node.prepare("delta", music, [self.editor, self.artist]))
        with self.assertRaises(ValueError):
            print_step(finish, printer)  # signed on the new head, now insolvent
        self.assertEqual(self.node.state()["apps"]["desk"], before["apps"]["desk"])
        self.check_store(4, 1, (4, 2, 0, 0))
        self.node.submit(self.order())
        print_step(finish, printer)
        self.check_store(6, 2, (2, 3, 0, 1))

    def test_same_balances_different_delivery_history(self):
        # Two private copies of the initial store, outside the live ordering domain.
        other = self.path.with_name("other")
        if self.path.is_dir():
            shutil.copytree(self.path, other)
        else:
            shutil.copyfile(self.path, other)
        fork = Node(other, self.apps)
        dawn, dusk = self.order("dawn"), self.order("dusk")
        self.node.submit(dawn)
        fork.submit(dusk)
        for field in ("balances", "apps", "revision", "epoch", "editor"):
            self.assertEqual(self.node.state()[field], fork.state()[field])
        self.assertNotEqual(self.node.receipt(1)["effects"], fork.receipt(1)["effects"])
        fresh = self.order()
        with self.assertRaises(ValueError):
            fork.submit(fresh)
        self.node.submit(fresh)
        self.check_store(2, 2, (2, 2, 2, 0))
        self.assertEqual(fork.replay()["revision"], 1)
