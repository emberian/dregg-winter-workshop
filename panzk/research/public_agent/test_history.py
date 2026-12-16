"""Run python3 -B -m unittest test_history from this directory."""

from copy import deepcopy
from hashlib import sha256
import json
import unittest

if __package__:
    from . import history
else:
    import history


def reference(records):
    """Build full perfect trees, without relying on the implementation's carry logic."""
    domain = b"PanZK/public-agent/history/v1\x00"

    def tree(start, height):
        if not height:
            return sha256(domain + b"L" + start.to_bytes(8, "big") + records[start]).digest()
        left = tree(start, height - 1)
        right = tree(start + 2**(height - 1), height - 1)
        return sha256(domain + b"N" + bytes([height]) + left + right).digest()

    offset = 0
    peaks = []
    while offset < len(records):
        height = (len(records) - offset).bit_length() - 1
        peaks.append(tree(offset, height))
        offset += 2**height
    return sha256(domain + b"R" + len(records).to_bytes(9, "big") + b"".join(peaks)).hexdigest()


class HistoryTests(unittest.TestCase):
    def test_restart_and_all_mountain_shapes(self):
        records = [i.to_bytes(2, "big") for i in range(70)]
        state = history.initial()
        self.assertEqual(history.root(state), reference([]))
        for i, record in enumerate(records):
            old = deepcopy(state)
            witness = history.new_witness(state, record)
            state2 = history.append(state, record)
            self.assertEqual(old, state)
            state = json.loads(json.dumps(state2))
            self.assertEqual(state["count"], i + 1)
            self.assertEqual(len(state["peaks"]), (i + 1).bit_count())
            root = history.root(state)
            self.assertEqual(root, reference(records[:i+1]))
            self.assertEqual(witness, history.prove(records[:i+1], i))
            for j in range(i+1):
                proof = history.prove(records[:i+1], j)
                self.assertTrue(history.verify(root, i+1, j, records[j], proof))

    def test_update_retained_answer_without_its_prior_archive(self):
        records = [b"repeated"] * 19 + [bytes([i]) for i in range(20)]
        root = reference(records)
        for index in [0, 1, 8, 13, 16, 18]:
            proof = history.prove(records[:19], index)
            old = deepcopy(proof)
            origin = reference(records[:19])
            renewed = history.advance(origin, 19, index, records[index], proof, records[19:])
            self.assertEqual(proof, old)
            self.assertEqual(renewed, history.prove(records, index))
            self.assertTrue(history.verify(root, len(records), index, records[index], renewed))
            fork = history.advance(origin, 19, index, records[index], proof, records[19:][::-1])
            self.assertFalse(history.verify(root, len(records), index, records[index], fork))
            with self.assertRaises(ValueError):
                history.advance(root, 19, index, records[index], proof, [])

    def test_hostile_archive(self):
        records = [b"aa"] * 6 + [b"b", b"", b"d", b"e", b"f"]
        root = reference(records)
        proof = history.prove(records, 3)
        self.assertTrue(history.verify(root, 11, 3, b"aa", proof))
        for count, index in [(10, 3), (11, 2), (11, 11), (11, -1), (True, 0),
                             (11, 3.0), (11, True), (2**64 + 1, 3), (0, 0)]:
            self.assertFalse(history.verify(root, count, index, b"aa", proof))
        for other in [b"ab", b"a", b"aaa", "aa", [97, 97]]:
            self.assertFalse(history.verify(root, 11, 3, other, proof))
        self.assertFalse(history.verify(root.upper(), 11, 3, b"aa", proof))
        for invalid in [None, [], {}, dict(proof, rank=0), dict(proof, path=[]),
                        dict(proof, path=proof["path"][::-1]),
                        dict(proof, peaks=proof["peaks"][::-1]),
                        dict(proof, peaks=proof["peaks"] + ["00"*32]),
                        dict(proof, peaks=proof["peaks"][:1] * 2)]:
            self.assertFalse(history.verify(root, 11, 3, b"aa", invalid))
        for invalid in [None, [], 4, 1.5, "aa", " "*64, "g0"*32, proof["path"][0].upper()]:
            bad = deepcopy(proof)
            bad["path"][0] = invalid
            self.assertFalse(history.verify(root, 11, 3, b"aa", bad))
        self.assertNotEqual(reference([b"ab", b"c"]), reference([b"a", b"bc"]))

    def test_frontier_is_canonical_and_cannot_wrap(self):
        for state in [None, {}, {"count": 0, "peaks": [], "extra": 1},
                      {"count": 2, "peaks": []}, {"count": -1, "peaks": []},
                      {"count": True, "peaks": ["00"*32]},
                      {"count": 3, "peaks": ["01"*32, "01"*32]}]:
            with self.assertRaises(ValueError):
                history.append(state, b"new")
        # A synthetic frontier exercises the last legal carry without 2^64 hashes.
        count = (1 << 64) - 1
        full = {"count": count, "peaks": [sha256(bytes([i])).hexdigest() for i in range(64)]}
        witness = history.new_witness(full, b"last")
        final = history.append(full, b"last")
        self.assertEqual(len(final["peaks"]), 1)
        self.assertEqual(len(witness["path"]), 64)
        self.assertTrue(history.verify(history.root(final), 1 << 64, count, b"last", witness))
        with self.assertRaises(OverflowError):
            history.append(final, b"overflow")


if __name__ == "__main__":
    unittest.main()
