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
    def test_graft_against_full_trees(self):
        # In an append-only extension the old frontier supplies every
        # needed left sibling. Right siblings below the fork must already
        # be inside the subscriber's old peak.
        records = [bytes([i]) for i in range(17)]
        for count in range(1, len(records) + 1):
            current = records[:count]
            root = reference(current)
            openings = [history.prove(current, i) for i in range(count)]
            for old_count in range(1, count + 1):
                old = records[:old_count]
                origin = reference(old)
                for i, record in enumerate(old):
                    proof = history.prove(old, i)
                    for donor, other in enumerate(current):
                        renewed = history.graft(origin, old_count, i, record, proof,
                                                root, count, donor, other, openings[donor])
                        # Size of the subtree containing i whose internal
                        # opening is not supplied by the new proof.
                        depth = min(len(openings[i]["path"]),
                                    max(0, (i ^ donor).bit_length() - 1))
                        end = ((i >> depth) + 1) << depth
                        self.assertEqual(renewed, openings[i] if end <= old_count else None)

    def test_graft_with_mutations_and_unrelated_valid_proofs(self):
        old = [bytes([i]) for i in range(8)]
        current = old + [bytes([i]) for i in range(8, 16)]
        current[1], current[15] = b"late A", b"late B"
        root = reference(current)
        start = (reference(old), 8, 7, old[7], history.prove(old, 7))
        for donor in range(16):
            proof = history.prove(current, donor)
            renewed = history.graft(*start, root, 16, donor, current[donor], proof)
            expected = history.prove(current, 7) if donor < 8 else None
            self.assertEqual(renewed, expected)
            with self.assertRaises(ValueError):
                history.graft(*start, root, 16, donor, b"wrong", proof)
        with self.assertRaises(ValueError):
            history.graft(*start, root, 16, 1, current[1], history.prove(old, 1))
        with self.assertRaises(ValueError):
            history.graft(*start, reference(old[:4]), 4, 0, old[0], history.prove(old[:4], 0))
        changed = [*old[:7], b"changed"]
        self.assertIsNone(history.graft(*start, reference(changed), 8, 7, changed[7],
                                        history.prove(changed, 7)))

    def test_untrusted_upper_path(self):
        prior = [bytes([i]) for i in range(8)]
        current = [b"changed", *prior[1:], *[bytes([i]) for i in range(8, 19)]]
        head = reference(current)
        args = (reference(prior), 8, 7, prior[7], history.prove(prior, 7), head, 19)
        upper = history.project_path(head, 19, 7, 0, current[0], history.prove(current, 0))
        self.assertEqual(history.try_graft(*args, upper), history.prove(current, 7))
        for malformed in (None, "", b"", upper[1:], bytes(7 * 32)):
            with self.assertRaises(ValueError):
                history.try_graft(*args, malformed)
        for offset in range(0, len(upper), 32):
            changed = bytearray(upper)
            changed[offset] ^= 1
            self.assertIsNone(history.try_graft(*args, bytes(changed)))

    def test_insufficient_donor_still_allows_archive_recovery(self):
        records = [b"a", b"b", b"c"]
        old = (reference(records[:1]), 1, 0, records[0], history.prove(records[:1], 0))
        root = reference(records)
        self.assertIsNone(history.graft(*old, root, 3, 2, records[2], history.prove(records, 2)))
        renewed = history.advance(*old, suffix=records[1:])
        self.assertTrue(history.verify(root, 3, 0, records[0], renewed))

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
