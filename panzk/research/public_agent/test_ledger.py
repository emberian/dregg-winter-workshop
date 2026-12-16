"""Compare bounded state and subscriber paths against full-list reference trees."""

import random
import unittest
from functools import partial
from hashlib import sha256
from itertools import permutations

if __package__:
    from . import agent, history, ledger, test_history
else:
    import agent
    import history
    import ledger
    import test_history


class Facts:
    """Synthetic, already-verified answer objects for the tree differential only."""

    def answer(self, request):
        return agent.output(request.question, "fill", "fill")


def request(i):
    return ledger.Request(0, sha256(f"test audience {i}".encode()).digest())


class LedgerTests(unittest.TestCase):
    def test_full_tree_differential_every_fill_order_and_receipt(self):
        # Four open leaves, two within the same pair, spread across peaks.
        holes = (0, 1, 9, 24)
        facts = Facts()
        baseline = ledger.Ledger()
        requests = [request(i) for i in range(29)]
        leaves = []
        for i, req in enumerate(requests):
            answer = baseline.append(i, req, None if i in holes else facts)
            leaves.append(req.leaf(answer))
            self.assertEqual(baseline.root, test_history.reference(leaves))
            snap = baseline.checkpoint()
            baseline = ledger.Ledger.restore(snap, baseline.pin(snap))
        terminals = set()
        for order in permutations(holes):
            state = ledger.Ledger.restore(snap, baseline.pin(snap))
            entries = leaves.copy()
            for index in order:
                old = state.root
                req, answer, patch = state.fill(index, facts)
                original = entries.copy()
                entries[index] = req.leaf(answer)
                self.assertEqual(test_history.reference(entries), state.root)
                for j, leaf in enumerate(original):
                    if j == index:
                        continue
                    opened = history.prove(original, j)
                    result = ledger.renew(
                        old, state.root, len(entries), index, req, answer, patch, j, leaf, opened
                    )
                    self.assertEqual(result, history.prove(entries, j))
                raw = state.checkpoint()
                state = ledger.Ledger.restore(raw, state.pin(raw))
                with self.assertRaises(ValueError):
                    state.fill(index, facts)
            terminals.add(state.checkpoint())
        self.assertEqual(len(terminals), 1)

    def test_no_eviction_and_no_loss_on_refusal(self):
        state = ledger.Ledger()
        for i in range(ledger.CAPACITY):
            state.append(i, request(i))
        prior = state.checkpoint()
        with self.assertRaisesRegex(ValueError, "capacity"):
            state.append(state.count, request(9))
        self.assertEqual(state.checkpoint(), prior)
        state.append(state.count, request(11), Facts())
        self.assertEqual(len(state.waiting), ledger.CAPACITY)
        state.fill(2, Facts())
        state.append(state.count, request(12))
        self.assertEqual(state.waiting, (0, 1, 3, 5))
        for i in [-1, True, 1, 7]:
            with self.assertRaises(ValueError):
                state.append(i, request(0))
        self.assertEqual(state.count, 6)

    def test_only_changed_siblings_travel(self):
        for count in (16, 19, 31, 32, 33):
            state = ledger.Ledger()
            entries = []
            holes = (0, 1, 9, count - 2)
            for i in range(count):
                req = request(i)
                answer = state.append(i, req, None if i in holes else Facts())
                entries.append(req.leaf(answer))
            prior = state.root
            final = entries.copy()
            updates = []
            for changed in reversed(holes):
                req, answer, proof = state.fill(changed, Facts())
                updates.append((changed, req, answer, proof))
                final[changed] = req.leaf(answer)
            for i in range(count):
                if i in holes:
                    continue
                receipt = history.prove(entries, i)
                wire = ledger.project_updates(count, i, updates)
                self.assertLessEqual(len(wire), 33 * len(holes))

                accept = partial(ledger.apply_updates, prior, state.root, count, i, entries[i], receipt)

                self.assertEqual(accept(wire), history.prove(final, i))
                for bad in (b"", wire[:-1], wire[:33] + wire, wire[:-1] + bytes([wire[-1] ^ 1])):
                    with self.assertRaises(ValueError):
                        accept(bad)

    def test_single_pending_peak_extension_and_loss(self):
        state = ledger.Ledger()
        state.append(0, request(0))
        root = state.root
        leaf = request(0).leaf()
        proof = history.prove([leaf], 0)
        for i in range(1, 4):
            state.append(i, request(i), Facts())
        extension = state.bridge(1, 0)
        self.assertEqual(len(extension), 64)
        updated = ledger.extend_receipt(root, state.root, 1, 4, 0, leaf, proof, extension)
        self.assertTrue(history.verify(state.root, 4, 0, leaf, updated))
        state.fill(0, Facts())
        with self.assertRaisesRegex(ValueError, "archived siblings"):
            state.bridge(1, 0)

    def test_duplicate_peaks_and_resolver_work_limit(self):
        state = ledger.Ledger()
        for i in range(3):
            state.append(i, request(i), Facts())
        raw = state.checkpoint()
        bad = raw[:-32] + raw[-64:-32]
        with self.assertRaisesRegex(ValueError, "duplicate peaks"):
            ledger.Ledger.restore(bad, ledger.Ledger.pin(bad))
        with self.assertRaisesRegex(ValueError, "resolver work"):
            ledger.Evidence(None, [0] * 16, "public")

    def test_receipt_bridge_availability_and_rollover(self):
        state = ledger.Ledger()
        entries = []
        for i in range(32):
            req = request(i)
            answer = state.append(i, req, None if i in (0, 8) else Facts())
            entries.append(req.leaf(answer))
        for index in [3, 7, 9]:
            n = 12
            wire = state.bridge(n, index)
            proof = history.prove(entries[:n], index)
            accept = partial(
                ledger.extend_receipt,
                test_history.reference(entries[:n]),
                state.root,
                n,
                32,
                index,
                entries[index],
                proof,
            )
            self.assertEqual(accept(wire), history.prove(entries, index))
            for bad in (wire[:-1], wire + b"!", bytes([wire[0] ^ 1]) + wire[1:]):
                with self.assertRaises(ValueError):
                    accept(bad)
        with self.assertRaisesRegex(ValueError, "archived siblings"):
            state.bridge(13, 12)
        state.fill(0, Facts())
        with self.assertRaisesRegex(ValueError, "archived siblings"):
            state.bridge(12, 7)

    def test_many_interleaved_cuts(self):
        rng = random.Random(241)
        state = ledger.Ledger()
        leaves = []
        for j in range(300):
            if state.waiting and rng.randrange(4) == 0:
                i = rng.choice(state.waiting)
                req, answer, _ = state.fill(i, Facts())
                leaves[i] = req.leaf(answer)
            else:
                req = request(j)
                hold = len(state.waiting) < 4 and rng.randrange(3) == 0
                leaves.append(req.leaf(state.append(state.count, req, None if hold else Facts())))
            raw = state.checkpoint()
            state = ledger.Ledger.restore(raw, ledger.Ledger.pin(raw))
            self.assertEqual(state.root, test_history.reference(leaves))

    def test_reject_wrong_pin_corrupt_gap_and_changed_audience(self):
        state = ledger.Ledger()
        state.append(0, request(0))
        answer, proof = state.issue(1, request(1), Facts())
        raw = state.checkpoint()
        pin = state.pin(raw)
        for bad in [raw[:-1], raw + b"a", bytes([raw[0] ^ 1]) + raw[1:]]:
            with self.assertRaises(ValueError):
                ledger.Ledger.restore(bad, state.pin(bad))
        damaged = raw[:-1] + bytes([raw[-1] ^ 1])
        with self.assertRaisesRegex(ValueError, "pending witness"):
            ledger.Ledger.restore(damaged, state.pin(damaged))
        old = state.root
        req, value, patch = state.fill(0, Facts())
        with self.assertRaisesRegex(ValueError, "wrong checkpoint pin"):
            ledger.Ledger.restore(state.checkpoint(), pin)
        for target, leaf in [(old, request(1).leaf(answer)), (state.root, request(2).leaf(answer))]:
            with self.assertRaises(ValueError):
                ledger.renew(old, target, 2, 0, req, value, patch, 1, leaf, proof)
        with self.assertRaises(ValueError):
            ledger.renew(
                old, state.root, 2, 0, request(9), value, patch, 1, request(1).leaf(answer), proof
            )

    def test_minimal_frontier_for_adjacent_and_separate_positions(self):
        for waits, siblings in [({0, 1, 2, 3}, 2), ({0, 4, 8, 12}, 8), (set(range(4, 8)), 2)]:
            state = ledger.Ledger()
            for i in range(16):
                state.append(i, request(i), None if i in waits else Facts())
            raw = state.checkpoint()
            self.assertEqual(len(raw), ledger.HEAD.size + 32 + 4 * ledger.WAIT.size + 32 * siblings)
            self.assertEqual(ledger.Ledger.restore(raw, state.pin(raw)).checkpoint(), raw)
            if siblings:
                bad = raw[:-64] + raw[-32:] + raw[-64:-32]
                with self.assertRaises(ValueError):
                    ledger.Ledger.restore(bad, state.pin(bad))

    def test_last_ordinal_and_maximum_checkpoint(self):
        # Synthetic but internally consistent current peaks at the count limit.
        n = ledger.MAX
        state = ledger.Ledger()
        for i in range(4):
            state.append(i, request(i))
        high = [sha256(f"hi{i}".encode()).digest() for i in range(2, 63)]
        peak = state._peaks[0]
        for height, sibling in enumerate(high, 3):
            peak = history._node(height, peak, sibling)
        for path in state._paths.values():
            path.extend(high)
        state._peaks = [peak] + [sha256(f"peak{i}".encode()).digest() for i in range(63)]
        state.count = n
        raw = state.checkpoint()
        self.assertLessEqual(len(raw), ledger.BOUND)
        reopened = ledger.Ledger.restore(raw, state.pin(raw))
        with self.assertRaises(ValueError):
            reopened.append(n, request(123), Facts())
        for i in [2, 1, 3, 0]:
            reopened.fill(i, Facts())
        self.assertEqual(reopened.waiting, ())
        self.assertEqual(reopened.count, n)


if __name__ == "__main__":
    unittest.main()
