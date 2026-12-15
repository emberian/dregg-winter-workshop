"""Small offline controls for the settlement measurement scripts.

Run from the workshop root with python3 -B dreggference/scripts/test_settle_controls.py.
No verifier build, RPC connection or transaction. The graph mutation is opt-in.
"""
from argparse import Namespace
from contextlib import redirect_stdout, redirect_stderr
from io import StringIO
import json
import os
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import member_cut
import p3_transcript
import p3_wrapper
import quotient_hint
import row_layer_check
import row_osaka
import row_phi
import row_wide
import solana_p3
import whir_terminal


class Controls(unittest.TestCase):
    def test_profiles_before_anvil(self):
        for profile, (name, tag) in row_osaka.PROFILES.items():
            self.assertEqual(row_osaka.verifier_front(profile, tag), name)
            with self.assertRaises(ValueError):
                row_osaka.verifier_front(profile, tag[:-1])
        with patch.object(row_osaka.socket, 'socket', side_effect=AssertionError):
            with self.assertRaises(ValueError), row_osaka.local_verifier(None, None, 'Everyday8O'):
                self.fail("unknown tier reached Anvil")
            with self.assertRaises(ValueError):
                row_osaka.measure(None, None, b'', 'Everyday80', lambda _: b'JSPQR56\0', None, None, None)

    def test_lib_layouts(self):
        for script in row_phi, row_layer_check:
            for lib in ('release/libdsig_binfield.rlib', 'release/deps/libdsig_binfield-test.rlib'):
                with patch.object(script.subprocess, 'run') as compiler:
                    script.compile_prover(Path('out'), Path(lib))
                    self.assertIn('dependency=release/deps', compiler.call_args.args[0])

    def test_quotient_source(self):
        for batch in False, True:
            src = quotient_hint.code(batch)
            guard = f'if (data.length != {quotient_hint.INPUT_BYTES}) return false;'
            self.assertLess(src.index(guard), src.index('let src := add(data,32)'))
            self.assertIn('function test_length()', src)
            self.assertIn('sub(mload(data),1)', src)
            self.assertIn('sub(mload(data),3)', src)

    def test_whir_gas(self):
        rows = [[100, 90], [103, 98], [100, 80]]
        stats = whir_terminal.gas_summary("profile", rows, 5)
        self.assertEqual((stats["minSaved"], stats["medianSaved"], stats["maxSaved"]), (5, 10, 20))
        with self.assertRaises(AssertionError):
            whir_terminal.gas_summary("profile", rows, 6)
        with self.assertRaises(AssertionError):
            whir_terminal.gas_summary("profile", [[8, 9]])

    def test_refusals(self):
        def rpc(code):
            def call(*args):
                raise RuntimeError(dict(message='execution reverted', data=code))
            return call
        tag = lambda n: '0x'+row_osaka.word(n).hex()
        row_wide.attempt(rpc(tag(33)), 'gate', b'', 33)
        for other in [tag(34), tag(41), '0x', None]:
            with self.assertRaises(AssertionError):
                row_wide.attempt(rpc(other), 'gate', b'', 33)
        with self.assertRaises(AssertionError):
            row_wide.attempt(lambda *args: b'', 'gate', b'', 41)

    @unittest.skipUnless(__debug__, "staged relay checks require assertions")
    def test_setup_and_failed_gas(self):
        # Receipt accounting only. The synthetic RPC yields no transfer.
        width = row_wide.WIDE
        carry = bytes(row_wide.first_state(width))
        word = row_osaka.word

        def deploy(rpc, *_):
            # A repeated poll cannot turn one deployment into two.
            for tx in ("deploy", "deploy", "initialize"):
                rpc("eth_getTransactionReceipt", tx)
            return None, "gate", lambda _: None, lambda _: None

        def send(_, account=0):
            def receipt(data, target, success=True):
                if not success:
                    return {"gasUsed": hex(17)}
                if len(data) == row_wide.first_size(width):
                    event = word(32) + word(len(carry)) + carry
                else:
                    event = row_wide.interleave(1) + word(3)
                return {"from": account, "gasUsed": hex(33), "logs": [{"data": "0x"+event.hex()}]}
            return receipt

        args = bytes(row_wide.first_size(width)), bytes(50000), carry, 0, 1
        out = StringIO()
        with (patch.object(row_wide, "example", return_value=args),
              patch.object(row_wide, "transaction_sender", side_effect=send),
              patch.object(row_wide, "deploy_pair", side_effect=deploy),
              patch.object(row_wide, "attempt"), patch.object(row_wide, "verify"),
              redirect_stdout(out)):
            row_wide.run(lambda *_: {"gasUsed": hex(100)}, None, None, [1, 2])
        self.assertIn("setup transactions, gas: 2 200", out.getvalue())
        self.assertIn("fresh setup + this success: 266", out.getvalue())
        self.assertIn("failed finalization gas so far: 17", out.getvalue())
        self.assertIn("mean incl shared setup and observed failures: 174.5", out.getvalue())

    @unittest.skipUnless(__debug__, "full graph checks require assertions")
    def test_native_coverage_requires_library(self):
        with (patch("sys.argv", ["member_cut.py", "--require-witness"]),
              redirect_stderr(StringIO()), self.assertRaises(SystemExit) as refused):
            member_cut.main()
        self.assertEqual(refused.exception.code, 2)

    def test_transcript_oracle(self):
        args = Namespace(oracle=None, rlib=None, words=False, export=False, self_check=False)
        with self.assertRaises(ValueError):
            p3_transcript.reference_mode(args)
        args.self_check = True
        self.assertIn('self-comparison', p3_transcript.reference_mode(args))
        args.export = True
        with self.assertRaises(ValueError):
            p3_transcript.reference_mode(args)
        args.self_check = False
        args.oracle = 'oracle'
        self.assertIn('independent', p3_transcript.reference_mode(args))
        args.words = True
        with self.assertRaises(ValueError):
            p3_transcript.reference_mode(args)
        args.oracle = None
        self.assertIn('recorded', p3_transcript.reference_mode(args))

    def test_word_contract(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for k, size in p3_transcript.WORD_WIRE:
                (root / (k+'.bin')).write_bytes(bytes(size))
            self.assertEqual(len(p3_transcript.payload(root, True)), 2184)
            for size in 0, 23, 25:
                (root/'value.bin').write_bytes(bytes(size))
                with self.assertRaisesRegex(ValueError, '24-byte scalar'):
                    p3_wrapper.export_shape(root, direct_words=True)
                with self.assertRaises(ValueError):
                    p3_transcript.payload(root, True)

    def test_p3_export(self):
        # Structural fixtures only. Zero-filled bytes have no proof authority.
        for profile in solana_p3.PROFILES.values():
            for direct in False, True:
                with self.subTest(rate=profile.rate, words=direct), TemporaryDirectory() as tmp:
                    path = Path(tmp)
                    out = path/'export'
                    def put(k, n):
                        (path/(k+'.bin')).write_bytes(bytes(n))
                    for k, n in p3_transcript.WORD_WIRE if direct else p3_transcript.WIRE:
                        put(k, n)
                    put('packet', 32)
                    put('sumcheck', 1296)
                    put('draws', profile.draws)
                    trees = []
                    for i, n in enumerate(profile.counts):
                        trees.append(dict(index=i, depth=profile.depths[i], opened_leaves=n,
                                          row_bytes=profile.rows[i]//n, sibling_count=1, sibling_bytes=32))
                        put(f'tree{i}-rows', profile.rows[i])
                        put(f'tree{i}-siblings', 32)
                    (path/'shape.json').write_text(json.dumps(dict(
                        log_inverse_rate=profile.rate, direct_words=direct, trees=trees)))
                    for k, n in [('draws',profile.draws), ('tree1-rows',profile.rows[1]),
                                 ('tree0-siblings',32), ('sumcheck',1296), ('final-poly',768)]:
                        put(k, n-1)
                        with self.assertRaises(ValueError):
                            solana_p3.export(path, out)
                        self.assertFalse(out.exists())
                        put(k, n)
                    with patch.object(solana_p3.subprocess, 'check_output',
                                      side_effect=['0x'+'00'*32,'0x'+'00'*4]):
                        solana_p3.export(path, out)
                    self.assertEqual((out/'profile.bin').read_bytes(), bytes([profile.rate, direct]))
                    prefix = 3084 if direct else 4620
                    self.assertEqual((out/'decision.bin').stat().st_size, prefix+sum(profile.rows)+96)

    @unittest.skipUnless(os.getenv("CHECK_MEMBER_MAPS") == "1", "set CHECK_MEMBER_MAPS=1")
    def test_fused_mutation(self):
        rows, _ = member_cut.transformed(*member_cut.read())
        direct, model = member_cut.Map.payment(), member_cut.variant(rows)
        rng = Random(241215)
        values = [0, *member_cut.ir.CONSTANTS] + [rng.getrandbits(320) for _ in model.inputs[6:]]
        # Keep the old four map outputs unchanged, corrupt a Keccak answer.
        model.maps[5] = 0
        with self.assertRaisesRegex(AssertionError, 'fused map 5'):
            member_cut.check_point(rows, direct, model, values)


if __name__ == "__main__":
    unittest.main()
