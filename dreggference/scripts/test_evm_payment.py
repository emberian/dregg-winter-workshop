"""Offline checks for the S03 deployment reader. The plan command also runs Anvil."""
import unittest
from unittest.mock import patch

from evm_payment import (
    check_receipt, computed, create_plan, digest, DISABLED, estimate_next, reader, sig, words, prefixed,
)
from p3_native_jaune import bundle


class PaymentPlanTest(unittest.TestCase):
    def test_no_broadcast(self):
        with patch("subprocess.check_output", side_effect=AssertionError):
            for name in ("eth_sendTransaction", "eth_sendRawTransaction", "eth_signTransaction"):
                with self.assertRaisesRegex(ValueError, "read-only"):
                    reader("https://example.invalid")(name)

    def test_early_profile_rejection(self):
        with patch("subprocess.check_output", side_effect=AssertionError):
            for chain, who, n, rate in [
                (1, "0x" + "12" * 20, 0, 8),
                (11155111, "0x" + "12" * 20, 0, 5),
                (11155111, "0x" + "00" * 20, 0, 8),
                (11155111, "0x" + "12" * 20, -1, 8),
            ]:
                with self.assertRaises(ValueError):
                    create_plan(chain, who, n, rate)
            for flags in [{}, {"delivery": True}, {"joint": True, "delivery": True, "salted": True}]:
                with self.assertRaises(ValueError):
                    bundle(None, True, "", [], chain_id=11155111, **flags)

    def test_atomic_only_local(self):
        for chain, flag in [(11155111, True), (31337, 1), (31337, "false")]:
            with self.assertRaisesRegex(ValueError, "atomic publication"):
                create_plan(chain, "0x" + "12" * 20, 0, 8, atomic=flag)

    def test_estimate_without_osaka_cap(self):
        sender = "0x" + "12" * 20
        tx = dict(name="book", data="0x1234", nonce=11, address=computed(sender, 11),
                  gas=6312905, gasUsed=5239921)
        plan = dict(chainId=11155111, deployer=sender, nonce=11, txs=[tx])

        def rpc(method, *args):
            if method == "eth_chainId":
                return "0xaa36a7"
            if method == "eth_getTransactionCount":
                self.assertEqual(args, (sender, "pending"))
                return "0xb"
            self.assertEqual(method, "eth_estimateGas")
            self.assertEqual(args, ({"from": sender, "nonce": "0xb", "data": "0x1234",
                                     "value": "0x0"}, "pending"))
            return hex(37619058)

        quote = estimate_next(rpc, plan)
        self.assertEqual(quote["estimatedGas"], 37619058)
        self.assertEqual(tx["gas"], 6312905)
        with self.assertRaisesRegex(ValueError, "outside"):
            estimate_next(rpc, dict(plan, nonce=12))

    def test_anchored_receipt(self):
        user, boot, router, vault = ["0x" + x * 20 for x in ("11", "22", "33", "44")]
        txid, block_hash, block = "0x" + "66" * 32, "0x" + "77" * 32, "0x21"
        code = "0x5f5ffd"
        pin = dict(name="bootstrap", address=boot, runtimeHash=digest(bytes.fromhex(code[2:])))
        plan = dict(chainId=11155111, deployer=user, vault=vault, verifier=router,
                    poolId=1, scope=2, spendVkDigest=3, contracts=[pin],
                    txs=[dict(nonce=4, address=boot, data="0x1234")])
        receipt = dict(transactionHash=txid, status="0x1", contractAddress=boot,
                       blockHash=block_hash, blockNumber=block)
        tx = {"from": user, "to": None, "input": "0x1234", "value": "0x0",
              "nonce": "0x4", "blockHash": block_hash}
        getters = {"MAX_LEAVES": 4**16, "poolId": 1, "poolScope": 2, "proofVerifier": router,
                   "spendVkDigest": 3, "spineBridge": boot, "coreceiptFillVkDigest": digest(DISABLED),
                   "finalityGracePeriod": 0}
        views = {prefixed(sig(k + "()")): prefixed(words([v])) for k, v in getters.items()}

        def rpc(method, *args):
            if method in {"eth_getCode", "eth_call"}:
                self.assertEqual(args[-1], block)
            if method == "eth_call":
                call = args[0]
                return views[call["data"]] if call["to"] == vault else prefixed(words([0]))
            return {"eth_chainId": "0xaa36a7", "eth_getTransactionReceipt": receipt,
                    "eth_getTransactionByHash": tx, "eth_getCode": code,
                    "eth_getBlockByNumber": {"hash": block_hash}}[method]

        manifest = check_receipt(rpc, plan, txid)
        self.assertEqual(manifest["deploymentBlock"], 33)
        self.assertNotIn("txs", manifest)
        for field, mutation in [
            ("eth_chainId", "0x1"),
            ("eth_getTransactionReceipt", dict(receipt, status="0x0")),
            ("eth_getTransactionByHash", dict(tx, nonce="0x3")),
            ("eth_getTransactionByHash", dict(tx, input="0x1235")),
            ("eth_call", prefixed(words([0]))),
            ("eth_getCode", "0x5f5ff3"),
            ("eth_getBlockByNumber", {"hash": "0x" + "42" * 32}),
        ]:
            def changed(method, *args):
                return mutation if method == field else rpc(method, *args)

            with self.subTest(field=field), self.assertRaises(ValueError):
                check_receipt(changed, plan, txid)


if __name__ == "__main__":
    unittest.main()
