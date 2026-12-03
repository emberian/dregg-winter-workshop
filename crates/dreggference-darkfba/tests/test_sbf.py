import hashlib
import struct
import sys
import unittest
from pathlib import Path

CRATE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CRATE.parents[1] / "tests"))
from sbf_client import BUFFER_HEADER, Client, Keypair, meta

BOOK = b"dreggference/fba/book/v1"
FILL = b"dreggference/fba/fills/v1"


def reference(orders):
    # Independent order-matching oracle: cross the sorted price/time priority queues.
    queues = [sorted((i for i, (s, _, q) in enumerate(orders) if s == side and q),
                     key=lambda i: ((-1 if side else 1) * orders[i][1], i))
              for side in (False, True)]
    cursors = [0, 0]
    fills = [0] * len(orders)
    while all(cursors[s] < len(queues[s]) for s in (0, 1)):
        a, b = (queues[s][cursors[s]] for s in (0, 1))
        if orders[a][1] > orders[b][1]:
            break
        amount = min(orders[i][2] - fills[i] for i in (a, b))
        for s, i in enumerate((a, b)):
            fills[i] += amount
            cursors[s] += fills[i] == orders[i][2]
    price = max((tick for fill, (buy, tick, _) in zip(fills, orders) if fill and not buy), default=64)
    dual = min(range(64), key=lambda d: sum(q * max(0, tick-d if buy else d-tick)
                                           for buy, tick, q in orders))
    return (dual if price != 64 else 64), dual, fills


def encode(orders):
    return bytes(range(32)) + b"".join(struct.pack("<HB", q, (buy << 6) | t) for buy, t, q in orders)


def fill_bytes(fills):
    return struct.pack(f"<{len(fills)}H", *fills)


class DarkFba(unittest.TestCase):
    def setUp(self):
        self.client = Client(CRATE)

    def test_rent_recovery_requires_state_signature(self):
        state = Keypair()
        self.client.allocate(state, 77, self.client.program)
        recipient = Keypair().pubkey()
        self.client.vm.airdrop(recipient, 1_000_000)
        before = self.client.vm.get_balance(recipient)
        rent = self.client.vm.get_balance(state.pubkey())
        self.client.call(bytes([3]), [meta(state.pubkey(), True), meta(recipient, True)], error="InvalidInstructionData")
        self.client.call(bytes([3]), [meta(state.pubkey(), True, True), meta(recipient, True)], signers=[state])
        self.assertEqual(self.client.vm.get_balance(recipient), before + rent)
        self.assertIsNone(self.client.vm.get_account(state.pubkey()))

    def test_settled_batch_observation_period(self):
        batch, ticket = Keypair(), Keypair()
        recipient = self.client.payer.pubkey()
        self.client.allocate(batch, 77, self.client.program)
        self.client.allocate(ticket, 44, self.client.program)
        book = encode([(True, 40, 1), (False, 20, 1)])
        rows = struct.pack("<H", 2)
        digest = hashlib.sha256(BOOK + bytes(batch.pubkey()) + rows + book).digest()
        state = meta(batch.pubkey(), True, True)
        self.client.call(bytes([0]) + rows + digest, [state], signers=[batch])
        self.clear((batch.pubkey(), self.client.upload(book)), 20, 20, [1, 1])
        self.client.call(bytes([4]), [state, meta(ticket.pubkey(), True, True)], signers=[batch, ticket])
        close = [state, meta(recipient, True), meta(ticket.pubkey(), True)]
        self.client.call(bytes([3]), close, signers=[batch], error="InvalidInstructionData")
        self.client.vm.warp_to_slot(self.client.vm.get_clock().slot + 1500)
        self.client.call(bytes([3]), close, signers=[batch])
        self.assertIsNone(self.client.vm.get_account(batch.pubkey()))
        self.assertIsNone(self.client.vm.get_account(ticket.pubkey()))

    def freeze(self, orders, fills=None, upload=True):
        key = Keypair()
        book = encode(orders)
        n = struct.pack("<H", len(orders))
        digest = hashlib.sha256(BOOK + bytes(key.pubkey()) + n + book).digest()
        self.client.allocate(key, 77, self.client.program)
        self.client.call(b"\0" + n + digest, [meta(key.pubkey(), True, True)], signers=[key])
        witness = self.client.upload(book + (fill_bytes(fills) if fills is not None else b"")) if upload else None
        return key.pubkey(), witness

    def clear(self, accounts, price, dual, fills=None, error=None):
        data = struct.pack("<BIBB", 1, BUFFER_HEADER, price, dual)
        if fills is not None:
            data += fill_bytes(fills)
        state, witness = accounts
        return self.client.call(data, [meta(state, True), meta(witness)], error=error)

    def check_batch(self, orders, inline):
        price, dual, fills = reference(orders)
        accounts = self.freeze(orders, None if inline else fills)
        cost, size = self.clear(accounts, price, dual, fills if inline else None)
        state = self.client.read(accounts[0])
        volume = sum(f for f, (buy, _, _) in zip(fills, orders) if buy)
        expected = bytes([1, price, dual]) + struct.pack("<I", volume)
        self.assertEqual(state[38:45], expected)
        self.assertEqual(state[45:], hashlib.sha256(FILL + bytes(accounts[0]) + state[6:38]
                                                    + expected[1:] + fill_bytes(fills)).digest())
        self.clear(accounts, price, dual, fills if inline else None, error="InvalidAccountData")
        print(f"orders={len(orders)} volume={volume} tick={price} dual={dual} CU={cost} bytes={size}")
        return cost

    def test_accepts_coordinator_256_order_certificate(self):
        fixture = (CRATE / "tests/fixtures/ext5_256.txt").read_text().splitlines()
        v = {k: bytes.fromhex(value) for k, value in (line.split("=", 1) for line in fixture
                                                       if not line.startswith("meta "))}
        orders = [(bool(flags & 64), flags & 63, qty) for qty, flags in struct.iter_unpack("<HB", v["book_bytes"][32:])]
        price, dual, fills = reference(orders)
        self.assertEqual(v["settle_inline_ix"][5:], bytes([price, dual]) + fill_bytes(fills))
        for mode in ("single_pkt", "inline", "staged"):
            with self.subTest(mode=mode):
                self.client = Client(CRATE)
                batch = Keypair.from_seed(bytes(range(32)))
                self.client.allocate(batch, 77, self.client.program)
                self.client.call(v["init_ix"], [meta(batch.pubkey(), True, True)], signers=[batch])
                accounts = [meta(batch.pubkey(), True)]
                if mode != "single_pkt":
                    witness = v["book_bytes"] + (v["fills_bytes"] if mode == "staged" else b"")
                    accounts.append(meta(self.client.upload(witness)))
                cost, size = self.client.call(v[f"settle_{mode}_ix"], accounts)
                self.assertEqual(self.client.read(batch.pubkey()), v["expected_state"])
                self.assertLess(cost, 50_000)
                print(f"Ext5 256 orders mode={mode} CU={cost} signed_bytes={size} fee={self.client.transactions[-1][2]}")

    def test_rejects_changed_inline_book_and_impossible_marginal_budget(self):
        fixture = (CRATE / "tests/fixtures/ext5_256.txt").read_text().splitlines()
        ix = dict(line.split("=", 1) for line in fixture)
        batch = Keypair.from_seed(bytes(range(32)))
        self.client.allocate(batch, 77, self.client.program)
        self.client.call(bytes.fromhex(ix["init_ix"]), [meta(batch.pubkey(), True, True)], signers=[batch])
        self.client.call(bytes.fromhex(ix["init_ix"]), [meta(batch.pubkey(), True, True)], signers=[batch],
                         error="InvalidInstructionData")
        for offset, value, reason in [(11, b"other salt", "Custom(1)"), (3, bytes([255])*4, "Custom(3)")]:
            data = bytearray.fromhex(ix["settle_single_pkt_ix"])
            data[offset:offset+len(value)] = value
            self.client.call(bytes(data), [meta(batch.pubkey(), True)], error=reason)
        self.assertEqual(self.client.read(batch.pubkey())[38], 0)

    def test_clears_2000_staged_orders(self):
        orders = [(i % 2 == 0, (i * 13 + i // 64) % 64, 65535) for i in range(2000)]
        self.check_batch(orders, False)

    def test_rejects_suboptimal_clearing_price(self):
        # Both payments respect every limit. Only the crossing tick is the canonical payment.
        orders = [(True, 50, 5), (False, 12, 5)]
        self.clear(self.freeze(orders), 13, 12, [5, 5], "Custom(2)")

    def test_rejects_unbalanced_fills(self):
        orders = [(True, 20, 5), (False, 20, 5)]
        self.clear(self.freeze(orders), 20, 20, [4, 5], "Custom(3)")

    def test_rejects_limit_price_violation(self):
        orders = [(False, 30, 1), (True, 40, 1)]
        self.clear(self.freeze(orders), 29, 30, [1, 1], "Custom(4)")

    def test_rejects_unfilled_strict_bid_and_out_of_order_marginal(self):
        orders = [(True, 61, 1), (False, 33, 2), (False, 33, 1)]
        a = self.freeze(orders)
        self.clear(a, 33, 33, [0, 0, 0], "Custom(5)")
        self.clear(a, 33, 33, [1, 0, 1], "Custom(6)")

    def test_rejects_wrong_or_truncated_book_and_fill_over_capacity(self):
        orders = [(False, 10, 5), (True, 50, 5)]
        state, book = self.freeze(orders)
        self.clear((state, self.client.upload(encode(list(reversed(orders))))), 10, 10, [5, 5], "Custom(1)")
        self.clear((state, self.client.upload(encode(orders)[:-1])), 10, 10, [5, 5], "InvalidInstructionData")
        self.clear((state, book), 10, 10, [6, 6], "InvalidInstructionData")
        self.assertEqual(self.client.read(state)[38], 0)

    def test_payment_at_dual_and_no_cross(self):
        self.check_batch([(False, 5, 1), (True, 55, 2)], True)
        self.check_batch([(False, 55, 1), (True, 5, 1), (False, 0, 0)], True)

    def test_bonded_size_and_opcode5_separation(self):
        # Opcode 0 rejects 142-byte bonded accounts (must go through PDA-signed opcode 6 CPI).
        bonded = Keypair()
        self.client.allocate(bonded, 142, self.client.program)
        self.client.call(
            b"\0" + struct.pack("<H", 2) + bytes(32),
            [meta(bonded.pubkey(), True, True)],
            signers=[bonded],
            error="InvalidInstructionData",
        )
        # Uninitialized 142-byte account can still reclaim rent via tag 3.
        recipient = self.client.payer.pubkey()
        self.client.call(
            bytes([3]),
            [meta(bonded.pubkey(), True, True), meta(recipient, True)],
            signers=[bonded],
        )
        self.assertIsNone(self.client.vm.get_account(bonded.pubkey()))
        # Opcode 6 rejects a non-PDA / wrong-owner source_record account.
        bonded2, fake_rec = Keypair(), Keypair()
        self.client.allocate(bonded2, 142, self.client.program)
        self.client.allocate(fake_rec, 266, self.client.program)
        fake_prog = Keypair().pubkey()
        self.client.call(
            bytes([6]) + struct.pack("<H", 2) + bytes(32) + bytes(fake_prog),
            [meta(bonded2.pubkey(), True, True), meta(fake_rec.pubkey(), False, True)],
            signers=[bonded2, fake_rec],
            error="Custom(7)",
        )

    def upload_shielded_vk(self, vk_bytes):
        vk = Keypair()
        self.client.allocate(vk, 1832, self.client.program)
        body = vk_bytes[4:]
        chunk_sz = 950
        chunks = [body[i:i + chunk_sz] for i in range(0, len(body), chunk_sz)]
        for idx, ch in enumerate(chunks):
            offset = 4 + idx * chunk_sz
            finalize = 1 if idx + 1 == len(chunks) else 0
            data = struct.pack("<BHB", 9, offset, finalize) + ch
            self.client.call(data, [meta(vk.pubkey(), True, True)], signers=[vk])
        self.assertEqual(self.client.read(vk.pubkey())[:4], b"FBVK")
        return vk

    def test_shielded_legogroth16_1tx_zero_leakage_n64_n256_n1024_and_falsifiers(self):
        fixtures_dir = CRATE / "tests/fixtures"
        vk_bytes = bytes.fromhex((fixtures_dir / "shielded_vk.hex").read_text().strip())
        vk = self.upload_shielded_vk(vk_bytes)

        cases = [
            ("shielded_everyday80_n64.txt", 0x21),
            ("shielded_everyday80_n256.txt", 0x22),
            ("shielded_everyday80_n1024.txt", 0x23),
            ("shielded_standard128_n256.txt", 0x24),
        ]
        for fname, seed_byte in cases:
            with self.subTest(fixture=fname):
                lines = (fixtures_dir / fname).read_text().splitlines()
                kv = dict(line.split("=", 1) for line in lines if not line.startswith("meta "))
                batch = Keypair.from_seed(bytes([seed_byte] * 32))
                self.assertEqual(bytes(batch.pubkey()).hex(), kv["batch_pubkey"])
                self.client.allocate(batch, 133, self.client.program)

                n = int(kv["num_orders"])
                c_book = bytes.fromhex(kv["c_book"])
                admission_root = bytes.fromhex(kv["admission_root"])
                settle_ix = bytes.fromhex(kv["settle_ix"])
                self.assertEqual(len(c_book), 48)
                self.assertEqual(len(settle_ix), 207)

                freeze_data = struct.pack("<BH", 8, n) + c_book + admission_root
                freeze_cu, freeze_sz = self.client.call(
                    freeze_data,
                    [meta(batch.pubkey(), True, True), meta(vk.pubkey())],
                    signers=[batch],
                )

                # Negative 1: Forged price* (mutated byte 1) MUST be rejected!
                forged_price = bytearray(settle_ix)
                forged_price[1] = (forged_price[1] + 1) % 64
                self.client.call(
                    bytes(forged_price),
                    [meta(batch.pubkey(), True), meta(vk.pubkey())],
                    error="Custom(2)",
                )

                # Negative 2: Forged volume* (byte 3) MUST fail BLS12-381 pairing (`Custom(8)`)!
                forged_vol = bytearray(settle_ix)
                forged_vol[3] ^= 1
                self.client.call(
                    bytes(forged_vol),
                    [meta(batch.pubkey(), True), meta(vk.pubkey())],
                    error="Custom(8)",
                )

                # Negative 2b: Forged (price*, dual*) shifting BOTH equally MUST fail pairing (`Custom(8)`)!
                forged_pd = bytearray(settle_ix)
                forged_pd[1] = (forged_pd[1] + 1) % 64
                forged_pd[2] = forged_pd[1]
                self.client.call(
                    bytes(forged_pd),
                    [meta(batch.pubkey(), True), meta(vk.pubkey())],
                    error="Custom(8)",
                )

                # Negative 3: Tampered compressed proof byte MUST fail decompress or pairing (`Custom(8)`)!
                bad_proof = bytearray(settle_ix)
                bad_proof[-1] ^= 0x01
                self.client.call(
                    bytes(bad_proof),
                    [meta(batch.pubkey(), True), meta(vk.pubkey())],
                    error="Custom(8)",
                )

                # Honest 1-tx BLS12-381 LegoGroth16 settlement (`0 B` plaintext orders on Solana!)
                cu, tx_bytes = self.client.call(
                    settle_ix,
                    [meta(batch.pubkey(), True), meta(vk.pubkey())],
                )
                self.assertLess(cu, 150_000)
                self.assertLessEqual(tx_bytes, 600)

                state = self.client.read(batch.pubkey())
                self.assertEqual(state[:4], b"FBA2")
                self.assertEqual(state[118], 1)
                self.assertEqual(state[119], int(kv["price"]))
                self.assertEqual(state[120], int(kv["dual"]))
                self.assertEqual(struct.unpack_from("<I", state, 121)[0], int(kv["volume"]))
                self.assertEqual(struct.unpack_from("<I", state, 125)[0], int(kv["b_at_dual"]))
                self.assertEqual(struct.unpack_from("<I", state, 129)[0], int(kv["a_at_dual"]))

                # Replay settlement MUST fail (`InvalidAccountData`).
                self.client.call(
                    settle_ix,
                    [meta(batch.pubkey(), True), meta(vk.pubkey())],
                    error="InvalidAccountData",
                )
                print(
                    f"Shielded {fname}: freeze_CU={freeze_cu} freeze_B={freeze_sz} "
                    f"settle_CU={cu} settle_signed_B={tx_bytes} unfilled={kv['unfilled_count']}/{n} "
                    f"plaintext_orders_on_chain=0B"
                )

        # Negative 4: Tampered frozen C_book (using rollover_c_book instead of c_book) MUST fail pairing!
        lines = (fixtures_dir / "shielded_everyday80_n64.txt").read_text().splitlines()
        kv = dict(line.split("=", 1) for line in lines if not line.startswith("meta "))
        tampered_batch = Keypair()
        self.client.allocate(tampered_batch, 133, self.client.program)
        self.client.call(
            struct.pack("<BH", 8, int(kv["num_orders"]))
            + bytes.fromhex(kv["rollover_c_book"])
            + bytes.fromhex(kv["admission_root"]),
            [meta(tampered_batch.pubkey(), True, True), meta(vk.pubkey())],
            signers=[tampered_batch],
        )
        self.client.call(
            bytes.fromhex(kv["settle_ix"]),
            [meta(tampered_batch.pubkey(), True), meta(vk.pubkey())],
            error="Custom(8)",
        )


if __name__ == "__main__":
    unittest.main()
