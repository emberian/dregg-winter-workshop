import json
import struct
import sys
import unittest
from pathlib import Path

CRATE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CRATE.parents[1] / "tests"))
from sbf_client import BUFFER_HEADER, Client, Keypair, meta

ROOT = bytes.fromhex("65a1a2f622f67a59390dcce1e8a7c9ea99f8ef1e7983b6af1988aa50ee3c7f3c")
N, J, Q = 34816, 30592, 771400770593
MODEL = ROOT + struct.pack("<II", N, J)
ACTUAL = -59279103650 % Q  # Bonsai settlement.y5[0]
FIXTURES = CRATE / "tests/fixtures"
ROWS = (FIXTURES / "bonsai_rows.i40").read_bytes()
MATRIX = json.loads((FIXTURES / "bonsai_matrix.json").read_bytes())


def cell(kind, t=0):
    c = MATRIX[kind]["cells"][t]
    return (ROWS[t*25600:(t+1)*25600] + struct.pack("<Q", c["value"])
            + bytes.fromhex(MATRIX["rows"][t]) + bytes.fromhex(c["path"]))

TILES = (FIXTURES / "bonsai_tiles.bin").read_bytes()
STRIDE = 3712 + 32 * 14


class ColumnDispute(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.client = Client(CRATE)
        cls.tiles = cls.client.upload(TILES)
        txs = cls.client.transactions
        print(f"tile staging txs={len(txs)} total_CU={sum(t[0] for t in txs)}")
        cls.claimant = Keypair()
        cls.cache = cls.new_cache()
        costs = [cls.append(cls.cache, cls.tiles, group) for group in range(40)]
        print(f"canonical cache build CU min={min(costs)} max={max(costs)} sum={sum(costs)}")
        assert cls.client.read(cls.cache)[44] == 40
        cls.preparation = cls.client.transactions.copy()

    def test_rent_recovery_requires_state_signature(self):
        state = Keypair()
        self.client.allocate(state, 1205, self.client.program)
        recipient = Keypair().pubkey()
        self.client.vm.airdrop(recipient, 1_000_000)
        before = self.client.vm.get_balance(recipient)
        rent = self.client.vm.get_balance(state.pubkey())
        self.client.call(bytes([5]), [meta(state.pubkey(), True), meta(recipient, True)], error="InvalidInstructionData")
        self.client.call(bytes([5]), [meta(state.pubkey(), True, True), meta(recipient, True)], signers=[state])
        self.assertEqual(self.client.vm.get_balance(recipient), before + rent)
        self.assertIsNone(self.client.vm.get_account(state.pubkey()))

    @classmethod
    def new_cache(cls, model=MODEL):
        a = Keypair()
        cls.client.allocate(a, 1205, cls.client.program)
        cls.client.call(b"\x02" + model, [meta(a.pubkey(), True, True)], signers=[a])
        return a.pubkey()

    @classmethod
    def append(cls, cache, witness, group, error=None):
        result = cls.client.call(b"\x03" + struct.pack("<I", BUFFER_HEADER + STRIDE * group),
                                 [meta(cache, True), meta(witness)], budget=400_000, error=error)
        return result[0] if result else None

    def open_case(self, kind=None, model_root=ROOT):
        a = Keypair()
        self.client.allocate(a, 198, self.client.program)
        statement = model_root + struct.pack("<II", N, 4) + bytes.fromhex(MATRIX["input_root"])
        self.client.call(b"\0" + statement + bytes(self.claimant.pubkey()) + bytes(self.client.payer.pubkey()),
                         [meta(a.pubkey(), True, True)], signers=[a])
        if kind is not None:
            self.claim(a.pubkey(), kind, self.claimant)
        return a.pubkey()

    def claim(self, case, kind, who, error=None):
        root = bytes.fromhex(MATRIX[kind]["root"])
        return self.client.call(b"\x01" + root, [meta(case, True), meta(who.pubkey(), signer=True)],
                                signers=[who], error=error)

    def resolve(self, case, witness, t=0, cache=None, error=None):
        return self.client.call(b"\x04" + struct.pack("<II", BUFFER_HEADER, t),
                                [meta(case, True), meta(cache or self.cache), meta(witness)], error=error)

    def test_accepts_honest_column_dot_no_slash(self):
        first_tx = len(self.client.transactions)
        case = self.open_case("honest")
        start = len(self.client.transactions)
        witness = self.client.upload(cell("honest"))
        txs = self.client.transactions[start:]
        print(f"cell witness staging txs={len(txs)} total_CU={sum(t[0] for t in txs)}")
        print("honest dispute CU, bytes", self.resolve(case, witness))
        all_txs = self.preparation + self.client.transactions[first_tx:]
        print(f"complete cold honest job txs={len(all_txs)} CU={sum(x[0] for x in all_txs)} "
              f"fees_lamports={sum(x[2] for x in all_txs)}")
        state = self.client.read(case)
        self.assertEqual(state[140:166], struct.pack("<BBIIQQ", 1, 2, 0, J, ACTUAL, ACTUAL))

    def test_slashes_single_trit_forged_output(self):
        trit = TILES[28 * (J % 128)] * 3 // 256 - 1
        scale = TILES[3584 + J % 128]
        forged = (ACTUAL - int.from_bytes(ROWS[:5], "little", signed=True) * trit * scale) % Q
        self.assertNotEqual(forged, ACTUAL)
        self.assertEqual(forged, MATRIX["forged"]["cells"][0]["value"])
        case = self.open_case("forged")
        # A worker can open an honest cell first. The disputed coordinate is still chosen afterwards.
        self.resolve(case, self.client.upload(cell("forged", 1)), t=1)
        self.assertEqual(self.client.read(case)[140:142], bytes([1, 2]))
        proof = self.client.upload(cell("forged"))
        print("slash dispute CU, bytes", self.resolve(case, proof))
        self.assertEqual(self.client.read(case)[140:166], struct.pack("<BBIIQQ", 2, 3, 0, J, forged, ACTUAL))
        self.resolve(case, proof, error="InvalidAccountData")

    def test_rejects_invalid_ptq1_merkle_proof(self):
        bad = bytearray(TILES[:STRIDE])
        bad[-1] ^= 1
        cache = self.new_cache()
        self.append(cache, self.client.upload(bad), 0, error="Custom(1)")
        self.assertEqual(self.client.read(cache)[44], 0)

    def test_rejects_uncommitted_row_or_output(self):
        case = self.open_case("honest")
        good = cell("honest")
        for i, error in [(4, "Custom(2)"), (25600, "Custom(3)"), (-1, "Custom(3)")]:
            bad = bytearray(good)
            bad[i] ^= 1
            self.resolve(case, self.client.upload(bad), error=error)
        proof = self.client.upload(good)
        self.resolve(case, proof, t=1, error="Custom(2)")
        self.resolve(case, proof, t=4, error="InvalidInstructionData")
        self.resolve(case, proof, cache=self.new_cache(), error="InvalidAccountData")
        other = self.open_case("honest", bytes(32))
        self.resolve(other, proof, error="InvalidAccountData")
        self.assertEqual(self.client.read(case)[140:142], bytes([1, 0]))

    def test_rejects_output_opened_at_another_column(self):
        other = self.new_cache(ROOT + struct.pack("<II", N, J + 1))
        for i in range(40):
            self.append(other, self.tiles, i)
        case = self.open_case("honest")
        self.resolve(case, self.client.upload(cell("honest")), cache=other, error="Custom(3)")

    def test_only_registered_claimant_can_post_once(self):
        case = self.open_case()
        self.claim(case, "honest", Keypair(), error="MissingRequiredSignature")
        self.claim(case, "honest", self.claimant)
        self.claim(case, "forged", self.claimant, error="InvalidAccountData")


if __name__ == "__main__":
    unittest.main()
