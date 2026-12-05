"""Run deployed SBF ELFs through LiteSVM with signature and packet-size checks."""
import struct
from pathlib import Path

from solders.compute_budget import set_compute_unit_limit
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.system_program import create_account
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata

LOADER = Pubkey.from_string("BPFLoaderUpgradeab1e11111111111111111111111")
BUFFER_HEADER = 37


def meta(address, writable=False, signer=False):
    return AccountMeta(address, signer, writable)


class Client:
    def __init__(self, crate):
        self.vm = LiteSVM().with_transaction_history(0)
        self.transactions = []
        self.payer = Keypair()
        self.program = Pubkey.new_unique()
        artifact = Path(__file__).resolve().parents[1] / "target/deploy" / (Path(crate).name.replace("-", "_") + ".so")
        self.vm.add_program_from_file(self.program, artifact)
        self.vm.airdrop(self.payer.pubkey(), 100_000_000_000)

    def send(self, instructions, signers=(), error=None):
        tx = Transaction.new_signed_with_payer(instructions, self.payer.pubkey(),
                                              [self.payer, *signers], self.vm.latest_blockhash())
        size = len(bytes(tx))
        assert size <= 1232, size
        result = self.vm.send_transaction(tx)
        if isinstance(result, FailedTransactionMetadata):
            assert error and error in str(result.err()), (result.err(), result.meta().logs())
            return
        assert error is None, ("expected transaction failure", error)
        self.transactions.append((result.compute_units_consumed(), size, result.fee()))
        return result.compute_units_consumed(), size

    def call(self, data, accounts, *, signers=(), budget=None, error=None):
        ix = Instruction(self.program, data, accounts)
        instructions = [set_compute_unit_limit(budget), ix] if budget else [ix]
        return self.send(instructions, signers, error)

    def allocate(self, account, size, owner):
        create = create_account(dict(from_pubkey=self.payer.pubkey(), to_pubkey=account.pubkey(),
                                     lamports=self.vm.minimum_balance_for_rent_exemption(size),
                                     space=size, owner=owner))
        self.send([create], [account])

    def upload(self, payload):
        """Use real upgradeable-loader buffer writes. Application programs read the payload at 37."""
        buffer = Keypair()
        self.allocate(buffer, BUFFER_HEADER + len(payload), LOADER)
        authority = self.payer.pubkey()
        self.send([Instruction(LOADER, struct.pack("<I", 0), [meta(buffer.pubkey(), True), meta(authority)])])
        for offset in range(0, len(payload), 900):
            chunk = payload[offset:offset + 900]
            data = struct.pack("<IIQ", 1, offset, len(chunk)) + chunk
            self.send([Instruction(LOADER, data, [meta(buffer.pubkey(), True), meta(authority, signer=True)])])
        return buffer.pubkey()

    def read(self, address):
        return bytes(self.vm.get_account(address).data)
