#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.10"
# dependencies = ["solders==0.29.0"]
# ///
"""Provision an independent Devnet D12 pool and its four SBF verifier keys.

Run with uv. Dry run by default. No signer is read unless --apply is supplied.
Only the fixed Solana Devnet deployment is supported. Re-run with the same
role to resume from the confirmed prefix. Fees on failed writes count against
the per-run lamport ceiling. No pool, account or key is ever closed. Import
the empty pool into dreggfi-devnetd and bind the keys before admitting users.
"""
import argparse
import base64
import gzip
import hashlib
import http.client
import json
import struct
import sys
import time
from pathlib import Path
from urllib.parse import quote

from solders.account import Account
from solders.compute_budget import set_compute_unit_limit
from solders.hash import Hash
from solders.instruction import AccountMeta, Instruction
from solders.litesvm import LiteSVM
from solders.message import Message, MessageV1, TransactionConfig
from solders.pubkey import Pubkey
from solders.signature import Signature
from solders.system_program import ID as SYSTEM
from solders.transaction import VersionedTransaction
from solders.transaction_metadata import FailedTransactionMetadata

GENESIS = Pubkey.from_string("EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG")
PROGRAM = Pubkey.from_string("4wrNLFWSEBbQPbPRT6rJYJnd7aULW8V62YgtTBh9UW4a")
CORE_SHA256 = "e8de8b4d62c0656b5809c681dc00d1dd749e0e5f8efc2f666a945dcfb9b1cc4c"
VERIFIER = Pubkey.from_string("BjY7RhDXchJM1QKXgnzjV3WWU14EgBDBf9j9ubmTZ1PS")
VERIFIER_LEN = 2_037_328
VERIFIER_SHA256 = "9ba6096c6d62187f3947a7e2e899561ed73f33cf1f31d4c5e59192e895c2bca3"
WRITER = Pubkey.from_string("B1HbyyXjJoh2xmh3VjBAnUBwHtn1kUwNkU9Ma5S9tsmY")
LOADER = Pubkey.from_string("BPFLoaderUpgradeab1e11111111111111111111111")
CONFIG = Pubkey.find_program_address([b"config"], PROGRAM)[0]
POOL_ID = hashlib.sha256(b"DreggFi/Devnet/workshop/2026-12-15/D12/SBF/v1").digest()
POOL, BUMP = Pubkey.find_program_address([b"drgpool5", POOL_ID], PROGRAM)
# Output of scripts/fi-pool-preflight.mjs, in opcode 96 order. Every digest
# is checked by executing OP_FREEZE_VK on the actual deployment in LiteSVM.
ROLES = {
    "spend": ("pool5_spend_d12", 0xF3, "6ed8efa2c150572787070485e484a5801a73d473502b6bebf3b0d6386d8b82d1"),
    "fill": ("coreceipt_fill_d12", 0xF1, "9ad559dd5ef6031692a7c9d648092ccd3d5e610f9d3035eb0a227df42ab2e16b"),
    "payword": ("pool5_payword_d12_s16", 0xF4, "aec13b76f22bd2def69b255296540486b7cba8486d6e2242dd02ed4e7a04a3c6"),
    "joinsplit": ("pool5_joinsplit_d12", 0xF2, "17bde09e12a441d03a1390acadcbd5f75397de3ad0b0f03f771ffcfc17c6d43d"),
}
ARTIFACTS = Path(__file__).resolve().parents[1] / "dreggference/crates/dreggference-wire/artifacts"
WRITER_META = AccountMeta(WRITER, True, True)
SYSTEM_META = AccountMeta(SYSTEM, False, False)
FEE = 5_000
V1 = TransactionConfig(compute_unit_limit=1_400_000, loaded_accounts_data_size_limit=64 << 20)
B64 = {"encoding": "base64", "commitment": "confirmed"}


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def encode(data):
    return base64.b64encode(bytes(data)).decode()


def unpack(account, owner, size=None):
    check(account and account["owner"] == str(owner) and not account["executable"], "wrong account or owner")
    data = base64.b64decode(account["data"][0], validate=True)
    check(size is None or len(data) == size, "wrong account size")
    return data


def verifier_elf(data):
    # The loader may reserve additional zero-filled bytes for future upgrades.
    elf = data[:VERIFIER_LEN]
    check(not any(data[VERIFIER_LEN:]) and hashlib.sha256(elf).hexdigest() == VERIFIER_SHA256,
          "unexpected verifier executable, review the build and deployment")
    return elf


def program_data_address(program):
    return Pubkey.find_program_address([bytes(program)], LOADER)[0]


def checked_program(program, executable, account):
    address = program_data_address(program)
    check(executable and executable["executable"] and executable["owner"] == str(LOADER)
          and base64.b64decode(executable["data"][0], validate=True) == struct.pack("<I", 2) + bytes(address),
          f"wrong loader or ProgramData link for {program}")
    data = unpack(account, LOADER)
    check(data[:4] == struct.pack("<I", 3) and data[12:45] == b"\x01" + bytes(WRITER),
          f"unexpected ProgramData or upgrade authority for {program}")
    if program == VERIFIER:
        return verifier_elf(data[45:])
    check(program == PROGRAM and hashlib.sha256(data[45:]).hexdigest() == CORE_SHA256,
          "unexpected core executable")
    return data[45:]


def check_deployment(rpc):
    # Both loader links, both executable byte strings and the config authority
    # must belong to the same bank before we quote or request a signer.
    keys = [CONFIG, PROGRAM, program_data_address(PROGRAM), VERIFIER, program_data_address(VERIFIER)]
    reply = rpc.call("getMultipleAccounts", list(map(str, keys)), dict(B64, minContextSlot=rpc.slot))
    rpc.slot = max(rpc.slot, reply["context"]["slot"])
    config, core, core_data, verifier, verifier_data = reply["value"]
    cfg = unpack(config, PROGRAM, 174)
    check(cfg[:40] == b"DRGCONF5" + bytes(WRITER), "config authority mismatch")
    checked_program(PROGRAM, core, core_data)
    return checked_program(VERIFIER, verifier, verifier_data)


class Devnet:
    def __init__(self, ceiling, helius):
        self.conn = http.client.HTTPSConnection("devnet.helius-rpc.com" if helius else "api.devnet.solana.com", timeout=20)
        self.path = "/"
        if helius:
            self.path += "?api-key=" + quote((Path.home() / ".helius-key").read_text().strip(), safe="")
        self.interval = 0.12 if helius else 0.27
        self.ceiling = ceiling
        self.reserved = 0
        self.signer = None
        self.last_send = 0
        self.submitted = set()
        self.slot = 0
        check(self.call("getGenesisHash") == str(GENESIS), "not Devnet")

    def call(self, method, *params):
        req = json.dumps(dict(jsonrpc="2.0", method=method, params=params, id=1))
        for attempt in range(5):
            try:
                self.conn.request("POST", self.path, req, {"Content-Type": "application/json"})
                reply = self.conn.getresponse()
                raw = reply.read()
                if reply.status == 200:
                    data = json.loads(raw)
                    if "result" in data:
                        return data["result"]
                    code = data.get("error", {}).get("code")
                    # A lagging RPC behind a load balancer may be behind
                    # our last confirmation or the latest blockhash slot.
                    check(code in (-32016, -32005, -32429, 429), f"{method} failed, RPC code {code}")
                else:
                    check(reply.status in (429, 502, 503, 504), f"{method} HTTP {reply.status}")
            except (OSError, http.client.HTTPException):
                self.conn.close()
            # For sendTransaction only the identical signed bytes can be retried.
            time.sleep(2 ** attempt)
        raise RuntimeError(f"{method} unavailable, resume later")

    def account(self, key, header=False):
        opts = dict(B64, minContextSlot=self.slot)
        if header:
            opts["dataSlice"] = dict(offset=0, length=84)
        reply = self.call("getAccountInfo", str(key), opts)
        self.slot = max(self.slot, reply["context"]["slot"])
        return reply["value"]

    def blockhash(self):
        reply = self.call("getLatestBlockhash", {"commitment": "confirmed", "minContextSlot": self.slot})
        self.slot = max(self.slot, reply["context"]["slot"])
        return Hash.from_string(reply["value"]["blockhash"])

    def simulate(self, instructions, rent):
        tx = transaction(instructions, self.blockhash())
        report = self.call("simulateTransaction", encode(tx), dict(B64, sigVerify=False, minContextSlot=self.slot))["value"]
        check(not report["err"], f"simulation failed: {report['err']}, {report['logs']}")
        check(report["fee"] == FEE and report["preBalances"][0] - report["postBalances"][0] == rent + FEE,
              "simulated cost differs from quote")
        print(f"  unsigned simulation {len(bytes(tx))} bytes, {report['unitsConsumed']} CU, debit {rent + FEE}")

    def send(self, instructions, blockhash, rent=0, confirm=True):
        check(self.signer and self.reserved + FEE + rent <= self.ceiling,
              "spending ceiling reached, resume with a new quote")
        # Consecutive freeze passes have identical instructions. The signature
        # of an earlier pass cannot serve as confirmation of the next pass.
        for _ in range(12):
            message_hash = MessageV1.try_compile(WRITER, instructions, blockhash, V1).hash()
            if message_hash not in self.submitted:
                break
            time.sleep(0.3)
            blockhash = self.blockhash()
        else:
            raise RuntimeError("recent blockhash did not advance, resume later")
        self.submitted.add(message_hash)
        self.reserved += FEE + rent
        tx = transaction(instructions, blockhash, self.signer)
        time.sleep(max(0, self.last_send + self.interval - time.monotonic()))
        self.last_send = time.monotonic()
        signature = str(tx.signatures[0])
        try:
            returned = self.call("sendTransaction", encode(tx), dict(encoding="base64",
                                 maxRetries=3 if confirm else 0, minContextSlot=self.slot,
                                 skipPreflight=not confirm, preflightCommitment="confirmed"))
        except RuntimeError:
            # An accepted first request can lose its reply. A resubmission
            # may report AlreadyProcessed. Check the original signature.
            if not self.call("getSignatureStatuses", [signature])["value"][0]:
                raise
        else:
            check(returned == signature, "wrong signature returned")
        if confirm:
            for _ in range(60):
                time.sleep(0.5)
                status = self.call("getSignatureStatuses", [signature])["value"][0]
                if status and status["confirmationStatus"] in ("confirmed", "finalized"):
                    check(not status["err"], f"{signature} failed: {status['err']}")
                    self.slot = max(self.slot, status["slot"])
                    print(f"  confirmed {signature}", flush=True)
                    return
            raise RuntimeError(f"confirmation timeout {signature}, recheck and resume")


def transaction(instructions, blockhash, signer=None):
    msg = MessageV1.try_compile(WRITER, instructions, blockhash, V1)
    tx = VersionedTransaction(msg, [signer]) if signer else VersionedTransaction.populate(msg, [Signature.default()])
    check(len(bytes(tx)) <= 4096, "oversized v1 packet")
    return tx


class Registration:
    def __init__(self, role, directory):
        self.role = role
        filename, slot, digest = ROLES[role]
        self.digest = bytes.fromhex(digest)
        self.salt = bytes([slot]) * 32
        self.key = Pubkey.find_program_address([b"pq-wprg-vk", bytes(WRITER), self.salt], VERIFIER)[0]
        self.metas = [WRITER_META, AccountMeta(self.key, False, True)]
        raw = gzip.decompress((directory / (filename + ".wprg.gz")).read_bytes())
        self.payload = struct.pack("<I", len(raw)) + raw + bytes(4)
        self.size = len(self.payload)
        self.freeze = Instruction(VERIFIER, b"\x02", self.metas)
        self.rent = 0
        self.initial = False
        self.written = 0
        self.frozen = False
        self.resume_header = None

    def state(self, rpc, header=False):
        account = rpc.account(self.key, header)
        if not account:
            check(not header and not self.written, f"{self.role} missing registration after confirmation")
            self.initial = True
            self.rent = rpc.call("getMinimumBalanceForRentExemption", self.size + 84)
            return
        data = unpack(account, VERIFIER)
        check(len(data) == (84 if header else account["space"]) and len(data) >= 84,
              f"{self.role} truncated registration")
        total, cursor = struct.unpack_from("<II", data, 76)
        check(data[:40] == b"WPRGVK01" + bytes(WRITER) and total == self.size and data[72] in (0, 1, 4, 5)
              and (data[72] == 0 or cursor == self.size)
              and self.written <= cursor <= self.size and 84 + cursor <= account["space"] <= self.size + 84,
              f"{self.role} invalid registration")
        if not header:
            check(data[84:84 + cursor] == self.payload[:cursor], f"{self.role} incompatible prefix")
            if cursor == self.size and data[72] != 1:
                self.resume_header = data[:84]
        self.initial, self.written, self.frozen = False, cursor, data[72] == 1
        self.rent = 0
        if self.frozen:
            check(cursor == self.size and data[40:72] == self.digest, f"{self.role} wrong frozen digest")

    def probe(self, vm):
        # Seed the exact post-upload header. A complete replay of the actual
        # freeze passes catches old executables with an oversized Keccak call.
        head = self.resume_header or (
            b"WPRGVK01" + bytes(WRITER) + bytes(36) + struct.pack("<II", self.size, self.size))
        vm.set_account(self.key, Account(40_000_000_000, head + self.payload, VERIFIER))
        msg = Message.new_with_blockhash([set_compute_unit_limit(1_400_000), self.freeze], WRITER, vm.latest_blockhash())
        tx = VersionedTransaction.populate(msg, [Signature.default()])
        for step in range(1, 33):
            result = vm.send_transaction(tx)
            check(not isinstance(result, FailedTransactionMetadata), f"{self.role} freeze {step} failed: {result}")
            head = vm.get_account(self.key).data[:84]
            if head[72] == 1:
                check(head[40:72] == self.digest, f"{self.role} verifier computed wrong digest")
                return step
        raise RuntimeError("freeze did not finish")

    def packet(self, cursor):
        # OP_INIT_VK + one write fits exactly 3799 B. Ordinary writes fit
        # 3800 + 64. Match dsig-solana-wire::packets with no pure grows.
        ixs = []
        if self.initial and cursor == 0:
            ixs.append(Instruction(VERIFIER, b"\0" + self.salt + struct.pack("<I", self.size),
                                   self.metas + [SYSTEM_META]))
        cap = 3799 if ixs else 3864
        last = self.size - cursor <= cap - 7
        end = min(cursor + cap, self.size if last else self.size - 1)
        for start in range(cursor, end, 3800):
            data = b"\1" + struct.pack("<I", start) + self.payload[start:min(end, start + 3800)]
            ixs.append(Instruction(VERIFIER, data, self.metas))
        if last:
            ixs.append(self.freeze)
        return ixs, end

    def quote(self, rpc, vm):
        self.state(rpc)
        print(f"{self.role} {self.key} payload {self.size}, cursor {self.written}, frozen {self.frozen}, rent {self.rent}")
        steps = self.probe(vm)
        if self.frozen:
            return 0
        cursor = self.written
        if cursor == self.size:
            rpc.simulate([self.freeze], 0)
        packets = 0
        while cursor < self.size:
            instructions, cursor = self.packet(cursor)
            if packets == 0:
                rpc.simulate(instructions, self.rent)
            packets += 1
        count = packets + steps - int(packets > 0)
        quote = self.rent + FEE * count
        print(f"  {packets} write packets, {steps} freeze passes, at most {count} successful transactions, {quote} lamports")
        return quote

    def apply(self, rpc):
        # A prior invocation may have committed its initialization, or more
        # bytes, while another key was in flight. Compare its full prefix.
        if not self.frozen:
            self.state(rpc)
        if self.frozen:
            return
        if self.initial:
            instructions, end = self.packet(0)
            try:
                rpc.send(instructions, rpc.blockhash(), self.rent)
            except RuntimeError:
                self.state(rpc)
                if self.initial or self.written < end:
                    raise
            else:
                self.state(rpc)
                check(not self.initial and self.written >= end, "confirmed initialization missing its first write")
        remaining = (self.size - self.written + 3863) // 3864
        attempts = remaining * 3 + 16
        window = 5
        while self.written < self.size:
            before = cursor = self.written
            blockhash = rpc.blockhash()
            for _ in range(window):
                check(attempts > 0, f"{self.role} too many lost writes, review RPC and resume")
                attempts -= 1
                instructions, cursor = self.packet(cursor)
                rpc.send(instructions, blockhash, confirm=False)
                if cursor == self.size:
                    break
            unchanged = 0
            prior = before
            for _ in range(6):
                time.sleep(0.35)
                self.state(rpc, header=True)
                if self.written >= cursor:
                    break
                unchanged = unchanged + 1 if self.written == prior else 0
                if self.written > before and unchanged >= 2:
                    break
                prior = self.written
            if self.written == before:
                try:
                    rpc.send(self.packet(before)[0], rpc.blockhash())
                except RuntimeError:
                    self.state(rpc, header=True)
                    if self.written == before:
                        raise
                else:
                    self.state(rpc, header=True)
                    check(self.written > before, "confirmed a write without progress")
            window = min(10, window + 1) if self.written >= cursor else max(2, window // 2)
            print(f"{self.role} {self.written}/{self.size} reserved {rpc.reserved}", flush=True)
        for _ in range(32):
            if self.frozen:
                self.state(rpc)
                print(f"{self.role} frozen and checked at {self.key}", flush=True)
                return
            rpc.send([self.freeze], rpc.blockhash())
            self.state(rpc, header=True)
        raise RuntimeError("freeze did not finish")


def pool(rpc, apply=False):
    pins = b"".join(bytes.fromhex(role[2]) for role in ROLES.values())
    body = POOL_ID + bytes(GENESIS) + bytes(VERIFIER) + pins
    ix = Instruction(PROGRAM, b"\x60" + body + bytes([12, 1]), [
        WRITER_META, AccountMeta(CONFIG, False, False), AccountMeta(POOL, False, True), SYSTEM_META])
    account = rpc.account(POOL)
    if account is None:
        rent = rpc.call("getMinimumBalanceForRentExemption", 10096)
        print(f"pool {POOL} rent {rent}")
        rpc.simulate([ix], rent)
        if not apply:
            return rent + FEE
        try:
            rpc.send([ix], rpc.blockhash(), rent)
        except RuntimeError:
            account = rpc.account(POOL)
            if account is None:
                raise
        else:
            account = rpc.account(POOL)
    data = unpack(account, PROGRAM, 10096)
    check(data[:236] == b"DRGPOOL5" + body + bytes([12, BUMP, 1, 0]), "wrong pool parameters")
    print(f"verified pool {POOL}, leaves {struct.unpack_from('<I', data, 236)[0]}")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=["all", "pool", *ROLES], default="all")
    parser.add_argument("--artifacts", type=Path, default=ARTIFACTS)
    parser.add_argument("--helius", action="store_true", help="use ~/.helius-key for Devnet RPC")
    parser.add_argument("--candidate", type=Path, help="dry run the freeze passes using this local verifier build")
    parser.add_argument("--apply", action="store_true")
    parser.add_argument("--keypair", type=Path)
    parser.add_argument("--max-lamports", type=int)
    args = parser.parse_args()
    if args.apply:
        check(args.keypair and args.max_lamports and not args.candidate, "apply requires keypair, ceiling and deployed verifier")
    else:
        check(not args.keypair and not args.max_lamports, "dry runs take no signer or fee limit")

    rpc = Devnet(args.max_lamports, args.helius)
    elf = check_deployment(rpc)
    print(f"authority {WRITER}, pool ID {POOL_ID.hex()}, loader pins checked at slot {rpc.slot}")
    if args.candidate:
        elf = args.candidate.read_bytes()
    print("candidate" if args.candidate else "deployed", "verifier SHA256", hashlib.sha256(elf).hexdigest())
    vm = LiteSVM().with_sigverify(False).with_transaction_history(0)
    vm.add_program(VERIFIER, elf)
    vm.set_account(WRITER, Account(100_000_000_000, b"", SYSTEM))
    include_pool = args.only in ("all", "pool")
    total = pool(rpc) if include_pool else 0
    registrations = []
    for role in ROLES:
        if include_pool or role == args.only:
            reg = Registration(role, args.artifacts)
            if args.only == "pool":
                reg.probe(vm)
            else:
                total += reg.quote(rpc, vm)
                registrations.append(reg)
    balance = rpc.call("getBalance", str(WRITER), {"commitment": "confirmed"})["value"]
    print(f"estimated lamports {total}, balance {balance}, including 5000 per signature, excluding retries", flush=True)
    if args.apply and total:
        rpc.ceiling = min(args.max_lamports, balance)
        check(total <= rpc.ceiling, "insufficient budget or balance")
        from solders.keypair import Keypair
        try:
            rpc.signer = Keypair.from_bytes(bytes(json.loads(args.keypair.read_bytes())))
        except Exception:
            raise RuntimeError("invalid keypair file") from None
        check(rpc.signer.pubkey() == WRITER, "wrong signing authority")
        for reg in registrations:
            if not reg.frozen:
                check_deployment(rpc)
            reg.apply(rpc)
        if include_pool:
            check_deployment(rpc)
            pool(rpc, apply=True)
        print("lamports reserved including retries", rpc.reserved)


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        sys.exit(str(exc))
