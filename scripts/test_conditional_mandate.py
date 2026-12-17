"""Focused private tests for the ETH payer's one-projection mandate."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest
from types import SimpleNamespace
import struct

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "dreggference/web/ops"))
import conditional_mandate as m
import bonsai_eth as eth
from eth_account import Account
from eth_account.messages import encode_defunct


def verifier(body, request, response):
    return {"valid": True, "request_sha256": m.digest(request),
            "response_sha256": m.digest(response), "channel": body["channel"],
            "session": body["session"], "worker": body["worker"],
            "model_sha256": body["model_sha256"]}


class Mandate(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.payer = Account.create()
        self.worker = Account.create()
        self.price = 10**12
        owner = os.urandom(32)
        self.bank = eth.Escrow(dict(chain_id=31337, rpc="http://127.0.0.1:1",
                                    worker=self.worker.address, worker_owner=owner.hex(),
                                    p12="0x"+"11"*20, escrow="0x"+"22"*20,
                                    code_hash="0x"+"33"*32, unit_price=str(self.price)))
        scope, seed = os.urandom(32), os.urandom(32)
        expiry = int(time.time()) + 7200
        domain = eth.turbo(b"DRGPWDOM/1" + struct.pack("<QQQ", 4, 1, expiry) + owner + scope)
        words = [seed]
        for _ in range(4):
            words.insert(0, eth.turbo(b"DRGPW12\x01" + domain + words[0]))
        root = words[0]
        app = eth.turbo(b"DRGPAYW/v1" + root + domain)
        self.voucher = b"DTIK0001" + app + scope + struct.pack("<I", 1) + words[1]
        self.lease = eth.Lease(bytes.fromhex(self.payer.address[2:]).rjust(32, b"\0"),
                               4, expiry, scope, root, 0, False, False)
        self.channel = eth.digest(scope + root)
        self.directory = Path(self.tmp.name) / self.channel.hex()
        self.worker_directory = Path(self.tmp.name) / "worker" / self.channel.hex()
        self.worker_directory.mkdir(mode=0o700, parents=True)
        (self.worker_directory / "credit").write_bytes(self.channel + b"\0")
        qauth = bytearray(os.urandom(291))
        qauth[:32] = self.channel
        qauth[32:40] = (24).to_bytes(8, "little")
        self.qauth, self.query, self.ksk = bytes(qauth), os.urandom(451), os.urandom(81)
        self.request = m.request_wire(self.qauth, self.query, self.ksk)
        self.prefix = hashlib.sha256(b"checked preceding 23").hexdigest()
        self.session = os.urandom(32)
        self.worker_ed448 = os.urandom(57)
        self.mldsa44_pin = os.urandom(32)
        self.response = os.urandom(320)
        self.now = int(time.time())
        self.mandate = m.signed(self.payer, channel=self.channel.hex(),
                                payer=self.payer.address, worker=self.worker.address,
                                worker_ed448=self.worker_ed448.hex(),
                                mldsa44_pin=self.mldsa44_pin.hex(),
                                model_sha256=eth.bw.MODEL_SHA, session=self.session.hex(),
                                scope=scope.hex(), request=self.request, prefix_sha256=self.prefix,
                                voucher=self.voucher, tick=1, price=self.price,
                                max_ticks=self.lease.ticks, lease_expiry=self.lease.expiry,
                                deadline=self.now + 3600)

    def admit(self, **overrides):
        args = dict(channel=self.channel, lease=self.lease, owner=self.bank.owner,
                    bank=self.bank, request=self.request, prefix_sha256=self.prefix,
                    voucher=self.voucher, now=self.now, expected_session=self.session,
                    expected_model=bytes.fromhex(eth.bw.MODEL_SHA),
                    expected_worker_ed448=self.worker_ed448,
                    expected_mldsa44_pin=self.mldsa44_pin)
        args.update(overrides)
        return m.admit(self.directory, self.worker_directory,
                       self.mandate, args.pop("voucher"), **args)

    def test_fence_release_and_retry(self):
        self.admit()
        self.assertFalse(m.may_collect(self.worker_directory))
        self.assertFalse(eth._conditional_allows(
            self.worker_directory, self.lease, self.bank, 0))
        self.assertTrue(eth._conditional_allows(
            self.worker_directory, self.lease, self.bank, 1))
        with self.assertRaises(eth.Refused):
            eth._conditional_allows(
                self.worker_directory, self.lease._replace(expiry=self.lease.expiry + 1),
                self.bank, 1)
        self.assertNotIn(self.voucher.hex(), (self.worker_directory / "conditional.json").read_text())
        with self.assertRaises(m.Refused):
            m.release(self.directory)
        self.assertEqual(m.publish(self.directory, self.request, self.response, verifier), self.voucher)
        self.assertEqual(m.release(self.directory), self.voucher)
        self.assertEqual(m.publish(self.directory, self.request, self.response, verifier), self.voucher)
        self.assertFalse(m.may_collect(self.worker_directory))
        (self.worker_directory / "earned").write_bytes(self.voucher)
        (self.worker_directory / "credit").write_bytes(self.channel + b"\1")
        self.assertTrue(m.may_collect(self.worker_directory))

    def test_worker_rejects_forged_fence(self):
        self.admit()
        fence = self.worker_directory / "conditional.json"
        forged = json.loads(fence.read_bytes())
        forged["mandate"]["signature"] = "00" * 65
        m.atomic(fence, json.dumps(forged).encode())
        with self.assertRaises(eth.Refused):
            eth._conditional_allows(self.worker_directory, self.lease, self.bank, 1)

    def test_wrong_request_policy_voucher_and_signature(self):
        (self.worker_directory / "credit").write_bytes(self.channel + b"\1")
        with self.assertRaises(m.Refused):
            self.admit()
        (self.worker_directory / "credit").write_bytes(self.channel + b"\0")
        self.admit()
        other = m.request_wire(self.qauth, self.query[:-1] + bytes([self.query[-1] ^ 1]), self.ksk)
        with self.assertRaises(m.Refused):
            self.admit(request=other)
        prior = self.mandate
        changed = dict(prior["body"], tick=2)
        self.mandate = {"body": changed, "signature": Account.sign_message(
            encode_defunct(primitive=m.canonical(changed)), self.payer.key).signature.hex()}
        try:
            with self.assertRaises(m.Refused):
                self.admit()
        finally:
            self.mandate = prior
        with self.assertRaises(m.Refused):
            self.admit(voucher=self.voucher[:-1] + bytes([self.voucher[-1] ^ 1]))
        with self.assertRaises(m.Refused):
            self.admit(expected_model=os.urandom(32))
        with self.assertRaises(m.Refused):
            self.admit(lease=self.lease._replace(expiry=self.lease.expiry + 1))
        with self.assertRaises(m.Refused):
            self.admit(lease=self.lease._replace(ticks=8))
        with self.assertRaises(m.Refused):
            self.admit(expected_worker_ed448=os.urandom(57))
        with self.assertRaises(m.Refused):
            self.admit(expected_mldsa44_pin=os.urandom(32))
        with self.assertRaises(m.Refused):
            self.admit(now=self.now + 3600)
        with self.assertRaises(m.Refused):
            m.publish(self.directory, other, self.response, verifier)
        with self.assertRaises(m.Refused):
            m.publish(self.directory, self.request, self.response, lambda *a: dict(verifier(*a), worker="0x"+"00"*20))
        with self.assertRaises(m.Refused):
            m.release(self.directory)
        forged = json.loads(json.dumps(self.mandate))
        forged["body"]["price"] += 1
        with self.assertRaises(m.Refused):
            m.check_authority(forged, channel=self.channel, lease=self.lease,
                              owner=self.bank.owner, bank=self.bank, request=self.request,
                              prefix_sha256=self.prefix, voucher=self.voucher, now=self.now,
                              expected_session=self.session,
                              expected_model=bytes.fromhex(eth.bw.MODEL_SHA),
                              expected_worker_ed448=self.worker_ed448,
                              expected_mldsa44_pin=self.mldsa44_pin)

    def test_crash_each_side_of_publication(self):
        for cut in ("response.bin", "released.json"):
            with self.subTest(cut=cut):
                root = Path(tempfile.mkdtemp(dir=self.tmp.name))
                path = root / self.channel.hex()
                self.directory = path
                self.worker_directory = root / "worker" / self.channel.hex()
                self.worker_directory.mkdir(mode=0o700, parents=True)
                (self.worker_directory / "credit").write_bytes(self.channel + b"\0")
                self.admit()
                (path / "request.tmp").write_bytes(self.request)
                (path / "reply.tmp").write_bytes(self.response)
                result = subprocess.run([sys.executable, "-I", __file__, "cut", str(path), cut],
                                        stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                self.assertEqual(result.returncode, 71, result.stderr.decode()[:400])
                self.assertTrue((path / "response.bin").exists())
                self.assertEqual((path / "released.json").exists(), cut == "released.json")
                self.assertFalse(m.may_collect(self.worker_directory))
                if cut == "response.bin":
                    with self.assertRaises(m.Refused):
                        m.release(path)
                else:
                    self.assertEqual(m.release(path), self.voucher)
                self.assertEqual(m.publish(path, self.request, self.response, verifier), self.voucher)
                self.assertEqual(m.release(path), self.voucher)
                self.assertEqual((path / "response.bin").read_bytes(), self.response)


def child(path, cut):
    original = m.implementation.atomic
    def stop_on_record(target, data):
        original(target, data)
        if target.name == cut:
            os._exit(71)
    m.implementation.atomic = stop_on_record
    m.publish(path, (path / "request.tmp").read_bytes(),
              (path / "reply.tmp").read_bytes(), verifier)
    raise RuntimeError("did not reach cut")


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "cut":
        child(Path(sys.argv[2]), sys.argv[3])
    else:
        unittest.main()
