"""One paid ETH projection authorized before the ciphertext request is forwarded.

The payer signs an EIP-191 mandate. The deputy keeps the exact DTIK preimage
and publishes the verified response before releasing it. The supplied
`verify_response` is a trusted host boundary. It must authenticate QAUTH,
worker signatures and independent arithmetic replay, not trust self-reported
JSON. The ordinary ETH escrow is unchanged.
"""
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import struct
import subprocess
import stat
import tempfile
from contextlib import contextmanager

from eth_account import Account
from eth_account.messages import encode_defunct

DOMAIN = "DWW/ETH/CONDITIONAL-PROJECTION/v1"
REQUEST_DOMAIN = b"DWW/R1/REQUEST/v1"
FIELDS = frozenset({"domain", "channel", "payer", "worker", "worker_ed448",
                    "mldsa44_pin", "model_sha256", "session",
                    "scope", "request_sha256", "prefix_sha256", "voucher_sha256", "tick",
                    "price", "max_ticks", "lease_expiry", "deadline", "descriptor_sha256"})


class Refused(Exception):
    pass


def require(test):
    if not test:
        raise Refused


def digest(data):
    return sha256(data).hexdigest()


def request_wire(qauth_wire, query_wire, ksk_wire):
    """The exact authenticated request identity shared with the replay host."""
    parts = (qauth_wire, query_wire, ksk_wire)
    require(all(type(part) is bytes and 0 < len(part) <= 1 << 20 for part in parts))
    return REQUEST_DOMAIN + b"".join(struct.pack("<I", len(part)) + part for part in parts)


def request_tick(wire, channel):
    """Parse one canonical R1 request before granting cumulative payment."""
    require(type(wire) is bytes and wire.startswith(REQUEST_DOMAIN))
    pos = len(REQUEST_DOMAIN)
    parts = []
    for _ in range(3):
        require(pos + 4 <= len(wire))
        size, = struct.unpack_from("<I", wire, pos)
        pos += 4
        require(0 < size <= 1 << 20 and pos + size <= len(wire))
        parts.append(wire[pos:pos + size])
        pos += size
    require(pos == len(wire) and len(parts[0]) == 291)
    qauth = parts[0]
    require(qauth[:32] == channel)
    seq, = struct.unpack_from("<Q", qauth, 32)
    require(seq in (24, 48, 72, 96))
    return seq // 24


def hex_fixed(value, size):
    require(type(value) is str and len(value) == size * 2)
    try:
        bytes.fromhex(value)
    except ValueError:
        raise Refused from None
    return value.lower()


def hex32(value):
    return hex_fixed(value, 32)


def canonical(body):
    require(type(body) is dict and body.keys() == FIELDS)
    require(body["domain"] == DOMAIN)
    for name in FIELDS - {"domain", "tick", "price", "max_ticks", "lease_expiry", "deadline",
                          "payer", "worker", "worker_ed448"}:
        hex32(body[name])
    hex_fixed(body["worker_ed448"], 57)
    for name in ("payer", "worker"):
        require(type(body[name]) is str and len(body[name]) == 42)
        try:
            int(body[name][2:], 16)
        except ValueError:
            raise Refused from None
        require(body[name].startswith("0x") and body[name] == body[name].lower())
    for name in ("tick", "price", "max_ticks", "lease_expiry", "deadline"):
        require(type(body[name]) is int and 0 < body[name] < 2**64)
    return json.dumps(body, sort_keys=True, separators=(",", ":")).encode()


def signed(account, *, channel, payer, worker, worker_ed448, mldsa44_pin,
           model_sha256, session, scope,
           request, prefix_sha256, voucher, tick, price, max_ticks, lease_expiry, deadline,
           descriptor_sha256=None):
    require(tick == request_tick(request, bytes.fromhex(hex32(channel))))
    body = dict(domain=DOMAIN, channel=hex32(channel), payer=payer.lower(),
                worker=worker.lower(), worker_ed448=hex_fixed(worker_ed448, 57),
                mldsa44_pin=hex32(mldsa44_pin), model_sha256=hex32(model_sha256),
                session=hex32(session), scope=hex32(scope),
                request_sha256=digest(request), prefix_sha256=hex32(prefix_sha256),
                voucher_sha256=digest(voucher), tick=tick, price=price,
                max_ticks=max_ticks, lease_expiry=lease_expiry,
                deadline=deadline,
                descriptor_sha256=hex32(descriptor_sha256) if descriptor_sha256 else "00" * 32)
    wire = canonical(body)
    require(account.address.lower() == body["payer"])
    signature = Account.sign_message(encode_defunct(primitive=wire), account.key).signature.hex()
    return {"body": body, "signature": signature}


def check_authority(mandate, *, channel, lease, owner, bank, request, prefix_sha256, voucher,
                    now, expected_session, expected_model, expected_worker_ed448,
                    expected_mldsa44_pin, settled_retry=False):
    require(type(mandate) is dict and mandate.keys() == {"body", "signature"})
    body = mandate["body"]
    message = encode_defunct(primitive=canonical(body))
    try:
        recovered = Account.recover_message(message, signature=bytes.fromhex(mandate["signature"]))
    except (ValueError, TypeError):
        raise Refused from None
    require(recovered.lower() == body["payer"])
    require(body["worker"] == bank.signer.lower())
    require(type(channel) is bytes and len(channel) == 32 and body["channel"] == channel.hex())
    from Crypto.Hash import keccak
    h = keccak.new(digest_bits=256, data=lease.scope + lease.root).digest()
    require(h == channel and body["scope"] == lease.scope.hex())
    require(body["model_sha256"] == expected_model.hex() and body["session"] == expected_session.hex())
    require(type(expected_worker_ed448) is bytes and len(expected_worker_ed448) == 57
            and body["worker_ed448"] == expected_worker_ed448.hex())
    require(type(expected_mldsa44_pin) is bytes and len(expected_mldsa44_pin) == 32
            and body["mldsa44_pin"] == expected_mldsa44_pin.hex())
    require(body["price"] == bank.price and body["tick"] <= lease.ticks
            and body["max_ticks"] == lease.ticks
            and body["lease_expiry"] == lease.expiry)
    require(body["deadline"] <= lease.expiry)
    if settled_retry:
        require(lease.closed and lease.paid == body["tick"])
    else:
        require(not lease.closed and not lease.refunded and lease.paid == 0
                and now < body["deadline"])
    require(body["request_sha256"] == digest(request) and body["prefix_sha256"] == prefix_sha256)
    require(body["tick"] == request_tick(request, channel))
    require(body["voucher_sha256"] == digest(voucher))
    require(lease.payer[12:] == bytes.fromhex(body["payer"][2:]))
    lease.verify(voucher, body["tick"], owner)
    return body


def sync(directory):
    fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def atomic(path, data):
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".conditional-", delete=False) as tmp:
        temp = Path(tmp.name)
        try:
            os.fchmod(tmp.fileno(), 0o600)
            tmp.write(data)
            tmp.flush()
            os.fsync(tmp.fileno())
            os.replace(temp, path)
            sync(path.parent)
        finally:
            temp.unlink(missing_ok=True)


@contextmanager
def locked(directory):
    directory.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        yield
    finally:
        os.close(fd)


def read_json(path):
    try:
        with path.open("rb") as file:
            raw = file.read(4097)
    except FileNotFoundError:
        raise Refused from None
    require(len(raw) <= 4096)
    try:
        return json.loads(raw)
    except (TypeError, ValueError):
        raise Refused from None


def admit(directory, worker_directory, mandate, voucher, *, channel, lease, owner, bank, request,
          prefix_sha256, now, expected_session, expected_model,
          expected_worker_ed448, expected_mldsa44_pin):
    """Publish deputy custody first, worker fence second, before forwarding."""
    require(directory.name == channel.hex())
    require(worker_directory.name == channel.hex() and directory != worker_directory)
    body = check_authority(mandate, channel=channel, lease=lease, owner=owner, bank=bank,
                           request=request, prefix_sha256=prefix_sha256,
                           voucher=voucher, now=now,
                           expected_session=expected_session,
                           expected_model=expected_model,
                           expected_worker_ed448=expected_worker_ed448,
                           expected_mldsa44_pin=expected_mldsa44_pin)
    require((worker_directory / "credit").read_bytes()
            == channel + bytes([body["tick"] - 1]))
    with locked(directory):
        path = directory / "mandate.json"
        if path.exists():
            require(read_json(path) == {"mandate": mandate, "voucher": voucher.hex()})
        else:
            atomic(path, canonical_record(mandate, voucher))
    with locked(worker_directory):
        fence = worker_directory / "conditional.json"
        record = {"mandate": mandate}
        if fence.exists():
            require(read_json(fence) == record)
        else:
            # Worker cannot see the voucher. The caller forwards the request
            # only after this file and its directory have reached storage.
            atomic(fence, json.dumps(record, sort_keys=True, separators=(",", ":")).encode())
    return body


def canonical_record(mandate, voucher):
    return json.dumps({"mandate": mandate, "voucher": voucher.hex()}, sort_keys=True,
                      separators=(",", ":")).encode()


def credited(worker_directory, body):
    """The worker's own earned/credit pair establishes the paid cursor."""
    channel = bytes.fromhex(body["channel"])
    try:
        credit = (worker_directory / "credit").read_bytes()
        earned = (worker_directory / "earned").read_bytes()
    except FileNotFoundError:
        return False
    return (len(credit) == 33 and credit[:32] == channel
            and credit[32] >= body["tick"]
            and len(earned) == 108 and earned[:8] == b"DTIK0001"
            and int.from_bytes(earned[72:76], "little") == credit[32])


def may_collect(worker_directory):
    """A supervisor calls this under its job lock before claim selection."""
    with locked(worker_directory):
        path = worker_directory / "conditional.json"
        if not path.exists():
            return True
        body = read_json(path)["mandate"]["body"]
        return credited(worker_directory, body)


def publish(directory, request, response, verify_response):
    """Publish exact bytes. A false/uncertain verifier answer never releases.

    `verify_response` receives the entire original mandate body and wire bytes.
    It must return a report with the authenticated request and response digests,
    channel, session and worker identity. It may raise after external work.
    """
    with locked(directory):
        journal = read_json(directory / "mandate.json")
        body = journal["mandate"]["body"]
        require(digest(request) == body["request_sha256"])
        report = verify_response(body, request, response)
        require(type(report) is dict and report.keys() == {
            "valid", "request_sha256", "response_sha256", "channel", "session", "worker", "model_sha256"})
        require(report == {"valid": True, "request_sha256": digest(request),
                           "response_sha256": digest(response), "channel": body["channel"],
                           "session": body["session"], "worker": body["worker"],
                           "model_sha256": body["model_sha256"]})
        output = directory / "response.bin"
        if output.exists():
            require(output.read_bytes() == response)
        else:
            atomic(output, response)
        released = directory / "released.json"
        outcome = {"mandate_sha256": digest(canonical(body)), "response_sha256": digest(response),
                   "voucher_sha256": body["voucher_sha256"]}
        if released.exists():
            require(read_json(released) == outcome)
        else:
            atomic(released, json.dumps(outcome, sort_keys=True, separators=(",", ":")).encode())
    return release(directory)


def release(directory):
    with locked(directory):
        journal = read_json(directory / "mandate.json")
        body = journal["mandate"]["body"]
        outcome = read_json(directory / "released.json")
        response = (directory / "response.bin").read_bytes()
        require(outcome == {"mandate_sha256": digest(canonical(body)),
                            "response_sha256": digest(response),
                            "voucher_sha256": body["voucher_sha256"]})
        voucher = bytes.fromhex(journal["voucher"])
        require(digest(voucher) == body["voucher_sha256"])
        return voucher


# A designated ingress witness signs when it observes the reply. The payer
# chooses this witness before dispatch by signing SHA256(public key) in the
# mandate's descriptor_sha256 field. Its clock is a trust assumption.
from Crypto.Signature import eddsa

OBSERVATION_DOMAIN = b"DWW/ETH/CONDITIONAL-OBSERVATION/v1"
OBSERVER_FUTURE_TOLERANCE = 60


def observation_message(channel, request_digest, response_digest, observed_slot):
    require(all(type(x) is bytes and len(x) == 32
                for x in (channel, request_digest, response_digest)))
    require(type(observed_slot) is int and 0 < observed_slot < 2**64)
    return (OBSERVATION_DOMAIN + channel + request_digest
            + response_digest + observed_slot.to_bytes(8, "little"))


def sign_observation(observer_seed, channel, request_digest, response, observed_slot):
    require(type(observer_seed) is bytes and len(observer_seed) == 57)
    key = eddsa.import_private_key(observer_seed)
    public = key.public_key().export_key(format="raw")
    response_digest = sha256(response).digest()
    message = observation_message(channel, request_digest, response_digest, observed_slot)
    signature = eddsa.new(key, "rfc8032", context=b"DWW/conditional-observer/v1").sign(message)
    return {"observer_ed448": public.hex(), "channel": channel.hex(),
            "request_sha256": request_digest.hex(),
            "response_sha256": response_digest.hex(), "observed_slot": observed_slot,
            "signature": signature.hex()}


def verify_observation(mandate_body, observation, response, *, now, expiry):
    require(type(observation) is dict and observation.keys() == {
        "observer_ed448", "channel", "request_sha256", "response_sha256",
        "observed_slot", "signature"})
    key = bytes.fromhex(hex_fixed(observation["observer_ed448"], 57))
    require(mandate_body["descriptor_sha256"] == sha256(key).hexdigest()
            and mandate_body["channel"] == observation["channel"]
            and mandate_body["request_sha256"] == observation["request_sha256"]
            and observation["response_sha256"] == digest(response))
    slot = observation["observed_slot"]
    require(type(slot) is int and 0 < slot <= now + OBSERVER_FUTURE_TOLERANCE
            and slot < expiry)
    signature = bytes.fromhex(observation["signature"])
    require(len(signature) == 114)
    message = observation_message(bytes.fromhex(observation["channel"]),
                                  bytes.fromhex(observation["request_sha256"]),
                                  bytes.fromhex(observation["response_sha256"]), slot)
    try:
        eddsa.new(eddsa.import_public_key(key), "rfc8032",
                  context=b"DWW/conditional-observer/v1").verify(message, signature)
    except ValueError:
        raise Refused from None
    return slot

def bounded_json(path, limit):
    with Path(path).open("rb") as f:
        raw = f.read(limit + 1)
    require(len(raw) <= limit)
    try:
        return json.loads(raw)
    except (ValueError, RecursionError):
        raise Refused from None


def retain_evidence(custody, request, receipt, observation):
    """Keep the evidence needed to verify a paid release after ingress loss."""
    with locked(custody):
        for name, value in (("request.json", request), ("receipt.json", receipt),
                            ("observation.json", observation)):
            data = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
            path = custody / name
            if path.exists():
                require(path.read_bytes() == data)
            else:
                atomic(path, data)


def approved_verifier(root, path):
    pin = read_json(Path(root) / "conditional-verifier.json")
    require(type(pin) is dict and pin.keys() == {"sha256"})
    expected = hex32(pin["sha256"])
    st = Path(path).stat()
    require(stat.S_ISREG(st.st_mode) and st.st_uid == os.getuid()
            and not st.st_mode & 0o022)
    with Path(path).open("rb") as binary:
        from hashlib import file_digest
        require(file_digest(binary, "sha256").hexdigest() == expected)
    return st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns


async def resume_conditional(service, custody, capture, verifier, eth):
    """One cold operator entry. No network-facing deputy endpoint.

    The observer is selected by the payer's signed mandate, and its original
    slot remains fixed across restarts. The worker uses the same signer,
    durable lease and generated DELIVER/WORKER programs as ordinary service.
    """
    custody, capture, verifier = map(Path, (custody, capture, verifier))
    require(custody.is_dir() and capture.is_dir() and verifier.is_file())
    verifier_file = approved_verifier(service.root, verifier)
    channel = bytes.fromhex(custody.name)
    worker_dir = service.leases / custody.name
    require(worker_dir.is_dir() and worker_dir.name == custody.name)
    journal = read_json(custody / "mandate.json")
    signed, voucher = journal["mandate"], bytes.fromhex(journal["voucher"])
    body = signed["body"]
    fence = read_json(worker_dir / "conditional.json")
    require(fence == {"mandate": signed} and body["channel"] == channel.hex())
    request = bounded_json(capture / "request.json", 8 << 20)
    receipt = bounded_json(capture / "receipt.json", 16 << 20)
    observation = read_json(capture / "observation.json")
    qa = bytes.fromhex(request["qauth_wire_hex"])
    query = bytes.fromhex(request["query_wire_hex"])
    ksk = bytes.fromhex(request["ksk_wire_hex"])
    require(len(qa) == 291 and 0 < len(query) < 1 << 20 and 0 < len(ksk) < 1 << 20)
    request_bytes = request_wire(qa, query, ksk)
    response = bytes.fromhex(receipt["response_wire_hex"])
    require(0 < len(response) <= 4 << 20)
    seq = int.from_bytes(qa[32:40], "little")
    require(seq in (24, 48) and body["tick"] == seq // 24)
    pins = service.pins
    require(body["worker_ed448"] == pins["worker_ed448_pk"]
            and body["mldsa44_pin"] == pins["worker_mldsa44_hash"])
    latest = await service.bank.lease(channel, "latest")
    safe = await service.bank.lease(channel, service.bank.safe)
    require(latest == safe)
    closed = safe.closed
    if closed:
        require(safe.paid == body["tick"] and (worker_dir / "claim.json").is_file())
    check_authority(
        signed, channel=channel, lease=safe, owner=service.bank.owner,
        bank=service.bank, request=request_bytes, prefix_sha256=body["prefix_sha256"],
        voucher=voucher, now=int(__import__("time").time()),
        expected_session=bytes.fromhex(body["session"]),
        expected_model=bytes.fromhex(eth.bw.MODEL_SHA),
        expected_worker_ed448=bytes.fromhex(pins["worker_ed448_pk"]),
        expected_mldsa44_pin=bytes.fromhex(pins["worker_mldsa44_hash"]),
        settled_retry=closed)
    observed_slot = verify_observation(
        body, observation, response, now=int(__import__("time").time()), expiry=safe.expiry)
    require(int.from_bytes(qa[104:112], "little") <= observed_slot)
    conf = subprocess.run([verifier, "config"], capture_output=True, timeout=10)
    require(conf.returncode == 0 and len(conf.stdout) < 2048)
    config = json.loads(conf.stdout)
    require(config["model_sha256"] == eth.bw.MODEL_SHA
            and config["security"] == 80
            and config["packed_rows"] == 1)
    verifier_pins = {
        "request_sha256": body["request_sha256"], "channel": channel.hex(),
        "client_ed448": qa[120:177].hex(),
        "worker_ed448": pins["worker_ed448_pk"],
        "mldsa44_pin": pins["worker_mldsa44_hash"],
        "seq": seq, "matrix_idx": seq - 1, "model_id": 1,
        "min_slot": int.from_bytes(qa[104:112], "little"),
        "observed_slot": observed_slot, "expiry_slot": safe.expiry,
        "max_slot_skew": 64, "security": 80, "crs_seed": config["crs_seed"]}
    with tempfile.TemporaryDirectory(dir=service.root) as tmp:
        pin_path = Path(tmp) / "pins.json"
        request_path = Path(tmp) / "request.json"
        receipt_path = Path(tmp) / "receipt.json"
        pin_path.write_text(json.dumps(verifier_pins, sort_keys=True))
        pin_path.chmod(0o600)
        request_path.write_text(json.dumps(request, sort_keys=True))
        receipt_path.write_text(json.dumps(receipt, sort_keys=True))
        request_path.chmod(0o600)
        receipt_path.chmod(0o600)
        checked = subprocess.run(
            [verifier, "verify", request_path, receipt_path,
             pin_path, service.model], capture_output=True, timeout=90)
    require(checked.returncode == 0 and len(checked.stdout) < 4096)
    report = json.loads(checked.stdout)
    require(report.get("valid") is True
            and report.get("request_sha256") == body["request_sha256"]
            and report.get("response_sha256") == digest(response)
            and report.get("seq") == seq and report.get("matrix") == seq - 1)
    st = verifier.stat()
    require(verifier_file == (st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns))
    current_latest = await service.bank.lease(channel, "latest")
    current_safe = await service.bank.lease(channel, service.bank.safe)
    require(current_latest == current_safe
            and current_safe[:5] == safe[:5]
            and current_safe.closed == safe.closed
            and current_safe.paid == safe.paid)
    if not closed:
        require(not current_safe.refunded and __import__("time").time() < body["deadline"])

    def accepted(outstanding, original_request, original_response):
        require(outstanding == body and original_request == request_bytes
                and original_response == response)
        return {
            "valid": True, "request_sha256": report["request_sha256"],
            "response_sha256": report["response_sha256"], "channel": body["channel"],
            "session": body["session"], "worker": body["worker"],
            "model_sha256": body["model_sha256"]}

    retain_evidence(custody, request, receipt, observation)
    released = publish(custody, request_bytes, response, accepted)
    require(released == voucher == release(custody))
    service.lease = safe
    if closed:
        require(credited(worker_dir, body))
        claim = eth._read_claim(worker_dir / "claim.json")
        data = (eth.digest(b"collect(bytes32,bytes)")[:4] + channel
                + eth.word(64) + eth.word(108) + voucher.ljust(128, b"\0"))
        eth._check_wire(service.bank, claim, data)
        receipt = await service.bank.rpc("eth_getTransactionReceipt", claim["hash"])
        require(receipt is not None
                and receipt["transactionHash"] == claim["hash"]
                and eth.qty(receipt["status"]) == 1)
        result = {"hash": claim["hash"], "tick": body["tick"],
                  "wei": str(body["tick"] * service.bank.price)}
        settled = worker_dir / "settled.json"
        if settled.exists():
            require(read_json(settled) == result)
        else:
            eth.record(settled, **result)
        return {"paid": safe.paid, "receipt": claim["hash"]}

    class ColdDelivery(eth.Delivery):
        async def answered(self):
            return True

    async with service.job:
        if not closed:
            current = await service.bank.lease(channel, service.bank.safe)
            require(current == safe and __import__("time").time() < body["deadline"])
        if not credited(worker_dir, body):
            require((worker_dir / "credit").read_bytes()
                    == channel + bytes([body["tick"] - 1]))
            delivery = ColdDelivery(service, worker_dir, released, body["tick"])
            eth.require(await eth.execute(eth.DELIVER, delivery))
            require(delivery.ack == bytes([body["tick"]]))
        require(may_collect(worker_dir))
        await service.collect(worker_dir)
    observed = await service.bank.lease(channel, service.bank.safe)
    require(observed.closed and observed.paid == body["tick"])
    return {"paid": observed.paid, "receipt": read_json(worker_dir / "settled.json")["hash"]}
