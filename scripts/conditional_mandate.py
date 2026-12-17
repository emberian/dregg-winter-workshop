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
                    expected_mldsa44_pin):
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
    require(not lease.closed and not lease.refunded and lease.paid == 0)
    require(body["deadline"] <= lease.expiry and now < body["deadline"])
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
