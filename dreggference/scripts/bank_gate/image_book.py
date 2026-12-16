"""Submit the exact account hash preimage. Cache hits are checked on-chain."""
from hashlib import sha256


def _word(n):
    return n.to_bytes(32, "big")


def _blob(b):
    return _word(len(b)) + b + bytes(-len(b) % 32)


def _spans(image):
    end = (len(image) - 1) // 1024
    if len(image) - 1024 * end < 65 and end > 1:
        end -= 1
    at = 1
    while at < end:
        width = min(8, at & -at, 1 << ((end - at).bit_length() - 1))
        yield at, width, image[1024*at:1024*(at+width)]
        at += width


def commitment(image):
    """Canonical receiver-side body pin. Excludes only the 8 lamport bytes."""
    head, tail = image[:1024], image[1024:]
    middle = bytearray()
    for at, width, part in _spans(image):
        middle += bytes([width]) + sha256(part).digest()
        tail = image[(at+width)*1024:]
    return sha256(b"DRGIMG01" + sha256(head[8:]).digest() +
                  sha256(middle).digest() + sha256(tail).digest()).digest()


def prepare(image, send, view):
    """send(sig, args) returns a mined receipt. view(sig, args) returns ABI bytes."""
    if not (73 <= len(image) <= 65536*1024 and any(image[:8]) and image[-65] < 2):
        raise ValueError("positive account preimage")
    if len(image) <= 1024:
        receipt = send("prepare(bytes)", _word(32) + _blob(image))
    else:
        head, tail = image[:1024], image[1024:]
        middle = bytearray()
        for at, width, part in _spans(image):
            digest = sha256(part).digest()
            hit = view("cached(uint32,uint8,bytes32)", _word(at)+_word(width)+digest)
            if hit == _word(0):
                send("cache(uint32,bytes)", _word(at)+_word(64)+_blob(part))
            elif hit != _word(1):
                raise ValueError("malformed cache read")
            middle += bytes([width]) + digest
            tail = image[(at+width)*1024:]
        a, b, c = map(_blob, (head, bytes(middle), tail))
        args = _word(96)+_word(96+len(a))+_word(96+len(a)+len(b))+a+b+c
        receipt = send("finish(bytes,bytes,bytes)", args)
    event, = receipt["logs"]
    payload = bytes.fromhex(event["data"].removeprefix("0x"))
    if (bytes.fromhex(event["topics"][1].removeprefix("0x")) != image[-32:]
            or len(payload) != 2112 or payload[:64] != _word(32)+_word(2048)):
        raise ValueError("malformed account vector")
    return payload[64:]
