"""Local exercise with one disposable, independently pinned lease selection.

Input and output are binary pipes. The authority to release a package is
separate from the ETH signing key. No live key material or network access.
"""
from hashlib import sha256
from pathlib import Path
import hmac
import os
import subprocess
import sys

from Crypto.Cipher import AES
from Crypto.Signature import eddsa
from Crypto.Hash import SHA256
from Crypto.Protocol.KDF import HKDF

DOMAIN = b"DWW/local-anvil/lease-release/adaptor-faest-128f-98c53a75/v1"
FULL, PRE = 11912, 5940


def check(ok):
    if not ok:
        raise ValueError("invalid release")


def run(op, data, size=None):
    proc = subprocess.run([BINARY, op], input=data, capture_output=True, timeout=10)
    if proc.returncode not in (0, 1) or (proc.returncode and proc.stdout):
        raise RuntimeError(f"unexpected {op} termination")
    if size is None:  # negative control, a crash is never a valid refusal
        check(proc.returncode == 1 and not proc.stdout)
        return
    check(proc.returncode == 0)
    if len(proc.stdout) != size:
        raise RuntimeError(f"bad {op} encoding")
    return proc.stdout


def cipher(order, instance, witness):
    check(len(order) == 64 and len(instance) == 32 and len(witness) == 16)
    key = HKDF(witness, 32, order, SHA256, context=DOMAIN + instance)
    box = AES.new(key, AES.MODE_SIV)
    box.update(DOMAIN + order + instance)
    return box


def message(order, instance, sealed):
    return sha256(DOMAIN + order + instance + sealed).digest()


def receipt_pin(msg, vk, instance, signature):
    return sha256(DOMAIN + b"/issued" + msg + vk + instance + signature).digest()


def statement(order, descriptor, envelope):
    check(len(order) == len(descriptor) == 64 and FULL + 16 + 108 < len(envelope) <= FULL + 16 + 108 + 2048)
    vk, pin = descriptor[:32], descriptor[32:]
    full, sealed = envelope[:FULL], envelope[FULL:]
    y = full[:32]
    msg = message(order, y, sealed)
    check(hmac.compare_digest(pin, receipt_pin(msg, vk, y, full[32:32 + PRE - 16])))
    return msg + vk + full


def open_release(order, descriptor, envelope, seed):
    verified = statement(order, descriptor, envelope)
    check(len(seed) == 16)
    key = run("recover", verified + seed, 16)
    box = cipher(order, envelope[:32], key)
    return box.decrypt_and_verify(envelope[FULL + 16:], envelope[FULL:FULL + 16])


def verify(order, descriptor, envelope):
    signed = statement(order, descriptor, envelope)
    run("verify", signed, 0)
    return signed


def prepare(order, package, *, controls=False, wrong_key=False):
    offer = run("offer", b"", 64)
    secret, y = offer[:32], offer[32:]
    key = os.urandom(16) if wrong_key else secret[16:]
    ciphertext, tag = cipher(order, y, key).encrypt_and_digest(package)
    sealed = tag + ciphertext
    msg = message(order, y, sealed)
    issued = run("two" if controls else "issue", msg + y, 32 + (2 if controls else 1) * PRE)
    vk, pre = issued[:32], issued[32:32 + PRE]
    # All of this is known *before* adaptation. Only the seed is private.
    descriptor = vk + receipt_pin(msg, vk, y, pre[:-16])
    seed = pre[-16:]
    if controls:
        # Two valid completions from the same key over the same instance,
        # ciphertext and order. Public signature verification accepts both.
        full = run("complete", msg + vk + secret + pre, FULL)
        envelope = full + sealed
        other = run("complete", msg + vk + secret + issued[-PRE:], FULL)
        run("verify", msg + vk + other, 0)
        run("recover", msg + vk + other + seed)
        refuse(verify, order, descriptor, other + sealed)
        alt = vk + receipt_pin(msg, vk, y, issued[-PRE:-16])
        check(open_release(order, alt, other + sealed, issued[-16:]) == package)
        check(open_release(order, descriptor, envelope, seed) == package)
        return alt, other + sealed
    if wrong_key:
        # Even a certified witness to the exact pair can accompany a bad seal.
        envelope = run("complete", msg + vk + secret + pre, FULL) + sealed
        signed = verify(order, descriptor, envelope)
        check(run("recover", signed + seed, 16) == secret[16:])
        refuse(open_release, order, descriptor, envelope, seed)
        return
    # Only the fulfiller gets this one-use witness and the presignature.
    return descriptor + seed, msg + vk + secret + pre, sealed


def refuse(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise RuntimeError("control accepted")


def changed(data):
    return bytes([data[0] ^ 1]) + data[1:]


def authenticate(order, owner, release):
    descriptor, certificate = release[:64], release[64:178]
    eddsa.new(eddsa.import_public_key(owner), "rfc8032",
              context=b"DWW/test/lease-approval/v1").verify(order + descriptor, certificate)
    return descriptor, release[178:]


def main(mode, path):
    args = sys.stdin.buffer.read(138)
    if mode == "complete":
        check(not args)
        pending = path.read_bytes()
        check(len(pending) == 96 + PRE)
        sys.stdout.buffer.write(run("complete", pending, FULL))
        return
    order, owner, seed = args[:64], args[64:121], args[121:]
    check(len(order) == 64)
    if mode in ("seal", "controls"):
        check(not owner)
        src = path / order[:32].hex()
        package = (src / "earned").read_bytes() + (src / "claim.json").read_bytes()
        check(108 < len(package) <= 108 + 2048)
        if mode == "controls":
            alt, other = prepare(order, package, controls=True)
            prepare(order, package, wrong_key=True)
            sys.stdout.buffer.write(alt + other)
        else:
            ticket, pending, sealed = prepare(order, package)
            sys.stdout.buffer.write(ticket + pending + sealed)
        return
    check(len(owner) == 57)
    release = path.read_bytes()
    descriptor, envelope = authenticate(order, owner, release)
    if mode == "check":
        check(not seed)
        refuse(authenticate, changed(order), owner, release)
        refuse(authenticate, order, owner, changed(release))
        refuse(verify, changed(order), descriptor, envelope)
        refuse(verify, order, changed(descriptor), envelope)
        refuse(verify, order, descriptor[:32] + changed(descriptor[32:]), envelope)
        refuse(verify, order, descriptor, envelope[:-1])
        refuse(verify, order, descriptor, envelope[:FULL] + changed(envelope[FULL:]))
        refuse(verify, order, descriptor, envelope[:-1] + changed(envelope[-1:]))
        refuse(open_release, order, descriptor, envelope, b"")
        # A different, self-consistent envelope has its own valid FAEST issuer.
        alt = path.with_name("other").read_bytes()
        verify(order, alt[:64], alt[64:])
        refuse(authenticate, order, owner, alt[:64] + release[64:178] + alt[64:])
    elif mode == "audit":
        check(not seed)
        verify(order, descriptor, envelope)
    elif mode == "bad-seed":
        check(len(seed) == 16)
        refuse(open_release, order, descriptor, envelope, changed(seed))
    elif mode == "open":
        sys.stdout.buffer.write(open_release(order, descriptor, envelope, seed))
    else:
        raise ValueError("unknown role")


if __name__ == "__main__":
    _, binary, role, file = sys.argv
    BINARY = Path(binary).resolve(strict=True)
    os.umask(0o077)
    check(not sys.stdout.isatty())
    main(role, Path(file))
