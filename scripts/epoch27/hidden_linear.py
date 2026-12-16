"""Public check of one clear x, y relation against independently pinned row commitments.

This is a small Ristretto255 control, not a 27B benchmark, a signature, or a
post-quantum scheme. H and the G_j are distinct hash-to-group generators.
The model publisher samples a separate uniform blind r_i for each row:
    C_i = r_i H + sum_j W_ij G_j.
Given public x, y the verifier derives D = sum_i x_i C_i - sum_j y_j G_j.
If y = xW the prover knows log_H D = sum_i x_i r_i. We test a Fiat-Shamir
Schnorr proof of this scalar. D always has a logarithm. Binding to y=xW
requires *knowledge* extraction plus discrete-log hardness for the generator
family and a pinned, correctly formed, bounded-integer release. This script
does not prove any of those assumptions or authenticate the model publisher.

Uses Python 3.10+ and libsodium >= 1.0.18. Variable-time research code.
References: https://www.rfc-editor.org/rfc/rfc8235 (Schnorr, adapted protocol)
and https://doc.libsodium.org/advanced/point-arithmetic/ristretto .
"""

from ctypes import CDLL, c_int, c_void_p, create_string_buffer
from ctypes.util import find_library
from functools import lru_cache
from hashlib import sha512
from secrets import randbelow

Q = 2**252 + 27742317777372353535851937790883648493
ZERO = bytes(32)
DOMAIN = b"epoch27/hidden-linear/v1/"
_path = find_library("sodium")
if not _path:
    raise RuntimeError("libsodium with Ristretto255 required")
_lib = CDLL(_path)
if _lib.sodium_init() < 0:
    raise RuntimeError("sodium_init failed")


def _function(name, arity):
    fn = getattr(_lib, "crypto_" + name)
    fn.argtypes = [c_void_p] * arity
    fn.restype = c_int
    return fn


_valid = _function("core_ristretto255_is_valid_point", 1)
_hash = _function("core_ristretto255_from_hash", 2)
_add = _function("core_ristretto255_add", 3)
_sub = _function("core_ristretto255_sub", 3)
_mul = _function("scalarmult_ristretto255", 3)


def valid(p):
    return isinstance(p, bytes) and len(p) == 32 and _valid(p) == 1


def _point(fn, *args):
    out = create_string_buffer(32)
    if fn(out, *args) != 0:
        raise ValueError("invalid Ristretto operation")
    return out.raw


def _digest(domain, *parts):
    h = sha512(DOMAIN + domain)
    for part in parts:
        h.update(len(part).to_bytes(8, "little"))
        h.update(part)
    return h.digest()


def generator(label):
    p = _point(_hash, _digest(b"generator", label))
    if p == ZERO:
        raise ValueError("identity generator")
    return p


H = generator(b"blind")


@lru_cache(maxsize=4096)
def G(j):
    return generator(b"column" + j.to_bytes(8, "little"))


def scalar(n):
    return (n % Q).to_bytes(32, "little")


def challenge(*parts):
    return int.from_bytes(_digest(b"challenge", *parts), "little") % Q


def random_scalar():
    return 1 + randbelow(Q - 1)


def _check_size(p):
    if not isinstance(p, bytes) or len(p) != 32:
        raise ValueError("expected a 32-byte point")


def add(p, q):
    _check_size(p)
    _check_size(q)
    return _point(_add, p, q)


def sub(p, q):
    _check_size(p)
    _check_size(q)
    return _point(_sub, p, q)


def mul(n, p):
    _check_size(p)
    if n % Q == 0 or p == ZERO:
        return ZERO
    return _point(_mul, scalar(n), p)


def msm(scalars, points):
    total = ZERO
    for s, p in zip(scalars, points, strict=True):
        total = add(total, mul(s, p))
    return total


def commit(weights, blind):
    return add(mul(blind, H), msm(weights, (G(j) for j in range(len(weights)))))


def release_id(rows, width):
    # The caller supplies a trusted release ID, independently of the proof.
    return _digest(b"matrix", width.to_bytes(8, "little"), *rows)[:32]


def _bind(pin, job, x, y, announcement):
    return challenge(
        b"public-x-y",
        pin,
        job,
        b"".join(map(scalar, x)),
        b"".join(map(scalar, y)),
        announcement,
    )


def prove(pin, job, x, y, witness):
    nonce = random_scalar()
    announcement = mul(nonce, H)
    c = _bind(pin, job, x, y, announcement)
    if not c:
        raise ValueError("retry with a new nonce")
    return announcement + scalar(nonce + c * witness)


def verify(pin, job, rows, x, y, proof):
    if (
        len(pin) != 32
        or not job
        or not x
        or not y
        or len(rows) != len(x)
        or not all(map(valid, rows))
        or release_id(rows, len(y)) != pin
        or not isinstance(proof, bytes)
        or len(proof) != 64
    ):
        return False
    bound = len(x) * 511 * 127
    if (
        2 * bound >= Q
        or any(type(a) is not int or abs(a) > 511 for a in x)
        or any(type(a) is not int or abs(a) > bound for a in y)
    ):
        return False
    announcement = proof[:32]
    response = int.from_bytes(proof[32:], "little")
    if not valid(announcement) or announcement == ZERO or response >= Q:
        return False
    c = _bind(pin, job, x, y, announcement)
    if c == 0:
        return False
    residual = sub(msm(x, rows), commit(y, 0))
    return mul(response, H) == add(announcement, mul(c, residual))


def _dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def main():
    # Miniature matching the legal three-trit delta in matrix 255.
    # Only the last three coordinates model that change.
    w = [[0] * 144 + [-101, 101, -101], [1] * 147]
    changed = [[0] * 144 + [0, -101, 0], w[1]]
    r = [randbelow(Q) for _ in w]
    rows = [commit(row, blind) for row, blind in zip(w, r)]
    pin = release_id(rows, 147)
    job = b"request-1"
    x = [-21, 13]
    y = [_dot(x, col) for col in zip(*w)]
    other_y = [_dot(x, col) for col in zip(*changed)]
    delta = [a - b for a, b in zip(other_y, y)]
    assert delta[-3:] == [-2121, 4242, -2121]
    assert sum(delta) == _dot(range(len(y)), delta) == 0
    witness = _dot(x, r) % Q
    proof = prove(pin, job, x, y, witness)
    assert verify(pin, job, rows, x, y, proof)
    assert not verify(pin, job, rows, x, other_y, prove(pin, job, x, other_y, witness))
    fake_rows = [commit(row, blind) for row, blind in zip(changed, r)]
    fake_pin = release_id(fake_rows, 147)
    other_proof = prove(fake_pin, job, x, other_y, witness)
    assert verify(fake_pin, job, fake_rows, x, other_y, other_proof)
    assert not verify(pin, job, fake_rows, x, other_y, other_proof)
    assert not verify(pin, job + b"!", rows, x, y, proof)
    assert not verify(pin, job, rows, [x[0], 12], y, proof)
    assert not verify(pin, job, rows, x, y, proof[:-1])
    assert not verify(pin, job, rows, x, y, proof[:32] + Q.to_bytes(32, "little"))
    assert not verify(pin, job, rows, x, [y[0] + Q, *y[1:]], proof)
    print(f"honest=pass proof_bytes={len(proof)} row_commitment_bytes={32 * len(rows)}")
    print(
        "trits=reject wrong_release=reject different_job=reject unchecked_new_pin=pass"
    )

    # e_i already reveals W_i via the OUTCOME. The extra loss with a naive
    # opening is the reusable scalar r_i and the ability to make fresh proofs.
    basis = [1, 0]
    leaked = _dot(basis, r) % Q
    assert commit(w[0], leaked) == rows[0]
    first = prove(pin, job, basis, w[0], leaked)
    assert not verify(pin, b"request-2", rows, basis, w[0], first)
    synthesized = prove(pin, b"request-2", basis, w[0], leaked)
    assert verify(pin, b"request-2", rows, basis, w[0], synthesized)
    print("basis_query=public_row leaked_naive_opening=fresh_proof_possible")

    # A correct equation need not identify any particular provider. For x=0
    # everyone knows the witness and can produce the proof without any model.
    zero = [0, 0]
    zeros = [0] * len(y)
    assert verify(pin, job, rows, zero, zeros, prove(pin, job, zero, zeros, 0))
    print("zero_input_without_weights=pass provider_authentication=absent")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    main()
