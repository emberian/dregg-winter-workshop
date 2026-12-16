"""C127 output privacy controls. Run with python3 -B circuit_privacy.py.

An unrescaled public-weight projection applies W to both b and a
(c127_coeff_gemm.rs, matmul_plain_grafted). With W=+1 versus -1, the
intended output on zero is identical, but a_out = W a_in. The input's
owner can recognize this before decryption. Local NoiseFlooding in
decrypt_channels_indcpad cannot change a ciphertext already received.

A proposed two-party alternative keeps (b,a) private at the evaluator.
For a public coefficient selector L, write the selected phase as
    L(b+a*s) = beta + sum_i d_i*s_i mod Q,
where d_i=L(a*e_i) in the secret's ternary basis. This is an identity
from ring linearity. The script models those scalars, not C127 encryption.
It enumerates ideal 1-of-3 transfers and ideal joint rounding. It does
not implement OT, malicious security, an FHE evaluator or a proof.

A real protocol needs a hiding proof tying all beta,d_i to the certified
evaluation, and committed-input OT and 2PC tying every sender triple, every
client trit and both final shares to those same commitments and the approved
key. It must hide failures and release only the permitted result. It must
first compute the desired grid output in coefficient form. C127's current
slot_to_coeff_w specializes to X-constant inputs. These controls do not
solve arbitrary slot conversion, argmax, or the full inference relation.
"""

from collections import Counter
from itertools import product
from math import isqrt, prod

TRITS = (-1, 0, 1)


def primes(n, count):
    """Reproduce Chain::rns30, with exact trial division."""
    spacing = 127 * 2 * n
    result = []
    for j in range(((1 << 30) - 1) // spacing, 0, -1):
        q = j * spacing + 1
        if all(q % i for i in range(3, isqrt(q) + 1, 2)):
            result.append(q)
            if len(result) == count:
                return result
    raise ValueError("insufficient primes")


def centered(z, q):
    return (z + q // 2) % q - q // 2


def rounded(z, q):
    # Integer grid spacing four. Tests have errors in {-1,0,1}.
    return (centered(z, q) + 2) // 4


def dot(d, s):
    return sum(x * y for x, y in zip(d, s, strict=True))


def ideal_views(q, s, d, beta):
    """Client transcript, then the unsafe variant that exposes the raw phase."""
    safe, raw = Counter(), Counter()
    for pads in product(range(q), repeat=len(s)):
        # The client learns only one selected entry of each transfer.
        selected = tuple((p + x * t) % q for p, x, t in zip(pads, d, s, strict=True))
        client = sum(selected) % q
        server = (beta - sum(pads)) % q
        phase = (server + client) % q
        assert phase == (beta + dot(d, s)) % q
        safe[selected, rounded(phase, q)] += 1
        raw[selected, phase] += 1
    return safe, raw


def controls():
    # For any fixed key, sample a known input with zero message and error 1.
    # Compute both signs, keeping all coefficient and phase arithmetic exact.
    q = 17
    a = (3, 6)
    count = 0
    for s in product(TRITS, repeat=len(a)):
        b = (1 - dot(a, s)) % q
        neg_a = tuple(-v % q for v in a)
        assert a != neg_a
        positive, exposed = ideal_views(q, s, a, b)
        negative, exposed_neg = ideal_views(q, s, neg_a, -b)
        assert positive == negative and len(positive) == q ** len(a)
        assert not (exposed.keys() & exposed_neg.keys())
        assert rounded(1, q) == rounded(-1, q) == 0
        # Accepting an unrelated server share changes the answer.
        assert rounded(1 + 4, q) != rounded(1, q)
        count += len(positive)
    # Without a link from OT choices to the buyer's committed decryption
    # key, choosing a different key can expose the sign through rounding.
    s, wrong = (0, 0), (1, 0)
    b = (1 - dot(a, s)) % q
    wrong_pos = rounded(b + dot(a, wrong), q)
    wrong_neg = rounded(-b + dot(neg_a, wrong), q)
    assert (wrong_pos, wrong_neg) == (1, -1)

    # Two replies using the same masks leak differences of selected entries.
    # For a fixed secret, the *same* model leaves zero differences on the
    # same query. Switching signs yields a distinct pair for every draw.
    s = (1, 0)
    b = (1 - dot(a, s)) % q
    for pads in product(range(q), repeat=len(s)):

        def choice(d, pads=pads):
            return tuple((p + x * t) % q for p, x, t in zip(pads, d, s, strict=True))

        assert choice(a) != choice(neg_a)
    assert rounded(b + dot(a, s), q) == rounded(-b + dot(neg_a, s), q)
    print(
        f"toy keys=9 views_per_sign={count} raw_phase_disjoint=True rounded_views_equal=True"
    )
    print("unbound_key_outputs=1,-1 reused_pads_reveal_change=True")


def sizes(n, levels, outputs):
    coeffs = 18 * n
    moduli = primes(n, levels)
    bits = prod(moduli).bit_length()
    # Logical messages, not physical OT traffic or a lower bound on it.
    selected = (outputs * coeffs * bits + 7) // 8
    print(
        f"n={n} limbs={levels} q_bits={bits} outputs={outputs} choices={coeffs} "
        f"selected_payload_B={selected} all_three_values_B={3 * selected}"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    controls()
    for n, levels in [(1024, 4), (2048, 8)]:
        sizes(n, levels, 1)
        sizes(n, levels, 248_320)
