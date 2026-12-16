"""Arithmetic screen for smaller WHIR challenge fields. No cryptographic claim.

Use the geometry of the measured paired opening and the JohnsonLinear
expressions of dsig-whir/src/schedule.rs. Keep the original blinder count,
tree digest size, number of queries and grinding. No new verifier here.
"""
from math import ceil, log2, sqrt
from random import Random

P = 2**61 - 2**54 + 1
FOLDS = [5, 3, 3, 2, 2]
QUERIES = [22, 15, 13, 11, 10]
DOMAINS = [27, 26, 25, 24, 23]


def cubic_mul(a, b):
    # X^3 = X + 2.
    u, v, w = a
    x, y, z = b
    d3, d4 = v*z+w*y, w*z
    return ((u*x + 2*d3) % P, (v*x + u*y + d3 + 2*d4) % P,
            (u*z + v*y + w*x + d4) % P)


def frobenius(a):
    r = (1, 0, 0)
    for bit in bin(P)[2:]:
        r = cubic_mul(r, r)
        if bit == "1":
            r = cubic_mul(r, a)
    return r


def check_cubic():
    # A cubic dividing X^(p^3)-X has factors of degrees 1 or 3 and
    # no repetitions. Exclude the case where they are all linear.
    x = (0, 1, 0)
    xp = frobenius(x)
    assert xp != x and frobenius(frobenius(xp)) == x


def screen(limbs):
    field = P**limbs - 1
    dim = 2**19 + 1024
    terms = {}
    for r, (d, k, q) in enumerate(zip(DOMAINS, FOLDS, QUERIES, strict=True)):
        codes = [(ceil(dim / 2**j), 2**(d-j)) for j in range(k+1)]
        rho = max(m/n for m, n in codes)
        a = sqrt(rho) * (1 + 1/256)
        size = ceil(1 / (2*(a-sqrt(rho))*sqrt(rho)))

        def error(m, n):
            s = sqrt((m-1) / n)
            t = max(3, ceil(s/(2*(a-s)))) + 0.5
            return 8*n*t**3 / (3*s*s*field)

        terms[f"fold{r}"] = max(error(m, n) for m, n in codes) + 3*size/field
        ood = 2 if r == 0 else 1
        terms[f"ood{r}"] = size**2 / 2 * (dim/field)**ood
        if r == 0:
            terms["mask"] = error(*codes[-1]) + (size+1)/field
            terms["combine"] = size*(65536+ood)/field
        else:
            terms[f"shift{r-1}"] += size*(QUERIES[r-1]+ood+1)/field
        terms[f"shift{r}"] = a**q / 2**22
        dim = codes[-1][0]
    assert dim == 17
    return {name: -log2(err) for name, err in terms.items()}


def bench():
    from cost_host import Local, local_osaka, word
    from p3_native_jaune import compile_programs
    from whir_terminal import product

    programs = compile_programs(
        ["WhirKeccakVerifier", "ExitFieldBench"],
        {"three": "ExitFieldBench.prog true", "five": "ExitFieldBench.prog false"},
    )
    rng = Random(0xCE11)
    with local_osaka() as rpc:
        host = Local(rpc)
        for name, limbs in (("three", 3), ("five", 5)):
            init, runtime = programs[name]
            target = host.send(None, None, init)["contractAddress"]
            assert host.rpc("eth_getCode", target, "latest") == "0x" + runtime.hex()
            pack = lambda xs: b"".join(map(word, xs))

            def multiply(a, b):
                if limbs == 3:
                    return cubic_mul(a, b)
                data = product(a, b)
                return tuple(int.from_bytes(data[i:i+32], "big") for i in range(0, 160, 32))

            for i in range(35):
                def operand():
                    if i < 3:
                        return ([0, 1, P-1][i],)*limbs
                    return tuple(rng.randrange(P) for _ in range(limbs))

                a, b = operand(), operand()
                args = pack(a+b)
                assert host.read(target, word(1)+args) == pack(multiply(a, b))
            gas = []
            for n in (11, 1011):
                data = word(n)+args
                value = a
                for _ in range(n):
                    value = multiply(value, b)
                assert host.read(target, data) == pack(value)
                receipt = host.send(None, target, data)
                charged = int(receipt["gasUsed"], 16)
                assert charged > 21000 + 40*len(data) - 30*data.count(0)
                gas.append(int(receipt["gasUsed"], 16) - 21000 - 16*len(data) + 12*data.count(0))
            print(name, "gas per multiply with loop and copy", (gas[1]-gas[0])/1000)


def main():
    import sys
    if not __debug__:
        raise RuntimeError("enable assertions")
    if "--bench" in sys.argv:
        bench()
    check_cubic()
    # Counts taken from the Keccak wire. Check the partition against
    # the observed 65,612 bytes including the decoding sumcheck.
    sampled = sum(q << k for k, q in zip(FOLDS[1:], QUERIES[1:], strict=True))
    scalars = 20 + 2 + 2*sum(FOLDS) + 1 + 4 + 17 + QUERIES[0] + sampled + 77
    fixed = 132 + 68 + 5*12 + 4*32 + 39648 + QUERIES[0]*(32 + 32*8)
    assert fixed + 40*scalars == 65612
    for limbs in (5, 3, 2):
        terms = screen(limbs)
        field_min = min(value for key, value in terms.items() if not key.startswith("shift"))
        packed = fixed + 8*limbs*scalars
        size = packed + 170*8*limbs + 168
        print(f"{limbs} limbs, worst term {min(terms.values()):.3f} bits, "
              f"worst non-shift term {field_min:.3f} bits, "
              f"repacked={packed}, with provisional outer={size}, "
              f"all-nonzero floor={21000+40*size}, "
              f"3M execution allowance={3000000-21000-16*size}")


if __name__ == "__main__":
    main()
