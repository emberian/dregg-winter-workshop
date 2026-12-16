"""Transform the short Agave capture into EIP-2537 point coordinates.

The runtime computes the vote, hash-to-curve and signature decision. This
module just changes point representation. The caller chooses the trusted
genesis key and shred version independently of the certificate.
"""

P = int("1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab", 16)


def _decode(data, n):
    if len(data) != 48 * n or data[0] & 0xc0 != 0x80:
        raise ValueError("expected a compressed, nonidentity point")
    sign = bool(data[0] & 0x20)
    data = bytes([data[0] & 0x1f]) + data[1:]
    # Compressed G2 carries imaginary x first. EIP-2537 uses real first.
    x = [int.from_bytes(data[i:i + 48], "big") for i in range(0, len(data), 48)]
    if max(x) >= P:
        raise ValueError("noncanonical point")
    return sign, x[::-1]


def _sqrt(x):
    return pow(x, (P + 1) // 4, P)


def _words(*v):
    return b"".join(x.to_bytes(64, "big") for x in v)


def key(anchor):
    """Initialize one fixed authority. Key possession is a genesis premise."""
    if anchor["stake"] <= 0:
        raise ValueError("empty genesis stake")
    sign, (x,) = _decode(bytes.fromhex(anchor["key"]), 1)
    rhs = (x**3 + 4) % P
    y = _sqrt(rhs)
    if y*y % P != rhs:
        raise ValueError("invalid G1")
    if (2*y > P) != sign:
        y = -y % P
    return anchor["version"].to_bytes(2, "little") + _words(x, y)


def pack(witness):
    """Pack the signers and signature. The contract also checks the bitmap."""
    bitmap = bytes.fromhex(witness["bitmap"])
    sign, (x, z) = _decode(bytes.fromhex(witness["signature"]), 2)
    # (u+iv)^2 = a+ib = (x+iz)^3 + (4+4i), i^2=-1.
    a = (x**3 - 3*x*z*z + 4) % P
    b = (3*x*x*z - z**3 + 4) % P
    norm = _sqrt((a*a + b*b) % P)
    for r in (norm, -norm):
        u = _sqrt((a+r) * ((P+1)//2) % P)
        v = b * pow(2*u, -1, P) % P if u else _sqrt(-a % P)
        if (u*u - v*v) % P == a and 2*u*v % P == b:
            if (2*(v or u) > P) != sign:
                u, v = -u % P, -v % P
            return bitmap + _words(x, z, u, v)
    raise ValueError("invalid G2")


def exercise():
    """Offline replay of the original frozen-cert inputs on loopback Anvil."""
    import gzip
    import json
    from pathlib import Path
    import sys

    here = Path(__file__).resolve().parent
    archive = here.parents[2] / "consensus/agave"
    sys.path.insert(0, str(here.parent))
    from row_effects import compile_control, local_osaka, sig, transaction_sender, word

    if not __debug__:
        raise RuntimeError("Enable assertions")
    code = compile_control((here / "FastCert.sol").read_text(), "FastCert")
    selector = sig("verify(bytes32,uint64,bytes)")
    a7 = json.loads((archive / "pins.json").read_text())["anchor"]
    with gzip.open(archive / "changes.json.gz") as f:
        run7 = json.load(f)
    with gzip.open(archive / "code-opening.json.gz") as f:
        run10 = json.load(f)
    a10 = run10["anchor"]

    def dynamic(data):
        return word(len(data)) + data + bytes(-len(data) % 32)

    with local_osaka() as rpc:
        send = transaction_sender(rpc)

        def deploy(public):
            receipt = send(code + word(32) + dynamic(public))
            return receipt["contractAddress"], int(receipt["gasUsed"], 16)

        # A valid point under the wrong sign encodes the opposite key.
        for run, anchor, source, names in [
            ("Run7", a7, run7, ["fill.json", "credit.json", "expire.json", "rollback.json"]),
            ("Run10", a10, run10, ["credit", "expire"]),
        ]:
            public = key(anchor)
            wrong_ver = key(dict(anchor, version=anchor["version"] ^ 1))
            alt = dict(anchor, key=f"{int(anchor['key'][:2], 16)^32:02x}" + anchor["key"][2:])
            addr, deployment_gas = deploy(public)
            bad_ver, _ = deploy(wrong_ver)
            bad_key, _ = deploy(key(alt))
            send(code + word(32) + dynamic(bytes(len(public))), success=False)
            print(run, "deploy", deployment_gas, "gas")
            for name in names:
                w = source[name]
                slot = w["slot"]
                block = bytes.fromhex(w["block"])
                proof = pack(w)

                def call(b=block, s=slot, p=proof):
                    return selector + b + word(s) + word(96) + dynamic(p)

                def check(address, data, expected):
                    answer = rpc("eth_call", {"to": address, "data": "0x"+data.hex()}, "latest")
                    assert int(answer, 16) == expected, (name, expected, answer)

                check(addr, call(), True)
                gas = int(send(call(), addr)["gasUsed"], 16)
                check(bad_ver, call(), False)
                check(bad_key, call(), False)
                other = dict(w, signature=f"{int(w['signature'][:2], 16)^32:02x}" + w["signature"][2:])
                cases = [
                    call(b=bytes([block[0] ^ 1]) + block[1:]), call(s=slot+1),
                    call(s=0), call(s=128), call(p=proof[:-1]), call(p=proof + b"\0"),
                    call(p=proof[:4] + bytes(256)), call(p=pack(other)),
                    call(p=proof[:4] + pack(source[names[(names.index(name)+1) % len(names)]])[4:]),
                ]
                for i in (0, 1, 2, 3, 4, 67, 131, 195, 259):
                    cases.append(call(p=proof[:i]+bytes([proof[i] ^ 1])+proof[i+1:]))
                for case in cases:
                    check(addr, case, False)
                print(name, "slot", slot, "signature input", len(proof),
                      "gas", gas, "refusals", len(cases)+2)


if __name__ == "__main__":
    exercise()
