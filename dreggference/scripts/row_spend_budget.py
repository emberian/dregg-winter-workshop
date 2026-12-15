"""Price a candidate spend envelope. No proof acceptance or network submission."""
from row_quotient import benchmark, make_hint, parse_args
from settlement_budget import FIXTURES, costs

# Settlement proxy from a separate test. Measure the verifier on the chosen fixture.
VAULT_PROXY = 167_749
CAP = 1 << 24
REFERENCE = 4_456_311


def targets(data, measured, vault):
    """Maximum full verifier work allowed, including the measured verifier stages.

    A negative remainder is the minimum execution saving before adding the
    omitted checks. These are necessary conditions, excluding call reserves.
    """
    intrinsic, floor, _ = costs(data)
    for name, cap in [('Osaka', CAP), ('SEAL transfer', REFERENCE), ('3M target', 3_000_000)]:
        if floor > cap:
            # Each nonzero byte can save at most 40 gas at the floor.
            print(f'{name}: calldata alone exceeds target by {floor-cap:,} gas, '
                  f'reduce by the equivalent of at least {(floor-cap+39)//40:,} nonzero bytes at this encoding')
            continue
        limit = cap - intrinsic - vault
        print(f'{name}: verifier budget {limit:,}, balance after measured stages {limit-measured:+,}')


def estimate(profile, fixtures):
    measured = benchmark(profile, fixtures)

    def load(name):
        return (fixtures / f'row-{name}.bin').read_bytes()

    proof, y, tree = load('proof'), load('y'), load('tree')
    hint = make_hint(tree, y, load('claims'))
    n = int.from_bytes(tree[48:80], 'big')
    # BinPcsProof.to_bytes places the opening count and base-fiber count after Y.
    start = proof.index(y) + len(y)
    le = lambda i: i.to_bytes(8, 'little')
    assert proof[start:start+16] == le(1) + le(n*27)
    end = start + 16 + n*27*8
    siblings = tree[80+288*n:]
    assert proof[end:] == le(0) + le(len(siblings)//48) + siblings + load('fs')[-8:] + le(0)
    columns = b''.join(tree[i+32:i+288] for i in range(80,80+288*n,288))
    expanded = proof[:start+8] + le(n*32) + columns + proof[end:] + hint
    assert len(expanded) == len(proof) + n*40 + len(hint)

    # Same public fields as the standard Quarter fixture, excluding its circuit descriptor.
    public = (FIXTURES / 'jsp2-statement.bin').read_bytes()[89:441]
    assert len(public) == 352
    envelope = public + expanded
    head = bytes.fromhex('5db45e00') + public[32:] + (352).to_bytes(32,'big')
    data = head + len(envelope).to_bytes(32,'big') + envelope + bytes(-len(envelope) % 32)
    intrinsic, floor, subtotal = costs(data, measured + VAULT_PROXY)
    print('Candidate encoding only. Joined measurement includes the scalar, excludes upstream derivation. Separate settlement proxy.')
    print(f'proof + expansion + hint {len(expanded):,}, envelope {len(envelope):,}, calldata {len(data):,}')
    print(f'intrinsic {intrinsic:,}, floor {floor:,}, subtotal {subtotal:,}')
    print(f'headroom to cap {CAP-subtotal:,}, verifier allowance at reference {REFERENCE-intrinsic-VAULT_PROXY:,}')
    print(f'reference minus floor {REFERENCE-floor:,}')
    targets(data, measured, VAULT_PROXY)
    # Compare the same three standalone calls in both systems. No withdrawal.
    our_setup = 61_713 + 88_817
    ref_setup = 120_484 + 1_028_479
    print(f'funded deposit + standalone publication + send: reference {ref_setup+REFERENCE:,}, '
          f'local subtotal before missing checks {our_setup+subtotal:,}')
    print(f'break-even spend for that bundle {ref_setup+REFERENCE-our_setup:,}')


if __name__ == '__main__':
    args = parse_args(__doc__)
    estimate(args.profile, args.fixtures)
