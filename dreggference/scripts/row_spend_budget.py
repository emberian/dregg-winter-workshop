"""Price a candidate spend envelope. No proof acceptance or network submission."""
from row_quotient import make_hint
from settlement_budget import FIXTURES, costs

# Execution from the seed-25 joined instrument and the separate settlement test.
OPENING = 11_159_032
VAULT_PROXY = 167_749
CAP = 1 << 24
REFERENCE = 4_456_311


def estimate():
    def load(name):
        return (FIXTURES / f'row-{name}.bin').read_bytes()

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
    intrinsic, floor, subtotal = costs(data, OPENING + VAULT_PROXY)
    print('Candidate encoding only. Fixed seed-25 execution and settlement proxy.')
    print(f'proof + expansion + hint {len(expanded):,}, envelope {len(envelope):,}, calldata {len(data):,}')
    print(f'intrinsic {intrinsic:,}, floor {floor:,}, subtotal {subtotal:,}')
    print(f'headroom to cap {CAP-subtotal:,}, verifier allowance at reference {REFERENCE-intrinsic-VAULT_PROXY:,}')
    print(f'reference minus floor {REFERENCE-floor:,}')


if __name__ == '__main__':
    estimate()
