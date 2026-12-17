"""Differential oracle for the Lean JSP2 public word matrix evaluator."""
from pathlib import Path
from struct import iter_unpack

PLAN = Path(__file__).resolve().parents[2] / (
    'dsig-v2/crates/dsig-solana-wire/src/row_bank/word/jsp2.bin')
MASK = (1 << 320) - 1
TOP = sum(1 << (64*i+63) for i in range(5))


def mul(a, b):
    """Shift and reduce in the native wire field, one coefficient at a time."""
    out = 0
    for _ in range(5):
        x = a
        for _ in range(64):
            if b & 1:
                out ^= x
            b >>= 1
            high = x & TOP
            x = ((x ^ high) << 1) ^ ((high >> 63) * 27)
        high = a >> 256
        a = ((a << 64) & MASK) ^ high ^ (high << 128)
    return out


def eq(point):
    values = [1]
    for x in point:
        hi = [mul(v, x) for v in values]
        values = [a ^ b for a, b in zip(values, hi)] + hi
    return values


def tape(trace, pending):
    # Each recorded preimage after the first carries the preceding output.
    result = bytearray()
    while trace:
        size = int.from_bytes(trace[:4], 'little')
        assert len(trace) >= 4 + size and size >= 72
        result.extend(trace[12:76])
        trace = trace[4+size:]
    result = result[64:] + pending[8:72]
    assert len(result) == 264*64
    return result


def evaluate(trace, pending, plan):
    frames = tape(trace, pending)

    def draw(i):
        return int.from_bytes(frames[64*i:64*i+40], 'little')

    reg = [0] * 784
    reg[6:8] = [draw(30), 1]
    r = [draw(12+i) for i in range(18)]
    rho = [draw(31+i) for i in range(19)]
    for off, point in [(8,r[:6]), (72,rho[:6]), (136,r[6:12]),
                       (200,r[12:]), (264,rho[12:]), (392,r[6:9]),
                       (400,rho[6:9]), (408,r[9:12]), (416,rho[9:12]),
                       (424,r[:3]), (432,rho[:3]), (440,r[3:6]), (448,rho[3:6])]:
        reg[off:off+(1 << len(point))] = eq(point)
    program = iter(w for w, in iter_unpack('<H', plan))

    def operand():
        value = 0
        for word in program:
            value ^= reg[word & 32767]
            if word & 32768:
                return value
        raise ValueError('missing operand terminator')

    for dst in program:
        value = mul(operand(), operand())
        index = dst & 32767
        reg[index] = value if dst & 32768 else reg[index] ^ value

    # Cross-check the weight against the native verifier's bank. Slot 95
    # combines lambda times the word weight and the initial batch coefficient.
    lam = draw(263)
    batch = 1
    for _ in range(26):
        batch = mul(batch, lam)
    for i in range(243, 263):
        batch = mul(batch, draw(i))
    slot95 = int.from_bytes(pending[1040+240*95:1080+240*95], 'little')
    assert mul(reg[2], lam) ^ batch == slot95
    return b''.join(((v >> (64*i)) & ((1 << 64)-1)).to_bytes(32, 'big')
                    for v in reg[1:3] for i in range(5))
