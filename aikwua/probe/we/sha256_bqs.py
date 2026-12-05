"""A Boolean quadratic system (BQS) for "m is a preimage of h under SHA-256",
in the shape Praxis (ePrint 2026/2971, Section 4) encrypts to.

A BQS over F_q (q = BN254's group order) has Boolean unknowns w_1..w_N, with
w_0 = 1, and constraints  sum_f <a_f, w> * <b_f, w> = <c, w>.  Booleanity of
every unknown is enforced by Praxis's QAP, not by constraints here.

Encoding (every value below is far smaller than q, so nothing wraps):
  * a word is 32 affine forms over the unknowns; rotations and shifts permute
    forms and cost nothing;
  * XOR3 and MAJ of bits a, b, c share one linear constraint
        a + b + c = s + 2 m,   s, m fresh Boolean,
    which forces s = a xor b xor c and m = maj(a, b, c);
  * Ch(e, f, g) = e (f - g) + g is one product and one fresh unknown;
  * a sum of k words mod 2^32 is one linear constraint
        sum_j sum_i 2^i x_{j,i} = sum_i 2^i z_i + 2^32 sum_t 2^t c_t
    with fresh Boolean output bits z and enough carry bits c for the largest
    possible carry, which forces z to be the sum mod 2^32;
  * the final feed-forward compares with the public digest h, so it needs only
    the carry bit of each word.
Constants are folded when every input of an operation is constant.

The statement is a single-block message of LEN bytes with SHA-256's standard
padding (so the digest is hashlib.sha256's).  The witness is the message bits
and every intermediate unknown.
"""
import hashlib
import struct

Q = 21888242871839275222246405745257275088548364400416034343698204186575808495617

K = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]
IV = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]


class Form:
    """An affine form over the unknowns: {wire: coef}; wire 0 is the constant 1."""
    __slots__ = ("t",)

    def __init__(self, t=None):
        self.t = {i: c for i, c in (t or {}).items() if c}

    @staticmethod
    def const(v):
        return Form({0: v})

    @staticmethod
    def var(i):
        return Form({i: 1})

    def is_const(self):
        return all(i == 0 for i in self.t)

    def cval(self):
        return self.t.get(0, 0)

    def __add__(self, o):
        t = dict(self.t)
        for i, c in o.t.items():
            t[i] = t.get(i, 0) + c
        return Form(t)

    def scale(self, k):
        return Form({i: c * k for i, c in self.t.items()})

    def __sub__(self, o):
        return self + o.scale(-1)

    def ev(self, w):
        return sum(c * w[i] for i, c in self.t.items())


ONE = Form.const(1)


class Builder:
    def __init__(self, track=True):
        self.n = 0                      # unknowns w_1..w_n
        self.cons = []                  # (products [(a, b)], rhs) meaning sum a*b = rhs
        self.w = [1] if track else None  # honest witness, built alongside

    def fresh(self, value=None):
        self.n += 1
        if self.w is not None:
            assert value in (0, 1)
            self.w.append(value)
        return Form.var(self.n)

    def val(self, f):
        return None if self.w is None else f.ev(self.w)

    def linear(self, lhs, rhs):
        """Constraint lhs = rhs, written as 1 * lhs = rhs."""
        self.cons.append(([(ONE, lhs)], rhs))

    # --- bit operations ---------------------------------------------------
    def xor_maj(self, a, b, c):
        if a.is_const() and b.is_const() and c.is_const():
            s = a.cval() + b.cval() + c.cval()
            return Form.const(s & 1), Form.const(s >> 1)
        tot = self.val(a + b + c)
        s = self.fresh(None if tot is None else tot & 1)
        m = self.fresh(None if tot is None else tot >> 1)
        self.linear(a + b + c, s + m.scale(2))
        return s, m

    def ch(self, e, f, g):
        if e.is_const():
            return f if e.cval() else g
        if f.is_const() and g.is_const() and f.cval() == g.cval():
            return f
        if f.is_const() and g.is_const():
            return (e.scale(f.cval() - g.cval()) + g)      # affine in e
        v = self.val(e)
        x = self.fresh(None if v is None else (self.val(f) if v else self.val(g)))
        self.cons.append(([(e, f - g)], x - g))
        return x

    # --- word operations --------------------------------------------------
    def xor3w(self, a, b, c):
        return [self.xor_maj(a[i], b[i], c[i])[0] for i in range(32)]

    def majw(self, a, b, c):
        return [self.xor_maj(a[i], b[i], c[i])[1] for i in range(32)]

    def chw(self, e, f, g):
        return [self.ch(e[i], f[i], g[i]) for i in range(32)]

    def add(self, words):
        """Sum mod 2^32 of words (lists of 32 forms, bit i = 2^i)."""
        lhs = Form()
        maxsum = 0
        for wd in words:
            for i, f in enumerate(wd):
                lhs = lhs + f.scale(1 << i)
            if all(f.is_const() for f in wd):
                maxsum += sum(f.cval() << i for i, f in enumerate(wd))
            else:
                maxsum += (1 << 32) - 1
        if lhs.is_const():
            v = lhs.cval() & 0xffffffff
            return [Form.const((v >> i) & 1) for i in range(32)]
        total = self.val(lhs)
        z = [self.fresh(None if total is None else (total >> i) & 1) for i in range(32)]
        ncarry = (maxsum >> 32).bit_length()
        cy = [self.fresh(None if total is None else (total >> (32 + t)) & 1) for t in range(ncarry)]
        rhs = Form()
        for i in range(32):
            rhs = rhs + z[i].scale(1 << i)
        for t in range(ncarry):
            rhs = rhs + cy[t].scale(1 << (32 + t))
        self.linear(lhs, rhs)
        return z

    def add_eq(self, words, target):
        """Constraint: sum of words = target (a public 32-bit constant) mod 2^32."""
        lhs = Form()
        maxsum = 0
        for wd in words:
            for i, f in enumerate(wd):
                lhs = lhs + f.scale(1 << i)
            maxsum += (1 << 32) - 1
        total = self.val(lhs)
        ncarry = (maxsum >> 32).bit_length()
        cy = [self.fresh(None if total is None else (total >> (32 + t)) & 1) for t in range(ncarry)]
        rhs = Form.const(target)
        for t in range(ncarry):
            rhs = rhs + cy[t].scale(1 << (32 + t))
        self.linear(lhs, rhs)


def cword(v):
    return [Form.const((v >> i) & 1) for i in range(32)]


def rotr(x, r):
    return [x[(i + r) % 32] for i in range(32)]


def shr(x, r):
    return [x[i + r] if i + r < 32 else Form.const(0) for i in range(32)]


def compress(bld, state, block):
    """block: 16 words of forms; state: 8 words of forms. Returns the 8 words
    a..h after 64 rounds (before the feed-forward)."""
    W = list(block)
    for t in range(16, 64):
        s0 = bld.xor3w(rotr(W[t - 15], 7), rotr(W[t - 15], 18), shr(W[t - 15], 3))
        s1 = bld.xor3w(rotr(W[t - 2], 17), rotr(W[t - 2], 19), shr(W[t - 2], 10))
        W.append(bld.add([s1, W[t - 7], s0, W[t - 16]]))
    a, b, c, d, e, f, g, h = state
    for t in range(64):
        S1 = bld.xor3w(rotr(e, 6), rotr(e, 11), rotr(e, 25))
        chv = bld.chw(e, f, g)
        S0 = bld.xor3w(rotr(a, 2), rotr(a, 13), rotr(a, 22))
        mj = bld.majw(a, b, c)
        t1 = [h, S1, chv, cword(K[t]), W[t]]
        new_e = bld.add([d] + t1)
        new_a = bld.add(t1 + [S0, mj])
        a, b, c, d, e, f, g, h = new_a, a, b, c, new_e, e, f, g
    return [a, b, c, d, e, f, g, h]


def padded_block_words(msg_bits_forms, length):
    """Single 512-bit block: message bits (big-endian per byte) then the
    standard padding, as 16 big-endian words of forms (bit i = 2^i)."""
    assert length <= 55
    bits = list(msg_bits_forms)                     # MSB-first stream
    bits.append(Form.const(1))
    while len(bits) < 448:
        bits.append(Form.const(0))
    L = length * 8
    bits += [Form.const((L >> (63 - i)) & 1) for i in range(64)]
    words = []
    for j in range(16):
        chunk = bits[32 * j:32 * j + 32]          # MSB first
        words.append([chunk[31 - i] for i in range(32)])
    return words


def build(digest, length, message=None):
    """BQS for: exists m in {0,1}^(8*length) with sha256(m) = digest."""
    bld = Builder(track=message is not None)
    mbits = []
    for byte_i in range(length):
        for k in range(8):
            v = None if message is None else (message[byte_i] >> (7 - k)) & 1
            mbits.append(bld.fresh(v))
    block = padded_block_words(mbits, length)
    out = compress(bld, [cword(v) for v in IV], block)
    hw = struct.unpack(">8I", digest)
    for i in range(8):
        bld.add_eq([cword(IV[i]), out[i]], hw[i])
    return bld


def check(bld, w):
    """Every constraint holds over F_q and every unknown is Boolean."""
    if w[0] != 1 or any(x not in (0, 1) for x in w):
        return False
    for prods, rhs in bld.cons:
        if sum(a.ev(w) * b.ev(w) for a, b in prods) % Q != rhs.ev(w) % Q:
            return False
    return True


def stats(bld):
    fmax = max(len(p) for p, _ in bld.cons)
    nnz = 0
    for prods, rhs in bld.cons:
        for a, b in prods:
            nnz += len(a.t) + len(b.t)
        nnz += len(rhs.t)
    return {"unknowns": bld.n, "constraints": len(bld.cons), "fmax": fmax, "nonzeros": nnz}


def write_native(bld, path, pad_to=1):
    """PXBQS001 sparse statement for the native backend of
    github.com/matthewdgreen/praxis-witness-encryption (native/src/bqs.rs).
    Pads with tautological constraints 0 = 0 (written 1 * 0 = 0) to a
    multiple of pad_to, as the backend's remainder chunking requires."""
    cons = list(bld.cons)
    while len(cons) % pad_to:
        cons.append(([(ONE, Form())], Form()))
    fmax = max(len(p) for p, _ in cons)
    with open(path, "xb") as out:
        out.write(b"PXBQS001" + struct.pack("<QQQ", bld.n, len(cons), fmax))

        def form(f):
            terms = sorted((i, c % Q) for i, c in f.t.items() if c % Q)
            out.write(struct.pack("<Q", len(terms)))
            for i, c in terms:
                out.write(struct.pack("<Q", i) + c.to_bytes(32, "little"))
        for prods, rhs in cons:
            out.write(struct.pack("<Q", len(prods)))
            for a, b in prods:
                form(a)
                form(b)
            form(rhs)
    return len(cons)


def write_witness(w, path):
    with open(path, "xb") as out:
        out.write(bytes(w))


if __name__ == "__main__":
    import json
    import sys
    msg = b"witness encryption probe, one SHA-256 block, 55 bytes!"[:55].ljust(55, b".")
    d = hashlib.sha256(msg).digest()
    bld = build(d, len(msg), msg)
    print(json.dumps(stats(bld)))
    assert check(bld, bld.w)
    if len(sys.argv) > 1:
        n = write_native(bld, sys.argv[1] + ".bqs", pad_to=11)
        write_witness(bld.w, sys.argv[1] + ".witness")
        print("wrote", n, "constraints")
