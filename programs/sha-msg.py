import hashlib, struct, sys
MAGIC = int.from_bytes(b"panzkv01", "little")
BASE = 4096
payload = bytes((7 * i + 3) & 0xff for i in range(32))
digest = hashlib.sha256(payload).digest()
D = [int.from_bytes(digest[8*c:8*c+8], "little") for c in range(4)]
P = [int.from_bytes(payload[8*c:8*c+8], "little") for c in range(4)]
def add(k): return f"(Op (Add) ((Var 0) (Const {k})))" if k else "(Var 0)"
def assign(v, e): return f"(Assign {v} {e})"
steps = [assign(12, add(0)), assign(6, "(Var 26)"), assign(13, add(8)), assign(7, "(Var 27)")]
steps += [assign(14 + i, add(16 + 8 * i)) for i in range(4)]
steps += [assign(18 + i, add(48 + 8 * i)) for i in range(4)]
for i in range(4):
    steps += [assign(22 + i, add(48 + 8 * i)), assign(8 + i, f"(Var {28 + i})")]
def xor(a, b): return f"(Op (Xor) ({a} {b}))"
def orr(a, b): return f"(Op (Or) ({a} {b}))"
acc = orr(xor("(Var 6)", f"(Const {MAGIC})"), xor("(Var 7)", "(Const 32)"))
for i in range(4):
    acc = orr(acc, xor(f"(Var {8 + i})", f"(Var {1 + i})"))
steps.append(assign(5, acc))
prog = steps[-1]
for s in reversed(steps[:-1]):
    prog = f"(Seq {s} {prog})"
init = [BASE] + D + [0] * 21 + [MAGIC, 32] + D
fin = list(init)
fin[12] = BASE; fin[6] = MAGIC; fin[13] = BASE + 8; fin[7] = 32
for i in range(4): fin[14 + i] = BASE + 16 + 8 * i
for i in range(4): fin[18 + i] = BASE + 48 + 8 * i
for i in range(4): fin[22 + i] = BASE + 48 + 8 * i; fin[8 + i] = D[i]
fin[5] = 0
def state(vs):
    loc = " ".join(f"({i} (Word {v}))" for i, v in enumerate(vs))
    return f"(state (locals ({loc})) (globals ()) (memaddrs ()) (memory ()) (sh_memaddrs ()) (clock 0) (be 0) (base_addr 0) (top_addr 4096) (code ()) (ffi 0) (io_events ()))"
print(f'(crep-eval (name "sha-msg") (prog {prog}) (state {state(init)}) (result (None)) (final {state(fin)}))')
print("payload", payload.hex(), "digest", digest.hex(), "P", P, "D", D, "MAGIC", MAGIC, file=sys.stderr)
