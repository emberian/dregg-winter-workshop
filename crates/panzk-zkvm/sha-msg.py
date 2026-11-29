"""Wrap the externalized slice in a crep-eval vector for one run.

    lean/.lake/build/bin/panzk-zkvm-emit | python3 crates/panzk-zkvm/sha-msg.py > crates/panzk-zkvm/sha-msg.sexp

The program text comes from Lean (`PanZk.Zkvm.sliceExt`). This script supplies the states of
one run: the base address, the public digest and the responses in the initial state, and the
requests and loaded values in the final one. `panzk-emit` checks both against `Crep.evaluate`.
"""
import hashlib
import sys

MAGIC = int.from_bytes(b"panzkv01", "little")
BASE = 4096
payload = bytes((7 * i + 3) & 0xFF for i in range(32))
digest = hashlib.sha256(payload).digest()
D = [int.from_bytes(digest[8 * c : 8 * c + 8], "little") for c in range(4)]

prog = sys.stdin.read().strip()
init = [BASE] + D + [0] * 21 + [MAGIC, 32] + D
fin = list(init)
fin[6], fin[7] = MAGIC, 32
fin[12], fin[13] = BASE, BASE + 8
for i in range(4):
    fin[14 + i] = BASE + 16 + 8 * i
    fin[18 + i] = BASE + 48 + 8 * i
    fin[22 + i] = BASE + 48 + 8 * i
    fin[8 + i] = D[i]


def state(vs):
    loc = " ".join(f"({i} (Word {v}))" for i, v in enumerate(vs))
    return (
        f"(state (locals ({loc})) (globals ()) (memaddrs ()) (memory ()) (sh_memaddrs ()) (clock 0) (be 0) "
        "(base_addr 0) (top_addr 4096) (code ()) (ffi 0) (io_events ()))"
    )


print(f'(crep-eval (name "sha-msg") (prog {prog}) (state {state(init)}) (result (None)) (final {state(fin)}))')
