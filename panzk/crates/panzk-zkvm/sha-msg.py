"""Wrap the externalized slice in a crep-eval vector for one run.

    lean/.lake/build/bin/panzk-zkvm-emit program K | python3 crates/panzk-zkvm/sha-msg.py K > VECTOR

The program text comes from Lean (`PanZk.Zkvm.sliceK K`, a payload of K words). This script
supplies the states of one run: the base address, the public digest and the responses in the
initial state, and the requests and loaded values in the final one. `panzk-emit` checks both
against `Crep.evaluate`; `panzk-zkvm-emit gates` reads the layout from the initial state.
"""
import hashlib
import sys

K = int(sys.argv[1]) if len(sys.argv) > 1 else 4
MAGIC = int.from_bytes(b"panzkv01", "little")
BASE = 4096
payload = bytes((7 * i + 3) & 0xFF for i in range(8 * K))
digest = hashlib.sha256(payload).digest()
D = [int.from_bytes(digest[8 * c : 8 * c + 8], "little") for c in range(4)]


def req(i):
    return 12 + i


def resp(i):
    return 22 + K + i


prog = sys.stdin.read().strip()
init = [0] * (28 + K)
init[0] = BASE
init[1:5] = D
init[resp(0)], init[resp(1)] = MAGIC, 8 * K
init[resp(2) : resp(6)] = D
fin = list(init)
fin[6], fin[7] = MAGIC, 8 * K
fin[req(0)], fin[req(1)] = BASE, BASE + 8
for i in range(K):
    fin[req(2 + i)] = BASE + 16 + 8 * i
for j in range(4):
    fin[req(2 + K + j)] = BASE + 16 + 8 * K + 8 * j
    fin[req(6 + K + j)] = BASE + 16 + 8 * K + 8 * j
    fin[8 + j] = D[j]


def state(vs):
    loc = " ".join(f"({i} (Word {v}))" for i, v in enumerate(vs))
    return (
        f"(state (locals ({loc})) (globals ()) (memaddrs ()) (memory ()) (sh_memaddrs ()) (clock 0) (be 0) "
        "(base_addr 0) (top_addr 4096) (code ()) (ffi 0) (io_events ()))"
    )


print(f'(crep-eval (name "sha-msg") (prog {prog}) (state {state(init)}) (result (None)) (final {state(fin)}))')
