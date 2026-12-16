"""Rebuild the graph, check its semantics and exercise a one-wire substitution."""

import json
import random
import subprocess
from pathlib import Path

HERE = Path(__file__).parent.resolve()


def trace(graph, x, field):
    assert graph["inputs"] == list(range(len(x)))
    state = x.copy()
    for op, i, j, k in graph["ops"]:
        assert k == len(state) and 0 <= i < k and 0 <= j < k
        a, b = state[i], state[j]
        state.append({"add": a + b, "sub": a - b, "mul": a * b}[op] % field)
    assert graph["outputs"] == [len(state) - 1]
    return state


def reference(x, field):
    h = x[0]
    for a, b in zip(x[1::2], x[2::2], strict=True):
        h = (h + (h + a) * (h + b)) % field
    return h


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    good = subprocess.check_output([HERE / "run"])
    assert good == (HERE / "chain.json").read_bytes()
    chain = json.loads(good)
    other = json.loads(subprocess.check_output([HERE / "run", "--rewired"]))
    edits = [
        (i, a, b)
        for i, (a, b) in enumerate(zip(chain["ops"], other["ops"], strict=True))
        if a != b
    ]
    assert edits == [(151, ["add", 276, 279, 280], ["add", 75, 279, 280])]
    rng = random.Random(64)
    for field in (65521, 2**31 - 1, 2**252 + 27742317777372353535851937790883648493):
        changes = 0
        for _ in range(512):
            x = [rng.randrange(field) for _ in range(129)]
            h = reference(x, field)
            assert trace(chain, x, field)[-1] == h
            changes += trace(other, x, field)[-1] != h
        assert changes == 512

        # Force the changed skip source to equal the original value. Even
        # complete wire-value equality cannot identify the selected graph.
        x[75] = reference(x[:75], field)
        assert trace(chain, x, field) == trace(other, x, field)
        print(f"p={field} matched=512 rewire_changed={changes} equal_skip=pass")


if __name__ == "__main__":
    main()
