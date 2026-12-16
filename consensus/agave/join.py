import json
import subprocess
import sys
from pathlib import Path

from reverse_origin import reverse_origin

from capture import run
from export import export
from verify import verify

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "panzk/research/bank"))
from footer import check
from receive import HERE, receive

from capture import k

d = Path(sys.argv[1])
proofs = {}
open_code = "--open-code" in sys.argv


def gate(a, p, w, expected):
    slot = w["slot"]
    if open_code:
        from verify import authenticate, deployment

        _, changed, _ = authenticate(a, w)
        deployment(a, changed)
        print("program and marker in same bank", slot, a["elf"])
        return
    route = {
        "program": a["program"],
        "genesis": a["genesis"],
        "terms": p["terms"],
        "tier": p["tier"],
        "pin": p["pin"],
    }
    policy = {
        "slot": slot,
        "version": a["version"],
        "block": w["block"],
        "routes": [route],
    }
    if slot not in proofs:
        edge = d / f"{slot}.edge"
        edge.write_text(json.dumps(w))
        proof = d / f"{slot}.bin"
        subprocess.run(
            [HERE / "target/release/bank-xof", "prove", edge, proof, "joined"],
            check=True,
        )
        proofs[slot] = proof
    result = receive(policy, w, proofs[slot], "joined")
    check(
        result["records"] == [expected.hex()]
        and result["root"] == k(b"JSP2REV1/ACCOUNT/v1" + expected).hex(),
        "PanZK receiver",
    )
    print("proof", slot, proofs[slot].stat().st_size, result["root"])


with reverse_origin() as origin:
    orders = run(d, origin, open_code=open_code)
    policy = json.loads((d / "policy.json").read_text())
    subprocess.run(
        [
            "bash",
            "replay.sh",
            d,
            str(policy["rollback"] - 1),
            str(policy["expire"]["slot"]),
        ],
        check=True,
    )
    export(d)
    # Cross-check capture requests against the funded Origin objects before admission.
    for name, order in orders.items():
        label = "credit" if name == "fill" else name
        check(
            policy[label]["terms"] == order.terms.hex()
            and policy[label]["pin"] == order.pin().hex(),
            "independent funded request",
        )
        order.check(1)
    verified = verify(d, gate, recovery=True)
    for name, order in orders.items():
        record = verified["credit" if name == "fill" else name]
        request = policy["credit" if name == "fill" else name]
        if order.terms.hex() != request["terms"] or order.pin().hex() != request["pin"]:
            raise ValueError("funding changed")
        result = order.finish(record, split_refund=True)
        (d / f"{name}.result").write_text(json.dumps(result))
        print(
            name,
            result["outcome"],
            result["solver_delta"],
            result["maker_delta"],
            len(result["rejected"]),
        )
