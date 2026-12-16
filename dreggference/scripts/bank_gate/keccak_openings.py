"""Replay merged Keccak openings and measure transaction receipts on loopback Osaka.

The supplied roots and queries come from a captured verifier run. This checks
the Merkle opening relation. Slab arithmetic, transcript sampling and the
authority for roots and queries are outside the contract.
"""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from row_effects import compile_control, local_osaka, sig, transaction_sender, word


def decode(value):
    return bytes.fromhex(value.removeprefix("0x"))


def pack(tree):
    leaves = [(int(index), decode(fiber)) for index, fiber in tree["leaves"]]
    siblings = [decode(value) for value in tree["siblings"]]
    root = decode(tree["root"])
    if not leaves or len(root) != 48 or any(len(value) != 48 for value in siblings):
        raise ValueError("invalid digest or empty opening")
    width = len(leaves[0][1])
    if not width or any(len(fiber) != width for _, fiber in leaves):
        raise ValueError("inconsistent fiber width")
    leaves_wire = b"".join(index.to_bytes(8, "big") + fiber for index, fiber in leaves)
    opening = len(leaves).to_bytes(4, "big") + width.to_bytes(4, "big")
    return root, opening + leaves_wire + b"".join(siblings), 8 + len(leaves_wire)


def flip(data, offset):
    return data[:offset] + bytes([data[offset] ^ 1]) + data[offset + 1 :]


def replay(witness, alternate_root=None):
    code = compile_control((HERE / "KeccakOpenings.sol").read_text(), "KeccakOpenings")
    selector = sig("verify(uint64,uint8,bytes32,bytes16,bytes)")
    trees = witness["trees"] if isinstance(witness, dict) else witness
    if not trees:
        raise ValueError("no Merkle opening witnesses")
    if alternate_root is not None and len(alternate_root) != 48:
        raise ValueError("alternate root must contain 48 bytes")
    results = []
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        deployment = send(code)
        address = deployment["contractAddress"]
        for tree in trees:
            tree_id, height = int(tree["tree_id"]), int(tree["height"])
            root, opening, sibling_start = pack(tree)

            def call(t=tree_id, h=height, r=root, p=opening):
                return (
                    selector
                    + word(t)
                    + word(h)
                    + r
                    + bytes(16)
                    + word(160)
                    + word(len(p))
                    + p
                    + bytes(-len(p) % 32)
                )

            def check(data, expected):
                answer = rpc(
                    "eth_call", {"to": address, "data": "0x" + data.hex()}, "latest"
                )
                if int(answer, 16) != expected:
                    raise RuntimeError(
                        f"tree {tree_id}: unexpected opening decision {answer}"
                    )

            valid = call()
            check(valid, True)
            receipt = send(valid, address)
            tx = rpc("eth_getTransactionByHash", receipt["transactionHash"])
            if not (int(tx["r"], 16) and int(tx["s"], 16)):
                raise RuntimeError("missing transaction signature")
            mutations = {
                "tree": call(t=tree_id ^ 1),
                "root-first": call(r=flip(root, 0)),
                "root-last": call(r=flip(root, 32)),
                "height": call(h=height ^ 1),
                "index": call(p=flip(opening, 15)),
                "leaf": call(p=flip(opening, 16)),
                "truncated": call(p=opening[:-1]),
                "trailing": call(p=opening + bytes(48)),
            }
            if alternate_root is not None:
                mutations["alternate-root"] = call(r=alternate_root)
            if len(tree["leaves"]) > 1:
                width = int.from_bytes(opening[4:8], "big")
                second_index = 16 + width
                mutations["duplicate-index"] = call(
                    p=opening[:second_index]
                    + opening[8:16]
                    + opening[second_index + 8 :]
                )
            if sibling_start < len(opening):
                mutations["sibling-first"] = call(p=flip(opening, sibling_start))
                mutations["sibling-last"] = call(p=flip(opening, sibling_start + 32))
            for name, mutation in mutations.items():
                try:
                    check(mutation, False)
                except RuntimeError as error:
                    raise RuntimeError(f"mutation {name}: {error}") from error
            tokens = 4 * len(valid) - 3 * valid.count(0)
            result = dict(
                tree_id=tree_id,
                height=height,
                leaves=len(tree["leaves"]),
                siblings=len(tree["siblings"]),
                calldata=len(valid),
                gas=int(receipt["gasUsed"], 16),
                floor=21_000 + 10 * tokens,
                refused=list(mutations),
            )
            results.append(result)
            print(json.dumps(result), flush=True)
    totals = {
        key: sum(result[key] for result in results)
        for key in ("gas", "floor", "calldata")
    }
    print(
        json.dumps(
            dict(
                trees=len(results),
                deployment_gas=int(deployment["gasUsed"], 16),
                **totals,
            )
        ),
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument(
        "--alternate-root", type=decode, help="48-byte root for substitution control"
    )
    args = parser.parse_args()
    replay(json.loads(args.witness.read_text()), args.alternate_root)
