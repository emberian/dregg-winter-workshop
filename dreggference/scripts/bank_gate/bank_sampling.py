"""Joint Run10 KECCAK256 sampling and Merkle check on loopback Osaka."""

import json
import sys
from pathlib import Path
from keccak_openings import (
    HERE,
    compile_control,
    flip,
    local_osaka,
    pack,
    sig,
    transaction_sender,
    word,
)


def exercise(directory):
    code = (HERE / "BankSampling.sol").read_text()
    dependency = (
        (HERE / "KeccakOpenings.sol").read_text().split("pragma solidity ^0.8.30;")[1]
    )
    code = compile_control(
        code.replace('import "./KeccakOpenings.sol";', dependency), "BankSampling"
    )
    statement = bytes.fromhex((directory / "statement.hex").read_text())
    assert len(statement) == 40 and statement[-8:] == bytes(8)
    expected = (directory / "frame.hex").read_text()
    tape = (directory / "tape.bin").read_bytes()
    assert len(tape) == 7868 * 9
    absorbs = b"".join(
        tape[i + 1 : i + 9] for i in range(0, len(tape), 9) if tape[i] == 0
    )
    rows = json.loads((directory / "trees.json").read_text())
    (root0, first, _), (root1, second, _) = map(pack, rows)
    assert absorbs[32 * 8 : 38 * 8] == root0 and absorbs[1555 * 8 : 1561 * 8] == root1
    selector = sig("sample(bytes32,bytes,bytes,bytes)")

    def call(key=statement[:32], words=absorbs, left=first, right=second):
        tail = bytearray()
        head = selector + key
        for part in (words, left, right):
            head += word(128 + len(tail))
            tail += word(len(part)) + part + bytes(-len(part) % 32)
        return head + tail

    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        created = send(code)
        addr = created["contractAddress"]
        data = call()
        answer = rpc("eth_call", dict(data="0x" + data.hex(), to=addr), "latest")
        assert answer[2:] == expected, answer
        receipt = send(data, addr)
        tx = rpc("eth_getTransactionByHash", receipt["transactionHash"])
        assert int(tx["r"], 16) and int(tx["s"], 16)
        bad = {
            "statement": call(key=flip(statement[:32], 0)),
            "circuit": call(words=flip(absorbs, 39 * 8)),
            "recipe": call(words=flip(absorbs, 585 * 8)),
            "primary-root": call(words=flip(absorbs, 32 * 8)),
            "fold-root": call(words=flip(absorbs, 1555 * 8)),
            "nonce": call(words=flip(absorbs, -8)),
            "missing-word": call(words=absorbs[:-8]),
            "extra-word": call(words=absorbs + bytes(8)),
            "position": call(left=flip(first, 15)),
            "first-fiber": call(left=flip(first, 16)),
            "second-fiber": call(right=flip(second, 16)),
            "second-path": call(right=flip(second, len(second) - 1)),
            "swap": call(left=second, right=first),
        }
        for name, altered in bad.items():
            try:
                send(altered, addr, success=False)
            except RuntimeError as exc:
                raise RuntimeError(name) from exc
        print(
            json.dumps(
                dict(
                    frame=expected,
                    calldata=len(data),
                    gas=int(receipt["gasUsed"], 16),
                    floor=21000 + 40 * len(data) - 30 * data.count(0),
                    deployment=int(created["gasUsed"], 16),
                    leaves=[len(row["leaves"]) for row in rows],
                    refused=list(bad),
                )
            )
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    exercise(Path(sys.argv[1]))
