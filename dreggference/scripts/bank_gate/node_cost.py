"""Concrete node pricing, not a verifier. Needs the Lean Zku1SemVmVerifier build."""

import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from row_effects import (
    compile_control,
    local_osaka,
    transaction_sender,
    word,
    sig,
    VAULT,
)


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    code = compile_control(
        """
        // SPDX-License-Identifier: AGPL-3.0-or-later
        pragma solidity ^0.8.30;
        interface Nodes { function binHashNode(uint256,uint256,uint256,bytes calldata)
            external view returns(bytes memory); }
        contract Meter {
            function walk(address target, uint256 n, bytes calldata children) external view returns(bytes memory){
                bytes memory h;
                for(uint256 i=0;i<n;++i) h=Nodes(target).binHashNode(3,7,21+i,children);
                return h;
            }
        }
    """,
        "Meter",
    )
    # Cost control only. Preserve the width and address inputs, but change
    # the digest and framing. No existing proof is accepted with this hash.
    native = compile_control(
        """
// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.30;
contract NativeNode {
 function binHashNode(uint256 tree,uint256 level,uint256 index,bytes calldata children) external pure returns(bytes memory) {
    require(children.length == 96 && level != 0 && tree<=type(uint64).max && level<=type(uint64).max && index<=type(uint64).max);
    return abi.encodePacked(
        keccak256(abi.encodePacked(bytes1(0x1b),uint64(tree),uint64(level),uint64(index),bytes1(0x00),children)),
        bytes16(keccak256(abi.encodePacked(bytes1(0x1b),uint64(tree),uint64(level),uint64(index),bytes1(0x01),children))));
 }
}
""",
        "NativeNode",
    )
    case = json.loads((VAULT.parent / "kats/zku1_sub.json").read_text())["node"]
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        meter = send(code)["contractAddress"]
        children = bytes.fromhex(case["children"][2:])

        def branch(i):
            header = (
                bytes([27])
                + b"".join(n.to_bytes(8, "big") for n in (3, 7, 21))
                + bytes([i])
            )
            return bytes.fromhex(rpc("web3_sha3", "0x" + (header + children).hex())[2:])

        reference = (VAULT.parent / "Zku1SemVmVerifier.init.bin").read_bytes()
        for name, init, expected in [
            ("TurboSHAKE", reference, bytes.fromhex(case["digest"][2:])),
            ("native Keccak pair", native, branch(0) + branch(1)[:16]),
        ]:
            target = send(init)["contractAddress"]
            prefix = sig("walk(address,uint256,bytes)") + word(int(target, 16))
            payload = word(96) + word(96) + children

            def call(n):
                return prefix + word(n) + payload

            digest = bytes.fromhex(
                rpc("eth_call", {"to": meter, "data": "0x" + call(1).hex()}, "latest")[
                    2:
                ]
            )
            assert digest[:64] == word(32) + word(48) and digest[64:112] == expected
            gas = [int(send(call(n), meter)["gasUsed"], 16) for n in (1, 65)]
            print(name, gas, "gas per additional call", (gas[1] - gas[0]) / 64)


if __name__ == "__main__":
    main()
