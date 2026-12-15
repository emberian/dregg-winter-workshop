// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.30;
import {ApprovedUnion} from "../src/ApprovedUnion.sol";
import {ProofAnchor} from "../src/ProofAnchor.sol";
import {Vm} from "./ProofAnchor.t.sol";

contract ApprovedUnionTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    ProofAnchor anchor = new ProofAnchor();

    function testUntrustedPublication() external {
        bytes32[] memory seeds = new bytes32[](0);
        ApprovedUnion gate = new ApprovedUnion(anchor, "policy", seeds);
        anchor.publish("any");
        require(!gate.approved("any"));
        bytes memory rows = new bytes(194);
        rows[96] = 0x01;
        rows[97] = 0x01;
        rows[193] = 0x02;
        (bool ok,) = address(gate).call(abi.encodeCall(gate.merge, ("a", "b", rows)));
        require(!ok);
    }

    function testRustMerge() external {
        string memory path = vm.envOr("PROOF_REPO_MERGE", "");
        vm.skip(bytes(path).length == 0);
        this.checkMerge(vm.readFileBinary(path));
    }

    function checkMerge(bytes calldata raw) external {
        bytes32[] memory seeds = new bytes32[](2);
        seeds[0] = bytes32(raw[32:64]);
        seeds[1] = bytes32(raw[64:96]);
        bytes32 lh = bytes32(raw[96:128]);
        bytes32 rh = bytes32(raw[128:160]);
        bytes32 expected = bytes32(raw[160:192]);
        anchor.publish(seeds[0]);
        anchor.publish(seeds[1]);
        ApprovedUnion gate = new ApprovedUnion(anchor, bytes32(raw[:32]), seeds);
        bytes memory rows = raw[192:];
        require(!gate.approved(expected));
        require(gate.merge(lh, rh, rows) == expected);
        require(gate.approved(expected) && anchor.published(expected));
        vm.prank(address(0x123));
        require(gate.merge(lh, rh, rows) == expected);
        mutations(gate, lh, rh, raw[192:]);
    }

    function mutations(ApprovedUnion gate, bytes32 lh, bytes32 rh, bytes calldata raw) private {
        // Changed proof, invented entry, omitted entry, repeated entry, wrong history.
        bytes memory bad = raw;
        bad[32] ^= 0x01;
        reject(gate, lh, rh, bad);
        bad = raw;
        bad[96] = bytes1(uint8(bad[96]) % 3 + 1);
        reject(gate, lh, rh, bad);
        bad[96] = 0x00;
        reject(gate, lh, rh, bad);
        reject(gate, lh, rh, raw[97:]);
        reject(gate, lh, rh, bytes.concat(raw, raw[raw.length - 97:]));
        reject(gate, lh ^ bytes32(uint256(1)), rh, raw);
    }

    function reject(ApprovedUnion gate, bytes32 lh, bytes32 rh, bytes memory rows) private {
        (bool ok,) = address(gate).call(abi.encodeCall(gate.merge, (lh, rh, rows)));
        require(!ok);
    }
}
