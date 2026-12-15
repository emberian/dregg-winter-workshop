// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.30;

import {ProofAnchor} from "../src/ProofAnchor.sol";

interface Vm {
    function envOr(string calldata key, string calldata fallbackValue) external view returns (string memory);
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function skip(bool condition) external;
    function prank(address sender) external;
}

contract ProofAnchorTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    ProofAnchor anchor = new ProofAnchor();

    function testPermissionlessPublication() external {
        vm.prank(address(1));
        anchor.publish(0);
        vm.prank(address(2));
        anchor.publish(bytes32(uint256(1)));
        anchor.publish(0);
        require(anchor.published(0) && anchor.published(bytes32(uint256(1))));
    }

    function leaf(ProofAnchor.Entry memory e) internal pure returns (bytes32) {
        return sha256(abi.encodePacked(hex"02", e.claimId, e.receiptSha256, e.daId));
    }

    function node(bytes32 a, bytes32 b) internal pure returns (bytes32) {
        return sha256(abi.encodePacked(hex"03", a, b));
    }

    function testSingleEntry() external {
        ProofAnchor.Entry memory e = ProofAnchor.Entry("claim", "receipt", "DA");
        ProofAnchor.Checkpoint memory c = ProofAnchor.Checkpoint("policy", "parents", 1, leaf(e));
        bytes32[] memory path = new bytes32[](0);
        require(!anchor.includes(c, 0, e, path));
        anchor.publish(anchor.checkpointId(c));
        require(anchor.includes(c, 0, e, path));
        require(!anchor.includes(c, 1, e, path));
        c.policy = "other";
        require(!anchor.includes(c, 0, e, path));
        c.count = 0;
        anchor.publish(anchor.checkpointId(c));
        require(!anchor.includes(c, 0, e, path));
    }

    function testOddTree() external {
        ProofAnchor.Entry memory e = ProofAnchor.Entry("last", "receipt", "DA");
        bytes32 h = leaf(e);
        bytes32[] memory path = new bytes32[](2);
        path[0] = h;
        path[1] = "left subtree";
        ProofAnchor.Checkpoint memory c = ProofAnchor.Checkpoint("policy", "parents", 3, node(path[1], node(h, h)));
        anchor.publish(anchor.checkpointId(c));
        require(anchor.includes(c, 2, e, path));
        require(!anchor.includes(c, 3, e, path));
        // Even a published root matching a noncanonical padding node must fail.
        path[0] = "other";
        c.indexRoot = node(path[1], node(h, path[0]));
        anchor.publish(anchor.checkpointId(c));
        require(!anchor.includes(c, 2, e, path));
    }

    function testExactDepth() external {
        ProofAnchor.Entry memory e;
        ProofAnchor.Checkpoint memory c = ProofAnchor.Checkpoint("policy", "parents", 2, leaf(e));
        anchor.publish(anchor.checkpointId(c));
        require(!anchor.includes(c, 0, e, new bytes32[](0)));
        c.count = 1;
        c.indexRoot = node(leaf(e), 0);
        anchor.publish(anchor.checkpointId(c));
        require(!anchor.includes(c, 0, e, new bytes32[](1)));
    }

    function testMaxWidthLeftBranch() external {
        ProofAnchor.Entry memory e = ProofAnchor.Entry("first", "receipt", "DA");
        bytes32 h = leaf(e);
        bytes32[] memory path = new bytes32[](64);
        for (uint256 i; i < path.length; ++i) {
            path[i] = bytes32(i);
            h = node(h, path[i]);
        }
        ProofAnchor.Checkpoint memory c = ProofAnchor.Checkpoint("policy", "parents", type(uint64).max, h);
        anchor.publish(anchor.checkpointId(c));
        require(anchor.includes(c, 0, e, path));
        require(!anchor.includes(c, 1, e, path));
        e.daId = "other";
        require(!anchor.includes(c, 0, e, path));
    }

    function testRustFixture() external {
        string memory path = vm.envOr("PROOF_REPO_FIXTURE", string(""));
        vm.skip(bytes(path).length == 0);
        this.checkFixture(vm.readFileBinary(path));
    }

    function checkFixture(bytes calldata raw) external {
        require(raw.length >= 240 && (raw.length - 240) % 32 == 0, "fixture size");
        bytes32 id = bytes32(raw[:32]);
        ProofAnchor.Checkpoint memory c = ProofAnchor.Checkpoint(
            bytes32(raw[32:64]), bytes32(raw[64:96]), uint64(bytes8(raw[96:104])), bytes32(raw[104:136])
        );
        uint64 index = uint64(bytes8(raw[136:144]));
        ProofAnchor.Entry memory e =
            ProofAnchor.Entry(bytes32(raw[144:176]), bytes32(raw[176:208]), bytes32(raw[208:240]));
        bytes32[] memory path = new bytes32[]((raw.length - 240) / 32);
        for (uint256 i; i < path.length; ++i) {
            uint256 offset = 240 + 32 * i;
            path[i] = bytes32(raw[offset:offset + 32]);
        }
        require(anchor.checkpointId(c) == id, "checkpoint mismatch");
        anchor.publish(id);
        require(anchor.includes(c, index, e, path), "membership mismatch");
        e.receiptSha256 ^= bytes32(uint256(1));
        require(!anchor.includes(c, index, e, path), "receipt unbound");
    }
}
