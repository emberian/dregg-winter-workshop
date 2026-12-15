// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.30;

import {ProofAnchor} from "./ProofAnchor.sol";

/// @notice A consumer pins its initial, independently audited snapshots.
/// Anyone may demonstrate an exact growing union. Publishing a digest
/// confers no approval. No new theorem or DA check is implied by a merge.
contract ApprovedUnion {
    ProofAnchor public immutable anchor;
    bytes32 public immutable policy;
    mapping(bytes32 => bool) public approved;
    event Merged(bytes32 indexed child, bytes32 indexed left, bytes32 indexed right);

    constructor(ProofAnchor registry, bytes32 policyId, bytes32[] memory trusted) {
        anchor = registry;
        policy = policyId;
        for (uint256 i; i < trusted.length; ++i) {
            require(registry.published(trusted[i]), "missing seed");
            approved[trusted[i]] = true;
        }
    }

    function root(bytes32[] memory nodes, uint256 n) private pure returns (bytes32) {
        require(n != 0, "empty");
        while (n > 1) {
            for (uint256 i; i < n; i += 2) {
                bytes32 b = i + 1 < n ? nodes[i + 1] : nodes[i];
                nodes[i >> 1] = sha256(abi.encodePacked(hex"03", nodes[i], b));
            }
            n = (n + 1) >> 1;
        }
        return nodes[0];
    }

    function digest(bytes32 parents, bytes32[] memory layer, uint256 n) private view returns (bytes32) {
        return sha256(abi.encodePacked(hex"04", policy, parents, uint64(n), root(layer, n)));
    }

    function ordered(bytes calldata a, bytes calldata b) private pure returns (bool) {
        for (uint256 i; i < 96; i += 32) {
            bytes32 x = bytes32(a[i:i + 32]);
            bytes32 y = bytes32(b[i:i + 32]);
            if (x != y) return x < y;
        }
        return false;
    }

    /// 97 bytes per distinct entry, ending in a bit mask of containing parents.
    /// A shared row occurs once. The parent IDs must be in ascending order.
    function merge(bytes32 leftHistory, bytes32 rightHistory, bytes calldata rows) external returns (bytes32 child) {
        uint256 n = rows.length / 97;
        require(n > 1 && n <= 65536 && n * 97 == rows.length, "size");
        bytes32[] memory all = new bytes32[](n);
        bytes32[] memory a = new bytes32[](n);
        bytes32[] memory b = new bytes32[](n);
        uint256 na;
        uint256 nb;
        for (uint256 j; j < n; ++j) {
            uint256 i = j * 97;
            uint8 mask = uint8(rows[i + 96]);
            require(mask > 0 && mask <= 3, "mask");
            if (j > 0) require(ordered(rows[i - 97:i - 1], rows[i:i + 96]), "order");
            bytes32 leaf = sha256(abi.encodePacked(hex"02", rows[i:i + 96]));
            all[j] = leaf;
            if (mask & 1 != 0) a[na++] = leaf;
            if (mask & 2 != 0) b[nb++] = leaf;
        }
        require(na < n && nb < n, "no growth");
        bytes32 left = digest(leftHistory, a, na);
        bytes32 right = digest(rightHistory, b, nb);
        require(left < right && approved[left] && approved[right], "parents");
        child = digest(sha256(abi.encodePacked(hex"05", left, right)), all, n);
        if (!approved[child]) {
            approved[child] = true;
            anchor.publish(child);
            emit Merged(child, left, right);
        }
    }
}
