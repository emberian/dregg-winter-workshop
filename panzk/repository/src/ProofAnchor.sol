// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.30;

/// @notice Anyone can record a digest. Clients choose which checkpoints to trust.
/// Membership alone says nothing about theorem validity or data availability.
contract ProofAnchor {
    struct Checkpoint {
        bytes32 policy;
        bytes32 parentsHash;
        uint64 count;
        bytes32 indexRoot;
    }

    struct Entry {
        bytes32 claimId;
        bytes32 receiptSha256;
        bytes32 daId;
    }

    mapping(bytes32 => bool) public published;
    event Published(bytes32 indexed checkpointId);

    /// @dev The first event's block dates publication. Replays have no effect.
    function publish(bytes32 id) external {
        if (published[id]) return;
        published[id] = true;
        emit Published(id);
    }

    function checkpointId(Checkpoint calldata c) public pure returns (bytes32) {
        return sha256(abi.encodePacked(hex"04", c.policy, c.parentsHash, c.count, c.indexRoot));
    }

    /// @param siblings Bottom up, including the repeated final node at each odd level.
    function includes(Checkpoint calldata c, uint64 index, Entry calldata entry, bytes32[] calldata siblings)
        external
        view
        returns (bool)
    {
        uint64 width = c.count;
        if (index >= width || !published[checkpointId(c)]) return false;
        bytes32 h = sha256(abi.encodePacked(hex"02", entry.claimId, entry.receiptSha256, entry.daId));
        for (uint256 i; i < siblings.length; ++i) {
            if (width == 1) return false;
            bytes32 sibling = siblings[i];
            if (index & 1 == 1) {
                h = sha256(abi.encodePacked(hex"03", sibling, h));
            } else {
                if (index == width - 1 && sibling != h) return false;
                h = sha256(abi.encodePacked(hex"03", h, sibling));
            }
            index >>= 1;
            width = (width >> 1) + (width & 1);
        }
        return width == 1 && h == c.indexRoot;
    }
}
