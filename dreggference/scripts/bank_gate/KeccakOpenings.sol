// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.30;

/// Reconstructs a binary Merkle root from sorted leaf openings and their shared frontier.
contract KeccakOpenings {
    /// opening = BE32 count || BE32 fiber width || (BE64 index || fiber)* || sibling[48]*.
    /// Roots and leaf coordinates here are supplied by the caller.
    function verify(
        uint64 tree, uint8 height, bytes32 rootFirst, bytes16 rootLast, bytes calldata opening
    ) external pure returns (bool) {
        assembly ("memory-safe") {
            function refuse() {
                mstore(0, 0)
                return(0, 32)
            }

            // Header layout: domain || BE64 tree || BE64 level || BE64 index || branch.
            function header(ptr, domain, treeId, level, index) {
                mstore(ptr, or(shl(248, domain), or(shl(184, treeId), or(shl(120, level), shl(56, index)))))
            }

            function digest(ptr, length) -> first, last {
                first := keccak256(ptr, length)
                mstore8(add(ptr, 25), 1)
                last := and(keccak256(ptr, length), shl(128, not(0)))
            }

            let pos := opening.offset
            let end := add(pos, opening.length)
            if or(lt(opening.length, 8), gt(height, 63)) { refuse() }
            let count := shr(224, calldataload(pos))
            let width := shr(224, calldataload(add(pos, 4)))
            pos := add(pos, 8)
            if or(iszero(count), iszero(width)) { refuse() }
            if gt(add(pos, mul(count, add(8, width))), end) { refuse() }

            // A frontier entry holds index and both words of its 48-byte digest.
            let frontier := mload(0x40)
            let scratch := add(frontier, mul(count, 96))
            let payload := add(scratch, 26)
            let prev := 0
            for { let i := 0 } lt(i, count) { i := add(i, 1) } {
                let index := shr(192, calldataload(pos))
                if shr(height, index) { refuse() }
                if and(iszero(iszero(i)), iszero(gt(index, prev))) { refuse() }
                prev := index
                header(scratch, 0x1a, tree, 0, index)
                calldatacopy(payload, add(pos, 8), width)
                let first, last := digest(scratch, add(26, width))
                let entry := add(frontier, mul(i, 96))
                mstore(entry, index)
                mstore(add(entry, 32), first)
                mstore(add(entry, 64), last)
                pos := add(pos, add(width, 8))
            }

            // Each parent replaces one or two consumed entries, leaving unread entries intact.
            for { let level := 1 } iszero(gt(level, height)) { level := add(level, 1) } {
                let nextCount := 0
                for { let i := 0 } lt(i, count) {} {
                    let entry := add(frontier, mul(i, 96))
                    let index := mload(entry)
                    let first := mload(add(entry, 32))
                    let last := mload(add(entry, 64))
                    let otherFirst := 0
                    let otherLast := 0
                    i := add(i, 1)
                    switch and(lt(i, count), eq(mload(add(entry, 96)), xor(index, 1)))
                    case 1 {
                        otherFirst := mload(add(entry, 128))
                        otherLast := mload(add(entry, 160))
                        i := add(i, 1)
                    }
                    default {
                        if gt(add(pos, 48), end) { refuse() }
                        otherFirst := calldataload(pos)
                        otherLast := calldataload(add(pos, 32))
                        pos := add(pos, 48)
                    }
                    let parent := shr(1, index)
                    header(scratch, 0x1b, tree, level, parent)
                    switch and(index, 1)
                    case 0 {
                        mstore(payload, first)
                        mstore(add(payload, 32), last)
                        mstore(add(payload, 48), otherFirst)
                        mstore(add(payload, 80), otherLast)
                    }
                    default {
                        mstore(payload, otherFirst)
                        mstore(add(payload, 32), otherLast)
                        mstore(add(payload, 48), first)
                        mstore(add(payload, 80), last)
                    }
                    first, last := digest(scratch, 122)
                    let next := add(frontier, mul(nextCount, 96))
                    mstore(next, parent)
                    mstore(add(next, 32), first)
                    mstore(add(next, 64), last)
                    nextCount := add(nextCount, 1)
                }
                count := nextCount
            }
            if or(iszero(eq(pos, end)), iszero(eq(count, 1))) { refuse() }
            mstore(0, and(eq(mload(add(frontier, 32)), rootFirst), eq(mload(add(frontier, 64)), rootLast)))
            return(0, 32)
        }
    }
}
