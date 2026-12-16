// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.30;

/// Checks the public word-level transcript record of an off-chain verifier.
contract TranscriptReplay {
    /// The record starts from the zero chain, with the format and context as its
    /// first absorbs. Each operation is a tag followed by eight little-endian bytes.
    function replay(bytes calldata calls) external pure returns (bytes32 finalFrameHash) {
        assembly {
            let end := add(calls.offset, calls.length)
            if mod(calls.length, 9) { revert(0, 0) }
            let frame := mload(0x40)
            mstore(frame, shl(192, 0x0400004452474631))
            let size := 72
            let consumed := 0

            function close(p, n, op) {
                mstore8(add(p, 1), op)
                let lo := keccak256(p, n)
                mstore8(p, 5)
                let hi := keccak256(p, n)
                mstore8(p, 4)
                mstore8(add(p, 1), 0)
                mstore8(add(p, 2), 0)
                mstore(add(p, 8), lo)
                mstore(add(p, 40), hi)
            }

            for { let at := calls.offset } lt(at, end) { at := add(at, 9) } {
                let record := shr(184, calldataload(at))
                let value := and(record, 0xffffffffffffffff)
                switch shr(64, record)
                case 0 {
                    mstore(add(frame, size), shl(192, value))
                    size := add(size, 8)
                }
                case 1 {
                    if or(or(gt(size, 72), iszero(consumed)), eq(consumed, 8)) {
                        close(frame, size, 0)
                        consumed := 0
                        size := 72
                    }
                    let offset := add(8, mul(8, consumed))
                    if iszero(eq(shr(192, mload(add(frame, offset))), value)) { revert(0, 0) }
                    consumed := add(consumed, 1)
                    mstore8(add(frame, 2), consumed)
                }
                case 2 {
                    if value { revert(0, 0) }
                    if or(consumed, gt(size, 72)) {
                        close(frame, size, 1)
                        consumed := 0
                        size := 72
                    }
                }
                default { revert(0, 0) }
            }
            finalFrameHash := keccak256(frame, size)
        }
    }
}
