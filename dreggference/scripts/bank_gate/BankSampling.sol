// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.30;
import "./KeccakOpenings.sol";

/// Fixed Run10 joint-zero geometry. This checks Fiat–Shamir sampling and
/// Merkle membership. It does not decide the arithmetic claims or pay.
contract BankSampling is KeccakOpenings {
    // Static words from the verifier's protocol, layout and fixed XOF circuit.
    bytes32 constant PREFIX = 0x5e9baa2f6543742ee54ed1e4f3f20766382014578e375db65a1c3ce7524d4d27;
    bytes32 constant CIRCUIT = 0xcbea92065d5c392be0a106e008f27039f45aa679d1847272dc125089b694ea77;

    function sample(bytes32 statement, bytes calldata a, bytes calldata first, bytes calldata second)
        external view returns (bytes32 finalFrame)
    {
        // a contains only the 6847 absorbed words. No draw values, opcodes,
        // proof-supplied control flow, additional roots or expected frame.
        require(a.length == 6847 * 8 && keccak256(a[:27*8]) == PREFIX);
        require(bytes32(a[27*8:31*8]) == statement && bytes8(a[31*8:32*8]) == 0);
        require(keccak256(a[38*8:47*8]) == CIRCUIT);
        require(bytes24(a[582*8:585*8]) == hex"010000000000000028000000000000005749524547454e31");
        require(bytes32(a[585*8:589*8]) == statement);
        uint256[288] memory seen;
        uint256 n;
        uint256 m;
        assembly ("memory-safe") {
            // Close an absorb run plus the previous draw cursor. Domains 4
            // and 5 produce the 64-byte chain, in transcript byte order.
            function close(p, size, op, consumed) {
                mstore8(add(p, 1), op)
                mstore8(add(p, 2), consumed)
                let lo := keccak256(p, size)
                mstore8(p, 5)
                let hi := keccak256(p, size)
                mstore(p, shl(192, 0x0400004452474631))
                mstore(add(p, 8), lo)
                mstore(add(p, 40), hi)
            }
            // Discard draw outputs used only by arithmetic. Preserve their
            // effects on the state, including the cursor on exact refills.
            function rounds(p, at, repeat, absorb, draw) -> end {
                let len := mul(absorb, 8)
                end := add(at, mul(repeat, len))
                for {} lt(at, end) { at := add(at, len) } {
                    calldatacopy(add(p, 72), at, len)
                    close(p, add(72, len), iszero(draw), byte(2, mload(p)))
                    let left := draw
                    for {} gt(left, 8) { left := sub(left, 8) } { close(p, 72, 0, 8) }
                    mstore8(add(p, 2), left)
                }
            }
            let p := mload(0x40)
            mstore(p, shl(192, 0x0400004452474631))
            mstore(add(p, 8), 0)
            mstore(add(p, 40), 0)
            let at := rounds(p, a.offset, 1, 47, 125)
            at := rounds(p, at, 26, 15, 5)
            at := rounds(p, at, 14, 10, 5)
            at := rounds(p, at, 1, 12, 115)
            at := rounds(p, at, 1, 15, 5)
            at := rounds(p, at, 24, 10, 5)
            at := rounds(p, at, 1, 16, 5)
            at := rounds(p, at, 25, 10, 5)
            // Two consecutive aligns, the second has nothing to close.
            at := rounds(p, at, 1, 5, 0)
            at := rounds(p, at, 1, 320, 10)
            at := rounds(p, at, 6, 20, 10)
            at := rounds(p, at, 1, 26, 10)
            at := rounds(p, at, 2, 20, 10)
            at := rounds(p, at, 1, 5135, 5)
            at := rounds(p, at, 9, 10, 5)
            at := rounds(p, at, 1, 1, 1)
            if iszero(eq(at, add(a.offset, a.length))) { revert(0,0) }
            if and(shr(232, mload(add(p, 8))), 0xffff0f) { revert(0,0) } // 20 low LE bits
            function mark(base, q) -> fresh {
                let ptr := add(base, shl(5, shr(8, q)))
                let bit := shl(and(q, 255), 1)
                fresh := iszero(and(bit, mload(ptr)))
                mstore(ptr, or(bit, mload(ptr)))
            }
            let cursor := 1
            for { let i := 0 } lt(i, 173) { i := add(i,1) } {
                if eq(cursor, 8) { close(p, 72, 0, 8) cursor := 0 }
                let x := mload(add(add(p, 8), mul(cursor, 8)))
                let q := or(byte(0, x), shl(8, byte(1, x)))
                n := add(n, mark(seen, q))
                m := add(m, mark(add(seen, 8192), shr(3, q)))
                cursor := add(cursor, 1)
            }
            mstore8(add(p, 2), cursor)
            finalFrame := keccak256(p, 72)
        }
        // Strict ordering in verify plus exact cardinality and membership
        // suffice for equality of the two query sets, including collisions.
        checkSet(first, seen, 0, n, 512);
        checkSet(second, seen, 256, m, 320);
        require(this.verify(0,16,bytes32(a[32*8:36*8]),bytes16(a[36*8:38*8]),first));
        require(this.verify(1,13,bytes32(a[1555*8:1559*8]),bytes16(a[1559*8:1561*8]),second));
    }

    function checkSet(bytes calldata opening, uint256[288] memory seen, uint256 base, uint256 count, uint256 width)
        private pure
    {
        require(uint32(bytes4(opening[:4])) == count && uint32(bytes4(opening[4:8])) == width);
        for (uint256 i; i<count; i++) {
            uint256 pos = 8 + i*(width+8);
            uint256 q = uint64(bytes8(opening[pos:pos+8]));
            require(seen[base + (q >> 8)] & (1 << (q & 255)) != 0);
        }
    }
}
