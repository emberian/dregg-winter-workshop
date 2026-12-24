// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

import {IBinPcsTerminal, TerminalVm} from "./BinPcsTerminal.t.sol";

/// Test-only low-polynomial evaluation on the same unpacked limbs as BinPcsTerminal.lean.
/// Coefficients are monomial, little-endian in the variable index. Each element has five
/// GF64 limbs, least significant first. The caller supplies the transcript challenges.
library LowSwar {
    function evaluate(uint256[1280] memory poly, uint256[40] memory tail) internal pure {
        assembly ("memory-safe") {
            // Space 64-bit limbs by 84 bits to carry sixteen Horner shifts before reduction.
            // H has at most 16 bits per lane. Therefore H*(1+X+X^3+X^4) fits in the low 20.
            function reduce(x) -> z {
                let h := and(shr(64, x), 0xfffff0000000000000000fffff0000000000000000fffff)
                let u := xor(h, shl(1, h))
                z := xor(and(x, 0xffffffffffffffff00000ffffffffffffffff00000ffffffffffffffff), xor(u, shl(3, u)))
            }
            // Table entry d is d(X)*r*Y^j, without reducing X. For each Y shift,
            // Y^5=Y^2+1 gives the next five limbs. Each entry uses a triple and a pair.
            function prepare(t, r) {
                let a := mload(r)
                let b := mload(add(r, 32))
                let c := mload(add(r, 64))
                let d := mload(add(r, 96))
                let e := mload(add(r, 128))
                for { let end := add(t, 5120) } lt(t, end) { t := add(t, 1024) } {
                    let x := or(a, or(shl(84, b), shl(168, c)))
                    let y := or(d, shl(84, e))
                    mstore(t, 0)
                    mstore(add(t, 32), 0)
                    for { let delta := 64 } lt(delta, 1024) { delta := shl(1, delta) } {
                        for { let p := t } lt(p, add(t, delta)) { p := add(p, 64) } {
                            mstore(add(p, delta), xor(mload(p), x))
                            mstore(add(add(p, delta), 32), xor(mload(add(p, 32)), y))
                        }
                        x := shl(1, x)
                        y := shl(1, y)
                    }
                    let hi := e
                    e := d
                    d := c
                    c := xor(b, hi)
                    b := a
                    a := hi
                }
            }
            // Lookup index 64 * ((r_j >> i) & 15) selects two adjacent
            // packed words. Combining the five results multiplies all Y limbs.
            function step(t, i, x, y, r0, r1, r2, r3, r4) -> a, b {
                let p := add(t, and(shl(6, shr(i, r0)), 960))
                a := xor(shl(4, x), mload(p))
                b := xor(shl(4, y), mload(add(p, 32)))
                p := add(add(t, 1024), and(shl(6, shr(i, r1)), 960))
                a := xor(a, mload(p))
                b := xor(b, mload(add(p, 32)))
                p := add(add(t, 2048), and(shl(6, shr(i, r2)), 960))
                a := xor(a, mload(p))
                b := xor(b, mload(add(p, 32)))
                p := add(add(t, 3072), and(shl(6, shr(i, r3)), 960))
                a := xor(a, mload(p))
                b := xor(b, mload(add(p, 32)))
                p := add(add(t, 4096), and(shl(6, shr(i, r4)), 960))
                a := xor(a, mload(p))
                b := xor(b, mload(add(p, 32)))
            }
            function butterfly(t, src, dest) {
                let x := 0
                let y := 0
                let r0 := mload(add(src, 160))
                let r1 := mload(add(src, 192))
                let r2 := mload(add(src, 224))
                let r3 := mload(add(src, 256))
                let r4 := mload(add(src, 288))
                // Constant shifts let the optimizer combine shifts and masks.
                // Each group of four nibbles produces at most 80 bits per lane.
                x, y := step(t, 60, x, y, r0, r1, r2, r3, r4)
                x, y := step(t, 56, x, y, r0, r1, r2, r3, r4)
                x, y := step(t, 52, x, y, r0, r1, r2, r3, r4)
                x, y := step(t, 48, x, y, r0, r1, r2, r3, r4)
                x := reduce(x)
                y := reduce(y)
                x, y := step(t, 44, x, y, r0, r1, r2, r3, r4)
                x, y := step(t, 40, x, y, r0, r1, r2, r3, r4)
                x, y := step(t, 36, x, y, r0, r1, r2, r3, r4)
                x, y := step(t, 32, x, y, r0, r1, r2, r3, r4)
                x := reduce(x)
                y := reduce(y)
                x, y := step(t, 28, x, y, r0, r1, r2, r3, r4)
                x, y := step(t, 24, x, y, r0, r1, r2, r3, r4)
                x, y := step(t, 20, x, y, r0, r1, r2, r3, r4)
                x, y := step(t, 16, x, y, r0, r1, r2, r3, r4)
                x := reduce(x)
                y := reduce(y)
                x, y := step(t, 12, x, y, r0, r1, r2, r3, r4)
                x, y := step(t, 8, x, y, r0, r1, r2, r3, r4)
                x, y := step(t, 4, x, y, r0, r1, r2, r3, r4)
                x, y := step(t, 0, x, y, r0, r1, r2, r3, r4)
                x := reduce(x)
                y := reduce(y)
                mstore(dest, xor(mload(src), and(x, 0xffffffffffffffff)))
                mstore(add(dest, 32), xor(mload(add(src, 32)), and(shr(84, x), 0xffffffffffffffff)))
                mstore(add(dest, 64), xor(mload(add(src, 64)), shr(168, x)))
                mstore(add(dest, 96), xor(mload(add(src, 96)), and(y, 0xffffffffffffffff)))
                mstore(add(dest, 128), xor(mload(add(src, 128)), shr(84, y)))
            }
            let table := mload(0x40)
            for { let n := 128 } n { n := shr(1, n) } {
                prepare(table, tail)
                let src := poly
                for { let dst := poly } lt(dst, add(poly, mul(n, 160))) { dst := add(dst, 160) } {
                    butterfly(table, src, dst)
                    src := add(src, 320)
                }
                tail := add(tail, 160)
            }
        }
    }
}

contract BinPcsSwarTest {
    TerminalVm private constant tools = TerminalVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    IBinPcsTerminal private constant probe = IBinPcsTerminal(address(0xB1C5));

    event log_named_uint(string key, uint256 value);

    function setUp() public {
        tools.etch(address(probe), tools.readFileBinary("artifacts/BinPcsTerminal.bin"));
    }

    function _fixture() private view returns (bytes memory segment, uint256[135] memory answers) {
        segment = tools.readFileBinary("test/fixtures/binpcs/jsp2.bin");
        require(segment.length == 12152 + 135 * 8);
        for (uint256 i; i < 135; ++i) {
            answers[i] = _limb(segment, 12152 + i * 8);
        }
        assembly ("memory-safe") { mstore(segment, 12152) }
    }

    function _limb(bytes memory segment, uint256 start) private pure returns (uint256 limb) {
        for (uint256 j; j < 8; ++j) {
            limb |= uint256(uint8(segment[start + j])) << (8 * j);
        }
    }

    function _call(bytes memory data, uint256[135] memory out) private view returns (uint256 used) {
        // The same preallocated return buffer and warm account for both calls.
        assembly ("memory-safe") {
            let start := gas()
            let ok := staticcall(gas(), 0xb1c5, add(data, 32), mload(data), out, 4320)
            used := sub(start, gas())
            if iszero(and(ok, eq(returndatasize(), 4320))) { revert(0, 0) }
        }
    }

    function _evaluate(bytes memory segment, uint256[135] memory answers) private view returns (uint256 used) {
        uint256[1280] memory poly;
        uint256[40] memory tail;
        for (uint256 i; i < 1280; ++i) {
            poly[i] = _limb(segment, 1872 + i * 8);
        }
        for (uint256 i; i < 40; ++i) {
            tail[i] = answers[95 + i];
        }
        uint256 start = gasleft();
        LowSwar.evaluate(poly, tail);
        used = start - gasleft();
        for (uint256 i; i < 5; ++i) {
            require(poly[i] == answers[30 + i], "low mismatch");
        }
    }

    /// Where `code` contains `part`, which it does once.
    function _only(bytes memory code, bytes memory part) private pure returns (uint256 at) {
        bytes32 want = keccak256(part);
        uint256 size = part.length;
        uint256 found;
        for (uint256 i; i + size <= code.length; ++i) {
            bytes32 have;
            assembly ("memory-safe") { have := keccak256(add(add(code, 32), i), size) }
            if (have == want) (at, found) = (i, found + 1);
        }
        require(found == 1, "evaluateLow has changed");
    }

    function test_SwarLow() public {
        (bytes memory segment, uint256[135] memory answers) = _fixture();
        bytes memory data = abi.encodeCall(probe.binPcsTerminal, (segment));
        uint256[135] memory out;
        _call(data, out);
        uint256 full = _call(data, out);
        require(keccak256(abi.encode(out)) == keccak256(abi.encode(answers)), "Rust mismatch");
        bytes memory runtime = address(probe).code;
        // The Lean emitter exposes no internal boundaries. In a local copy of the
        // runtime, replace the start of evaluateLow with a jump to its end. It starts
        // with vT0 = tail, vT2 = 128 * 160 and ends before the first copy to the output.
        // Everything else runs, including the caller's transcript work. The gas
        // difference includes an 11-gas underestimate from this extra jump.
        uint256 start = _only(runtime, hex"616be0611360526150006113a0525b");
        uint256 end = _only(runtime, hex"5b6103206124006160005e");
        runtime[start] = 0x61;
        runtime[start + 1] = bytes1(uint8(end >> 8));
        runtime[start + 2] = bytes1(uint8(end));
        runtime[start + 3] = 0x56;
        tools.etch(address(probe), runtime);
        _call(data, out);
        uint256 skipped = _call(data, out);
        for (uint256 i; i < 135; ++i) {
            require(out[i] == (30 <= i && i < 35 ? _limb(segment, 1872 + (i - 30) * 8) : answers[i]));
        }
        uint256 used = _evaluate(segment, answers);
        emit log_named_uint("Lean evaluateLow differential gas", full - skipped);
        emit log_named_uint("SWAR evaluateLow gas including tables", used);
        require(used < full - skipped, "no execution saving");
    }

    function test_SwarNonuniformCoefficients() public view {
        (bytes memory segment,) = _fixture();
        // Mix every 64-bit limb independently. Only replace the 256 x 40 byte coefficient block.
        for (uint256 seed; seed < 8; ++seed) {
            for (uint256 offset = 1872; offset < 1872 + 256 * 40; offset += 32) {
                bytes32 word = keccak256(abi.encode(seed, offset));
                assembly ("memory-safe") {
                    mstore(add(add(segment, 32), offset), word)
                }
            }
            _evaluate(segment, probe.binPcsTerminal(segment));
        }
    }

    function test_SwarDenseCoefficients() public view {
        (bytes memory segment,) = _fixture();
        for (uint256 i = 1872; i < 1872 + 256 * 40; ++i) {
            segment[i] = 0xff;
        }
        uint256[135] memory answers = probe.binPcsTerminal(segment);
        _evaluate(segment, answers);
    }

    function test_SwarSparseCoefficients() public view {
        (bytes memory segment,) = _fixture();
        for (uint256 i = 1872; i < 1872 + 256 * 40; ++i) {
            segment[i] = 0x00;
        }
        segment[1872 + 256 * 40 - 1] = 0x80;
        uint256[135] memory answers = probe.binPcsTerminal(segment);
        _evaluate(segment, answers);
    }
}
