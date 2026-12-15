// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {TestBase} from "./DreggFiTestHelpers.sol";

interface VmCohort {
    function lastCallGas() external view returns (uint64 gasLimit, uint64 gasTotalUsed);
    function cool(address target) external;
}

/// @notice Experimental public-input check for a 64-position fixed-denomination group.
/// @dev The test publisher stands in for a vault that authenticates funded, append-only
///      prefixes. Each published digest occupies one new slot. Funding, computing that
///      digest on deposit, proving ownership and spending are outside this measurement.
contract CohortPrefixProbe {
    address private immutable publisher = msg.sender;
    bytes32 private immutable scope;
    mapping(bytes32 => bool) private published;

    constructor(bytes32 poolScope) {
        // The agreed pool scope commits to chain, vault and denomination policy.
        scope = poolScope;
    }

    function publish(bytes32 digest) external {
        require(msg.sender == publisher);
        published[digest] = true;
    }

    function check(uint64 first, bytes calldata rows) external view returns (bool) {
        if (first % 64 != 0 || rows.length == 0 || rows.length > 64 * 48 || rows.length % 48 != 0) {
            return false;
        }
        uint8 count = uint8(rows.length / 48);
        return published[keccak256(abi.encodePacked(bytes8("DRGCOH01"), scope, first, count, rows))];
    }
}

contract CohortPrefixTest is TestBase {
    VmCohort private constant meter = VmCohort(address(vm));
    bytes32 private constant SCOPE = 0x1111111111111111111111111111111111111111111111111111111111111111;
    uint64 private constant FIRST = 128;
    bytes32 private constant TWO = 0xf69ab3396e47e7ee3ddf479492b7b95867e3bdf55697fbd842875384907bdbb7;
    CohortPrefixProbe private probe;

    event log_named_uint(string key, uint256 val);

    function setUp() public {
        probe = new CohortPrefixProbe(SCOPE);
    }

    // The two-row vector is the byte sequence 00..5f. Continue modulo 256 for larger groups.
    function _rows(uint8 count) private pure returns (bytes memory rows) {
        rows = new bytes(uint256(count) * 48);
        for (uint256 i; i < rows.length; ++i) {
            rows[i] = bytes1(uint8(i));
        }
    }

    function _digest(uint64 first, uint8 count, bytes memory rows) private pure returns (bytes32) {
        return keccak256(abi.encodePacked("DRGCOH01", SCOPE, first, count, rows));
    }

    function test_KnownAnswerAndGrowth() public {
        bytes memory early = _rows(2);
        assertEq(_digest(FIRST, 2, early), TWO);
        assertFalse(probe.check(FIRST, early));
        probe.publish(TWO);
        bytes memory full = _rows(64);
        assertFalse(probe.check(FIRST, full));
        probe.publish(_digest(FIRST, 64, full));
        assertTrue(probe.check(FIRST, full));
        assertTrue(probe.check(FIRST, early));
        assertFalse(probe.check(FIRST, _rows(3))); // an unpublished intermediate prefix
        assertFalse(probe.check(FIRST + 64, early));
        early[48] ^= 0x01;
        assertFalse(probe.check(FIRST, early));
        assertFalse(probe.check(FIRST, bytes.concat(_rows(2), new bytes(48))));
        CohortPrefixProbe other = new CohortPrefixProbe(bytes32(uint256(SCOPE) + 1));
        other.publish(TWO);
        assertFalse(other.check(FIRST, _rows(2)));
    }

    function test_RejectMalformedEvenWithDigest() public {
        _reject(FIRST + 1, 2, _rows(2));
        _reject(FIRST, 0, "");
        _reject(FIRST, 65, _rows(65));
        _reject(FIRST, 2, bytes.concat(_rows(2), hex"00"));
        _reject(FIRST, 1, _rows(2));
    }

    function _reject(uint64 first, uint8 count, bytes memory rows) private {
        probe.publish(_digest(first, count, rows));
        assertFalse(probe.check(first, rows));
    }

    // Price a standalone top-level call using its exact ABI bytes and the cold callee
    // frame. For a combined spend recompute the floor once over the entire transaction.
    function _report(string memory label, bytes memory data, uint256 execution) private {
        uint256 tokens;
        for (uint256 i; i < data.length; ++i) {
            tokens += data[i] == 0 ? 1 : 4;
        }
        uint256 floor = 21000 + 10 * tokens;
        uint256 ordinary = 21000 + 4 * tokens + execution;
        emit log_named_uint(string.concat(label, " calldata bytes"), data.length);
        emit log_named_uint(string.concat(label, " execution gas"), execution);
        emit log_named_uint(string.concat(label, " EIP-7623 floor"), floor);
        emit log_named_uint(string.concat(label, " modeled transaction gas"), ordinary > floor ? ordinary : floor);
    }

    function _bench(uint8 count) private {
        bytes memory rows = _rows(count);
        bytes32 digest = _digest(FIRST, count, rows);
        meter.cool(address(probe));
        probe.publish(digest);
        (, uint256 writeGas) = meter.lastCallGas();
        _report("publish", abi.encodeCall(probe.publish, (digest)), writeGas);
        meter.cool(address(probe));
        assertTrue(probe.check(FIRST, rows));
        (, uint256 readGas) = meter.lastCallGas();
        _report("check", abi.encodeCall(probe.check, (FIRST, rows)), readGas);
    }

    function test_Gas01() public {
        _bench(1);
    }

    function test_Gas16() public {
        _bench(16);
    }

    function test_Gas64() public {
        _bench(64);
    }
}
