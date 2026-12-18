// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

import {TestBase} from "./DreggFiTestHelpers.sol";

interface IJsp2Tree {
    function binVerifyJsp2Tree(bytes calldata opening) external view returns (bool);
}

interface VmJsp2Tree {
    function lastCallGas() external view returns (uint64 gasLimit, uint64 gasTotalUsed);
    function readFile(string calldata path) external view returns (string memory);
    function parseJsonBytes(string calldata json, string calldata key) external pure returns (bytes memory);
}

/// @notice Merged openings of tree 0 at height 17 in the Keccak suite at 32-byte digests (one
///         KECCAK256 a node), 1, 16 and 58 queries over 512-byte leaves, written by
///         `dreggference-wire` `zku1_sub::tests` from `BinMerkleTree::open` (`artifacts/kats/zku1_sub.json`,
///         `.jsp2.q1` / `.q16` / `.q58`). Foundry -vv reports the execution gas of each call. The input
///         carries its own root and indices, so this measures the Merkle check alone.
contract Jsp2TreeTest is TestBase {
    event log_named_uint(string key, uint256 val);

    uint256 private constant HEADER = 32 + 32;
    uint256 private constant RECORD = 32 + 512;
    bytes4 private constant INVALID_OPENING = bytes4(keccak256("InvalidOpening()"));
    IJsp2Tree private constant tree = IJsp2Tree(address(0xB170));
    string private sub;

    function setUp() public {
        bytes memory runtime = vm.readFileBinary("artifacts/Jsp2Tree.bin");
        assertTrue(runtime.length > 0 && runtime.length <= 24576);
        vm.etch(address(tree), runtime);
        sub = VmJsp2Tree(address(vm)).readFile("artifacts/kats/zku1_sub.json");
    }

    function _opening(string memory q) private view returns (bytes memory) {
        return VmJsp2Tree(address(vm)).parseJsonBytes(sub, string.concat(".jsp2.", q));
    }

    function _word(bytes memory data, uint256 offset) private pure returns (uint256 x) {
        assembly ("memory-safe") {
            x := mload(add(add(data, 32), offset))
        }
    }

    function _set(bytes memory data, uint256 offset, uint256 x) private pure {
        assembly ("memory-safe") {
            mstore(add(add(data, 32), offset), x)
        }
    }

    function test_MergedOpeningGas() public {
        string[3] memory qs = [string("q1"), "q16", "q58"];
        for (uint256 i = 0; i < 3; i++) {
            bytes memory opening = _opening(qs[i]);
            uint256 count = _word(opening, 32);
            uint256 siblings = (opening.length - HEADER - RECORD * count) / 32;
            assertTrue(tree.binVerifyJsp2Tree(opening));
            (, uint256 gasUsed) = VmJsp2Tree(address(vm)).lastCallGas();
            emit log_named_uint(string.concat("keccak32 binVerifyJsp2Tree ", qs[i], " execution gas"), gasUsed);
            emit log_named_uint("  queries", count);
            emit log_named_uint("  sibling digests", siblings);
            emit log_named_uint("  KECCAK256 calls (leaves + internal nodes)", 2 * count + siblings - 1);
            emit log_named_uint("  opening bytes", opening.length);
        }
    }

    function test_BindsLeafSiblingAndRoot() public view {
        bytes memory opening = _opening("q16");
        opening[HEADER + 32] ^= 0x01;
        assertTrue(!tree.binVerifyJsp2Tree(opening));
        opening[HEADER + 32] ^= 0x01;
        opening[opening.length - 1] ^= 0x01;
        assertTrue(!tree.binVerifyJsp2Tree(opening));
        opening[opening.length - 1] ^= 0x01;
        opening[31] ^= 0x01;
        assertTrue(!tree.binVerifyJsp2Tree(opening));
    }

    function test_RequiresSortedDistinctInRangeQueries() public {
        bytes memory opening = _opening("q16");
        uint256 count = _word(opening, 32);
        assertEq(count, 16);
        _set(opening, 32, 0);
        vm.expectRevert(INVALID_OPENING);
        tree.binVerifyJsp2Tree(opening);
        _set(opening, 32, 59);
        vm.expectRevert(INVALID_OPENING);
        tree.binVerifyJsp2Tree(opening);
        _set(opening, 32, count);
        uint256 first = _word(opening, HEADER);
        _set(opening, HEADER, 1 << 17);
        vm.expectRevert(INVALID_OPENING);
        tree.binVerifyJsp2Tree(opening);
        _set(opening, HEADER, _word(opening, HEADER + RECORD));
        vm.expectRevert(INVALID_OPENING);
        tree.binVerifyJsp2Tree(opening);
        _set(opening, HEADER, first);
        _set(opening, HEADER + RECORD, first);
        vm.expectRevert(INVALID_OPENING);
        tree.binVerifyJsp2Tree(opening);
    }

    function test_RequiresExactSiblingConsumption() public {
        bytes memory opening = _opening("q16");
        bytes memory extra = bytes.concat(opening, new bytes(32));
        vm.expectRevert(INVALID_OPENING);
        tree.binVerifyJsp2Tree(extra);
        assembly ("memory-safe") {
            mstore(opening, sub(mload(opening), 32))
        }
        vm.expectRevert(INVALID_OPENING);
        tree.binVerifyJsp2Tree(opening);
    }
}
