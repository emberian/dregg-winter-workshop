// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {TestBase} from "./DreggFiTestHelpers.sol";
import {IZku1SemVmVerifier} from "./Zku1SemVmVerifier.t.sol";

interface IJsp2Tree {
    function binVerifyJsp2Tree(bytes calldata opening) external view returns (bool);
}

interface VmJsp2Tree {
    function lastCallGas() external view returns (uint64 gasLimit, uint64 gasTotalUsed);
}

/// @notice Real depth-16 JSP2 small/quarter tree opening, extracted by the Rust prover.
///         Foundry -vv reports execution gas inside the Lean runtime. The input carries
///         its own root and indices, so this measures the Merkle subcheck alone.
/// @dev Generate from the workspace root with
///      JSP2_FIXTURES="$PWD/dreggference/evm/test/fixtures" DSIG_THREADS=3 cargo test --offline
///      --locked -j3 -p dreggference-wire --features evm-fixtures --lib -- evm_joinsplit::tests::quarter_opening
contract Jsp2TreeTest is TestBase {
    event log_named_uint(string key, uint256 val);

    uint256 private constant HEADER = 48 + 32;
    uint256 private constant RECORD = 32 + 512;
    bytes4 private constant INVALID_OPENING = bytes4(keccak256("InvalidOpening()"));
    IJsp2Tree private constant tree = IJsp2Tree(address(0xB170));

    function setUp() public {
        bytes memory runtime = vm.readFileBinary("artifacts/Jsp2Tree.bin");
        assertTrue(runtime.length > 0 && runtime.length <= 24576);
        vm.etch(address(tree), runtime);
    }

    function _fixture() private view returns (bytes memory) {
        return vm.readFileBinary("test/fixtures/jsp2-tree.bin");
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
        bytes memory opening = _fixture();
        uint256 count = _word(opening, 48);
        uint256 tail = opening.length - HEADER - RECORD * count;
        assertEq(tail % 48, 0);
        uint256 siblings = tail / 48;
        // Each internal hash merges two children. Each leaf needs four permutations
        // for its 512 bytes plus address. Each 120-byte internal message needs one.
        uint256 nodes = count + siblings - 1;
        assertTrue(tree.binVerifyJsp2Tree(opening));
        (, uint256 gasUsed) = VmJsp2Tree(address(vm)).lastCallGas();
        emit log_named_uint("opening bytes", opening.length);
        emit log_named_uint("distinct leaves", count);
        emit log_named_uint("sibling digests", siblings);
        emit log_named_uint("internal nodes", nodes);
        emit log_named_uint("Keccak-p[1600,12] permutations", count * 4 + nodes);
        emit log_named_uint("merged opening execution gas", gasUsed);
    }

    function test_SingleAndAdjacentLeavesMatchSinglePath() public {
        // Exercise both the minimum count and an immediate merge at the right edge.
        IZku1SemVmVerifier z = IZku1SemVmVerifier(address(0xB171));
        vm.etch(address(z), vm.readFileBinary("artifacts/Zku1SemVmVerifier.bin"));
        uint256 last = (1 << 17) - 1;
        bytes memory left = new bytes(512);
        bytes memory right = new bytes(512);
        right[511] = 0x01;
        bytes memory upper = new bytes(16 * 48);
        bytes memory path = bytes.concat(z.binHashLeaf(0, last - 1, left), upper);
        bytes memory root = z.binPathRoot(0, last, right, path);
        assertTrue(tree.binVerifyJsp2Tree(abi.encodePacked(root, uint256(1), last, right, path)));
        assertTrue(tree.binVerifyJsp2Tree(abi.encodePacked(root, uint256(2), last - 1, left, last, right, upper)));
    }

    function test_BindsLeafSiblingAndRoot() public view {
        bytes memory opening = _fixture();
        opening[HEADER + 32] ^= 0x01;
        assertFalse(tree.binVerifyJsp2Tree(opening));
        opening[HEADER + 32] ^= 0x01;
        opening[opening.length - 1] ^= 0x01;
        assertFalse(tree.binVerifyJsp2Tree(opening));
        opening[opening.length - 1] ^= 0x01;
        opening[47] ^= 0x01;
        assertFalse(tree.binVerifyJsp2Tree(opening));
    }

    function test_RequiresSortedDistinctInRangeQueries() public {
        bytes memory opening = _fixture();
        uint256 count = _word(opening, 48);
        assertTrue(count >= 2 && count <= 58);
        _set(opening, 48, 0);
        vm.expectRevert(INVALID_OPENING);
        tree.binVerifyJsp2Tree(opening);
        _set(opening, 48, 59);
        vm.expectRevert(INVALID_OPENING);
        tree.binVerifyJsp2Tree(opening);
        _set(opening, 48, count);
        _set(opening, HEADER, 1 << 17);
        vm.expectRevert(INVALID_OPENING);
        tree.binVerifyJsp2Tree(opening);
        _set(opening, HEADER, _word(opening, HEADER + RECORD));
        vm.expectRevert(INVALID_OPENING);
        tree.binVerifyJsp2Tree(opening);
        _set(opening, HEADER + RECORD, _word(opening, HEADER) - 1);
        vm.expectRevert(INVALID_OPENING);
        tree.binVerifyJsp2Tree(opening);
    }

    function test_RequiresExactSiblingConsumption() public {
        bytes memory opening = _fixture();
        bytes memory extra = bytes.concat(opening, new bytes(48));
        vm.expectRevert(INVALID_OPENING);
        tree.binVerifyJsp2Tree(extra);
        assembly ("memory-safe") {
            mstore(opening, sub(mload(opening), 48))
        }
        vm.expectRevert(INVALID_OPENING);
        tree.binVerifyJsp2Tree(opening);
    }
}
