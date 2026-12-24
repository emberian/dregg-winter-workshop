// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
import {QuarterTerminal} from "./QuarterTerminal.sol";
import {TerminalVm, IBinPcsTerminal} from "./BinPcsTerminal.t.sol";

interface QuarterVm is TerminalVm {
    function expectRevert(bytes calldata data) external;
}

contract QuarterTerminalTest is QuarterTerminal {
    QuarterVm constant vm = QuarterVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    event log_named_uint(string k, uint256 v);

    function setUp() public {
        vm.etch(address(0xB1C5), vm.readFileBinary("artifacts/BinPcsTerminal.bin"));
        vm.etch(address(0xB170), vm.readFileBinary("artifacts/QuarterTree.bin"));
    }

    function fixture() private view returns (bytes memory segment, bytes memory tree) {
        segment = vm.readFileBinary("test/fixtures/binpcs/jsp2.bin");
        require(segment.length == 12152 + 135 * 8);
        assembly ("memory-safe") { mstore(segment, 12152) }
        tree = vm.readFileBinary("test/fixtures/jsp2-tree.bin");
    }

    function testQuarterTerminal() public {
        (bytes memory segment, bytes memory tree) = fixture();
        uint256 start = gasleft();
        check(segment, tree);
        emit log_named_uint("terminal, original tree and all folded evaluations", start - gasleft());
    }

    function run(bytes memory segment, bytes memory tree) external view {
        check(segment, tree);
    }

    function arithmetic(bytes memory segment, bytes memory tree, uint256[135] memory answers) external pure {
        checkFolds(segment, tree, answers);
    }

    function mismatch(bytes memory tree, uint256 index) private {
        uint256 q;
        assembly ("memory-safe") { q := mload(add(add(tree, 112), mul(index, 544))) }
        vm.expectRevert(abi.encodeWithSelector(InvalidQuarterFold.selector, q));
    }

    function testRejectUnauthenticatedLeaf() public {
        (bytes memory segment, bytes memory tree) = fixture();
        tree[112] ^= 0x01;
        vm.expectRevert(abi.encodeWithSelector(InvalidQuarterTree.selector));
        this.run(segment, tree);
    }

    function testRejectHighCoefficient() public {
        (bytes memory segment, bytes memory tree) = fixture();
        segment[12151] ^= 0x80;
        mismatch(tree, 0);
        this.run(segment, tree);
    }

    function testRejectLastFoldChallenge() public {
        (bytes memory segment, bytes memory tree) = fixture();
        uint256[135] memory answers = IBinPcsTerminal(address(0xB1C5)).binPcsTerminal(segment);
        answers[94] ^= 1 << 63;
        mismatch(tree, 0);
        this.arithmetic(segment, tree, answers);
    }

    // Bypass the tree check to isolate the arithmetic on the last leaf.
    function testRejectLastLeafLastWord() public {
        (bytes memory segment, bytes memory tree) = fixture();
        uint256[135] memory answers = IBinPcsTerminal(address(0xB1C5)).binPcsTerminal(segment);
        tree[80 + 58 * 544 - 1] ^= 0x80;
        mismatch(tree, 57);
        this.arithmetic(segment, tree, answers);
    }
}
