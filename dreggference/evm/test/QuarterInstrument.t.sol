// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

import {QuarterQueries} from "./QuarterQueries.sol";
import {QuarterTerminal} from "./QuarterTerminal.sol";
import {TerminalVm} from "./BinPcsTerminal.t.sol";

/// Replay one Rust vector across the Lean entry points. The pins, digests that the
/// vector's writer puts beside it, stand in for missing proof stages and
/// deliberately exclude every other spend.
contract QuarterInstrumentTest is QuarterQueries, QuarterTerminal {
    TerminalVm constant vm = TerminalVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    event log_named_uint(string name, uint256 value);

    function setUp() public {
        vm.etch(address(0xB1C5), vm.readFileBinary("artifacts/BinPcsTerminal.bin"));
        vm.etch(address(0xB170), vm.readFileBinary("artifacts/QuarterTree.bin"));
        vm.etch(address(0xB171), vm.readFileBinary("artifacts/Zku1SemVmVerifier.bin"));
        vm.etch(address(0xB174), vm.readFileBinary("artifacts/Jsp2Statement.bin"));
        vm.etch(address(0xB175), vm.readFileBinary("artifacts/Jsp2Expand.bin"));
    }

    uint256 constant STATEMENT = 528;
    uint256 constant HINTS = STATEMENT + 240;
    uint256 constant PROOF = HINTS + 58 * 43;
    /// The terminal's segment within an opening.
    uint256 constant SEGMENT = 4280;

    /// The statement, the state and claim before the terminal, the omitted words of each leaf, the proof.
    function fixture() private view returns (bytes memory) {
        bytes memory initial = vm.readFileBinary("test/fixtures/binpcs/jsp2.bin");
        bytes memory tree = vm.readFileBinary("test/fixtures/jsp2-tree.bin");
        bytes memory statement = vm.readFileBinary("test/fixtures/jsp2-statement.bin");
        bytes memory hints = new bytes(58 * 43);
        uint256 count;
        assembly ("memory-safe") { count := mload(add(tree, 80)) }
        require(statement.length == STATEMENT && initial.length >= 240 && count == 58);
        assembly ("memory-safe") { mstore(initial, 240) }
        for (uint256 i; i < 58; ++i) {
            assembly ("memory-safe") {
                mcopy(add(add(hints, 32), mul(i, 43)), add(add(tree, 141), mul(i, 544)), 43)
            }
        }
        return bytes.concat(statement, initial, hints, vm.readFileBinary("test/fixtures/jsp2-proof.bin"));
    }

    function replay(bytes calldata p, bytes calldata tree, uint256[135] memory a, bool canonical) external view {
        checkQueries(p, tree, a);
        if (canonical) checkPivots(tree, a);
    }

    function profile(bytes calldata input, bool canonical) external view returns (bytes32) {
        bytes calldata st = input[:STATEMENT];
        bytes calldata initial = input[STATEMENT:HINTS];
        bytes calldata p = input[PROOF:];
        bytes memory seen = abi.encodePacked(keccak256(st), keccak256(p[:OPENING + SEGMENT]), keccak256(initial));
        require(keccak256(seen) == keccak256(vm.readFileBinary("test/fixtures/jsp2-pins.bin")), "pins");
        (bool ok, bytes memory got) = address(0xB174).staticcall(abi.encodeWithSignature(
            "jsp2Statement(bytes32,bytes32,bytes)",bytes32(st[464:496]),bytes32(st[496:]),bytes.concat(st[104:456],p)));
        require(ok && keccak256(got) == keccak256(st), "statement");
        (bool good, bytes memory tree) = address(0xB175).staticcall(
            abi.encodeWithSignature("jsp2Expand(bytes)",input[HINTS:]));
        require(good && tree.length > 31632, "expand");
        uint256[135] memory a = check(bytes.concat(initial,p[OPENING + SEGMENT:OPENING + STAGES]),tree);
        this.replay(p,tree,a,canonical);
        return keccak256(tree);
    }

    function testJoinedFixture() public {
        bytes memory data = fixture();
        uint256 start = gasleft();
        bytes32 digest = this.profile(data,true);
        emit log_named_uint("Quarter pinned replay including pivots",start - gasleft());
        require(digest == keccak256(vm.readFileBinary("test/fixtures/jsp2-tree.bin")));
    }

    // In this variant the wire carries every symbol. Retain all tree, query
    // and fold checks. We make no claim of canonical Rust compression here.
    function testExpandedWire() public {
        bytes memory data = fixture();
        uint256 start = gasleft();
        bytes32 digest = this.profile(data,false);
        emit log_named_uint("Quarter expanded wire replay",start - gasleft());
        require(digest == keccak256(vm.readFileBinary("test/fixtures/jsp2-tree.bin")));
    }

    function refuses(uint256 at) private view {
        bytes memory data = fixture();
        data[at] ^= 0x01;
        (bool ok,) = address(this).staticcall(abi.encodeCall(this.profile,(data,false)));
        require(!ok);
    }

    /// A word the wire omits: only the tree and the folds see it.
    function testChangedHint() public view {
        refuses(HINTS + 3);
    }

    /// The end of the public words, of the claim, of the hidden messages and of the siblings.
    function testChangedStage() public view {
        refuses(455);
        refuses(HINTS - 1);
        refuses(PROOF + OPENING - 1);
        refuses(fixture().length - 17);
    }
}
