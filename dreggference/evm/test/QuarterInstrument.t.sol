// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

import {QuarterQueries} from "./QuarterQueries.sol";
import {QuarterTerminal} from "./QuarterTerminal.sol";
import {TerminalVm} from "./BinPcsTerminal.t.sol";

/// Replay one Rust vector across the Lean entry points. The pins stand in
/// for missing proof stages and deliberately exclude every other spend.
contract QuarterInstrumentTest is QuarterQueries, QuarterTerminal {
    TerminalVm constant vm = TerminalVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    event log_named_uint(string name, uint256 value);

    function setUp() public {
        vm.etch(address(0xB1C5), vm.readFileBinary("artifacts/BinPcsTerminal.bin"));
        vm.etch(address(0xB170), vm.readFileBinary("artifacts/Jsp2Tree.bin"));
        vm.etch(address(0xB171), vm.readFileBinary("artifacts/Zku1SemVmVerifier.bin"));
        vm.etch(address(0xB174), vm.readFileBinary("artifacts/Jsp2Statement.bin"));
        vm.etch(address(0xB175), vm.readFileBinary("artifacts/Jsp2Expand.bin"));
    }

    function fixture() private view returns (bytes memory) {
        bytes memory initial = vm.readFileBinary("test/fixtures/binpcs/jsp2.bin");
        bytes memory tree = vm.readFileBinary("test/fixtures/jsp2-tree.bin");
        bytes memory hints = new bytes(58 * 43);
        require(initial.length >= 240 && tree.length == 60000);
        assembly ("memory-safe") { mstore(initial, 240) }
        for (uint256 i; i < 58; ++i) {
            assembly ("memory-safe") {
                mcopy(add(add(hints, 32), mul(i, 43)), add(add(tree, 141), mul(i, 544)), 43)
            }
        }
        return bytes.concat(vm.readFileBinary("test/fixtures/jsp2-statement.bin"),
            vm.readFileBinary("test/fixtures/jsp2-proof.bin"), initial, hints);
    }

    function replay(bytes calldata p, bytes calldata tree, uint256[135] memory a, bool canonical) external view {
        checkQueries(p, tree, a);
        if (canonical) checkPivots(tree, a);
    }

    function profile(bytes calldata input, bool canonical) external view returns (bytes32) {
        require(input.length == 96918);
        bytes calldata st = input[:528];
        bytes calldata p = input[528:94184];
        bytes calldata initial = input[94184:94424];
        require(keccak256(st) == 0x19abcbedb960275526cac281f5e20130304ddeace2d0f7036843daae0b50df50, "statement pin");
        require(keccak256(p[:25952]) == 0x3d5c562275f593970428d846a3b32bf2b0ce661ac3c227f252ddc985907f5363, "prefix pin");
        require(keccak256(initial) == 0x4064a852343803fce999b88546e8350a1cba77d85138497ad65b9cb714e64496, "terminal pin");
        (bool ok, bytes memory got) = address(0xB174).staticcall(abi.encodeWithSignature(
            "jsp2Statement(bytes32,bytes32,bytes)",bytes32(st[464:496]),bytes32(st[496:]),bytes.concat(st[104:456],p)));
        require(ok && keccak256(got) == keccak256(st), "statement");
        (bool good, bytes memory tree) = address(0xB175).staticcall(
            abi.encodeWithSignature("jsp2Expand(bytes)",bytes.concat(p,input[94424:])));
        require(good && tree.length == 60000, "expand");
        uint256[135] memory a = check(bytes.concat(initial,p[25952:37864]),tree);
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

    function testChangedHint() public view {
        bytes memory data = fixture();
        data[94408] ^= 0x01;
        (bool ok,) = address(this).staticcall(abi.encodeCall(this.profile,(data,false)));
        require(!ok);
    }
}
