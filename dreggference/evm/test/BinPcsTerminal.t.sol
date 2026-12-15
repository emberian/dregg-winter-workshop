// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

interface TerminalVm {
    function etch(address target, bytes calldata runtime) external;
    function readFileBinary(string calldata path) external view returns (bytes memory);
}

interface IBinPcsTerminal {
    function binPcsTerminal(bytes calldata segment) external view returns (uint256[135] memory);
}

/// A slice of native BinPcs verification, with state and sigma supplied by
/// the Rust verifier. No opening or settlement is accepted by this contract.
/// The JSP2_FIXTURES export in dreggference-wire's evm_joinsplit::tests::quarter_opening
/// writes these inputs and outputs when built with the evm-fixtures feature.
contract BinPcsTerminalTest {
    TerminalVm private constant vm = TerminalVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    IBinPcsTerminal private constant terminal = IBinPcsTerminal(address(0xB1C5));
    uint256 private constant INPUT = 12152;
    uint256 private constant WORDS = 135;

    event log_named_uint(string key, uint256 val);

    function setUp() public {
        bytes memory runtime = vm.readFileBinary("artifacts/BinPcsTerminal.bin");
        require(runtime.length > 0 && runtime.length <= 24576, "runtime size");
        vm.etch(address(terminal), runtime);
    }

    function fixture() private view returns (bytes memory segment, uint256[135] memory answers) {
        // After alpha, sigma, framed arrays, then post-state, claim,
        // low polynomial, six pairs of fold challenges and eight tail draws.
        segment = vm.readFileBinary("test/fixtures/binpcs/jsp2.bin");
        require(segment.length == INPUT + WORDS * 8, "fixture length");
        for (uint256 i; i < WORDS; ++i) {
            for (uint256 j; j < 8; ++j) {
                answers[i] |= uint256(uint8(segment[INPUT + 8 * i + j])) << (8 * j);
            }
        }
        assembly ("memory-safe") {
            mstore(segment, INPUT)
        }
    }

    function test_native_terminal_segment() public {
        (bytes memory segment, uint256[135] memory want) = fixture();
        bytes memory callData = abi.encodeCall(terminal.binPcsTerminal, (segment));
        uint256 beforeGas = gasleft();
        (bool ok, bytes memory result) = address(terminal).staticcall(callData);
        uint256 used = beforeGas - gasleft();
        require(ok, "terminal call");
        require(keccak256(result) == keccak256(abi.encode(want)), "Rust mismatch");
        emit log_named_uint("BinPcs terminal staticcall gas including return copy", used);
    }

    function test_high_coefficient_is_absorbed() public view {
        (bytes memory segment, uint256[135] memory want) = fixture();
        segment[INPUT - 1] ^= 0x01;
        uint256[135] memory got = terminal.binPcsTerminal(segment);
        require(got[0] != want[0] && got[95] != want[95], "final coefficient omitted");
    }

    function test_segment_shape_is_fixed() public view {
        (bytes memory segment,) = fixture();
        uint256[4] memory offsets = [uint256(240), 1368, 1856, 1864];
        for (uint256 i; i < 4; ++i) {
            segment[offsets[i]] ^= 0x01;
            (bool ok,) = address(terminal).staticcall(abi.encodeCall(terminal.binPcsTerminal, (segment)));
            require(!ok, "altered array count");
            segment[offsets[i]] ^= 0x01;
        }
        assembly ("memory-safe") {
            mstore(segment, sub(INPUT, 1))
        }
        (bool success,) = address(terminal).staticcall(abi.encodeCall(terminal.binPcsTerminal, (segment)));
        require(!success, "truncated segment");
    }
}
