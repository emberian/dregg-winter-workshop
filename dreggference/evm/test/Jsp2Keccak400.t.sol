// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {TestBase} from "./DreggFiTestHelpers.sol";

interface IKeccak400 {
    function verifyKeccak400Tree(bytes calldata opening) external view returns (bool);
}

interface VmKeccak400 {
    function lastCallGas() external view returns (uint64, uint64);
}

contract Jsp2Keccak400Test is TestBase {
    event log_named_uint(string key, uint256 val);
    IKeccak400 constant tree = IKeccak400(address(0xB176));

    function setUp() public {
        vm.etch(address(tree), vm.readFileBinary("artifacts/Jsp2Keccak400.bin"));
    }

    function testNative400() public {
        bytes memory b = vm.readFileBinary("test/fixtures/jsp2-keccak400.bin");
        assertEq(b.length, 82 + 58 * 544 + 591 * 50);
        assertTrue(tree.verifyKeccak400Tree(b));
        (,uint64 used) = VmKeccak400(address(vm)).lastCallGas();
        emit log_named_uint("Lean two-call 50-byte tree",used);
        uint256[5] memory offsets = [uint256(0),32,49,114,b.length-1];
        for (uint256 i; i < offsets.length; ++i) {
            b[offsets[i]] ^= 0x01;
            assertTrue(!tree.verifyKeccak400Tree(b));
            b[offsets[i]] ^= 0x01;
        }
    }

    function testFraming() public view {
        bytes memory b = vm.readFileBinary("test/fixtures/jsp2-keccak400.bin");
        malformed(bytes.concat(b,hex"00"));
        assembly ("memory-safe") { mstore(b,sub(mload(b),1)) }
        malformed(b);
        assembly ("memory-safe") {
            mstore(b,add(mload(b),1))
            mstore(add(b,658),mload(add(b,114)))
        }
        malformed(b);
    }

    function malformed(bytes memory b) private view {
        (bool ok,) = address(tree).staticcall(abi.encodeCall(tree.verifyKeccak400Tree,(b)));
        require(!ok);
    }
}
