// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

import {TestBase} from "./DreggFiTestHelpers.sol";

/// The Lean front returns raw Fiat–Shamir input bytes. It has no spend selector.
contract Jsp2StatementTest is TestBase {
    address constant FRONT = address(0xB174);
    bytes4 constant SELECTOR = bytes4(keccak256("jsp2Statement(bytes32,bytes32,bytes)"));
    function setUp() public {
        vm.etch(FRONT, vm.readFileBinary("artifacts/Jsp2Statement.bin"));
    }

    function fixture() internal view returns (bytes memory statement, bytes memory env, bytes32 vk, bytes32 root) {
        statement = vm.readFileBinary("test/fixtures/jsp2-statement.bin");
        assertTrue(statement.length == 528);
        bytes memory words = new bytes(352);
        assembly ("memory-safe") {
            mcopy(add(words, 32), add(statement, 136), 352)
            vk := mload(add(statement, 496))
            root := mload(add(statement, 528))
        }
        env = bytes.concat(words, vm.readFileBinary("test/fixtures/jsp2-proof.bin"));
    }

    function testJsp2MatchesRustStatement() public view {
        (bytes memory expected, bytes memory env, bytes32 vk, bytes32 root) = fixture();
        (bool ok, bytes memory got) = FRONT.staticcall(abi.encodeWithSelector(SELECTOR, vk, root, env));
        assertTrue(ok && got.length == 528 && keccak256(got) == keccak256(expected));
    }

    function rejects(bytes32 key, bytes32 digest, bytes memory envelope) internal view {
        (bool ok,) = FRONT.staticcall(abi.encodeWithSelector(SELECTOR, key, digest, envelope));
        assertTrue(!ok);
    }

    function testJsp2PinnedInputsAndEnvelope() public view {
        (, bytes memory envelope, bytes32 vk, bytes32 root) = fixture();
        rejects(bytes32(0), root, envelope);
        rejects(vk, bytes32(0), envelope);
        uint256[7] memory positions = [uint256(0), 32, 256, 288, 351, 352, 352 + 21432];
        for (uint256 i; i < positions.length; i++) {
            envelope[positions[i]] ^= 0x01;
            rejects(vk, root, envelope);
            envelope[positions[i]] ^= 0x01;
        }
        (bool ok,) = FRONT.staticcall(abi.encodeWithSignature("verifyReceipt(bytes32,bytes32,bytes)", vk, root, envelope));
        assertTrue(!ok);
    }
}
