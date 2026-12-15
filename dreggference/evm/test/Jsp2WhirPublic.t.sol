// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {TestBase} from "./DreggFiTestHelpers.sol";

/// The two vectors both verify as genuine openings. Only one table matches
/// the public IO of the seeded JSP2 statement. No binary proof is supplied.
contract Jsp2WhirPublicTest is TestBase {
    address constant FRONT = address(0x1742);
    address constant OPENING = address(0x1743);
    bytes4 constant LINK = bytes4(keccak256("jsp2WhirPublic(bytes32,bytes)"));
    bytes4 constant VERIFY = bytes4(keccak256("verifyWhirOpening(bytes32,bytes32,bytes)"));
    bytes32 constant VK = 0x15b30335ec55cfcd58434367167d4b065dbcd5f06f03d7eba571232202abe713;
    bytes32 digest;
    bytes32 context;
    bytes words;

    event log_named_uint(string key, uint256 val);

    function setUp() public {
        vm.etch(FRONT, vm.readFileBinary("artifacts/Jsp2WhirPublic.bin"));
        vm.etch(OPENING, vm.readFileBinary("artifacts/WhirKeccakVerifier.bin"));
        bytes memory statement = vm.readFileBinary("test/fixtures/jsp2-statement.bin");
        bytes memory pub = new bytes(352);
        bytes32 descriptor;
        require(statement.length == 509);
        assembly ("memory-safe") {
            mcopy(add(pub, 32), add(statement, 121), 352)
            descriptor := mload(add(statement, 477))
            sstore(digest.slot, mload(add(statement, 509)))
        }
        words = pub;
        context = keccak256(abi.encode(bytes32("jsp2/u32/v1"), descriptor, digest, VK));
    }

    function test_public_obligation() public {
        bytes memory proof = vm.readFileBinary("test/fixtures/jsp2-whir.bin");
        bytes memory callData = abi.encodeWithSelector(LINK, digest, bytes.concat(words, proof));
        bytes memory control = abi.encodeWithSelector(VERIFY, VK, context, proof);
        uint256 g = gasleft();
        (bool ok, bytes memory result) = FRONT.staticcall(callData);
        uint256 linked = g - gasleft();
        require(ok && result.length == 32, "linked proof");
        g = gasleft();
        (bool opened, bytes memory expected) = OPENING.staticcall(control);
        uint256 plain = g - gasleft();
        require(opened && keccak256(expected) == keccak256(result), "opening digest");
        uint256 tokens;
        for (uint256 i; i < callData.length; ++i) tokens += callData[i] == 0 ? 1 : 4;
        uint256 ordinary = linked + 4 * tokens;
        emit log_named_uint("Opening-only execution", plain);
        emit log_named_uint("Opening + public binding execution", linked);
        emit log_named_uint("Linked ABI bytes", callData.length);
        emit log_named_uint("Linked L1 estimate", 21000 + (ordinary > 10 * tokens ? ordinary : 10 * tokens));
    }

    function test_valid_opening_wrong_public_word() public view {
        bytes memory proof = vm.readFileBinary("test/fixtures/jsp2-whir-wrong-io.bin");
        (bool opened, bytes memory result) = OPENING.staticcall(abi.encodeWithSelector(VERIFY, VK, context, proof));
        require(opened && result.length == 32, "must be a valid opening");
        (bool ok, bytes memory err) = FRONT.staticcall(abi.encodeWithSelector(LINK, digest, bytes.concat(words, proof)));
        require(!ok && bytes4(err) == bytes4(keccak256("InvalidPublicIO()")), "wrong public IO");
    }

    function test_statement_and_selector() public view {
        bytes memory proof = vm.readFileBinary("test/fixtures/jsp2-whir.bin");
        bytes memory env = bytes.concat(words, proof);
        env[351] ^= 0x01;
        (bool ok,) = FRONT.staticcall(abi.encodeWithSelector(LINK, digest, env));
        require(!ok, "changed memo");
        env[351] ^= 0x01;
        (ok,) = FRONT.staticcall(abi.encodeWithSignature("verifyReceipt(bytes32,bytes32,bytes)", VK, digest, env));
        require(!ok, "receipt selector");
    }
}
