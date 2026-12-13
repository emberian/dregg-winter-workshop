// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {DreggFiTypes, IDreggPortal, IPikkuFoldVerifier} from "../src/DreggFiTypes.sol";
import {DreggFiLeanFixture} from "./DreggFiTestHelpers.sol";

/// @notice End-to-end Foundry suite for single-source Lean-emitted `DreggPortal.bin` (`IDreggPortal`):
///         1. Real EVM `CREATE` deployment via `DreggPortal.init.bin` matching `DreggPortal.bin`;
///         2. 4-verb `executeAnchorcall` downcall (`read_roots`, global nullifier burn, `emit_commits`,
///            `host_io` ETH outflow + PTLC signal digest) verified against `vkKernel`;
///         3. Synchronous `powercallConsumePort` returning exact 48 B `Digest48` with single-use replay guard;
///         4. Asynchronous `powercallSendAsync` -> `SoonId`, Zoe-offer-safe `fulfillPowercall`,
///            and `ClockWheel`-era `refundExpiredPowercall`!
contract DreggPortalTest is DreggFiLeanFixture {
    bytes32 internal constant PORTAL_ID = keccak256("dregg.portal.v1");
    bytes32 internal constant VK_KERNEL = keccak256("dregg.vk_kernel.v1");
    bytes32 internal constant BOOK_CLASS_ID = keccak256("zolean.book.class.v1");

    IDreggPortal internal portal;

    function setUp() public {
        _deployFixture();
        // Deploy `DreggPortal.init.bin` via REAL EVM `CREATE` and verify runtime byte parity!
        bytes memory initCode = vm.readFileBinary("artifacts/DreggPortal.init.bin");
        bytes memory expectedRuntime = vm.readFileBinary("artifacts/DreggPortal.bin");
        address deployed;
        assembly {
            deployed := create(0, add(initCode, 32), mload(initCode))
        }
        assertTrue(deployed != address(0));
        assertEq(deployed.code.length, expectedRuntime.length);
        assertEq(keccak256(deployed.code), keccak256(expectedRuntime));
        assertTrue(expectedRuntime.length > 0 && expectedRuntime.length <= 24_576);
        portal = IDreggPortal(deployed);
        portal.initialize(PORTAL_ID, address(verifier), VK_KERNEL, 10);
    }

    function _anchorcallStmt(IDreggPortal.AnchorcallFrameEvm memory f) internal view returns (bytes32) {
        bytes memory p1 = abi.encodePacked(
            "DRG/ANCHORCALL/EVM/v1",
            portal.portalScope(),
            VK_KERNEL,
            f.stateRoot,
            f.era,
            f.eternalGapRoot,
            f.mortalWheelRoot
        );
        bytes memory p2 = abi.encodePacked(
            f.nullifier,
            f.nullifierExpiryEra,
            f.emitCommit,
            f.daPayloadRoot,
            f.ptlcSignalDigest,
            f.recipient,
            f.ethOutAmount
        );
        return keccak256(bytes.concat(p1, p2));
    }

    function test_Anchorcall4VerbDowncallExecutesAndBlocksNullifierReplay() public {
        // Fund portal ETH reserve for `HOST_IO` outflow.
        vm.prank(MAKER);
        portal.depositPortalEth{value: 5 ether}();
        assertEq(portal.ethReserve(), 5 ether);

        IDreggPortal.AnchorcallFrameEvm memory frame = IDreggPortal.AnchorcallFrameEvm({
            stateRoot: keccak256("lair.state.1"),
            era: 12,
            eternalGapRoot: keccak256("gap.root.1"),
            mortalWheelRoot: keccak256("wheel.root.1"),
            nullifier: keccak256("global.nf.1"),
            nullifierExpiryEra: 16,
            emitCommit: keccak256("cm.out.1"),
            daPayloadRoot: keccak256("da.root.1"),
            ptlcSignalDigest: keccak256("ptlc.signal.1"),
            recipient: RECIPIENT,
            ethOutAmount: 1.5 ether
        });
        bytes32 stmt = _anchorcallStmt(frame);
        bytes memory proof = _makeSingleReceiptProof(VK_KERNEL, stmt);

        uint256 recipBefore = RECIPIENT.balance;
        portal.executeAnchorcall(frame, proof);
        assertEq(RECIPIENT.balance - recipBefore, 1.5 ether);
        assertEq(portal.ethReserve(), 3.5 ether);
        assertEq(portal.currentEra(), 12);
        assertEq(portal.stateRoot(), frame.stateRoot);
        assertTrue(portal.nullifiers(frame.nullifier));
        assertTrue(portal.ptlcSignals(frame.ptlcSignalDigest));

        // Replaying the same nullifier (even reclassified as Eternal `nullifierExpiryEra = 0`!) MUST revert!
        IDreggPortal.AnchorcallFrameEvm memory reclass = frame;
        reclass.nullifierExpiryEra = 0;
        bytes memory reclassProof = _makeSingleReceiptProof(VK_KERNEL, _anchorcallStmt(reclass));
        vm.expectRevert(IDreggPortal.NullifierAlreadySpent.selector);
        portal.executeAnchorcall(reclass, reclassProof);
    }

    function test_PowercallSyncConsumePortReturnsDigest48AndBlocksReplay() public {
        bytes32 ctxHash = keccak256("swap.public.ctx.1");
        bytes32 digLo = keccak256("drglink.port48.lo");
        bytes16 digHi = bytes16(keccak256("drglink.port48.hi"));
        bytes32 portKey = keccak256(
            abi.encodePacked("DRG/POWERCALL/PORT/v1", portal.portalScope(), BOOK_CLASS_ID, ctxHash, digLo, digHi)
        );
        bytes memory proof = _makeSingleReceiptProof(BOOK_CLASS_ID, portKey);

        (bytes32 gotLo, bytes16 gotHi) = portal.powercallConsumePort(BOOK_CLASS_ID, ctxHash, digLo, digHi, proof);
        assertEq(gotLo, digLo);
        assertEq(gotHi, digHi);

        // Single-use replay guard!
        vm.expectRevert(IDreggPortal.NullifierAlreadySpent.selector);
        portal.powercallConsumePort(BOOK_CLASS_ID, ctxHash, digLo, digHi, proof);
    }

    function test_PowercallAsyncZoeOfferSafety() public {
        bytes32 targetCell = keccak256("bushel.amm.cell.1");
        bytes32 methodTag = keccak256("swap_exact_in");
        bytes32 payloadH = keccak256("args");

        // Send async powercall #1 with 1 ETH attached & Zoe floor = 2 ETH return, expiryEra = 20.
        vm.prank(MAKER);
        (uint64 soon1, bytes32 reqLo1, bytes16 reqHi1) = portal.powercallSendAsync{value: 1 ether}(
            targetCell, methodTag, payloadH, 2 ether, 20, RECIPIENT
        );
        assertEq(soon1, 1);
        assertEq(portal.powercallStatus(soon1), 1);

        bytes32 respLo = keccak256("resp.lo");
        bytes16 respHi = bytes16(keccak256("resp.hi"));

        // Zoe offer safety: delivering 1.99 ETH < 2 ETH minReturnFloor MUST revert!
        bytes memory badProof = _makeSingleReceiptProof(
            VK_KERNEL,
            keccak256(
                abi.encodePacked(
                    "DRG/POWERCALL/FULFILL/v1",
                    portal.portalScope(),
                    soon1,
                    reqLo1,
                    reqHi1,
                    respLo,
                    respHi,
                    uint128(1.99 ether)
                )
            )
        );
        vm.prank(SOLVER_EOA);
        vm.expectRevert(IDreggPortal.OfferSafetyFloorViolated.selector);
        portal.fulfillPowercall{value: 1.99 ether}(soon1, respLo, respHi, badProof);

        // Honest fulfillment >= 2 ETH delivers 2.1 ETH to RECIPIENT and releases 1 ETH escrow to SOLVER_EOA!
        bytes memory okProof = _makeSingleReceiptProof(
            VK_KERNEL,
            keccak256(
                abi.encodePacked(
                    "DRG/POWERCALL/FULFILL/v1",
                    portal.portalScope(),
                    soon1,
                    reqLo1,
                    reqHi1,
                    respLo,
                    respHi,
                    uint128(2.1 ether)
                )
            )
        );
        uint256 recipBefore = RECIPIENT.balance;
        uint256 solverBefore = SOLVER_EOA.balance;
        vm.prank(SOLVER_EOA);
        portal.fulfillPowercall{value: 2.1 ether}(soon1, respLo, respHi, okProof);
        assertEq(RECIPIENT.balance - recipBefore, 2.1 ether);
        assertEq(solverBefore - SOLVER_EOA.balance, 1.1 ether); // paid 2.1, received 1.0 escrow!
        assertEq(portal.powercallStatus(soon1), 2);
    }

    function test_PowercallAsyncClockWheelTimeoutRefund() public {
        vm.prank(MAKER);
        (uint64 soonId,,) = portal.powercallSendAsync{value: 0.75 ether}(
            keccak256("bushel.amm.cell.1"), keccak256("swap_exact_in"), keccak256("slow"), 1 ether, 15, RECIPIENT
        );
        assertEq(soonId, 1);

        // Refund before era reaches 15 MUST revert!
        vm.expectRevert(IDreggPortal.IntentNotYetExpired.selector);
        portal.refundExpiredPowercall(soonId);

        // Advance portal era to 15 via an Anchorcall downcall!
        IDreggPortal.AnchorcallFrameEvm memory tickFrame = IDreggPortal.AnchorcallFrameEvm({
            stateRoot: keccak256("lair.state.era15"),
            era: 15,
            eternalGapRoot: keccak256("gap.15"),
            mortalWheelRoot: keccak256("wheel.15"),
            nullifier: keccak256("nf.era15"),
            nullifierExpiryEra: 0,
            emitCommit: bytes32(0),
            daPayloadRoot: bytes32(0),
            ptlcSignalDigest: bytes32(0),
            recipient: address(0),
            ethOutAmount: 0
        });
        portal.executeAnchorcall(tickFrame, _makeSingleReceiptProof(VK_KERNEL, _anchorcallStmt(tickFrame)));
        assertEq(portal.currentEra(), 15);

        // Permissionless timeout refund restores 0.75 ETH strictly back to MAKER!
        uint256 makerBefore = MAKER.balance;
        portal.refundExpiredPowercall(soonId);
        assertEq(MAKER.balance - makerBefore, 0.75 ether);
        assertEq(portal.powercallStatus(soonId), 3);

        // Double refund reverts!
        vm.expectRevert(IDreggPortal.IntentNotOpen.selector);
        portal.refundExpiredPowercall(soonId);
    }
}
