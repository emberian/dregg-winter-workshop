// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {DreggFiTypes, IDreggPortal, IPikkuFoldVerifier} from "../src/DreggFiTypes.sol";
import {DreggFiLeanFixture} from "./DreggFiTestHelpers.sol";

/// @notice End-to-end Foundry suite for single-source Lean-emitted `DreggPortal.bin` (`IDreggPortal`):
///         1. Real EVM `CREATE` deployment via `DreggPortal.init.bin` matching `DreggPortal.bin`;
///         2. 4-verb `executeAnchorcall` downcall (`read_roots`, global nullifier burn, `emit_commits`,
///            `host_io` ETH outflow + PTLC signal digest) verified against `vkKernel` at the pinned roots;
///         2b. `rotateSpineTip`: the pinned roots move only by a proof of the rotation from the roots
///            the portal holds (`DRG/SPINE/ROTATE/v1` packs both);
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

    struct Roots {
        uint64 era;
        bytes32 stateRoot;
        bytes32 gapRoot;
        bytes32 wheelRoot;
    }

    function _pinned() internal view returns (Roots memory) {
        return Roots(portal.currentEra(), portal.stateRoot(), portal.eternalGapRoot(), portal.mortalWheelRoot());
    }

    function _rotateStmt(Roots memory prev, Roots memory next, bytes32 da, bytes32 outbox, uint128 reserve)
        internal
        view
        returns (bytes32)
    {
        bytes memory p1 = abi.encodePacked(
            "DRG/SPINE/ROTATE/v1",
            portal.portalScope(),
            VK_KERNEL,
            prev.era,
            prev.stateRoot,
            prev.gapRoot,
            prev.wheelRoot
        );
        bytes memory p2 = abi.encodePacked(
            next.era, next.stateRoot, next.gapRoot, next.wheelRoot, da, outbox, reserve
        );
        return keccak256(bytes.concat(p1, p2));
    }

    /// Rotate the portal to `next` with a proof of the rotation from the roots it holds.
    function _rotate(Roots memory next) internal {
        bytes memory proof = _makeSingleReceiptProof(
            VK_KERNEL, _rotateStmt(_pinned(), next, keccak256("da"), keccak256("outbox"), 0)
        );
        portal.rotateSpineTip(
            next.era, next.stateRoot, next.gapRoot, next.wheelRoot, keccak256("da"), keccak256("outbox"), 0, proof
        );
    }

    function test_RotateSpineTipChainsFromPinnedRoots() public {
        Roots memory r1 = Roots(12, keccak256("lair.state.1"), keccak256("gap.root.1"), keccak256("wheel.root.1"));
        _rotate(r1);
        assertEq(portal.currentEra(), 12);
        assertEq(portal.stateRoot(), r1.stateRoot);
        assertEq(portal.eternalGapRoot(), r1.gapRoot);
        assertEq(portal.mortalWheelRoot(), r1.wheelRoot);
        // The same era is allowed; the next rotation starts from `r1`.
        Roots memory r2 = Roots(12, keccak256("lair.state.2"), keccak256("gap.root.2"), keccak256("wheel.root.2"));
        _rotate(r2);
        assertEq(portal.stateRoot(), r2.stateRoot);
    }

    function test_RotateRefusesProofMadeFromOtherRoots() public {
        Roots memory r1 = Roots(12, keccak256("lair.state.1"), keccak256("gap.root.1"), keccak256("wheel.root.1"));
        _rotate(r1);
        Roots memory r2 = Roots(13, keccak256("lair.state.2"), keccak256("gap.root.2"), keccak256("wheel.root.2"));
        bytes32 da = keccak256("da");
        bytes32 outbox = keccak256("outbox");
        // A rotation proved from a state root the portal does not hold (the unchained overwrite).
        Roots memory forged = _pinned();
        forged.stateRoot = keccak256("lair.state.forged");
        bytes memory badProof = _makeSingleReceiptProof(VK_KERNEL, _rotateStmt(forged, r2, da, outbox, 0));
        vm.expectRevert(IDreggPortal.InvalidProof.selector);
        portal.rotateSpineTip(r2.era, r2.stateRoot, r2.gapRoot, r2.wheelRoot, da, outbox, 0, badProof);
        // ... from another gap root, wheel root, or era.
        forged = _pinned();
        forged.gapRoot = keccak256("gap.forged");
        badProof = _makeSingleReceiptProof(VK_KERNEL, _rotateStmt(forged, r2, da, outbox, 0));
        vm.expectRevert(IDreggPortal.InvalidProof.selector);
        portal.rotateSpineTip(r2.era, r2.stateRoot, r2.gapRoot, r2.wheelRoot, da, outbox, 0, badProof);
        forged = _pinned();
        forged.era = 11;
        badProof = _makeSingleReceiptProof(VK_KERNEL, _rotateStmt(forged, r2, da, outbox, 0));
        vm.expectRevert(IDreggPortal.InvalidProof.selector);
        portal.rotateSpineTip(r2.era, r2.stateRoot, r2.gapRoot, r2.wheelRoot, da, outbox, 0, badProof);
        // A proof binds the attested fields too: another outbox root is another statement.
        bytes memory okProof = _makeSingleReceiptProof(VK_KERNEL, _rotateStmt(_pinned(), r2, da, outbox, 0));
        vm.expectRevert(IDreggPortal.InvalidProof.selector);
        portal.rotateSpineTip(r2.era, r2.stateRoot, r2.gapRoot, r2.wheelRoot, da, keccak256("other"), 0, okProof);
        assertEq(portal.stateRoot(), r1.stateRoot);
        // The era may not go back, and the next state root may not be zero.
        Roots memory back = Roots(11, keccak256("s"), keccak256("g"), keccak256("w"));
        bytes memory backProof = _makeSingleReceiptProof(VK_KERNEL, _rotateStmt(_pinned(), back, da, outbox, 0));
        vm.expectRevert(IDreggPortal.OrderExpired.selector);
        portal.rotateSpineTip(back.era, back.stateRoot, back.gapRoot, back.wheelRoot, da, outbox, 0, backProof);
        Roots memory zero = Roots(13, bytes32(0), keccak256("g"), keccak256("w"));
        bytes memory zeroProof = _makeSingleReceiptProof(VK_KERNEL, _rotateStmt(_pinned(), zero, da, outbox, 0));
        vm.expectRevert(IDreggPortal.InvalidTerms.selector);
        portal.rotateSpineTip(zero.era, zero.stateRoot, zero.gapRoot, zero.wheelRoot, da, outbox, 0, zeroProof);
        // The honest proof from the pinned roots goes through.
        portal.rotateSpineTip(r2.era, r2.stateRoot, r2.gapRoot, r2.wheelRoot, da, outbox, 0, okProof);
        assertEq(portal.stateRoot(), r2.stateRoot);
        assertEq(portal.currentEra(), 13);
    }

    /// A fresh copy: assigning a memory struct only aliases it.
    function _copyFrame(IDreggPortal.AnchorcallFrameEvm memory f)
        internal
        pure
        returns (IDreggPortal.AnchorcallFrameEvm memory c)
    {
        c = abi.decode(abi.encode(f), (IDreggPortal.AnchorcallFrameEvm));
    }

    function test_AnchorcallReadsPinnedRootsAndNeverWritesThem() public {
        // Nothing is pinned yet: no anchorcall can name the roots.
        IDreggPortal.AnchorcallFrameEvm memory frame = IDreggPortal.AnchorcallFrameEvm({
            stateRoot: keccak256("lair.state.1"),
            era: 12,
            eternalGapRoot: keccak256("gap.root.1"),
            mortalWheelRoot: keccak256("wheel.root.1"),
            nullifier: keccak256("global.nf.pinned"),
            nullifierExpiryEra: 0,
            emitCommit: bytes32(0),
            daPayloadRoot: bytes32(0),
            ptlcSignalDigest: bytes32(0),
            recipient: address(0),
            ethOutAmount: 0
        });
        bytes memory proof = _makeSingleReceiptProof(VK_KERNEL, _anchorcallStmt(frame));
        vm.expectRevert(IDreggPortal.SpineRootMismatch.selector);
        portal.executeAnchorcall(frame, proof);

        _rotate(Roots(12, frame.stateRoot, frame.eternalGapRoot, frame.mortalWheelRoot));
        // A frame naming other roots, or a later era, is refused even with a proof of its statement.
        IDreggPortal.AnchorcallFrameEvm memory other = _copyFrame(frame);
        other.stateRoot = keccak256("lair.state.other");
        bytes memory otherProof = _makeSingleReceiptProof(VK_KERNEL, _anchorcallStmt(other));
        vm.expectRevert(IDreggPortal.SpineRootMismatch.selector);
        portal.executeAnchorcall(other, otherProof);
        other = _copyFrame(frame);
        other.mortalWheelRoot = keccak256("wheel.other");
        otherProof = _makeSingleReceiptProof(VK_KERNEL, _anchorcallStmt(other));
        vm.expectRevert(IDreggPortal.SpineRootMismatch.selector);
        portal.executeAnchorcall(other, otherProof);
        other = _copyFrame(frame);
        other.era = 13;
        otherProof = _makeSingleReceiptProof(VK_KERNEL, _anchorcallStmt(other));
        vm.expectRevert(IDreggPortal.SpineRootMismatch.selector);
        portal.executeAnchorcall(other, otherProof);

        portal.executeAnchorcall(frame, proof);
        assertTrue(portal.nullifiers(frame.nullifier));
        assertEq(portal.currentEra(), 12);
        assertEq(portal.stateRoot(), frame.stateRoot);
        assertEq(portal.eternalGapRoot(), frame.eternalGapRoot);
        assertEq(portal.mortalWheelRoot(), frame.mortalWheelRoot);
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
        _rotate(Roots(frame.era, frame.stateRoot, frame.eternalGapRoot, frame.mortalWheelRoot));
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

        // Advance portal era to 15 by a spine rotation.
        _rotate(Roots(15, keccak256("lair.state.era15"), keccak256("gap.15"), keccak256("wheel.15")));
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
